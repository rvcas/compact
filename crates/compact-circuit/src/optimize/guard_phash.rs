// This file is part of Compact.
// Copyright (C) 2025 Midnight Foundation
// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Unwrap guard-selected inputs inside `PersistentHash` when an earlier unconditional hash already
//! validated their byte-slot bit-widths (`Damp/Optimize/GuardPhash.lean`).

use std::collections::HashMap;

use super::hash_ranges::expr_hash_slots;
use super::simplify::simplify;
use super::ssa::{DefMap, align_slot_bits};
use crate::{CircuitInstr, CircuitVal, CircuitVar, ProofCircuit};

/// Unwrap guard-selected `PersistentHash` inputs inside guarded `Ledger` statements when an earlier
/// hash already proved the underlying value fits the required byte-slot bit-width (`--O3`).
pub fn guard_phash(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);

    // Known unconditional hashed byte widths `(canon_var_id -> min_bits_hashed)`.
    let mut hashed_widths: HashMap<u32, u32> = HashMap::new();
    let mut phashes_used_in_ledger: HashMap<u32, CircuitVal> = HashMap::new();
    let mut phash_all_uses_match_guard: HashMap<u32, Option<CircuitVal>> = HashMap::new();

    // Map `BytesIntoNatives` outputs back to `PersistentHash` bytes var.
    let mut bin_to_bytes: HashMap<u32, CircuitVar> = HashMap::new();
    for instr in &snapshot.instructions {
        if let CircuitInstr::BytesIntoNatives { bytes, outputs } = instr {
            for o in outputs {
                bin_to_bytes.insert(o.id, *bytes);
            }
        }
    }

    for instr in &snapshot.instructions {
        if let CircuitInstr::Ledger { guard, .. } = instr {
            super::ssa::visit_instr_uses(instr, |v| {
                if let CircuitVal::Var(rv) = defs.resolve_val(&snapshot, v)
                    && let Some(b) = bin_to_bytes.get(&rv.id)
                {
                    phashes_used_in_ledger
                        .entry(b.id)
                        .or_insert_with(|| guard.clone());
                    phash_all_uses_match_guard
                        .entry(b.id)
                        .and_modify(|e| {
                            if e.as_ref() != Some(guard) {
                                *e = None;
                            }
                        })
                        .or_insert_with(|| Some(guard.clone()));
                }
            });
        } else if !matches!(instr, CircuitInstr::BytesIntoNatives { .. }) {
            super::ssa::visit_instr_uses(instr, |v| {
                if let CircuitVal::Var(rv) = defs.resolve_val(&snapshot, v)
                    && let Some(b) = bin_to_bytes.get(&rv.id)
                {
                    phash_all_uses_match_guard.insert(b.id, None);
                }
            });
        }
    }

    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for instr in orig {
        if let CircuitInstr::PersistentHash {
            alignment,
            inputs,
            output,
        } = &instr
            && let Some(Some(guard)) = phash_all_uses_match_guard.get(&output.id)
            && let Some(slots) = align_slot_bits(alignment)
        {
            let mut new_inputs = inputs.clone();
            let mut local_changed = false;
            for (idx, inp) in inputs.iter().enumerate() {
                let Some(Some(w)) = slots.get(idx).copied() else {
                    continue;
                };
                if let CircuitVal::Var(sv) = defs.resolve_val(&snapshot, inp)
                    && let Some(CircuitInstr::CondSelect { bit, a, b, .. }) =
                        defs.def_instr(&snapshot, sv)
                {
                    let unwrapped = if b.is_const_false()
                        && defs.resolve_val(&snapshot, bit) == defs.resolve_val(&snapshot, guard)
                    {
                        Some(a.clone())
                    } else if a.is_const_false() && defs.is_negation_of(&snapshot, guard, bit) {
                        Some(b.clone())
                    } else {
                        None
                    };
                    if let Some(u) = unwrapped
                        && let CircuitVal::Var(uv) = defs.resolve_val(&snapshot, &u)
                        && hashed_widths.get(&uv.id).is_some_and(|&w_prev| w_prev <= w)
                    {
                        new_inputs[idx] = u;
                        local_changed = true;
                    }
                }
            }
            if local_changed {
                let new_ph = CircuitInstr::PersistentHash {
                    alignment: alignment.clone(),
                    inputs: new_inputs,
                    output: *output,
                };
                for (val, w) in expr_hash_slots(&new_ph) {
                    if let CircuitVal::Var(uv) = defs.resolve_val(&snapshot, &val) {
                        hashed_widths
                            .entry(uv.id)
                            .and_modify(|prev| *prev = (*prev).min(w))
                            .or_insert(w);
                    }
                }
                out.push(new_ph);
                changed = true;
                continue;
            }
        }

        // Record slots unconditionally hashed by non-witness instructions.
        if !matches!(instr, CircuitInstr::Witness { .. }) {
            for (val, w) in expr_hash_slots(&instr) {
                if let CircuitVal::Var(uv) = defs.resolve_val(&snapshot, &val) {
                    hashed_widths
                        .entry(uv.id)
                        .and_modify(|prev| *prev = (*prev).min(w))
                        .or_insert(w);
                }
            }
        }
        out.push(instr);
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}
