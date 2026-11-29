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

//! Eliminate unused `PersistentHash` gates by replacing them with the byte-slot range checks
//! implied by their alignment (`Damp/Optimize/DeadPhash.lean`).

use std::collections::HashSet;

use super::bounds::BoundsState;
use super::ssa::{DefMap, align_slot_bits, visit_instr_uses};
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Replace unused `(PersistentHash, BytesIntoNatives)` pairs whose alignment has valid shape
/// and total inputs with `ConstrainBits` checks on any slots not already proven to fit (`--O3`).
pub fn dead_phash(circuit: &mut ProofCircuit) {
    // Run until no more dead `PersistentHash` + `BytesIntoNatives` pairs remain.
    for _ in 0..4 {
        if !dead_phash_step(circuit) {
            break;
        }
    }
}

fn dead_phash_step(circuit: &mut ProofCircuit) -> bool {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);

    // Compute bounds per instruction index BEFORE executing that instruction.
    let mut bounds_before = Vec::with_capacity(snapshot.instructions.len());
    let mut cur_bounds = BoundsState::new(snapshot.var_names.len());
    for instr in &snapshot.instructions {
        bounds_before.push(cur_bounds.clone());
        cur_bounds.step_with_defs(instr, &snapshot, &defs);
    }

    // Track live variables backward; note `BytesIntoNatives` whose outputs are all dead is dead,
    // which in turn makes its input `bytes` dead if unused elsewhere.
    let mut live: HashSet<u32> = HashSet::new();
    let mut dead_bin = vec![false; snapshot.instructions.len()];
    for (idx, instr) in snapshot.instructions.iter().enumerate().rev() {
        match instr {
            CircuitInstr::BytesIntoNatives { bytes, outputs } => {
                if outputs.iter().all(|o| !live.contains(&o.id)) {
                    dead_bin[idx] = true;
                } else {
                    live.insert(bytes.id);
                }
            }
            CircuitInstr::PersistentHash { output, inputs, .. } => {
                if live.contains(&output.id) {
                    for inp in inputs {
                        if let CircuitVal::Var(v) = inp {
                            live.insert(v.id);
                        }
                    }
                }
            }
            _ => {
                visit_instr_uses(instr, |v| {
                    if let CircuitVal::Var(var) = v {
                        live.insert(var.id);
                    }
                });
            }
        }
    }

    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for (idx, instr) in orig.into_iter().enumerate() {
        if dead_bin[idx] {
            changed = true;
            continue;
        }
        if let CircuitInstr::PersistentHash {
            alignment,
            inputs,
            output,
        } = &instr
            && !live.contains(&output.id)
            && let Some(slots) = align_slot_bits(alignment)
        {
            let b = &bounds_before[idx];
            if slots.len() <= inputs.len()
                && inputs
                    .iter()
                    .all(|inp| b.is_val_total(&snapshot, &defs, inp))
            {
                for (s_idx, slot) in slots.into_iter().enumerate() {
                    if let Some(w) = slot
                        && !b.fits_bits(&inputs[s_idx], w)
                    {
                        out.push(CircuitInstr::ConstrainBits {
                            val: inputs[s_idx].clone(),
                            bits: w,
                        });
                    }
                }
                changed = true;
                continue;
            }
        }
        out.push(instr);
    }

    circuit.instructions = out;
    changed
}
