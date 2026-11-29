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

//! Drop earlier range checks that are guaranteed to be enforced by a subsequent unconditional
//! `PersistentHash` byte-slot alignment (`Damp/Optimize/HashRanges.lean`).

use std::collections::HashMap;

use super::ssa::align_slot_bits;
use crate::{CircuitInstr, CircuitVal, ProofCircuit, WireConstraint, WireType};

/// Extract `(val, slot_bits)` pairs unconditionally range-checked by `PersistentHash` in `instr`.
pub fn expr_hash_slots(instr: &CircuitInstr) -> Vec<(CircuitVal, u32)> {
    let CircuitInstr::PersistentHash {
        alignment, inputs, ..
    } = instr
    else {
        return Vec::new();
    };
    let Some(slots) = align_slot_bits(alignment) else {
        return Vec::new();
    };
    if slots.len() > inputs.len() {
        return Vec::new();
    }
    slots
        .into_iter()
        .enumerate()
        .filter_map(|(i, sw)| sw.map(|w| (inputs[i].clone(), w)))
        .collect()
}

/// Drop earlier `ConstrainBits(v, n)` and relax `WitnessOut` `Bits(n)`/`Boolean` constraints when a
/// later unconditional `PersistentHash` hashes `v` at `<= n` bits (`--O3`).
pub fn hash_ranges(circuit: &mut ProofCircuit) {
    let n = circuit.instructions.len();
    // Backward pass: `future_slots[v.id]` stores minimum bit-width guaranteed to be checked later.
    let mut future_slots: HashMap<u32, u32> = HashMap::new();
    let mut drop_instr = vec![false; n];
    let mut weaken_witness: HashMap<usize, Vec<usize>> = HashMap::new();

    for (idx, instr) in circuit.instructions.iter().enumerate().rev() {
        match instr {
            CircuitInstr::ConstrainBits {
                val: CircuitVal::Var(v),
                bits,
            } if *bits < 255 => {
                if future_slots.get(&v.id).is_some_and(|&w| w <= *bits) {
                    drop_instr[idx] = true;
                }
            }
            CircuitInstr::Witness { outs, .. } => {
                let mut indices = Vec::new();
                for (o_idx, o) in outs.iter().enumerate() {
                    if o.val_t == WireType::Native {
                        let bits_needed = match o.constraint {
                            WireConstraint::Bits(b) if b < 255 => Some(b),
                            WireConstraint::Boolean => Some(1),
                            _ => None,
                        };
                        if let Some(bn) = bits_needed
                            && future_slots.get(&o.var.id).is_some_and(|&w| w <= bn)
                        {
                            indices.push(o_idx);
                        }
                    }
                    // `o.var` is bound here, so forget any future requirement before `Witness`.
                    future_slots.remove(&o.var.id);
                }
                if !indices.is_empty() {
                    weaken_witness.insert(idx, indices);
                }
            }
            CircuitInstr::Ledger { reads, .. } => {
                for r in reads {
                    future_slots.remove(&r.var.id);
                    for ev in &r.encoded_vars {
                        future_slots.remove(&ev.id);
                    }
                }
            }
            _ => {
                for v in super::ssa::defined_vars(instr) {
                    future_slots.remove(&v.id);
                }
                for (val, w) in expr_hash_slots(instr) {
                    if let CircuitVal::Var(v) = val {
                        future_slots
                            .entry(v.id)
                            .and_modify(|prev| *prev = (*prev).min(w))
                            .or_insert(w);
                    }
                }
            }
        }
    }

    if drop_instr.iter().any(|&d| d) || !weaken_witness.is_empty() {
        let orig = std::mem::take(&mut circuit.instructions);
        let mut out = Vec::with_capacity(orig.len());
        for (idx, mut instr) in orig.into_iter().enumerate() {
            if drop_instr[idx] {
                continue;
            }
            if let Some(indices) = weaken_witness.get(&idx)
                && let CircuitInstr::Witness { outs, .. } = &mut instr
            {
                for &oi in indices {
                    outs[oi].constraint = WireConstraint::None;
                }
            }
            out.push(instr);
        }
        circuit.instructions = out;
    }
}
