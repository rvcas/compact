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

//! Drop ledger cell writes immediately overwritten by a subsequent write to the same key
//! (`Damp/Optimize/LedgerDeadStore.lean`).

use super::super::bounds::BoundsState;
use super::super::ssa::DefMap;
use super::frame::{ConstAv, is_state_witness};
use crate::{CircuitInstr, ImpactStateValue, ImpactVmOp, ProofCircuit};

const DEAD_STORE_WINDOW: usize = 64;

fn cell_write_kv(
    instr: &CircuitInstr,
) -> Option<(ConstAv, &Vec<crate::AlignmentAtom>, &Vec<crate::CircuitVal>)> {
    let CircuitInstr::Ledger { guard, reads, ops } = instr else {
        return None;
    };
    if !guard.is_const_true() || !reads.is_empty() {
        return None;
    }
    let [
        ImpactVmOp::Push {
            storage: false,
            value:
                ImpactStateValue::Cell {
                    alignment: k_al,
                    values: k_vals,
                },
        },
        ImpactVmOp::Push {
            storage: true,
            value:
                ImpactStateValue::Cell {
                    alignment: v_al,
                    values: v_vals,
                },
        },
        ImpactVmOp::Ins {
            cached: false,
            n: 1,
        },
    ] = ops.as_slice()
    else {
        return None;
    };
    let kv = ConstAv::from_cell(k_al, k_vals)?;
    Some((kv, v_al, v_vals))
}

/// Drop cell writes overwritten before any intervening ledger interaction or user witness
/// (`--ledger-opt`).
pub fn ledger_dead_store(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);
    let mut out = Vec::with_capacity(snapshot.instructions.len());

    let instrs = &snapshot.instructions;
    for i in 0..instrs.len() {
        if let Some((kv, v_al, v_vals)) = cell_write_kv(&instrs[i]) {
            let total_field = v_al == &[crate::AlignmentAtom::Field]
                && v_vals.len() == 1
                && bounds.is_val_total(&snapshot, &defs, &v_vals[0]);
            let const_hash_val =
                ConstAv::from_cell(v_al, v_vals).is_some_and(|av| av.atoms.len() == 1);
            if total_field || const_hash_val {
                let limit = (i + 1 + DEAD_STORE_WINDOW).min(instrs.len());
                let mut overwritten = false;
                for item in &instrs[(i + 1)..limit] {
                    match item {
                        CircuitInstr::Ledger { .. } => {
                            if let Some((kv2, _, _)) = cell_write_kv(item)
                                && kv2 == kv
                            {
                                overwritten = true;
                            }
                            break;
                        }
                        CircuitInstr::Witness { target, .. } if is_state_witness(target) => break,
                        _ => {}
                    }
                }
                if overwritten {
                    continue;
                }
            }
        }
        out.push(instrs[i].clone());
    }

    circuit.instructions = out;
}
