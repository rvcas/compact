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

//! Eliminate or zero inactive (`guard == 0`) ledger transactions (`Damp/Optimize/ZeroLedger.lean`).

use super::bounds::BoundsState;
use super::dead_phash::dead_phash;
use super::simplify::simplify;
use super::ssa::{DefMap, visit_state_value_vals};
use crate::{CircuitInstr, CircuitVal, ImpactVmOp, PathSegment, ProofCircuit};

/// Replace total operands inside `guard == 0` `Ledger` transactions with `0` (`--O3`), preserving
/// `reads` and `Popeq.results`. Also triggers `dead_phash` cleanup when any persistent hash becomes dead.
pub fn zero_ledger_phash(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);
    let mut changed = false;

    for instr in &mut circuit.instructions {
        let CircuitInstr::Ledger { guard, reads, ops } = instr else {
            continue;
        };
        if !defs.resolve_val(&snapshot, guard).is_const_false()
            || (reads.is_empty() && ops.is_empty())
        {
            continue;
        }
        for op in ops.iter_mut() {
            match op {
                ImpactVmOp::Idx { path, .. } => {
                    for seg in path {
                        if let PathSegment::Dynamic { values, .. } = seg {
                            for v in values {
                                if !v.is_const_false() && bounds.is_val_total(&snapshot, &defs, v) {
                                    *v = CircuitVal::FALSE;
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                ImpactVmOp::Push { value, .. } => {
                    super::ssa::rewrite_state_value_vals(value, &mut |v| {
                        if !v.is_const_false() && bounds.is_val_total(&snapshot, &defs, v) {
                            *v = CircuitVal::FALSE;
                            changed = true;
                        }
                    });
                }
                ImpactVmOp::Addi { immediate } | ImpactVmOp::Subi { immediate }
                    if !immediate.is_const_false()
                        && bounds.is_val_total(&snapshot, &defs, immediate) =>
                {
                    *immediate = CircuitVal::FALSE;
                    changed = true;
                }
                _ => {}
            }
        }
    }

    if changed {
        dead_phash(circuit);
        simplify(circuit);
    }
}

/// Drop `Ledger { guard == 0, reads: [], ops }` statements whose operands all evaluate totally
/// (`--O3 --ledger-opt`).
pub fn dead_zero_ledger(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);

    circuit.instructions.retain(|instr| {
        let CircuitInstr::Ledger { guard, reads, ops } = instr else {
            return true;
        };
        if !reads.is_empty()
            || ops.is_empty()
            || !defs.resolve_val(&snapshot, guard).is_const_false()
        {
            return true;
        }
        let mut all_total = true;
        for op in ops {
            match op {
                ImpactVmOp::Idx { path, .. } => {
                    for seg in path {
                        if let PathSegment::Dynamic { values, .. } = seg {
                            for v in values {
                                if !bounds.is_val_total(&snapshot, &defs, v) {
                                    all_total = false;
                                }
                            }
                        }
                    }
                }
                ImpactVmOp::Push { value, .. } => {
                    visit_state_value_vals(value, &mut |v| {
                        if !bounds.is_val_total(&snapshot, &defs, v) {
                            all_total = false;
                        }
                    });
                }
                ImpactVmOp::Addi { immediate } | ImpactVmOp::Subi { immediate }
                    if !bounds.is_val_total(&snapshot, &defs, immediate) =>
                {
                    all_total = false;
                }
                _ => {}
            }
        }
        !all_total
    });
}
