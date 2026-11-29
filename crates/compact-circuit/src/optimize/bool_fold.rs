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

//! Boolean 0/1 constraint folding and known-bit comparison normalization (`Damp/Optimize/BoolFold.lean`).
//!
//! - Collapses known-bit `TestEq(x, 1) -> x`, `TestEq(x, 0) -> Not(x)` (if total)
//! - Flattens `CondSelect(TestEq(c0, 0), a, b)` / `CondSelect(TestEq(c0, 1), a, b)` for known-bit `c0`
//! - Collapses `CondSelect(TestEq(u, v), u, v) -> v` (when `u` total)
//! - Collapses nested `CondSelect(c, CondSelect(c, t2, e2), b)`

use super::bounds::BoundsState;
use super::field::circuit_val_to_fr;
use super::simplify::simplify;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};
use midnight_transient_crypto::curve::Fr;

fn as_eq_const(
    val: &CircuitVal,
    target: Fr,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> Option<CircuitVal> {
    let CircuitVal::Var(v) = defs.resolve_val(circuit, val) else {
        return None;
    };
    let Some(CircuitInstr::TestEq { a, b, .. }) = defs.def_instr(circuit, v) else {
        return None;
    };
    if circuit_val_to_fr(b) == Some(target) {
        Some(a.clone())
    } else if circuit_val_to_fr(a) == Some(target) {
        Some(b.clone())
    } else {
        None
    }
}

/// Collapse boolean 0/1 constraints, fold known-bit `TestEq`, and simplify nested/comparison `CondSelect`s.
pub fn bool_fold(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let bounds = BoundsState::from_circuit(circuit);
    let mut changed = false;

    for idx in 0..circuit.instructions.len() {
        let repl: Option<CircuitInstr> = match &circuit.instructions[idx] {
            CircuitInstr::TestEq { a, b, output } => {
                if bounds.is_bit(a) {
                    match circuit_val_to_fr(b) {
                        Some(k) if k == Fr::from(1u64) => Some(CircuitInstr::Copy {
                            val: a.clone(),
                            output: *output,
                        }),
                        Some(k) if k == Fr::from(0u64) => Some(CircuitInstr::Not {
                            a: a.clone(),
                            output: *output,
                        }),
                        _ => None,
                    }
                } else if bounds.is_bit(b) {
                    match circuit_val_to_fr(a) {
                        Some(k) if k == Fr::from(1u64) => Some(CircuitInstr::Copy {
                            val: b.clone(),
                            output: *output,
                        }),
                        Some(k) if k == Fr::from(0u64) => Some(CircuitInstr::Not {
                            a: b.clone(),
                            output: *output,
                        }),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            CircuitInstr::CondSelect { bit, a, b, output } => {
                let mut new_a = a.clone();
                let mut new_b = b.clone();
                let mut touched = false;

                // Collapse nested select when outer `bit` is a known bit.
                if bounds.is_bit(bit) {
                    let rbit = defs.resolve_val(circuit, bit);
                    if let CircuitVal::Var(va) = defs.resolve_val(circuit, a)
                        && let Some(CircuitInstr::CondSelect {
                            bit: c2,
                            a: t2,
                            b: e2,
                            ..
                        }) = defs.def_instr(circuit, va)
                    {
                        let rc2 = defs.resolve_val(circuit, c2);
                        if rc2 == rbit && bounds.is_val_total(circuit, &defs, e2) {
                            new_a = t2.clone();
                            touched = true;
                        } else if defs.is_negation_of(circuit, &rc2, &rbit)
                            && bounds.is_val_total(circuit, &defs, t2)
                        {
                            new_a = e2.clone();
                            touched = true;
                        }
                    }
                    if let CircuitVal::Var(vb) = defs.resolve_val(circuit, b)
                        && let Some(CircuitInstr::CondSelect {
                            bit: c2,
                            a: t2,
                            b: e2,
                            ..
                        }) = defs.def_instr(circuit, vb)
                    {
                        let rc2 = defs.resolve_val(circuit, c2);
                        if rc2 == rbit && bounds.is_val_total(circuit, &defs, t2) {
                            new_b = e2.clone();
                            touched = true;
                        } else if defs.is_negation_of(circuit, &rc2, &rbit)
                            && bounds.is_val_total(circuit, &defs, e2)
                        {
                            new_b = t2.clone();
                            touched = true;
                        }
                    }
                }

                // `select (eq u v) a b -> b` when `{u, v} == {a, b}` and `a` is total.
                let mut done = None;
                if bounds.is_val_total(circuit, &defs, &new_a)
                    && let CircuitVal::Var(vb) = defs.resolve_val(circuit, bit)
                    && let Some(CircuitInstr::TestEq { a: u, b: v, .. }) =
                        defs.def_instr(circuit, vb)
                {
                    let ru = defs.resolve_val(circuit, u);
                    let rv = defs.resolve_val(circuit, v);
                    let ra = defs.resolve_val(circuit, &new_a);
                    let rb = defs.resolve_val(circuit, &new_b);
                    if (ru == ra && rv == rb) || (ru == rb && rv == ra) {
                        done = Some(CircuitInstr::Copy {
                            val: new_b.clone(),
                            output: *output,
                        });
                    }
                }

                if done.is_none() {
                    if let Some(c0) = as_eq_const(bit, Fr::from(0u64), circuit, &defs) {
                        if bounds.is_bit(&c0) {
                            done = Some(if new_a.is_const_false() && new_b.is_const_true() {
                                CircuitInstr::Copy {
                                    val: c0,
                                    output: *output,
                                }
                            } else {
                                CircuitInstr::CondSelect {
                                    bit: c0,
                                    a: new_b,
                                    b: new_a,
                                    output: *output,
                                }
                            });
                        }
                    } else if let Some(c0) = as_eq_const(bit, Fr::from(1u64), circuit, &defs) {
                        if bounds.is_bit(&c0) {
                            done = Some(if new_a.is_const_false() && new_b.is_const_true() {
                                CircuitInstr::Not {
                                    a: c0,
                                    output: *output,
                                }
                            } else {
                                CircuitInstr::CondSelect {
                                    bit: c0,
                                    a: new_a,
                                    b: new_b,
                                    output: *output,
                                }
                            });
                        }
                    } else if touched {
                        done = Some(CircuitInstr::CondSelect {
                            bit: bit.clone(),
                            a: new_a,
                            b: new_b,
                            output: *output,
                        });
                    }
                }
                done
            }
            CircuitInstr::ConstrainEq { a, b } => {
                // Recognize `CondSelect(TestEq(x, 1), 0, x) == 0` -> `ConstrainToBoolean(x)`
                let candidate = if b.is_const_false() {
                    Some(a)
                } else if a.is_const_false() {
                    Some(b)
                } else {
                    None
                };
                if let Some(CircuitVal::Var(v)) = candidate.map(|c| defs.resolve_val(circuit, c)) {
                    if let Some(CircuitInstr::CondSelect {
                        bit, a: sa, b: sb, ..
                    }) = defs.def_instr(circuit, v)
                    {
                        if sa.is_const_false() {
                            if let Some(x) = as_eq_const(bit, Fr::from(1u64), circuit, &defs) {
                                if defs.resolve_val(circuit, &x) == defs.resolve_val(circuit, sb) {
                                    Some(CircuitInstr::ConstrainToBoolean { val: x })
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };

        if let Some(r) = repl {
            circuit.instructions[idx] = r;
            changed = true;
        }
    }

    if changed {
        simplify(circuit);
    }
}
