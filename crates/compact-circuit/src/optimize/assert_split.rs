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

//! Split compound `Assert` statements into smaller equality/zero checks
//! (`Damp/Optimize/AssertSplit.lean`).
//!
//! - `Assert(CondSelect(a, b, 0))` -> `Assert(a)` + `Assert(b)` recursively
//! - `Assert(CondSelect(a, 0, b))` -> `ConstrainEq(a, 0)` + (if `b != 1`, `Assert(b)`)
//! - `Assert(Not(a))` -> `ConstrainEq(a, 0)`
//! - `Assert(TestEq(a, b))` -> `ConstrainEq(a, b)`
//! - `Assert(CondSelect(g, body, 1))` / `Assert(CondSelect(g, 1, body))` when `body` is
//!   `TestEq(a, b)`, `Not(a)` (with `is_bit(a)`), or conjunction under simple guard `g`.

use midnight_transient_crypto::curve::Fr;

use super::bounds::BoundsState;
use super::field::{circuit_val_to_fr, fr_to_circuit_val};
use super::ssa::{DefMap, alloc_var};
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

const SPLIT_FUEL: usize = 16;

fn is_simple_atom(val: &CircuitVal) -> bool {
    match val {
        CircuitVal::Var(_) | CircuitVal::Imm(_) | CircuitVal::ImmBytes(_) => true,
    }
}

fn is_split_guard(allow_eq: bool, val: &CircuitVal, circuit: &ProofCircuit, defs: &DefMap) -> bool {
    if is_simple_atom(val) {
        if allow_eq {
            return true;
        }
        if let CircuitVal::Var(v) = val
            && matches!(
                defs.def_instr(circuit, *v),
                Some(CircuitInstr::TestEq { .. })
            )
        {
            return false;
        }
        return true;
    }
    false
}

fn emit_eq_diff(
    a: &CircuitVal,
    b: &CircuitVal,
    circuit: &mut ProofCircuit,
    out: &mut Vec<CircuitInstr>,
) -> CircuitVal {
    if let Some(fb) = circuit_val_to_fr(b) {
        if fb == Fr::from(0u64) {
            return a.clone();
        }
        let tmp = alloc_var(circuit, "eq_diff");
        out.push(CircuitInstr::Add {
            a: a.clone(),
            b: fr_to_circuit_val(-fb),
            output: tmp,
        });
        return CircuitVal::Var(tmp);
    }
    if let Some(fa) = circuit_val_to_fr(a) {
        if fa == Fr::from(0u64) {
            return b.clone();
        }
        let tmp = alloc_var(circuit, "eq_diff");
        out.push(CircuitInstr::Add {
            a: b.clone(),
            b: fr_to_circuit_val(-fa),
            output: tmp,
        });
        return CircuitVal::Var(tmp);
    }
    let neg_b = alloc_var(circuit, "neg");
    out.push(CircuitInstr::Neg {
        a: b.clone(),
        output: neg_b,
    });
    let diff = alloc_var(circuit, "eq_diff");
    out.push(CircuitInstr::Add {
        a: a.clone(),
        b: CircuitVal::Var(neg_b),
        output: diff,
    });
    CircuitVal::Var(diff)
}

fn emit_guarded_zero(
    g: &CircuitVal,
    pos: bool,
    expr: &CircuitVal,
    bounds: &BoundsState,
    circuit: &mut ProofCircuit,
    out: &mut Vec<CircuitInstr>,
) {
    let sel_var = alloc_var(circuit, "guarded");
    if pos && bounds.is_bit(g) {
        out.push(CircuitInstr::Mul {
            a: g.clone(),
            b: expr.clone(),
            output: sel_var,
        });
    } else if pos {
        out.push(CircuitInstr::CondSelect {
            bit: g.clone(),
            a: expr.clone(),
            b: CircuitVal::FALSE,
            output: sel_var,
        });
    } else {
        out.push(CircuitInstr::CondSelect {
            bit: g.clone(),
            a: CircuitVal::FALSE,
            b: expr.clone(),
            output: sel_var,
        });
    }
    out.push(CircuitInstr::ConstrainEq {
        a: CircuitVal::Var(sel_var),
        b: CircuitVal::FALSE,
    });
}

enum GuardedBody {
    Eq(CircuitVal, CircuitVal),
    And(CircuitVal, CircuitVal),
    Not(CircuitVal),
}

fn classify_body(val: &CircuitVal, circuit: &ProofCircuit, defs: &DefMap) -> Option<GuardedBody> {
    let CircuitVal::Var(v) = defs.resolve_val(circuit, val) else {
        return None;
    };
    match defs.def_instr(circuit, v)? {
        CircuitInstr::TestEq { a, b, .. } => Some(GuardedBody::Eq(a.clone(), b.clone())),
        CircuitInstr::Not { a, .. } => Some(GuardedBody::Not(a.clone())),
        CircuitInstr::CondSelect { bit, a, b, .. } if b.is_const_false() => {
            Some(GuardedBody::And(bit.clone(), a.clone()))
        }
        CircuitInstr::CondSelect { bit, a, b, .. } if a.is_const_false() && b.is_const_true() => {
            Some(GuardedBody::Not(bit.clone()))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn split_cond(
    cond: &CircuitVal,
    msg: &str,
    allow_eq: bool,
    fuel: usize,
    snapshot: &ProofCircuit,
    defs: &DefMap,
    bounds: &BoundsState,
    circuit: &mut ProofCircuit,
    out: &mut Vec<CircuitInstr>,
) {
    if fuel == 0 {
        out.push(CircuitInstr::Assert {
            cond: cond.clone(),
            message: msg.to_owned(),
        });
        return;
    }

    let resolved = defs.resolve_val(snapshot, cond);
    if let CircuitVal::Var(v) = resolved
        && let Some(def_i) = defs.def_instr(snapshot, v)
    {
        match def_i {
            CircuitInstr::Not { a, .. } => {
                out.push(CircuitInstr::ConstrainEq {
                    a: a.clone(),
                    b: CircuitVal::FALSE,
                });
                return;
            }
            CircuitInstr::CondSelect { bit, a, b, .. } if b.is_const_false() => {
                split_cond(
                    bit,
                    msg,
                    allow_eq,
                    fuel - 1,
                    snapshot,
                    defs,
                    bounds,
                    circuit,
                    out,
                );
                split_cond(
                    a,
                    msg,
                    allow_eq,
                    fuel - 1,
                    snapshot,
                    defs,
                    bounds,
                    circuit,
                    out,
                );
                return;
            }
            CircuitInstr::CondSelect { bit, a, b, .. } if a.is_const_false() => {
                out.push(CircuitInstr::ConstrainEq {
                    a: bit.clone(),
                    b: CircuitVal::FALSE,
                });
                if !b.is_const_true() {
                    split_cond(
                        b,
                        msg,
                        allow_eq,
                        fuel - 1,
                        snapshot,
                        defs,
                        bounds,
                        circuit,
                        out,
                    );
                }
                return;
            }
            CircuitInstr::TestEq { a, b, .. } => {
                out.push(CircuitInstr::ConstrainEq {
                    a: a.clone(),
                    b: b.clone(),
                });
                return;
            }
            CircuitInstr::CondSelect { bit, a, b, .. }
                if b.is_const_true() || a.is_const_true() =>
            {
                let (pos, g, body) = if b.is_const_true() {
                    (true, bit, a)
                } else {
                    (false, bit, b)
                };
                match classify_body(body, snapshot, defs) {
                    Some(GuardedBody::Eq(ea, eb)) => {
                        let diff = emit_eq_diff(&ea, &eb, circuit, out);
                        emit_guarded_zero(g, pos, &diff, bounds, circuit, out);
                        return;
                    }
                    Some(GuardedBody::Not(na)) if bounds.is_bit(&na) => {
                        emit_guarded_zero(g, pos, &na, bounds, circuit, out);
                        return;
                    }
                    Some(GuardedBody::And(ba, bb))
                        if is_split_guard(allow_eq, g, snapshot, defs) && bounds.is_bit(&ba) =>
                    {
                        let g1 = alloc_var(circuit, "g_split");
                        let g2 = alloc_var(circuit, "g_split");
                        if pos {
                            out.push(CircuitInstr::CondSelect {
                                bit: g.clone(),
                                a: ba,
                                b: CircuitVal::TRUE,
                                output: g1,
                            });
                            out.push(CircuitInstr::CondSelect {
                                bit: g.clone(),
                                a: bb,
                                b: CircuitVal::TRUE,
                                output: g2,
                            });
                        } else {
                            out.push(CircuitInstr::CondSelect {
                                bit: g.clone(),
                                a: CircuitVal::TRUE,
                                b: ba,
                                output: g1,
                            });
                            out.push(CircuitInstr::CondSelect {
                                bit: g.clone(),
                                a: CircuitVal::TRUE,
                                b: bb,
                                output: g2,
                            });
                        }
                        out.push(CircuitInstr::Assert {
                            cond: CircuitVal::Var(g1),
                            message: msg.to_owned(),
                        });
                        out.push(CircuitInstr::Assert {
                            cond: CircuitVal::Var(g2),
                            message: msg.to_owned(),
                        });
                        return;
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    out.push(CircuitInstr::Assert {
        cond: cond.clone(),
        message: msg.to_owned(),
    });
}

fn run_assert_split(circuit: &mut ProofCircuit, allow_eq: bool) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut bounds = BoundsState::new(snapshot.var_names.len());
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());

    for instr in orig {
        match &instr {
            CircuitInstr::Assert { cond, message } => {
                split_cond(
                    cond, message, allow_eq, SPLIT_FUEL, &snapshot, &defs, &bounds, circuit,
                    &mut out,
                );
                bounds.step_with_defs(&instr, &snapshot, &defs);
            }
            _ => {
                bounds.step_with_defs(&instr, &snapshot, &defs);
                out.push(instr);
            }
        }
    }

    circuit.instructions = out;
}

/// Split compound assertions without duplicating equality guards (`--O2`).
pub fn assert_split(circuit: &mut ProofCircuit) {
    run_assert_split(circuit, false);
}

/// Split compound assertions including simple equality guards (`--O3`).
pub fn assert_split_max(circuit: &mut ProofCircuit) {
    run_assert_split(circuit, true);
}
