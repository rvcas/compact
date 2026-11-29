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

//! Guard-implied equality propagation (`Damp/Optimize/GuardImply.lean`).
//!
//! When earlier constraints guarantee `g == 1 => lhs == rhs`, simplifies later `CondSelect(g, lhs == rhs, 0)`
//! or `Mul(g, lhs == rhs)` to `g`.

use super::bounds::BoundsState;
use super::field::{circuit_val_to_fr, fr_to_circuit_val};
use super::simplify::simplify;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

fn match_sub(
    val: &CircuitVal,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> Option<(CircuitVal, CircuitVal)> {
    let CircuitVal::Var(v) = defs.resolve_val(circuit, val) else {
        return None;
    };
    let CircuitInstr::Add { a, b, .. } = defs.def_instr(circuit, v)? else {
        return None;
    };
    if let CircuitVal::Var(vb) = defs.resolve_val(circuit, b)
        && let Some(CircuitInstr::Neg { a: inner, .. }) = defs.def_instr(circuit, vb)
    {
        return Some((a.clone(), inner.clone()));
    }
    if let CircuitVal::Var(va) = defs.resolve_val(circuit, a)
        && let Some(CircuitInstr::Neg { a: inner, .. }) = defs.def_instr(circuit, va)
    {
        return Some((b.clone(), inner.clone()));
    }
    if let Some(fb) = circuit_val_to_fr(b) {
        return Some((a.clone(), fr_to_circuit_val(-fb)));
    }
    if let Some(fa) = circuit_val_to_fr(a) {
        return Some((b.clone(), fr_to_circuit_val(-fa)));
    }
    None
}

/// Propagate guard-implied equalities `(g == 1 => a == b)` to eliminate redundant `TestEq` checks (`--O3`).
pub fn guard_imply(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);

    // Track `(g_canon, a_canon, b_canon)`.
    let mut implied: Vec<(CircuitVal, CircuitVal, CircuitVal)> = Vec::new();
    let has_imply = |implied: &[(CircuitVal, CircuitVal, CircuitVal)],
                     g: &CircuitVal,
                     a: &CircuitVal,
                     b: &CircuitVal|
     -> bool {
        let rg = defs.resolve_val(&snapshot, g);
        let ra = defs.resolve_val(&snapshot, a);
        let rb = defs.resolve_val(&snapshot, b);
        implied
            .iter()
            .any(|(ig, ia, ib)| *ig == rg && ((*ia == ra && *ib == rb) || (*ia == rb && *ib == ra)))
    };

    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for instr in orig {
        let mut rewritten = instr.clone();

        match &instr {
            CircuitInstr::CondSelect { bit, a, b, output } if b.is_const_false() => {
                if bounds.is_bit(bit)
                    && let CircuitVal::Var(va) = defs.resolve_val(&snapshot, a)
                    && let Some(CircuitInstr::TestEq { a: lhs, b: rhs, .. }) =
                        defs.def_instr(&snapshot, va)
                    && has_imply(&implied, bit, lhs, rhs)
                    && bounds.is_val_total(&snapshot, &defs, lhs)
                    && bounds.is_val_total(&snapshot, &defs, rhs)
                {
                    rewritten = CircuitInstr::Copy {
                        val: bit.clone(),
                        output: *output,
                    };
                    changed = true;
                }
                if matches!(rewritten, CircuitInstr::CondSelect { .. })
                    && bounds.is_bit(a)
                    && let CircuitVal::Var(vb) = defs.resolve_val(&snapshot, bit)
                    && let Some(CircuitInstr::TestEq { a: lhs, b: rhs, .. }) =
                        defs.def_instr(&snapshot, vb)
                    && has_imply(&implied, a, lhs, rhs)
                    && bounds.is_val_total(&snapshot, &defs, lhs)
                    && bounds.is_val_total(&snapshot, &defs, rhs)
                {
                    rewritten = CircuitInstr::Copy {
                        val: a.clone(),
                        output: *output,
                    };
                    changed = true;
                }
            }
            CircuitInstr::Mul { a, b, output } => {
                if bounds.is_bit(a) {
                    if let CircuitVal::Var(vb) = defs.resolve_val(&snapshot, b)
                        && let Some(CircuitInstr::TestEq { a: lhs, b: rhs, .. }) =
                            defs.def_instr(&snapshot, vb)
                        && has_imply(&implied, a, lhs, rhs)
                        && bounds.is_val_total(&snapshot, &defs, lhs)
                        && bounds.is_val_total(&snapshot, &defs, rhs)
                    {
                        rewritten = CircuitInstr::Copy {
                            val: a.clone(),
                            output: *output,
                        };
                        changed = true;
                    }
                } else if bounds.is_bit(b)
                    && let CircuitVal::Var(va) = defs.resolve_val(&snapshot, a)
                    && let Some(CircuitInstr::TestEq { a: lhs, b: rhs, .. }) =
                        defs.def_instr(&snapshot, va)
                    && has_imply(&implied, b, lhs, rhs)
                    && bounds.is_val_total(&snapshot, &defs, lhs)
                    && bounds.is_val_total(&snapshot, &defs, rhs)
                {
                    rewritten = CircuitInstr::Copy {
                        val: b.clone(),
                        output: *output,
                    };
                    changed = true;
                }
            }
            _ => {}
        }

        // Learn facts from rewritten `ConstrainEq` / `Assert`.
        match &rewritten {
            CircuitInstr::ConstrainEq { a, b } => {
                // `CondSelect(g, lhs, c) == c` -> `g == 1 => lhs == c`
                if let CircuitVal::Var(va) = defs.resolve_val(&snapshot, a)
                    && let Some(CircuitInstr::CondSelect {
                        bit, a: t, b: f, ..
                    }) = defs.def_instr(&snapshot, va)
                    && defs.resolve_val(&snapshot, f) == defs.resolve_val(&snapshot, b)
                {
                    implied.push((
                        defs.resolve_val(&snapshot, bit),
                        defs.resolve_val(&snapshot, t),
                        defs.resolve_val(&snapshot, b),
                    ));
                }
                let zero_side = if b.is_const_false() {
                    Some(a)
                } else if a.is_const_false() {
                    Some(b)
                } else {
                    None
                };
                if let Some(CircuitVal::Var(zv)) = zero_side.map(|z| defs.resolve_val(&snapshot, z))
                    && let Some(def_i) = defs.def_instr(&snapshot, zv)
                {
                    match def_i {
                        CircuitInstr::Mul { a: ma, b: mb, .. } => {
                            if let Some((x, y)) = match_sub(mb, &snapshot, &defs) {
                                implied.push((
                                    defs.resolve_val(&snapshot, ma),
                                    defs.resolve_val(&snapshot, &x),
                                    defs.resolve_val(&snapshot, &y),
                                ));
                            } else if let Some((x, y)) = match_sub(ma, &snapshot, &defs) {
                                implied.push((
                                    defs.resolve_val(&snapshot, mb),
                                    defs.resolve_val(&snapshot, &x),
                                    defs.resolve_val(&snapshot, &y),
                                ));
                            }
                        }
                        CircuitInstr::CondSelect {
                            bit, a: t, b: f, ..
                        } if f.is_const_false() => {
                            if let Some((x, y)) = match_sub(t, &snapshot, &defs) {
                                implied.push((
                                    defs.resolve_val(&snapshot, bit),
                                    defs.resolve_val(&snapshot, &x),
                                    defs.resolve_val(&snapshot, &y),
                                ));
                            }
                        }
                        _ => {}
                    }
                }
            }
            CircuitInstr::Assert { cond, .. } => {
                if let CircuitVal::Var(cv) = defs.resolve_val(&snapshot, cond)
                    && let Some(CircuitInstr::CondSelect { bit, a, b, .. }) =
                        defs.def_instr(&snapshot, cv)
                    && b.is_const_true()
                    && let CircuitVal::Var(av) = defs.resolve_val(&snapshot, a)
                    && let Some(CircuitInstr::TestEq { a: x, b: y, .. }) =
                        defs.def_instr(&snapshot, av)
                {
                    implied.push((
                        defs.resolve_val(&snapshot, bit),
                        defs.resolve_val(&snapshot, x),
                        defs.resolve_val(&snapshot, y),
                    ));
                }
            }
            _ => {}
        }

        out.push(rewritten);
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}
