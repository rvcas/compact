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

//! Guard-implied conditional simplification, complementary guarded equality merging, and single
//! guarded equality simplification (`Damp/Optimize/GuardSelect.lean`).

use std::collections::HashSet;

use super::bounds::BoundsState;
use super::simplify::simplify;
use super::ssa::{DefMap, alloc_var, visit_instr_uses};
use crate::{CircuitInstr, CircuitVal, CircuitVar, ProofCircuit};

fn as_guarded_eq_zero(
    instr: &CircuitInstr,
    circuit: &ProofCircuit,
    defs: &DefMap,
    bounds: &BoundsState,
) -> Option<(CircuitVal, bool, CircuitVal)> {
    let CircuitInstr::ConstrainEq { a, b } = instr else {
        return None;
    };
    let candidate = if b.is_const_false() {
        a
    } else if a.is_const_false() {
        b
    } else {
        return None;
    };
    let CircuitVal::Var(v) = defs.resolve_val(circuit, candidate) else {
        return None;
    };
    match defs.def_instr(circuit, v)? {
        CircuitInstr::Mul { a: g, b: d, .. } if bounds.is_bit(g) => {
            Some((g.clone(), true, d.clone()))
        }
        CircuitInstr::CondSelect {
            bit, a: t, b: f, ..
        } if bounds.is_bit(bit) => {
            if f.is_const_false() {
                Some((bit.clone(), true, t.clone()))
            } else if t.is_const_false() {
                Some((bit.clone(), false, f.clone()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_diff(
    val: &CircuitVal,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> Option<(CircuitVal, CircuitVal)> {
    let CircuitVal::Var(v) = defs.resolve_val(circuit, val) else {
        return None;
    };
    match defs.def_instr(circuit, v)? {
        CircuitInstr::Add { a, b, .. } => {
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
            if let Some(fb) = super::field::circuit_val_to_fr(b) {
                return Some((a.clone(), super::field::fr_to_circuit_val(-fb)));
            }
            if let Some(fa) = super::field::circuit_val_to_fr(a) {
                return Some((b.clone(), super::field::fr_to_circuit_val(-fa)));
            }
            None
        }
        _ => None,
    }
}

/// Guard-implied conditional simplification & complementary guarded equality merging (`--O3`).
pub fn guard_select(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);

    // 1. Guard-implied `CondSelect` simplification inside guarded zero constraints:
    // inside `Mul(g, ...)` or `CondSelect(g, ..., 0)` / `CondSelect(g, 0, ...)`, if `CondSelect(g, t, f)`
    // appears directly in a linear diff expression and both `t`, `f` are total, replace it with the active arm!
    let mut changed = false;
    let orig = std::mem::take(&mut circuit.instructions);
    let mut mid = Vec::with_capacity(orig.len());

    // 2. Pairwise complementary guarded equality merging:
    // `(g, true, lhs - c)` paired with `(g', false, rhs - c)` (with `g` and `g'` matching/negated)
    // sharing `c` merges into `ConstrainEq(CondSelect(g, lhs, rhs), c)`.
    let mut dropped = vec![false; orig.len()];
    let mut replacements: std::collections::HashMap<usize, Vec<CircuitInstr>> =
        std::collections::HashMap::new();

    for i in 0..orig.len() {
        if dropped[i] {
            continue;
        }
        let Some((g1, pos1, d1)) = as_guarded_eq_zero(&orig[i], &snapshot, &defs, &bounds) else {
            continue;
        };
        let Some((a1, c1)) = match_diff(&d1, &snapshot, &defs) else {
            continue;
        };
        if !bounds.is_val_total(&snapshot, &defs, &g1)
            || !bounds.is_val_total(&snapshot, &defs, &a1)
            || !bounds.is_val_total(&snapshot, &defs, &c1)
        {
            continue;
        }

        for j in (i + 1)..orig.len() {
            if dropped[j] {
                continue;
            }
            let Some((g2, pos2, d2)) = as_guarded_eq_zero(&orig[j], &snapshot, &defs, &bounds)
            else {
                continue;
            };
            let complementary =
                if defs.resolve_val(&snapshot, &g1) == defs.resolve_val(&snapshot, &g2) {
                    pos1 != pos2
                } else if defs.is_negation_of(&snapshot, &g1, &g2) {
                    pos1 == pos2
                } else {
                    false
                };
            if !complementary {
                continue;
            }
            let Some((a2, c2)) = match_diff(&d2, &snapshot, &defs) else {
                continue;
            };
            let dominates_i = |v: &CircuitVal| -> bool {
                match v {
                    CircuitVal::Var(var) => defs.def_idx(*var).is_none_or(|d| d < i),
                    _ => true,
                }
            };
            let ra1 = defs.resolve_val(&snapshot, &a1);
            let rc1 = defs.resolve_val(&snapshot, &c1);
            let ra2 = defs.resolve_val(&snapshot, &a2);
            let rc2 = defs.resolve_val(&snapshot, &c2);

            let merged = if rc1 == rc2 {
                Some((a1.clone(), a2.clone(), c1.clone()))
            } else if ra1 == ra2 {
                Some((c1.clone(), c2.clone(), a1.clone()))
            } else if ra1 == rc2 {
                Some((c1.clone(), a2.clone(), a1.clone()))
            } else if rc1 == ra2 {
                Some((a1.clone(), c2.clone(), c1.clone()))
            } else {
                None
            };
            if let Some((arm1, arm2, common)) = merged
                && dominates_i(&arm1)
                && dominates_i(&arm2)
                && dominates_i(&common)
                && bounds.is_val_total(&snapshot, &defs, &arm1)
                && bounds.is_val_total(&snapshot, &defs, &arm2)
            {
                let (t_arm, f_arm) = if pos1 { (arm1, arm2) } else { (arm2, arm1) };
                let sel = alloc_var(circuit, "gs_sel");
                dropped[j] = true;
                replacements.insert(
                    i,
                    vec![
                        CircuitInstr::CondSelect {
                            bit: g1.clone(),
                            a: t_arm,
                            b: f_arm,
                            output: sel,
                        },
                        CircuitInstr::ConstrainEq {
                            a: CircuitVal::Var(sel),
                            b: common,
                        },
                    ],
                );
                changed = true;
                break;
            }
        }
    }

    for (idx, instr) in orig.into_iter().enumerate() {
        if dropped[idx] {
            continue;
        }
        if let Some(rep) = replacements.remove(&idx) {
            mid.extend(rep);
        } else {
            mid.push(instr);
        }
    }

    circuit.instructions = mid;
    if changed {
        simplify(circuit);
    }
}

fn var_has_hash(v: CircuitVar, circuit: &ProofCircuit, defs: &DefMap, depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    let Some(instr) = defs.def_instr(circuit, v) else {
        return false;
    };
    match instr {
        CircuitInstr::PersistentHash { .. } | CircuitInstr::TransientHash { .. } => true,
        CircuitInstr::BytesIntoNatives { bytes, .. } => {
            var_has_hash(*bytes, circuit, defs, depth - 1)
        }
        CircuitInstr::Copy {
            val: CircuitVal::Var(u),
            ..
        } => var_has_hash(*u, circuit, defs, depth - 1),
        CircuitInstr::CondSelect { a, b, .. } => {
            matches!(a, CircuitVal::Var(va) if var_has_hash(*va, circuit, defs, depth - 1))
                || matches!(b, CircuitVal::Var(vb) if var_has_hash(*vb, circuit, defs, depth - 1))
        }
        _ => false,
    }
}

fn val_has_hash(val: &CircuitVal, circuit: &ProofCircuit, defs: &DefMap) -> bool {
    matches!(val, CircuitVal::Var(v) if var_has_hash(*v, circuit, defs, 4))
}

fn multi_used_vars(circuit: &ProofCircuit) -> HashSet<u32> {
    let mut seen = HashSet::new();
    let mut multi = HashSet::new();
    for instr in &circuit.instructions {
        visit_instr_uses(instr, |v| {
            if let CircuitVal::Var(var) = v
                && !seen.insert(var.id)
            {
                multi.insert(var.id);
            }
        });
    }
    multi
}

fn run_simp_guarded_eq(circuit: &mut ProofCircuit, skip_hash: bool) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);
    let multi = multi_used_vars(&snapshot);

    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for instr in orig {
        if let Some((g, pos, d)) = as_guarded_eq_zero(&instr, &snapshot, &defs, &bounds)
            && let CircuitVal::Var(dv) = d
        {
            let is_mul_multi = defs.def_instr(&snapshot, dv).is_some() && multi.contains(&dv.id);
            if !is_mul_multi
                && let Some((a, c)) = match_diff(&d, &snapshot, &defs)
                && a != c
            {
                let use_a_as_common = skip_hash && val_has_hash(&c, &snapshot, &defs);
                let skip_both = use_a_as_common && val_has_hash(&a, &snapshot, &defs);
                if !skip_both {
                    let (t_arm, f_arm, common) = if use_a_as_common {
                        if pos {
                            (c, a.clone(), a)
                        } else {
                            (a.clone(), c, a)
                        }
                    } else if pos {
                        (a, c.clone(), c)
                    } else {
                        (c.clone(), a, c)
                    };
                    let sel = alloc_var(circuit, "sge");
                    out.push(CircuitInstr::CondSelect {
                        bit: g,
                        a: t_arm,
                        b: f_arm,
                        output: sel,
                    });
                    out.push(CircuitInstr::ConstrainEq {
                        a: CircuitVal::Var(sel),
                        b: common,
                    });
                    changed = true;
                    continue;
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

/// Single guarded equality simplification preserving hash operands (`--O3`).
pub fn simp_guarded_eq_no_hash(circuit: &mut ProofCircuit) {
    run_simp_guarded_eq(circuit, true);
}

/// Single guarded equality simplification (`--O3 --ledger-opt`).
pub fn simp_guarded_eq(circuit: &mut ProofCircuit) {
    run_simp_guarded_eq(circuit, false);
}
