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

//! Merge equivalent assertions and range constraints appearing under complementary branch guards
//! (`Damp/Optimize/MergeChecks.lean`).
//!
//! Example:
//! - `Assert(CondSelect(g, c, 1))` paired with `Assert(CondSelect(!g, c', 1))` where `c` and `c'`
//!   are equivalent (up to commutative operands of `Add`/`Mul`/`TestEq`): merges into `Assert(c)`
//!   and `ConstrainToBoolean(g)`!
//! - `ConstrainBits(CondSelect(g, x, 0), bits)` paired with `ConstrainBits(CondSelect(!g, x, 0), bits)`:
//!   merges into `ConstrainBits(x, bits)`!

use super::simplify::simplify;
use super::ssa::{DefMap, defined_vars, visit_instr_uses};
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CommuteShape {
    Atom(Option<u32>, i128, Vec<u8>),
    Bin(&'static str, Box<CommuteShape>, Box<CommuteShape>),
    Unary(&'static str, Box<CommuteShape>),
    Select(Box<CommuteShape>, Box<CommuteShape>, Box<CommuteShape>),
}

impl Ord for CommuteShape {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        format!("{self:?}").cmp(&format!("{other:?}"))
    }
}

impl PartialOrd for CommuteShape {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

fn commute_shape(
    val: &CircuitVal,
    circuit: &ProofCircuit,
    defs: &DefMap,
    depth: u8,
) -> CommuteShape {
    let val = defs.resolve_val(circuit, val);
    match &val {
        CircuitVal::Imm(n) => CommuteShape::Atom(None, *n, Vec::new()),
        CircuitVal::ImmBytes(b) => CommuteShape::Atom(None, 0, b.clone()),
        CircuitVal::Var(v) => {
            if depth > 0
                && let Some(instr) = defs.def_instr(circuit, *v)
            {
                match instr {
                    CircuitInstr::Add { a, b, .. } => {
                        let s1 = commute_shape(a, circuit, defs, depth - 1);
                        let s2 = commute_shape(b, circuit, defs, depth - 1);
                        let (lo, hi) = if s1 <= s2 { (s1, s2) } else { (s2, s1) };
                        return CommuteShape::Bin("add", Box::new(lo), Box::new(hi));
                    }
                    CircuitInstr::Mul { a, b, .. } => {
                        let s1 = commute_shape(a, circuit, defs, depth - 1);
                        let s2 = commute_shape(b, circuit, defs, depth - 1);
                        let (lo, hi) = if s1 <= s2 { (s1, s2) } else { (s2, s1) };
                        return CommuteShape::Bin("mul", Box::new(lo), Box::new(hi));
                    }
                    CircuitInstr::TestEq { a, b, .. } => {
                        let s1 = commute_shape(a, circuit, defs, depth - 1);
                        let s2 = commute_shape(b, circuit, defs, depth - 1);
                        let (lo, hi) = if s1 <= s2 { (s1, s2) } else { (s2, s1) };
                        return CommuteShape::Bin("eq", Box::new(lo), Box::new(hi));
                    }
                    CircuitInstr::Not { a, .. } => {
                        return CommuteShape::Unary(
                            "not",
                            Box::new(commute_shape(a, circuit, defs, depth - 1)),
                        );
                    }
                    CircuitInstr::CondSelect { bit, a, b, .. } => {
                        return CommuteShape::Select(
                            Box::new(commute_shape(bit, circuit, defs, depth - 1)),
                            Box::new(commute_shape(a, circuit, defs, depth - 1)),
                            Box::new(commute_shape(b, circuit, defs, depth - 1)),
                        );
                    }
                    _ => {}
                }
            }
            CommuteShape::Atom(Some(v.id), 0, Vec::new())
        }
    }
}

fn check_vars_defined_before(instr: &CircuitInstr, first_idx: usize, defs: &DefMap) -> bool {
    let mut ok = true;
    visit_instr_uses(instr, |v| {
        if let CircuitVal::Var(var) = v
            && let Some(def_i) = defs.def_idx(*var)
            && def_i >= first_idx
        {
            ok = false;
        }
    });
    ok
}

enum GuardedCheck {
    Assert {
        g: CircuitVal,
        body: CircuitVal,
        msg: String,
    },
    Bits {
        g: CircuitVal,
        x: CircuitVal,
        bits: u32,
    },
}

fn unwrap_guarded_check(
    instr: &CircuitInstr,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> Option<GuardedCheck> {
    match instr {
        CircuitInstr::Assert { cond, message } => {
            if let CircuitVal::Var(v) = defs.resolve_val(circuit, cond)
                && let Some(CircuitInstr::CondSelect { bit, a, b, .. }) = defs.def_instr(circuit, v)
                && b.is_const_true()
            {
                return Some(GuardedCheck::Assert {
                    g: bit.clone(),
                    body: a.clone(),
                    msg: message.clone(),
                });
            }
            None
        }
        CircuitInstr::ConstrainBits { val, bits } => {
            if let CircuitVal::Var(v) = defs.resolve_val(circuit, val)
                && let Some(CircuitInstr::CondSelect { bit, a, b, .. }) = defs.def_instr(circuit, v)
                && b.is_const_false()
            {
                return Some(GuardedCheck::Bits {
                    g: bit.clone(),
                    x: a.clone(),
                    bits: *bits,
                });
            }
            None
        }
        _ => None,
    }
}

/// Merge checks repeated under complementary guards (`g` and `!g`).
pub fn merge_checks(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let mut dropped = vec![false; circuit.instructions.len()];
    let mut replacements: Vec<(usize, Vec<CircuitInstr>)> = Vec::new();
    let mut changed = false;

    for i in 0..circuit.instructions.len() {
        if dropped[i] {
            continue;
        }
        let Some(first) = unwrap_guarded_check(&circuit.instructions[i], circuit, &defs) else {
            continue;
        };
        let mut bound_between = std::collections::HashSet::new();
        for j in (i + 1)..circuit.instructions.len() {
            if !dropped[j]
                && let Some(second) = unwrap_guarded_check(&circuit.instructions[j], circuit, &defs)
                && check_vars_defined_before(&circuit.instructions[j], i, &defs)
            {
                match (&first, &second) {
                    (
                        GuardedCheck::Assert {
                            g: g1,
                            body: b1,
                            msg,
                        },
                        GuardedCheck::Assert {
                            g: g2, body: b2, ..
                        },
                    ) if defs.is_negation_of(circuit, g1, g2)
                        && commute_shape(b1, circuit, &defs, 4)
                            == commute_shape(b2, circuit, &defs, 4) =>
                    {
                        dropped[j] = true;
                        replacements.push((
                            i,
                            vec![
                                CircuitInstr::ConstrainToBoolean { val: g1.clone() },
                                CircuitInstr::Assert {
                                    cond: b1.clone(),
                                    message: msg.clone(),
                                },
                            ],
                        ));
                        changed = true;
                        break;
                    }
                    (
                        GuardedCheck::Bits {
                            g: g1,
                            x: x1,
                            bits: bits1,
                        },
                        GuardedCheck::Bits {
                            g: g2,
                            x: x2,
                            bits: bits2,
                        },
                    ) if bits1 == bits2
                        && defs.is_negation_of(circuit, g1, g2)
                        && commute_shape(x1, circuit, &defs, 4)
                            == commute_shape(x2, circuit, &defs, 4) =>
                    {
                        dropped[j] = true;
                        replacements.push((
                            i,
                            vec![
                                CircuitInstr::ConstrainToBoolean { val: g1.clone() },
                                CircuitInstr::ConstrainBits {
                                    val: x1.clone(),
                                    bits: *bits1,
                                },
                            ],
                        ));
                        changed = true;
                        break;
                    }
                    _ => {}
                }
            }
            for dv in defined_vars(&circuit.instructions[j]) {
                bound_between.insert(dv.id);
            }
            let _ = &bound_between;
        }
    }

    if changed {
        let mut rep_map = std::collections::HashMap::new();
        for (idx, seq) in replacements {
            rep_map.insert(idx, seq);
        }
        let orig = std::mem::take(&mut circuit.instructions);
        let mut out = Vec::with_capacity(orig.len());
        for (idx, instr) in orig.into_iter().enumerate() {
            if dropped[idx] {
                continue;
            }
            if let Some(seq) = rep_map.remove(&idx) {
                out.extend(seq);
            } else {
                out.push(instr);
            }
        }
        circuit.instructions = out;
        simplify(circuit);
    }
}
