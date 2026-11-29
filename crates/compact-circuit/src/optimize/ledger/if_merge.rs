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

//! Merge complementary-guard `Ledger` transactions with matching Impact op skeletons by
//! multiplexing differing operands (`Damp/Optimize/LedgerIfMerge.lean`).

use std::collections::HashSet;

use super::super::bounds::BoundsState;
use super::super::simplify::simplify;
use super::super::ssa::{DefMap, alloc_var, defined_vars};
use super::frame::{is_isolated_witness, ops_all_vars, stmt_muses};
use crate::{
    CircuitInstr, CircuitVal, CircuitVar, ImpactStateValue, ImpactVmOp, LedgerRead, PathSegment,
    ProofCircuit, WireType,
};

const IF_MERGE_WINDOW: usize = 80;

fn mux_val(
    g: &CircuitVal,
    a: &CircuitVal,
    b: &CircuitVal,
    circuit: &mut ProofCircuit,
    prefix: &mut Vec<CircuitInstr>,
) -> CircuitVal {
    if a == b {
        a.clone()
    } else {
        let mv = alloc_var(circuit, "lim_mux");
        prefix.push(CircuitInstr::CondSelect {
            bit: g.clone(),
            a: a.clone(),
            b: b.clone(),
            output: mv,
        });
        CircuitVal::Var(mv)
    }
}

fn mux_vals(
    g: &CircuitVal,
    xs: &[CircuitVal],
    ys: &[CircuitVal],
    circuit: &mut ProofCircuit,
    prefix: &mut Vec<CircuitInstr>,
) -> Option<Vec<CircuitVal>> {
    if xs.len() != ys.len() {
        return None;
    }
    Some(
        xs.iter()
            .zip(ys.iter())
            .map(|(a, b)| mux_val(g, a, b, circuit, prefix))
            .collect(),
    )
}

fn mux_path(
    g: &CircuitVal,
    p1: &[PathSegment],
    p2: &[PathSegment],
    circuit: &mut ProofCircuit,
    prefix: &mut Vec<CircuitInstr>,
) -> Option<Vec<PathSegment>> {
    if p1.len() != p2.len() {
        return None;
    }
    let mut out = Vec::with_capacity(p1.len());
    for (s1, s2) in p1.iter().zip(p2.iter()) {
        match (s1, s2) {
            (PathSegment::Static(a), PathSegment::Static(b)) if a == b => {
                out.push(PathSegment::Static(*a));
            }
            (PathSegment::Stack, PathSegment::Stack) => out.push(PathSegment::Stack),
            (
                PathSegment::Dynamic {
                    alignment: a1,
                    values: v1,
                },
                PathSegment::Dynamic {
                    alignment: a2,
                    values: v2,
                },
            ) if a1 == a2 => {
                let vals = mux_vals(g, v1, v2, circuit, prefix)?;
                out.push(PathSegment::Dynamic {
                    alignment: a1.clone(),
                    values: vals,
                });
            }
            _ => return None,
        }
    }
    Some(out)
}

fn mux_state_value(
    g: &CircuitVal,
    s1: &ImpactStateValue,
    s2: &ImpactStateValue,
    circuit: &mut ProofCircuit,
    prefix: &mut Vec<CircuitInstr>,
) -> Option<ImpactStateValue> {
    match (s1, s2) {
        (ImpactStateValue::Null, ImpactStateValue::Null) => Some(ImpactStateValue::Null),
        (ImpactStateValue::EmptyMap, ImpactStateValue::EmptyMap) => {
            Some(ImpactStateValue::EmptyMap)
        }
        (
            ImpactStateValue::MerkleTree { depth: d1 },
            ImpactStateValue::MerkleTree { depth: d2 },
        ) if d1 == d2 => Some(ImpactStateValue::MerkleTree { depth: *d1 }),
        (
            ImpactStateValue::Cell {
                alignment: a1,
                values: v1,
            },
            ImpactStateValue::Cell {
                alignment: a2,
                values: v2,
            },
        ) if a1 == a2 => Some(ImpactStateValue::Cell {
            alignment: a1.clone(),
            values: mux_vals(g, v1, v2, circuit, prefix)?,
        }),
        _ => None,
    }
}

fn zip_ops(
    g: &CircuitVal,
    ops1: &[ImpactVmOp],
    ops2: &[ImpactVmOp],
    fresh_iter: &mut impl Iterator<Item = CircuitVar>,
    circuit: &mut ProofCircuit,
    prefix: &mut Vec<CircuitInstr>,
) -> Option<Vec<ImpactVmOp>> {
    if ops1.len() != ops2.len() {
        return None;
    }
    let mut out = Vec::with_capacity(ops1.len());
    for (op1, op2) in ops1.iter().zip(ops2.iter()) {
        match (op1, op2) {
            (
                ImpactVmOp::Idx {
                    cached: c1,
                    push_path: pp1,
                    path: p1,
                },
                ImpactVmOp::Idx {
                    cached: c2,
                    push_path: pp2,
                    path: p2,
                },
            ) if c1 == c2 && pp1 == pp2 => {
                out.push(ImpactVmOp::Idx {
                    cached: *c1,
                    push_path: *pp1,
                    path: mux_path(g, p1, p2, circuit, prefix)?,
                });
            }
            (
                ImpactVmOp::Push {
                    storage: st1,
                    value: v1,
                },
                ImpactVmOp::Push {
                    storage: st2,
                    value: v2,
                },
            ) if st1 == st2 => {
                out.push(ImpactVmOp::Push {
                    storage: *st1,
                    value: mux_state_value(g, v1, v2, circuit, prefix)?,
                });
            }
            (ImpactVmOp::Addi { immediate: i1 }, ImpactVmOp::Addi { immediate: i2 }) => {
                out.push(ImpactVmOp::Addi {
                    immediate: mux_val(g, i1, i2, circuit, prefix),
                })
            }
            (ImpactVmOp::Subi { immediate: i1 }, ImpactVmOp::Subi { immediate: i2 }) => {
                out.push(ImpactVmOp::Subi {
                    immediate: mux_val(g, i1, i2, circuit, prefix),
                })
            }
            (
                ImpactVmOp::Popeq {
                    cached: c1,
                    alignment: a1,
                    results: res1,
                },
                ImpactVmOp::Popeq {
                    cached: c2,
                    alignment: a2,
                    results: res2,
                },
            ) if c1 == c2 && a1 == a2 && res1.len() == res2.len() => {
                let mut f_res = Vec::with_capacity(res1.len());
                for _ in 0..res1.len() {
                    f_res.push(CircuitVal::Var(fresh_iter.next()?));
                }
                out.push(ImpactVmOp::Popeq {
                    cached: *c1,
                    alignment: a1.clone(),
                    results: f_res,
                });
            }
            _ if op1 == op2 => out.push(op1.clone()),
            _ => return None,
        }
    }
    Some(out)
}

fn can_commute_past(
    u: &CircuitInstr,
    g1: &CircuitVal,
    s2_uses: &HashSet<u32>,
    s2_binds: &HashSet<u32>,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> bool {
    let u_uses = stmt_muses(u);
    if u_uses.iter().any(|id| s2_binds.contains(id)) {
        return false;
    }
    let u_binds: HashSet<u32> = defined_vars(u).into_iter().map(|v| v.id).collect();
    if u_binds
        .iter()
        .any(|id| s2_uses.contains(id) || s2_binds.contains(id))
    {
        return false;
    }
    if let CircuitVal::Var(gv) = g1
        && u_binds.contains(&gv.id)
    {
        return false;
    }
    match u {
        CircuitInstr::Ledger { .. } | CircuitInstr::Output { .. } => false,
        CircuitInstr::Witness { guard, target, .. } => {
            defs.resolve_val(circuit, guard) == defs.resolve_val(circuit, g1)
                || is_isolated_witness(target)
        }
        _ => true,
    }
}

/// Merge complementary guarded `Ledger` transactions with compatible skeletons (`--O3 --ledger-opt`).
pub fn ledger_if_merge(circuit: &mut ProofCircuit) {
    let mut changed = false;
    for _ in 0..8 {
        if !if_merge_once(circuit) {
            break;
        }
        changed = true;
    }
    if changed {
        simplify(circuit);
    }
}

fn if_merge_once(circuit: &mut ProofCircuit) -> bool {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);
    let instrs = &snapshot.instructions;

    for i in 0..instrs.len() {
        let CircuitInstr::Ledger {
            guard: g1,
            reads: rs1,
            ops: ops1,
        } = &instrs[i]
        else {
            continue;
        };
        if ops1.is_empty()
            || !bounds.is_bit(g1)
            || !bounds.is_val_total(&snapshot, &defs, g1)
            || !rs1
                .iter()
                .all(|r| r.val_t == WireType::Native && r.encoded_vars.is_empty())
        {
            continue;
        }

        let limit = (i + 1 + IF_MERGE_WINDOW).min(instrs.len());
        for j in (i + 1)..limit {
            let CircuitInstr::Ledger {
                guard: g2,
                reads: rs2,
                ops: ops2,
            } = &instrs[j]
            else {
                continue;
            };
            if ops2.is_empty()
                || rs1.len() != rs2.len()
                || !rs2
                    .iter()
                    .all(|r| r.val_t == WireType::Native && r.encoded_vars.is_empty())
                || !defs.is_negation_of(&snapshot, g1, g2)
            {
                continue;
            }
            let r1_ids: HashSet<u32> = rs1.iter().map(|r| r.var.id).collect();
            if rs2.iter().any(|r| r1_ids.contains(&r.var.id)) {
                continue;
            }
            let s2_uses = ops_all_vars(ops2);
            let s2_binds: HashSet<u32> = rs2.iter().map(|r| r.var.id).collect();
            let mid_ok = instrs[(i + 1)..j]
                .iter()
                .all(|u| can_commute_past(u, g1, &s2_uses, &s2_binds, &snapshot, &defs));
            if !mid_ok {
                continue;
            }

            let mut fresh_vars = Vec::with_capacity(rs1.len());
            for _ in 0..rs1.len() {
                fresh_vars.push(alloc_var(circuit, "lim_r"));
            }
            let mut prefix = Vec::new();
            let mut f_iter = fresh_vars.iter().copied();
            let Some(merged_ops) = zip_ops(g1, ops1, ops2, &mut f_iter, circuit, &mut prefix)
            else {
                continue;
            };

            let fresh_reads: Vec<LedgerRead> = fresh_vars
                .iter()
                .zip(rs1.iter())
                .map(|(&fv, r)| LedgerRead {
                    var: fv,
                    val_t: r.val_t,
                    encoded_vars: Vec::new(),
                })
                .collect();

            let mut out = Vec::with_capacity(instrs.len() + prefix.len() + rs1.len() * 2 + 2);
            out.extend(instrs[..i].iter().cloned());
            out.extend(prefix);
            out.push(CircuitInstr::Ledger {
                guard: CircuitVal::TRUE,
                reads: fresh_reads,
                ops: merged_ops,
            });
            for (r1, &fv) in rs1.iter().zip(fresh_vars.iter()) {
                out.push(CircuitInstr::CondSelect {
                    bit: g1.clone(),
                    a: CircuitVal::Var(fv),
                    b: CircuitVal::FALSE,
                    output: r1.var,
                });
            }
            for (r2, &fv) in rs2.iter().zip(fresh_vars.iter()) {
                out.push(CircuitInstr::CondSelect {
                    bit: g1.clone(),
                    a: CircuitVal::FALSE,
                    b: CircuitVal::Var(fv),
                    output: r2.var,
                });
            }
            out.extend(instrs[(i + 1)..j].iter().cloned());
            out.extend(instrs[(j + 1)..].iter().cloned());
            circuit.instructions = out;
            return true;
        }
    }
    false
}
