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

//! Reuse identical multi-instruction read-only ledger queries (`Damp/Optimize/LedgerQueryReuse.lean`).

use super::super::simplify::simplify;
use super::super::ssa::{DefMap, defined_vars};
use super::frame::ops_all_vars;
use crate::{
    CircuitInstr, CircuitVal, CircuitVar, ImpactStateValue, ImpactVmOp, LedgerRead, PathSegment,
    ProofCircuit,
};

fn ro_op_effect(op: &ImpactVmOp) -> Option<(usize, isize)> {
    match op {
        ImpactVmOp::Dup { n } => Some((*n as usize + 1, 1)),
        ImpactVmOp::Swap { n } => Some((*n as usize + 2, 0)),
        ImpactVmOp::Idx {
            push_path: false,
            path,
            ..
        } if !path.is_empty() && !path.iter().any(|s| matches!(s, PathSegment::Stack)) => {
            Some((1, 0))
        }
        ImpactVmOp::Push {
            value: ImpactStateValue::Null | ImpactStateValue::Cell { .. },
            ..
        } => Some((0, 1)),
        ImpactVmOp::Pop | ImpactVmOp::Popeq { .. } => Some((1, -1)),
        ImpactVmOp::Type
        | ImpactVmOp::Size
        | ImpactVmOp::Neg
        | ImpactVmOp::Root
        | ImpactVmOp::Addi { .. }
        | ImpactVmOp::Subi { .. } => Some((1, 0)),
        ImpactVmOp::Lt
        | ImpactVmOp::Eq
        | ImpactVmOp::Add
        | ImpactVmOp::Member
        | ImpactVmOp::Concat { .. } => Some((2, -1)),
        _ => None,
    }
}

/// Verify via forward stack-depth analysis that `ops` is a read-only query over the initial state.
pub fn is_read_only_query(ops: &[ImpactVmOp]) -> bool {
    if ops.is_empty() || ops.len() > 256 {
        return false;
    }
    // Track extra stack depth above `init_stack = 3` (`0` at start and end).
    let len = ops.len();
    let mut depths: Vec<Option<usize>> = vec![None; len + 1];
    depths[0] = Some(0);

    for i in 0..len {
        let Some(d) = depths[i] else {
            continue;
        };
        match &ops[i] {
            ImpactVmOp::Branch { skip } => {
                let target = i + 1 + (*skip as usize);
                if d < 1 || target > len {
                    return false;
                }
                for next in [i + 1, target] {
                    match depths[next] {
                        None => depths[next] = Some(d - 1),
                        Some(prev) if prev == d - 1 => {}
                        _ => return false,
                    }
                }
            }
            ImpactVmOp::Jmp { skip } => {
                let target = i + 1 + (*skip as usize);
                if target > len {
                    return false;
                }
                match depths[target] {
                    None => depths[target] = Some(d),
                    Some(prev) if prev == d => {}
                    _ => return false,
                }
            }
            op => {
                let Some((req, delta)) = ro_op_effect(op) else {
                    return false;
                };
                // Only `Dup` reaches below top if `req > d` when `dup` reads `init_stack` (`n < d + 3`).
                if matches!(op, ImpactVmOp::Dup { n } if (*n as usize) < d + 3) {
                    // Valid read from initial stack `[ctx, eff, state]` or local stack.
                } else if req > d {
                    return false;
                }
                let next_d = (d as isize) + delta;
                if next_d < 0 {
                    return false;
                }
                let nd = next_d as usize;
                match depths[i + 1] {
                    None => depths[i + 1] = Some(nd),
                    Some(prev) if prev == nd => {}
                    _ => return false,
                }
            }
        }
    }
    depths[len] == Some(0)
}

fn ops_structurally_equal_blanked(a: &[ImpactVmOp], b: &[ImpactVmOp]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter().zip(b.iter()).all(|(x, y)| match (x, y) {
        (
            ImpactVmOp::Popeq {
                cached: c1,
                alignment: a1,
                ..
            },
            ImpactVmOp::Popeq {
                cached: c2,
                alignment: a2,
                ..
            },
        ) => c1 == c2 && a1 == a2,
        _ => x == y,
    })
}

struct QueryCacheEntry {
    guard: CircuitVal,
    ops: Vec<ImpactVmOp>,
    reads: Vec<LedgerRead>,
    used_vars: std::collections::HashSet<u32>,
}

/// Deduplicate identical read-only `Ledger` queries across non-mutating spans (`--O3 --ledger-opt`).
pub fn ledger_query_reuse(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut cached: Vec<QueryCacheEntry> = Vec::new();
    let mut out = Vec::with_capacity(snapshot.instructions.len());
    let mut changed = false;

    for instr in &snapshot.instructions {
        match instr {
            CircuitInstr::Ledger { guard, reads, ops } => {
                let ro = is_read_only_query(ops);
                if ro {
                    if let Some(hit) = cached.iter().find(|c| {
                        (defs.resolve_val(&snapshot, &c.guard).is_const_true()
                            || defs.resolve_val(&snapshot, &c.guard)
                                == defs.resolve_val(&snapshot, guard))
                            && ops_structurally_equal_blanked(&c.ops, ops)
                            && c.reads.len() == reads.len()
                            && c.reads.iter().zip(reads.iter()).all(|(r1, r2)| {
                                r1.val_t == r2.val_t
                                    && r1.encoded_vars.len() == r2.encoded_vars.len()
                            })
                    }) {
                        let gate = !defs.resolve_val(&snapshot, &hit.guard).is_const_true()
                            && !guard.is_const_true();
                        for (r_old, r_new) in hit.reads.iter().zip(reads.iter()) {
                            let emit_val =
                                |src: CircuitVar, dst: CircuitVar, out: &mut Vec<CircuitInstr>| {
                                    if gate || guard.is_const_true() {
                                        out.push(CircuitInstr::Copy {
                                            val: CircuitVal::Var(src),
                                            output: dst,
                                        });
                                    } else {
                                        out.push(CircuitInstr::CondSelect {
                                            bit: guard.clone(),
                                            a: CircuitVal::Var(src),
                                            b: CircuitVal::FALSE,
                                            output: dst,
                                        });
                                    }
                                };
                            emit_val(r_old.var, r_new.var, &mut out);
                            for (&ev_old, &ev_new) in
                                r_old.encoded_vars.iter().zip(r_new.encoded_vars.iter())
                            {
                                emit_val(ev_old, ev_new, &mut out);
                            }
                        }
                        changed = true;
                        continue;
                    }
                    out.push(instr.clone());
                    cached.push(QueryCacheEntry {
                        guard: guard.clone(),
                        ops: ops.clone(),
                        reads: reads.clone(),
                        used_vars: ops_all_vars(ops),
                    });
                } else {
                    // Mutating ledger statement clears cached read-only queries over contract state.
                    cached.clear();
                    out.push(instr.clone());
                }
            }
            other => {
                let bound = defined_vars(other);
                if !bound.is_empty() {
                    cached.retain(|c| !bound.iter().any(|bv| c.used_vars.contains(&bv.id)));
                }
                out.push(other.clone());
            }
        }
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}
