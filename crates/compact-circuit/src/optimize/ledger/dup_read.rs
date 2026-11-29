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

//! Deduplicate consecutive identical read-only lookup blocks inside a single `Ledger` block
//! (`Damp/Optimize/LedgerDupRead.lean`).

use super::super::simplify::simplify;
use crate::{CircuitInstr, CircuitVal, ImpactStateValue, ImpactVmOp, PathSegment, ProofCircuit};

fn pure_op_effect(op: &ImpactVmOp) -> Option<(usize, isize)> {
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
        ImpactVmOp::Pop => Some((1, -1)),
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

fn validate_pure_block(body: &[ImpactVmOp]) -> bool {
    if body.is_empty() || body.len() > 128 {
        return false;
    }
    let len = body.len();
    let mut depths: Vec<Option<usize>> = vec![None; len + 1];
    depths[0] = Some(1);
    for i in 0..len {
        let Some(d) = depths[i] else {
            continue;
        };
        match &body[i] {
            ImpactVmOp::Branch { skip } => {
                let target = i + 1 + (*skip as usize);
                if d < 1 || target > len {
                    return false;
                }
                for next in [i + 1, target] {
                    match depths[next] {
                        None => depths[next] = Some(d - 1),
                        Some(p) if p == d - 1 => {}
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
                    Some(p) if p == d => {}
                    _ => return false,
                }
            }
            op => {
                let Some((req, delta)) = pure_op_effect(op) else {
                    return false;
                };
                if req > d {
                    return false;
                }
                let nd = (d as isize) + delta;
                if nd < 1 {
                    return false;
                }
                let next_u = nd as usize;
                match depths[i + 1] {
                    None => depths[i + 1] = Some(next_u),
                    Some(p) if p == next_u => {}
                    _ => return false,
                }
            }
        }
    }
    depths[len] == Some(1)
}

/// Deduplicate consecutive identical read blocks within `Ledger.ops` (`--O3 --ledger-opt`).
pub fn ledger_dup_read(circuit: &mut ProofCircuit) {
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for instr in orig {
        if let CircuitInstr::Ledger {
            guard,
            mut reads,
            mut ops,
        } = instr
        {
            let mut copies: Vec<CircuitInstr> = Vec::new();
            let mut i = 0;
            let mut popeq_cursor = 0usize;
            let mut read_cursor = 0usize;

            while i < ops.len() {
                if let ImpactVmOp::Dup { n: 0 } = &ops[i] {
                    // Find closing Popeq starting after `i`
                    if let Some(p1_rel) = ops[i + 1..]
                        .iter()
                        .position(|op| matches!(op, ImpactVmOp::Popeq { .. }))
                    {
                        let p1 = i + 1 + p1_rel;
                        let body = &ops[i + 1..p1];
                        let block_len = p1 - i + 1;
                        if validate_pure_block(body) && p1 + block_len < ops.len() {
                            let next_start = p1 + 1;
                            let next_p = next_start + 1 + body.len();
                            if next_p < ops.len()
                                && ops[next_start] == (ImpactVmOp::Dup { n: 0 })
                                && &ops[next_start + 1..next_p] == body
                                && let (
                                    ImpactVmOp::Popeq {
                                        alignment: a1,
                                        results: res1,
                                        ..
                                    },
                                    ImpactVmOp::Popeq {
                                        alignment: a2,
                                        results: res2,
                                        ..
                                    },
                                ) = (&ops[p1], &ops[next_p])
                            {
                                // Match corresponding `LedgerRead` ranges for popeq #popeq_cursor and #popeq_cursor+1.
                                if a1 == a2 && res1.len() == res2.len() && !res1.is_empty() {
                                    let mut rc1 = read_cursor;
                                    let mut r_count1 = 0usize;
                                    let mut vars1 = 0usize;
                                    while rc1 < reads.len() && vars1 < res1.len() {
                                        vars1 += reads[rc1].encoded_vars.len().max(1);
                                        rc1 += 1;
                                        r_count1 += 1;
                                    }
                                    let mut rc2 = rc1;
                                    let mut r_count2 = 0usize;
                                    let mut vars2 = 0usize;
                                    while rc2 < reads.len() && vars2 < res2.len() {
                                        vars2 += reads[rc2].encoded_vars.len().max(1);
                                        rc2 += 1;
                                        r_count2 += 1;
                                    }
                                    if vars1 == res1.len()
                                        && vars2 == res2.len()
                                        && r_count1 == r_count2
                                        && reads[read_cursor..rc1]
                                            .iter()
                                            .zip(reads[rc1..rc2].iter())
                                            .all(|(x, y)| {
                                                x.val_t == y.val_t
                                                    && x.encoded_vars.len() == y.encoded_vars.len()
                                            })
                                    {
                                        // Drop block 2 (`next_start..=next_p`) and `reads[rc1..rc2]`!
                                        for (x, y) in reads[read_cursor..rc1]
                                            .iter()
                                            .zip(reads[rc1..rc2].iter())
                                        {
                                            copies.push(CircuitInstr::Copy {
                                                val: CircuitVal::Var(x.var),
                                                output: y.var,
                                            });
                                            for (&ex, &ey) in
                                                x.encoded_vars.iter().zip(y.encoded_vars.iter())
                                            {
                                                copies.push(CircuitInstr::Copy {
                                                    val: CircuitVal::Var(ex),
                                                    output: ey,
                                                });
                                            }
                                        }
                                        reads.drain(rc1..rc2);
                                        ops.drain(next_start..=next_p);
                                        changed = true;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                if let ImpactVmOp::Popeq { results, .. } = &ops[i] {
                    popeq_cursor += 1;
                    let mut sum = 0usize;
                    while read_cursor < reads.len() && sum < results.len() {
                        sum += reads[read_cursor].encoded_vars.len().max(1);
                        read_cursor += 1;
                    }
                }
                i += 1;
            }

            let _ = popeq_cursor;
            out.push(CircuitInstr::Ledger { guard, reads, ops });
            out.extend(copies);
        } else {
            out.push(instr);
        }
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}
