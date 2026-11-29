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

//! Batch consecutive updates to the same top-level container key inside a `Ledger` block
//! (`Damp/Optimize/LedgerBatchPath.lean`).

use super::frame::ConstAv;
use crate::{CircuitInstr, ImpactVmOp, PathSegment, ProofCircuit};

pub fn no_jumps(ops: &[ImpactVmOp]) -> bool {
    ops.iter()
        .all(|op| !matches!(op, ImpactVmOp::Branch { .. } | ImpactVmOp::Jmp { .. }))
}

pub fn op_cache_safe(op: &ImpactVmOp) -> bool {
    !matches!(
        op,
        ImpactVmOp::Idx { cached: true, .. }
            | ImpactVmOp::Ins { cached: true, .. }
            | ImpactVmOp::Rem { cached: true }
            | ImpactVmOp::Branch { .. }
            | ImpactVmOp::Jmp { .. }
    ) && !matches!(op, ImpactVmOp::Idx { path, .. } if path.iter().any(|s| matches!(s, PathSegment::Stack)))
}

pub fn is_simple_child_body(body: &[ImpactVmOp]) -> bool {
    matches!(
        body,
        [ImpactVmOp::Addi { .. }]
            | [ImpactVmOp::Subi { .. }]
            | [
                ImpactVmOp::Push { storage: false, .. },
                ImpactVmOp::Push { storage: true, .. },
                ImpactVmOp::Ins {
                    cached: false,
                    n: 1,
                },
            ]
    )
}

pub fn rule_c_tail_safe(ops: &[ImpactVmOp]) -> bool {
    let mut i = 0;
    while i < ops.len() {
        if let Some(
            [
                ImpactVmOp::Idx {
                    cached: false,
                    push_path: true,
                    path,
                },
                op1,
                ImpactVmOp::Ins { cached: true, n: 1 },
            ],
        ) = ops.get(i..i + 3)
            && path.len() == 1
            && is_simple_child_body(std::slice::from_ref(op1))
        {
            i += 3;
            continue;
        }
        if let Some(
            [
                ImpactVmOp::Idx {
                    cached: false,
                    push_path: true,
                    path,
                },
                op1,
                op2,
                op3,
                ImpactVmOp::Ins { cached: true, n: 1 },
            ],
        ) = ops.get(i..i + 5)
            && path.len() == 1
            && is_simple_child_body(&[op1.clone(), op2.clone(), op3.clone()])
        {
            i += 5;
            continue;
        }
        if !op_cache_safe(&ops[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn match_head(ops: &[ImpactVmOp]) -> Option<(ConstAv, PathSegment, Vec<ImpactVmOp>, usize)> {
    match ops {
        [
            ImpactVmOp::Idx {
                cached: false,
                push_path: true,
                path,
            },
            step @ (ImpactVmOp::Addi { .. } | ImpactVmOp::Subi { .. }),
            ImpactVmOp::Ins { cached: true, n: 1 },
            ..,
        ] if path.len() == 1 => {
            let av = ConstAv::from_segment(&path[0])?;
            Some((av, path[0].clone(), vec![step.clone()], 3))
        }
        [
            ImpactVmOp::Idx {
                cached: false,
                push_path: true,
                path,
            },
            p1 @ ImpactVmOp::Push { storage: false, .. },
            p2 @ ImpactVmOp::Push { storage: true, .. },
            ins1 @ ImpactVmOp::Ins {
                cached: false,
                n: 1,
            },
            ImpactVmOp::Ins { cached: true, n: 1 },
            ..,
        ] if path.len() == 1 => {
            let av = ConstAv::from_segment(&path[0])?;
            Some((
                av,
                path[0].clone(),
                vec![p1.clone(), p2.clone(), ins1.clone()],
                5,
            ))
        }
        _ => None,
    }
}

fn batch_ops(ops: Vec<ImpactVmOp>) -> Vec<ImpactVmOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;

    while i < ops.len() {
        if let Some((av, seg, first_body, first_len)) = match_head(&ops[i..]) {
            let mut count = 1usize;
            let mut cursor = i + first_len;
            let mut combined = first_body;
            while let Some((av2, _, body2, len2)) = match_head(&ops[cursor..]) {
                if av2 == av {
                    combined.extend(body2);
                    cursor += len2;
                    count += 1;
                } else {
                    break;
                }
            }
            if count >= 2 && rule_c_tail_safe(&ops[cursor..]) {
                out.push(ImpactVmOp::Idx {
                    cached: false,
                    push_path: true,
                    path: vec![seg],
                });
                out.extend(combined);
                out.push(ImpactVmOp::Ins { cached: true, n: 1 });
                out.extend_from_slice(&ops[cursor..]);
                return out;
            }
        }
        out.push(ops[i].clone());
        i += 1;
    }

    out
}

/// Collapse runs of `>= 2` updates along the same constant top-level container path
/// (`--O3 --ledger-opt`).
pub fn ledger_batch_path(circuit: &mut ProofCircuit) {
    for instr in &mut circuit.instructions {
        if let CircuitInstr::Ledger { ops, .. } = instr
            && ops.len() <= 10_000
            && no_jumps(ops)
        {
            let cur = std::mem::take(ops);
            *ops = batch_ops(cur);
        }
    }
}
