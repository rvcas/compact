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

//! Straight-line peepholes for Impact VM programs (`Damp/Optimize/LedgerPeephole.lean`).
//!
//! - Rule A: `push false k; push true v; ins c n` -> `push true k; dup 0; ins c n` when `k == v` and `n >= 1`
//! - Rule B: `swap 0; swap 0` -> nop when stack depth `>= 2`
//! - Rule C: Drop idempotent top-level write `push false k; push true v; ins false 1` when `(k, v)`
//!   is already known present at depth 3 and tail is `rule_c_tail_safe`.

use super::batch_path::{no_jumps, rule_c_tail_safe};
use super::frame::ConstAv;
use crate::{CircuitInstr, ImpactStateValue, ImpactVmOp, ProofCircuit};

/// Conservative key disjointness across `.map` (`ConstAv`), `.array` (`to_u8`), and `.bmt` (`to_u64`).
pub fn disjoint_key(a: &ConstAv, b: &ConstAv) -> bool {
    if a == b {
        return false;
    }
    if let (Some(x), Some(y)) = (a.to_u8(), b.to_u8())
        && x == y
    {
        return false;
    }
    if let (Some(x), Some(y)) = (a.to_u64(), b.to_u64())
        && x == y
    {
        return false;
    }
    true
}

fn op_stack_effect(op: &ImpactVmOp) -> (usize, isize) {
    match op {
        ImpactVmOp::Lt
        | ImpactVmOp::Eq
        | ImpactVmOp::Add
        | ImpactVmOp::Member
        | ImpactVmOp::Rem { .. }
        | ImpactVmOp::Concat { .. } => (2, -1),
        ImpactVmOp::Type
        | ImpactVmOp::Size
        | ImpactVmOp::Neg
        | ImpactVmOp::Root
        | ImpactVmOp::Addi { .. }
        | ImpactVmOp::Subi { .. } => (1, 0),
        ImpactVmOp::Log | ImpactVmOp::Pop | ImpactVmOp::Popeq { .. } => (1, -1),
        ImpactVmOp::Push { .. } => (0, 1),
        ImpactVmOp::Dup { n } => (*n as usize + 1, 1),
        ImpactVmOp::Swap { n } => (*n as usize + 2, 0),
        ImpactVmOp::Idx {
            push_path, path, ..
        } => {
            if path.iter().any(|s| matches!(s, crate::PathSegment::Stack)) {
                (2, -1)
            } else {
                (
                    1,
                    if *push_path {
                        2 * path.len() as isize
                    } else {
                        0
                    },
                )
            }
        }
        ImpactVmOp::Ins { n, .. } => (2 * (*n as usize) + 1, -(2 * (*n as isize))),
        ImpactVmOp::Ckpt => (0, 0),
        ImpactVmOp::Branch { .. } | ImpactVmOp::Jmp { .. } => (0, 0),
    }
}

fn step_depth(depth: Option<usize>, op: &ImpactVmOp) -> Option<usize> {
    if matches!(op, ImpactVmOp::Branch { .. } | ImpactVmOp::Jmp { .. }) {
        return None;
    }
    let d = depth?;
    let (req, delta) = op_stack_effect(op);
    if req <= d {
        let next = (d as isize) + delta;
        if next >= 0 { Some(next as usize) } else { None }
    } else {
        None
    }
}

fn peep_ops(mut depth: Option<usize>, ops: Vec<ImpactVmOp>) -> Vec<ImpactVmOp> {
    let mut known: Vec<(ConstAv, ConstAv)> = Vec::new();
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;

    while i < ops.len() {
        // Rule B: swap 0; swap 0
        if i + 1 < ops.len()
            && ops[i] == (ImpactVmOp::Swap { n: 0 })
            && ops[i + 1] == (ImpactVmOp::Swap { n: 0 })
            && depth.is_some_and(|d| d >= 2)
        {
            i += 2;
            continue;
        }

        // Rule A / Rule C: push false k; push true v; ins c n
        if let Some(
            [
                ImpactVmOp::Push {
                    storage: false,
                    value:
                        k @ ImpactStateValue::Cell {
                            alignment: ka,
                            values: kv,
                        },
                },
                ImpactVmOp::Push {
                    storage: true,
                    value:
                        v @ ImpactStateValue::Cell {
                            alignment: va,
                            values: vv,
                        },
                },
                ImpactVmOp::Ins { cached, n },
            ],
        ) = ops.get(i..i + 3)
        {
            let rest = &ops[i + 3..];
            if !*cached && *n == 1 && depth == Some(3) && rule_c_tail_safe(rest) {
                if let (Some(kav), Some(vav)) =
                    (ConstAv::from_cell(ka, kv), ConstAv::from_cell(va, vv))
                {
                    if known.iter().any(|(pk, pv)| *pk == kav && *pv == vav) {
                        i += 3;
                        continue;
                    }
                    known.retain(|(pk, _)| disjoint_key(&kav, pk));
                    known.push((kav, vav));
                }
            } else {
                known.clear();
            }

            if k == v && *n >= 1 {
                let p_true = ImpactVmOp::Push {
                    storage: true,
                    value: k.clone(),
                };
                let dup0 = ImpactVmOp::Dup { n: 0 };
                let ins = ImpactVmOp::Ins {
                    cached: *cached,
                    n: *n,
                };
                depth = step_depth(depth, &p_true);
                depth = step_depth(depth, &dup0);
                depth = step_depth(depth, &ins);
                out.push(p_true);
                out.push(dup0);
                out.push(ins);
                i += 3;
                continue;
            }
        } else if depth != Some(3) {
            known.clear();
        }

        depth = step_depth(depth, &ops[i]);
        out.push(ops[i].clone());
        i += 1;
    }

    out
}

/// Apply straight-line Impact VM peepholes (`push/dup`, `swap 0; swap 0`, idempotent writes)
/// (`--O3 --ledger-opt`).
pub fn ledger_peephole(circuit: &mut ProofCircuit) {
    for instr in &mut circuit.instructions {
        if let CircuitInstr::Ledger { ops, .. } = instr
            && ops.len() <= 10_000
            && no_jumps(ops)
        {
            let cur = std::mem::take(ops);
            *ops = peep_ops(Some(3), cur);
        }
    }
}
