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

//! Fuse consecutive same-cached non-pushPath `Idx` hops (`Damp/Optimize/LedgerIdxFuse.lean`).

use crate::{CircuitInstr, ImpactVmOp, PathSegment, ProofCircuit};

fn op_skip(op: &ImpactVmOp) -> usize {
    match op {
        ImpactVmOp::Branch { skip } | ImpactVmOp::Jmp { skip } => *skip as usize,
        _ => 0,
    }
}

fn fuse_ops(ops: Vec<ImpactVmOp>) -> Vec<ImpactVmOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut rem_skip = 0usize;
    let mut i = 0;

    while i < ops.len() {
        if rem_skip == 0
            && i + 1 < ops.len()
            && let (
                ImpactVmOp::Idx {
                    cached: c1,
                    push_path: false,
                    path: p1,
                },
                ImpactVmOp::Idx {
                    cached: c2,
                    push_path: false,
                    path: p2,
                },
            ) = (&ops[i], &ops[i + 1])
            && c1 == c2
            && !p1.is_empty()
            && !p2.is_empty()
            && p1.len() + p2.len() <= 16
            && !p1.iter().any(|s| matches!(s, PathSegment::Stack))
            && !p2.iter().any(|s| matches!(s, PathSegment::Stack))
        {
            let mut combined = p1.clone();
            combined.extend(p2.iter().cloned());
            // Push fused `Idx` and re-evaluate in case another `Idx` follows!
            let mut rest = Vec::with_capacity(ops.len() - i - 1);
            rest.push(ImpactVmOp::Idx {
                cached: *c1,
                push_path: false,
                path: combined,
            });
            rest.extend_from_slice(&ops[i + 2..]);
            out.extend(fuse_ops(rest));
            return out;
        }
        let op = ops[i].clone();
        if rem_skip == 0 {
            rem_skip = op_skip(&op);
        } else {
            rem_skip = (rem_skip - 1).max(op_skip(&op));
        }
        out.push(op);
        i += 1;
    }

    out
}

/// Fuse adjacent same-cached literal-path `Idx` instructions inside `Ledger` blocks
/// (`--O3 --ledger-opt`).
pub fn ledger_idx_fuse(circuit: &mut ProofCircuit) {
    for instr in &mut circuit.instructions {
        if let CircuitInstr::Ledger { ops, .. } = instr {
            let cur = std::mem::take(ops);
            *ops = fuse_ops(cur);
        }
    }
}
