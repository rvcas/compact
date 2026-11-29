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

//! Hoist call-context reads up to an earlier compatible ledger transaction (`Damp/Optimize/LedgerHoist.lean`).

use super::super::ssa::DefMap;
use super::merge::{lcommutes, try_merge_into};
use crate::{CircuitInstr, ImpactVmOp, PathSegment, ProofCircuit};

const HOIST_WINDOW: usize = 64;

fn is_ctx_read(instr: &CircuitInstr) -> bool {
    let CircuitInstr::Ledger { ops, .. } = instr else {
        return false;
    };
    matches!(
        ops.as_slice(),
        [
            ImpactVmOp::Dup { n: 2 },
            ImpactVmOp::Idx {
                push_path: false,
                path,
                ..
            },
            ImpactVmOp::Popeq { .. },
        ] if !path.iter().any(|s| matches!(s, PathSegment::Stack))
    )
}

/// Hoist call-context reads up to right after an earlier same-guard `Ledger` statement
/// they can merge with (`--ledger-opt`).
pub fn ledger_hoist(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut instrs = std::mem::take(&mut circuit.instructions);
    let mut i = 0usize;

    while i < instrs.len() {
        if let CircuitInstr::Ledger { guard, reads, ops } = &instrs[i] {
            let limit = (i + 1 + HOIST_WINDOW).min(instrs.len());
            let mut found = None;
            for j in (i + 1)..limit {
                if let CircuitInstr::Ledger {
                    guard: gj,
                    ops: opsj,
                    ..
                } = &instrs[j]
                {
                    if opsj.is_empty() {
                        break;
                    }
                    if is_ctx_read(&instrs[j])
                        && defs.resolve_val(&snapshot, gj) == defs.resolve_val(&snapshot, guard)
                        && try_merge_into(guard, reads, ops, &instrs[j], &snapshot, &defs).is_some()
                    {
                        let mid_ok = instrs[(i + 1)..j].iter().all(|x| {
                            !matches!(x, CircuitInstr::Ledger { ops: ox, .. } if ox.is_empty())
                                && lcommutes(true, &instrs[j], x)
                        });
                        if mid_ok {
                            found = Some(j);
                        }
                        break;
                    }
                }
            }
            if let Some(j) = found {
                let hoisted = instrs.remove(j);
                instrs.insert(i + 1, hoisted);
            }
        }
        i += 1;
    }

    circuit.instructions = instrs;
}
