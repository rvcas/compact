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

//! Merge adjacent same-guard effects-only ledger transactions touching disjoint effects slots
//! (`Damp/Optimize/LedgerEffectsMerge.lean`).

use super::super::ssa::DefMap;
use super::merge::MAX_MERGE_OPS;
use super::sink::effects_slots;
use crate::{CircuitInstr, ProofCircuit};

/// Merge adjacent same-guard effects-only `Ledger` statements whose touched effects slots `0..8`
/// are disjoint (`--O3 --ledger-opt`).
pub fn ledger_effects_merge(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut instrs = std::mem::take(&mut circuit.instructions);
    let mut i = 0;

    while i + 1 < instrs.len() {
        let can_merge = match (&instrs[i], &instrs[i + 1]) {
            (
                CircuitInstr::Ledger {
                    guard: g1,
                    reads: r1,
                    ops: ops1,
                },
                CircuitInstr::Ledger {
                    guard: g2,
                    reads: r2,
                    ops: ops2,
                },
            ) => {
                defs.resolve_val(&snapshot, g1) == defs.resolve_val(&snapshot, g2)
                    && r1.is_empty()
                    && r2.is_empty()
                    && !ops1.is_empty()
                    && !ops2.is_empty()
                    && ops1.len() + ops2.len() <= MAX_MERGE_OPS
                    && match (effects_slots(ops1), effects_slots(ops2)) {
                        (Some(s1), Some(s2)) => s1.iter().all(|slot| !s2.contains(slot)),
                        _ => false,
                    }
            }
            _ => false,
        };

        if can_merge {
            let second = instrs.remove(i + 1);
            if let (
                CircuitInstr::Ledger { ops: ops1, .. },
                CircuitInstr::Ledger { ops: ops2, .. },
            ) = (&mut instrs[i], second)
            {
                ops1.extend(ops2);
                continue;
            }
        }
        i += 1;
    }

    circuit.instructions = instrs;
}
