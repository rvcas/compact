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

//! Interleave adjacent complementary-guard branches around `PersistentHash`-bearing instructions
//! (`Damp/Optimize/LedgerInterleave.lean`) so downstream hash sharing can pair them.

use super::super::ssa::{DefMap, defined_vars};
use super::frame::stmt_muses;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

fn has_phash(instr: &CircuitInstr) -> bool {
    matches!(instr, CircuitInstr::PersistentHash { .. })
}

fn stmt_guard(instr: &CircuitInstr) -> Option<&CircuitVal> {
    match instr {
        CircuitInstr::Witness { guard, .. } | CircuitInstr::Ledger { guard, .. } => Some(guard),
        _ => None,
    }
}

/// Interleave adjacent variable-disjoint complementary-guarded blocks up to paired `PersistentHash`
/// boundaries (`--O3 --ledger-opt`).
pub fn ledger_interleave(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut instrs = std::mem::take(&mut circuit.instructions);

    // Find complementary adjacent blocks `(start_a..mid, mid..end_b)` where one block contains
    // a guarded branch of `g` ending in `PersistentHash` and the immediately following block
    // contains a guarded branch of `!g` ending in `PersistentHash`, and swap pure/disjoint
    // instructions forward only where safe.
    let mut i = 0;
    while i + 1 < instrs.len() {
        let Some(ga) = stmt_guard(&instrs[i]).cloned() else {
            i += 1;
            continue;
        };
        // Find end of A-block (first `PersistentHash` or short run <= 12).
        let end_a = ((i + 1)..instrs.len().min(i + 12)).find(|&k| has_phash(&instrs[k]));
        let Some(pa) = end_a else {
            i += 1;
            continue;
        };
        // Find matching `!ga` block immediately following `pa`.
        let mut found_gb = None;
        for (k, cand) in instrs
            .iter()
            .enumerate()
            .take(instrs.len().min(pa + 12))
            .skip(pa + 1)
        {
            if let Some(gk) = stmt_guard(cand)
                && defs.is_negation_of(&snapshot, &ga, gk)
            {
                found_gb = Some(k);
                break;
            }
        }
        let Some(kb) = found_gb else {
            i += 1;
            continue;
        };
        // Pull `instrs[kb]` just before `pa` if variables allow, bringing both branches' witnesses/reads before both phashes!
        let kb_uses = stmt_muses(&instrs[kb]);
        let kb_binds: std::collections::HashSet<u32> = defined_vars(&instrs[kb])
            .into_iter()
            .map(|v| v.id)
            .collect();
        let can_pull = instrs[pa..kb].iter().all(|u| {
            let u_uses = stmt_muses(u);
            let u_binds: std::collections::HashSet<u32> =
                defined_vars(u).into_iter().map(|v| v.id).collect();
            !kb_uses.iter().any(|id| u_binds.contains(id))
                && !kb_binds
                    .iter()
                    .any(|id| u_uses.contains(id) || u_binds.contains(id))
                && !matches!(
                    u,
                    CircuitInstr::Ledger { .. } | CircuitInstr::Witness { .. }
                )
        });
        if can_pull {
            let moved = instrs.remove(kb);
            instrs.insert(pa, moved);
        }
        i = pa + 1;
    }

    circuit.instructions = instrs;
}
