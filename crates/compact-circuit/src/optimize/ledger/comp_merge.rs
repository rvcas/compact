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

//! Merge adjacent identical empty-read `Ledger` blocks under complementary guards
//! (`Damp/Optimize/LedgerCompMerge.lean`).

use super::super::bounds::BoundsState;
use super::super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Collapse adjacent complementary-guard identical-ops `Ledger { reads: [] }` blocks into a
/// single unconditional `Ledger { guard: 1, reads: [], ops }` (`--O3 --ledger-opt`).
pub fn ledger_comp_merge(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);

    let mut instrs = std::mem::take(&mut circuit.instructions);
    let mut i = 0;
    while i + 1 < instrs.len() {
        let match_pair = match (&instrs[i], &instrs[i + 1]) {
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
                r1.is_empty()
                    && r2.is_empty()
                    && !ops1.is_empty()
                    && ops1 == ops2
                    && bounds.is_bit(g1)
                    && bounds.is_val_total(&snapshot, &defs, g1)
                    && defs.is_negation_of(&snapshot, g1, g2)
            }
            _ => false,
        };
        if match_pair {
            instrs.remove(i + 1);
            if let CircuitInstr::Ledger { guard, .. } = &mut instrs[i] {
                *guard = CircuitVal::TRUE;
            }
        } else {
            i += 1;
        }
    }

    circuit.instructions = instrs;
}
