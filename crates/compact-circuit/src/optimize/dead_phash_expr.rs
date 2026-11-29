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

//! Eliminate unused pure/cond-select/divmod subgraphs wrapping dead `PersistentHash` gates
//! (`Damp/Optimize/DeadPhashExpr.lean`).

use std::collections::HashSet;

use super::bounds::BoundsState;
use super::dead_phash::dead_phash;
use super::simplify::simplify;
use super::ssa::{DefMap, defined_vars, visit_instr_uses};
use crate::{CircuitVal, ProofCircuit};

/// Sweep backward eliminating dead total wrappers (`Copy`, `Add`, `Mul`, `CondSelect`, `DivModPowerOfTwo`,
/// etc.) that sit between unused outputs and `PersistentHash`, then invoke `dead_phash` (`--O3`).
pub fn dead_phash_expr(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);

    let mut bounds_before = Vec::with_capacity(snapshot.instructions.len());
    let mut cur_bounds = BoundsState::new(snapshot.var_names.len());
    for instr in &snapshot.instructions {
        bounds_before.push(cur_bounds.clone());
        cur_bounds.step_with_defs(instr, &snapshot, &defs);
    }

    // Standard liveness: keep any instruction that has side effects OR is total check OR has live outputs.
    // Crucially: if a dead instruction is pure+total (given known bounds), drop it here so
    // `dead_phash` then sees the wrapped `PersistentHash` as dead!
    let mut live: HashSet<u32> = HashSet::new();
    let mut drop_flags = vec![false; snapshot.instructions.len()];
    let mut changed = false;

    for (idx, instr) in snapshot.instructions.iter().enumerate().rev() {
        let defs_here = defined_vars(instr);
        let any_live = defs_here.iter().any(|v| live.contains(&v.id));
        let droppable_dead =
            !any_live && bounds_before[idx].is_instr_total(&snapshot, &defs, instr);
        if droppable_dead {
            drop_flags[idx] = true;
            changed = true;
        } else {
            visit_instr_uses(instr, |v| {
                if let CircuitVal::Var(var) = v {
                    live.insert(var.id);
                }
            });
        }
    }

    if changed {
        let orig = std::mem::take(&mut circuit.instructions);
        circuit.instructions = orig
            .into_iter()
            .enumerate()
            .filter_map(|(i, ins)| if drop_flags[i] { None } else { Some(ins) })
            .collect();
        dead_phash(circuit);
        simplify(circuit);
    } else {
        dead_phash(circuit);
    }
}
