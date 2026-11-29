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

//! Share `TransientHash` computations across complementary guarded branches (`Damp/Optimize/ShareBranchOp.lean`).
//!
//! Because `TransientHash` is total over `Fr` inputs (`Pass.Sound`), complementary guarded
//! invocations `TransientHash(as)` (active under `g`) and `TransientHash(bs)` (active under `!g`)
//! of equal arity can share a single `TransientHash(zip_sel(g, as, bs))`.

use std::collections::HashMap;

use super::bounds::BoundsState;
use super::simplify::simplify;
use super::ssa::{DefMap, alloc_var};
use crate::{CircuitInstr, CircuitVal, CircuitVar, ProofCircuit};

/// Share matching-arity `TransientHash` computations across complementary guarded branches (`--O3`).
pub fn share_branch_op(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);

    struct ThashSite {
        idx: usize,
        output: CircuitVar,
        inputs: Vec<CircuitVal>,
    }

    let mut sites = Vec::new();
    for (idx, instr) in snapshot.instructions.iter().enumerate() {
        if let CircuitInstr::TransientHash { inputs, output } = instr {
            sites.push(ThashSite {
                idx,
                output: *output,
                inputs: inputs.clone(),
            });
        }
    }
    if sites.len() < 2 {
        return;
    }

    // Associate each `TransientHash` output var with a guarded consumer (`Ledger` or guarded check).
    let mut guard_of: HashMap<u32, (usize, CircuitVal)> = HashMap::new();
    for (c_idx, instr) in snapshot.instructions.iter().enumerate() {
        let g_opt = match instr {
            CircuitInstr::Ledger { guard, .. } => Some(guard.clone()),
            _ => None,
        };
        if let Some(g) = g_opt {
            super::ssa::visit_instr_uses(instr, |v| {
                if let CircuitVal::Var(rv) = defs.resolve_val(&snapshot, v)
                    && matches!(
                        defs.def_instr(&snapshot, rv),
                        Some(CircuitInstr::TransientHash { .. })
                    )
                {
                    guard_of.entry(rv.id).or_insert_with(|| (c_idx, g.clone()));
                }
            });
        }
    }

    let mut replacements: HashMap<usize, (CircuitVal, Vec<CircuitVal>, Vec<CircuitVal>)> =
        HashMap::new();
    for i in 0..sites.len() {
        let Some((ci, gi)) = guard_of.get(&sites[i].output.id) else {
            continue;
        };
        if !bounds.is_bit(gi) {
            continue;
        }
        for j in (i + 1)..sites.len() {
            let Some((cj, gj)) = guard_of.get(&sites[j].output.id) else {
                continue;
            };
            if ci == cj
                || sites[i].inputs.len() != sites[j].inputs.len()
                || sites[i].inputs == sites[j].inputs
                || replacements.contains_key(&sites[i].idx)
                || replacements.contains_key(&sites[j].idx)
            {
                continue;
            }
            if !defs.is_negation_of(&snapshot, gi, gj) {
                continue;
            }
            let diffs = sites[i]
                .inputs
                .iter()
                .zip(sites[j].inputs.iter())
                .filter(|(a, b)| a != b)
                .count();
            if diffs == 0 || diffs > 8 {
                continue;
            }
            let dominates = |v: &CircuitVal| -> bool {
                match v {
                    CircuitVal::Var(var) => defs.def_idx(*var).is_none_or(|d| d < sites[i].idx),
                    _ => true,
                }
            };
            if !dominates(gi)
                || !sites[i]
                    .inputs
                    .iter()
                    .all(|a| bounds.is_val_total(&snapshot, &defs, a))
                || !sites[j]
                    .inputs
                    .iter()
                    .all(|b| dominates(b) && bounds.is_val_total(&snapshot, &defs, b))
            {
                continue;
            }
            replacements.insert(
                sites[i].idx,
                (gi.clone(), sites[i].inputs.clone(), sites[j].inputs.clone()),
            );
            replacements.insert(
                sites[j].idx,
                (gi.clone(), sites[i].inputs.clone(), sites[j].inputs.clone()),
            );
            break;
        }
    }

    if replacements.is_empty() {
        return;
    }

    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    for (idx, instr) in orig.into_iter().enumerate() {
        if let Some((g, as_in, bs_in)) = replacements.get(&idx)
            && let CircuitInstr::TransientHash { output, .. } = instr
        {
            let mut sel_ins = Vec::with_capacity(as_in.len());
            for (a, b) in as_in.iter().zip(bs_in.iter()) {
                if a == b {
                    sel_ins.push(a.clone());
                } else {
                    let s = alloc_var(circuit, "bth_in");
                    out.push(CircuitInstr::CondSelect {
                        bit: g.clone(),
                        a: a.clone(),
                        b: b.clone(),
                        output: s,
                    });
                    sel_ins.push(CircuitVal::Var(s));
                }
            }
            out.push(CircuitInstr::TransientHash {
                inputs: sel_ins,
                output,
            });
            continue;
        }
        out.push(instr);
    }

    circuit.instructions = out;
    simplify(circuit);
}
