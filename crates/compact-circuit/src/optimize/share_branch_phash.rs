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

//! Share persistent hashes across complementary guarded branches even when differing inputs
//! are non-constant (proven bit-bounded via `BoundsState` or known-zero on the inactive branch)
//! (`Damp/Optimize/ShareBranchPhash.lean`).

use std::collections::HashMap;

use super::bounds::BoundsState;
use super::simplify::simplify;
use super::ssa::{DefMap, align_slot_bits, alloc_var};
use crate::{AlignmentAtom, CircuitInstr, CircuitVal, CircuitVar, ProofCircuit};

/// Records variables known to be `0` when a guard `g` is inactive (`pos == true` means `0` when
/// `g == 0`; `pos == false` means `0` when `g == 1`).
#[derive(Debug, Clone, Default)]
struct GuardZeroMap {
    /// var_id -> Vec<(guard_val, zero_when_guard_is_zero)>
    entries: HashMap<u32, Vec<(CircuitVal, bool)>>,
}

impl GuardZeroMap {
    fn record_step(&mut self, instr: &CircuitInstr) {
        match instr {
            CircuitInstr::Witness { guard, outs, .. } if !guard.is_const_true() => {
                for o in outs {
                    self.entries
                        .entry(o.var.id)
                        .or_default()
                        .push((guard.clone(), true));
                }
            }
            CircuitInstr::Ledger { guard, reads, .. } if !guard.is_const_true() => {
                for r in reads {
                    self.entries
                        .entry(r.var.id)
                        .or_default()
                        .push((guard.clone(), true));
                }
            }
            CircuitInstr::CondSelect { bit, a, b, output } => {
                if b.is_const_false() {
                    self.entries
                        .entry(output.id)
                        .or_default()
                        .push((bit.clone(), true));
                }
                if a.is_const_false() {
                    self.entries
                        .entry(output.id)
                        .or_default()
                        .push((bit.clone(), false));
                }
            }
            _ => {}
        }
    }

    fn is_zero_when(
        &self,
        val: &CircuitVal,
        c: &CircuitVal,
        zero_when_c_is_zero: bool,
        circuit: &ProofCircuit,
        defs: &DefMap,
    ) -> bool {
        if val.is_const_false() {
            return true;
        }
        let check_var = |v: CircuitVar| -> bool {
            self.entries.get(&v.id).is_some_and(|list| {
                list.iter().any(|(g, pos)| {
                    if *pos == zero_when_c_is_zero {
                        defs.resolve_val(circuit, g) == defs.resolve_val(circuit, c)
                    } else {
                        defs.is_negation_of(circuit, g, c)
                    }
                })
            })
        };
        if let CircuitVal::Var(v) = val
            && check_var(*v)
        {
            return true;
        }
        if let CircuitVal::Var(rv) = defs.resolve_val(circuit, val)
            && check_var(rv)
        {
            return true;
        }
        false
    }
}

#[allow(clippy::too_many_arguments)]
fn branch_slots_ok(
    al: &[AlignmentAtom],
    xs: &[CircuitVal],
    ys: &[CircuitVal],
    c: &CircuitVal,
    bounds: &BoundsState,
    gz: &GuardZeroMap,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> bool {
    if xs.len() != ys.len() || xs == ys {
        return false;
    }
    let Some(slots) = align_slot_bits(al) else {
        return false;
    };
    if slots.len() > xs.len() {
        return false;
    }
    for (idx, (a, b)) in xs.iter().zip(ys.iter()).enumerate() {
        if a == b {
            continue;
        }
        if !bounds.is_val_total(circuit, defs, a) || !bounds.is_val_total(circuit, defs, b) {
            return false;
        }
        let Some(Some(bits)) = slots.get(idx).copied() else {
            return false;
        };
        let a_ok = bounds.fits_bits(a, bits) || gz.is_zero_when(a, c, true, circuit, defs);
        let b_ok = bounds.fits_bits(b, bits) || gz.is_zero_when(b, c, false, circuit, defs);
        if !(a_ok && b_ok) {
            return false;
        }
    }
    true
}

/// Share `PersistentHash` instances across complementary guarded `Ledger` branches using
/// static bit-widths and inactive-zero knowledge.
pub fn share_branch_phash(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut bounds = BoundsState::new(snapshot.var_names.len());
    let mut gz = GuardZeroMap::default();

    struct PhashSite {
        idx: usize,
        bytes_var: CircuitVar,
        alignment: Vec<AlignmentAtom>,
        inputs: Vec<CircuitVal>,
    }

    let mut sites = Vec::new();
    let mut gz_at: Vec<(BoundsState, GuardZeroMap)> =
        Vec::with_capacity(snapshot.instructions.len());
    for (idx, instr) in snapshot.instructions.iter().enumerate() {
        gz_at.push((bounds.clone(), gz.clone()));
        if let CircuitInstr::PersistentHash {
            alignment,
            inputs,
            output,
        } = instr
        {
            sites.push(PhashSite {
                idx,
                bytes_var: *output,
                alignment: alignment.clone(),
                inputs: inputs.clone(),
            });
        }
        bounds.step_with_defs(instr, &snapshot, &defs);
        gz.record_step(instr);
    }

    // Collect guarded ledger statements consuming each `BytesIntoNatives` output.
    let mut bin_to_bytes: HashMap<u32, CircuitVar> = HashMap::new();
    for instr in &snapshot.instructions {
        if let CircuitInstr::BytesIntoNatives { bytes, outputs } = instr {
            for o in outputs {
                bin_to_bytes.insert(o.id, *bytes);
            }
        }
    }

    let mut guard_of_phash: HashMap<u32, (usize, CircuitVal)> = HashMap::new();
    for (l_idx, instr) in snapshot.instructions.iter().enumerate() {
        if let CircuitInstr::Ledger { guard, .. } = instr {
            let mut b_ids = Vec::new();
            super::ssa::visit_instr_uses(instr, |v| {
                if let CircuitVal::Var(rv) = defs.resolve_val(&snapshot, v)
                    && let Some(b) = bin_to_bytes.get(&rv.id)
                {
                    b_ids.push(b.id);
                }
            });
            for bid in b_ids {
                guard_of_phash
                    .entry(bid)
                    .or_insert_with(|| (l_idx, guard.clone()));
            }
        }
    }

    let mut replacements: HashMap<usize, (CircuitVal, Vec<CircuitVal>, Vec<CircuitVal>)> =
        HashMap::new();
    for i in 0..sites.len() {
        let Some((li, gi)) = guard_of_phash.get(&sites[i].bytes_var.id) else {
            continue;
        };
        let (bi, gzi) = &gz_at[sites[i].idx];
        if !bi.is_bit(gi) {
            continue;
        }
        for j in (i + 1)..sites.len() {
            let Some((lj, gj)) = guard_of_phash.get(&sites[j].bytes_var.id) else {
                continue;
            };
            if li == lj
                || sites[i].alignment != sites[j].alignment
                || replacements.contains_key(&sites[i].idx)
                || replacements.contains_key(&sites[j].idx)
            {
                continue;
            }
            if !defs.is_negation_of(&snapshot, gi, gj) {
                continue;
            }
            // Check guard `gi` and all `sites[j].inputs` dominate `sites[i].idx`.
            let dominates = |v: &CircuitVal| -> bool {
                match v {
                    CircuitVal::Var(var) => defs.def_idx(*var).is_none_or(|d| d < sites[i].idx),
                    _ => true,
                }
            };
            if !dominates(gi) || !sites[j].inputs.iter().all(dominates) {
                continue;
            }
            if branch_slots_ok(
                &sites[i].alignment,
                &sites[i].inputs,
                &sites[j].inputs,
                gi,
                bi,
                gzi,
                &snapshot,
                &defs,
            ) {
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
    }

    if replacements.is_empty() {
        return;
    }

    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    for (idx, instr) in orig.into_iter().enumerate() {
        if let Some((g, as_in, bs_in)) = replacements.get(&idx)
            && let CircuitInstr::PersistentHash {
                alignment, output, ..
            } = instr
        {
            let mut sel_ins = Vec::with_capacity(as_in.len());
            for (a, b) in as_in.iter().zip(bs_in.iter()) {
                if a == b {
                    sel_ins.push(a.clone());
                } else {
                    let s = alloc_var(circuit, "bph_in");
                    out.push(CircuitInstr::CondSelect {
                        bit: g.clone(),
                        a: a.clone(),
                        b: b.clone(),
                        output: s,
                    });
                    sel_ins.push(CircuitVal::Var(s));
                }
            }
            out.push(CircuitInstr::PersistentHash {
                alignment,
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
