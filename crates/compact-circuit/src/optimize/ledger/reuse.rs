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

//! Ledger read-after-read and read-after-write reuse (`Damp/Optimize/LedgerReuse.lean`).

use super::super::simplify::simplify;
use super::super::ssa::{DefMap, alloc_var, defined_vars};
use super::frame::{
    ConstAv, const_prefix, frame_keeps, is_ctx_witness, path_same, segment_to_cell,
};
use crate::{
    AlignmentAtom, CircuitInstr, CircuitVal, CircuitVar, ImpactStateValue, ImpactVmOp, LedgerRead,
    PathSegment, ProofCircuit, WireType,
};

#[derive(Debug, Clone)]
struct LFact {
    guard: CircuitVal,
    /// `0` = contract state, `2` = call context.
    root: u8,
    path: Vec<PathSegment>,
    align: Vec<AlignmentAtom>,
    /// Values corresponding to `Popeq.results` (either variables for read reuse or written expressions).
    vals: Vec<CircuitVal>,
    /// Full `LedgerRead` templates when fact comes from an earlier `Ledger` read (used for matching non-native reads).
    read_types: Vec<(WireType, usize)>,
}

fn single_limb(align: &[AlignmentAtom]) -> bool {
    align.iter().all(|a| match a {
        AlignmentAtom::Bytes(n) => *n <= 31,
        AlignmentAtom::Field => true,
        AlignmentAtom::Compress => false,
    })
}

fn plain_read<'a>(
    reads: &'a [LedgerRead],
    ops: &'a [ImpactVmOp],
) -> Option<(u8, Vec<PathSegment>, Vec<AlignmentAtom>)> {
    if !reads.iter().all(|r| r.encoded_vars.is_empty()) {
        // Multi-wire non-native reads can match repeated reads if both match structurally.
    }
    match ops {
        [
            ImpactVmOp::Dup { n },
            ImpactVmOp::Idx {
                cached: false,
                push_path: false,
                path,
            },
            ImpactVmOp::Popeq { alignment, .. },
        ] if *n <= 2 && !path.iter().any(|s| matches!(s, PathSegment::Stack)) => {
            Some((*n, path.clone(), alignment.clone()))
        }
        [
            ImpactVmOp::Dup { n },
            ImpactVmOp::Idx {
                cached: true,
                push_path: false,
                path,
            },
            ImpactVmOp::Popeq { alignment, .. },
        ] if (*n == 1 || *n == 2) && !path.iter().any(|s| matches!(s, PathSegment::Stack)) => {
            Some((*n, path.clone(), alignment.clone()))
        }
        [
            ImpactVmOp::Dup { n: 0 },
            ImpactVmOp::Idx {
                cached: false,
                push_path: false,
                path: p1,
            },
            ImpactVmOp::Idx {
                cached: false,
                push_path: false,
                path: p2,
            },
            ImpactVmOp::Popeq { alignment, .. },
        ] if !p1.iter().any(|s| matches!(s, PathSegment::Stack))
            && !p2.iter().any(|s| matches!(s, PathSegment::Stack)) =>
        {
            let mut full = p1.clone();
            full.extend(p2.iter().cloned());
            Some((0, full, alignment.clone()))
        }
        _ => None,
    }
}

fn cell_write(
    ops: &[ImpactVmOp],
) -> Option<(Vec<PathSegment>, Vec<AlignmentAtom>, Vec<CircuitVal>)> {
    match ops {
        [
            ImpactVmOp::Push {
                storage: false,
                value:
                    ImpactStateValue::Cell {
                        alignment: k_al,
                        values: k_vals,
                    },
            },
            ImpactVmOp::Push {
                storage: true,
                value:
                    ImpactStateValue::Cell {
                        alignment: v_al,
                        values: v_vals,
                    },
            },
            ImpactVmOp::Ins {
                cached: false,
                n: 1,
            },
        ] if k_al.len() == 1 || !k_vals.is_empty() => Some((
            vec![PathSegment::Dynamic {
                alignment: k_al.clone(),
                values: k_vals.clone(),
            }],
            v_al.clone(),
            v_vals.clone(),
        )),
        [
            ImpactVmOp::Idx {
                cached: false,
                push_path: true,
                path: p1,
            },
            ImpactVmOp::Push {
                storage: false,
                value:
                    ImpactStateValue::Cell {
                        alignment: k2_al,
                        values: k2_vals,
                    },
            },
            ImpactVmOp::Push {
                storage: true,
                value:
                    ImpactStateValue::Cell {
                        alignment: v_al,
                        values: v_vals,
                    },
            },
            ImpactVmOp::Ins { cached: _, n: 1 },
            ImpactVmOp::Ins { cached: _, n: 1 },
        ] if p1.len() == 1 => {
            let mut full = p1.clone();
            full.push(PathSegment::Dynamic {
                alignment: k2_al.clone(),
                values: k2_vals.clone(),
            });
            Some((full, v_al.clone(), v_vals.clone()))
        }
        _ => None,
    }
}

fn fact_survives_ledger(fact: &LFact, ops: &[ImpactVmOp]) -> bool {
    if fact.root == 2 {
        // Call context never modified by ledger requests.
        return true;
    }
    if fact.root != 0 {
        return false;
    }
    let pi = const_prefix(4, &fact.path);
    !pi.is_empty() && frame_keeps(&pi, ops)
}

fn keeps_across_witness(fact: &LFact, target: &crate::WitnessTarget, bound: &[CircuitVar]) -> bool {
    if bound.iter().any(|bv| {
        fact.guard == CircuitVal::Var(*bv)
            || fact.vals.contains(&CircuitVal::Var(*bv))
            || fact.path.iter().any(|seg| {
                segment_to_cell(seg).is_some_and(|(_, vs)| vs.contains(&CircuitVal::Var(*bv)))
            })
    }) {
        return false;
    }
    if fact.root == 2 && is_ctx_witness(target) {
        // Check if context path starts with static/const 1 (`com_indices`).
        if let Some(av) = fact.path.first().and_then(ConstAv::from_segment) {
            if av.to_u8() == Some(1) {
                return false;
            }
        } else {
            return false;
        }
    }
    true
}

fn run_reuse(circuit: &mut ProofCircuit, _max_mode: bool) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut facts: Vec<LFact> = Vec::new();
    let mut out = Vec::with_capacity(snapshot.instructions.len());
    let mut changed = false;

    for instr in &snapshot.instructions {
        match instr {
            CircuitInstr::Ledger { guard, reads, ops } => {
                if let Some((root, path, align)) = plain_read(reads, ops)
                    && let Some(hit) = facts.iter().find(|f| {
                        f.root == root
                            && f.align == align
                            && defs.resolve_val(&snapshot, &f.guard)
                                == defs.resolve_val(&snapshot, guard)
                            && path_same(&f.path, &path)
                            && f.read_types.len() == reads.len()
                            && f.read_types
                                .iter()
                                .zip(reads.iter())
                                .all(|((wt, ec), r)| *wt == r.val_t && *ec == r.encoded_vars.len())
                            && f.vals.len() == reads.len()
                    })
                {
                    // Reuse earlier values! Note if `!f.guard.is_const_true()` and `fact` came
                    // from a cell write (whose write values aren't gated), guard by `guard`!
                    for (r, v) in reads.iter().zip(hit.vals.iter()) {
                        if guard.is_const_true() || v.is_const_false() {
                            out.push(CircuitInstr::Copy {
                                val: v.clone(),
                                output: r.var,
                            });
                        } else {
                            out.push(CircuitInstr::CondSelect {
                                bit: guard.clone(),
                                a: v.clone(),
                                b: CircuitVal::FALSE,
                                output: r.var,
                            });
                        }
                    }
                    changed = true;
                    continue;
                }

                // Did not hit: keep `Ledger` and update facts.
                out.push(instr.clone());
                if let Some((root, path, align)) = plain_read(reads, ops) {
                    if !reads.is_empty() && reads.iter().all(|r| r.encoded_vars.is_empty()) {
                        facts.insert(
                            0,
                            LFact {
                                guard: guard.clone(),
                                root,
                                path,
                                align,
                                vals: reads.iter().map(|r| CircuitVal::Var(r.var)).collect(),
                                read_types: reads
                                    .iter()
                                    .map(|r| (r.val_t, r.encoded_vars.len()))
                                    .collect(),
                            },
                        );
                    }
                } else {
                    facts.retain(|f| fact_survives_ledger(f, ops));
                    if let Some((w_path, w_align, w_vals)) = cell_write(ops)
                        && single_limb(&w_align)
                    {
                        let gated_vals: Vec<CircuitVal> = if guard.is_const_true() {
                            w_vals
                        } else {
                            w_vals
                                .into_iter()
                                .map(|wv| {
                                    if wv.is_const_false() {
                                        CircuitVal::FALSE
                                    } else {
                                        let gv = alloc_var(circuit, "lr_guard");
                                        out.push(CircuitInstr::CondSelect {
                                            bit: guard.clone(),
                                            a: wv,
                                            b: CircuitVal::FALSE,
                                            output: gv,
                                        });
                                        CircuitVal::Var(gv)
                                    }
                                })
                                .collect()
                        };
                        let n = gated_vals.len();
                        facts.insert(
                            0,
                            LFact {
                                guard: guard.clone(),
                                root: 0,
                                path: w_path,
                                align: w_align,
                                vals: gated_vals,
                                read_types: vec![(WireType::Native, 0); n],
                            },
                        );
                    }
                }
                facts.truncate(32);
            }
            CircuitInstr::Witness { target, outs, .. } => {
                let bound: Vec<CircuitVar> = outs.iter().map(|o| o.var).collect();
                facts.retain(|f| keeps_across_witness(f, target, &bound));
                out.push(instr.clone());
            }
            other => {
                let bound = defined_vars(other);
                if !bound.is_empty() {
                    facts.retain(|f| {
                        !bound.iter().any(|bv| {
                            f.guard == CircuitVal::Var(*bv)
                                || f.vals.contains(&CircuitVal::Var(*bv))
                        })
                    });
                }
                out.push(other.clone());
            }
        }
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}

/// Forward reuse of plain ledger reads & written cell values (`--ledger-opt`).
pub fn ledger_reuse(circuit: &mut ProofCircuit) {
    run_reuse(circuit, false);
}

/// Reuse pass variant in `ledgerMaxPasses` (`--O3 --ledger-opt`).
pub fn ledger_reuse_max(circuit: &mut ProofCircuit) {
    run_reuse(circuit, true);
}

/// Normalize literal cell pushes inside `Ledger` ops (no-op in `compact-circuit` where
/// `ImpactStateValue::Cell` is already unified under `ImpactVmOp::Push`, kept for pipeline symmetry).
pub fn ledger_norm_push_cell(_circuit: &mut ProofCircuit) {}
