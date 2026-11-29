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

//! Group disjoint constant-slot effects set-inserts and batch same-slot writes under one `idx`
//! (`Damp/Optimize/LedgerEffectsBatch.lean`).

use super::batch_path::no_jumps;
use super::frame::ConstAv;
use super::merge::prefix_leaves_mboundary;
use super::peephole::disjoint_key;
use crate::{CircuitInstr, ImpactStateValue, ImpactVmOp, PathSegment, ProofCircuit};

#[derive(Clone)]
struct SetInsAtom {
    slot: PathSegment,
    slot_av: ConstAv,
    key: ImpactStateValue,
}

fn peel_set_ins(mut ops: &[ImpactVmOp]) -> (Vec<SetInsAtom>, &[ImpactVmOp]) {
    let mut atoms = Vec::new();
    while let [
        ImpactVmOp::Idx {
            cached: true,
            push_path: true,
            path,
        },
        ImpactVmOp::Push {
            storage: false,
            value: key @ ImpactStateValue::Cell { .. },
        },
        ImpactVmOp::Push {
            storage: false,
            value: ImpactStateValue::Null,
        },
        ImpactVmOp::Ins { cached: true, n: 2 },
        rest @ ..,
    ] = ops
    {
        if path.len() == 1
            && let Some(av) = ConstAv::from_segment(&path[0])
        {
            atoms.push(SetInsAtom {
                slot: path[0].clone(),
                slot_av: av,
                key: key.clone(),
            });
            ops = rest;
            continue;
        }
        break;
    }
    (atoms, ops)
}

fn group_atoms(atoms: Vec<SetInsAtom>) -> Vec<SetInsAtom> {
    // Stable bubble-left within disjoint slots so same-slot writes become contiguous.
    let mut acc: Vec<SetInsAtom> = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let mut insert_at = acc.len();
        let mut idx = acc.len();
        while idx > 0 {
            idx -= 1;
            if acc[idx].slot_av == atom.slot_av {
                insert_at = idx + 1;
                break;
            }
            if !disjoint_key(&atom.slot_av, &acc[idx].slot_av) {
                break;
            }
        }
        acc.insert(insert_at, atom);
    }
    acc
}

fn emit_batched(atoms: &[SetInsAtom]) -> Vec<ImpactVmOp> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < atoms.len() {
        let av = &atoms[i].slot_av;
        let slot = atoms[i].slot.clone();
        let mut j = i + 1;
        while j < atoms.len() && atoms[j].slot_av == *av {
            j += 1;
        }
        out.push(ImpactVmOp::Idx {
            cached: true,
            push_path: true,
            path: vec![slot],
        });
        for (k, atom) in atoms.iter().enumerate().take(j).skip(i) {
            out.push(ImpactVmOp::Push {
                storage: false,
                value: atom.key.clone(),
            });
            out.push(ImpactVmOp::Push {
                storage: false,
                value: ImpactStateValue::Null,
            });
            out.push(ImpactVmOp::Ins {
                cached: true,
                n: if k + 1 == j { 2 } else { 1 },
            });
        }
        i = j;
    }
    out
}

fn scan_ops(ops: Vec<ImpactVmOp>) -> Vec<ImpactVmOp> {
    for idx in 0..ops.len() {
        if ops[idx] == (ImpactVmOp::Swap { n: 0 }) {
            let (atoms, after) = peel_set_ins(&ops[idx + 1..]);
            if atoms.len() >= 2 && prefix_leaves_mboundary(&ops[..idx]) {
                let grouped = group_atoms(atoms);
                let batched = emit_batched(&grouped);
                if batched.len() < grouped.len() * 4 {
                    let mut out = ops[..=idx].to_vec();
                    out.extend(batched);
                    out.extend_from_slice(after);
                    return out;
                }
            }
        }
    }
    ops
}

/// Group & batch same-slot effects set-inserts inside straight-line `Ledger` transactions
/// (`--O3 --ledger-opt`).
pub fn ledger_effects_batch(circuit: &mut ProofCircuit) {
    for instr in &mut circuit.instructions {
        if let CircuitInstr::Ledger { ops, .. } = instr
            && ops.len() <= 10_000
            && no_jumps(ops)
        {
            let cur = std::mem::take(ops);
            *ops = scan_ops(cur);
        }
    }
}
