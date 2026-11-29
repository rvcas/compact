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

//! Sink `Ledger` transactions down past independent local instructions and isolated witnesses
//! (`Damp/Optimize/LedgerSink.lean`).

use std::collections::HashSet;

use super::super::ssa::{defined_vars, visit_instr_uses};
use super::frame::{ConstAv, is_isolated_witness, stmt_muses};
use crate::{CircuitInstr, CircuitVal, ImpactStateValue, ImpactVmOp, PathSegment, ProofCircuit};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AKind {
    State,
    Eff,
    Ctx,
    SlotKey(u8),
    Loc,
}

impl AKind {
    fn is_loc(self) -> bool {
        matches!(self, Self::Loc | Self::SlotKey(_))
    }
}

fn const_slot(seg: &PathSegment) -> Option<u8> {
    let k = ConstAv::from_segment(seg)?.to_u8()?;
    (k < 9).then_some(k)
}

fn const_slot_sv(sv: &ImpactStateValue) -> Option<u8> {
    let ImpactStateValue::Cell { alignment, values } = sv else {
        return None;
    };
    let k = ConstAv::from_cell(alignment, values)?.to_u8()?;
    (k < 9).then_some(k)
}

fn step_eff_op(op: &ImpactVmOp, stack: &mut Vec<AKind>) -> Option<Vec<u8>> {
    match op {
        ImpactVmOp::Swap { n } => {
            let idx = *n as usize + 1;
            if idx >= stack.len() {
                return None;
            }
            let top = stack.len() - 1;
            stack.swap(top, top - idx);
            Some(Vec::new())
        }
        ImpactVmOp::Dup { n } => {
            let idx = *n as usize;
            let k = *stack.get(stack.len().checked_sub(1 + idx)?)?;
            if k.is_loc() {
                stack.push(k);
                Some(Vec::new())
            } else {
                None
            }
        }
        ImpactVmOp::Pop => {
            if stack.pop()?.is_loc() {
                Some(Vec::new())
            } else {
                None
            }
        }
        ImpactVmOp::Push { value, .. } => {
            let tag = const_slot_sv(value).map_or(AKind::Loc, AKind::SlotKey);
            stack.push(tag);
            Some(Vec::new())
        }
        ImpactVmOp::Lt
        | ImpactVmOp::Eq
        | ImpactVmOp::Add
        | ImpactVmOp::Member
        | ImpactVmOp::Concat { .. } => {
            let b = stack.pop()?;
            let a = stack.pop()?;
            if a.is_loc() && b.is_loc() {
                stack.push(AKind::Loc);
                Some(Vec::new())
            } else {
                None
            }
        }
        ImpactVmOp::Type
        | ImpactVmOp::Size
        | ImpactVmOp::Neg
        | ImpactVmOp::Root
        | ImpactVmOp::Addi { .. }
        | ImpactVmOp::Subi { .. } => {
            if stack.pop()?.is_loc() {
                stack.push(AKind::Loc);
                Some(Vec::new())
            } else {
                None
            }
        }
        ImpactVmOp::Idx {
            push_path, path, ..
        } => {
            if *push_path && path.len() == 1 && stack.last() == Some(&AKind::Eff) {
                let k = const_slot(&path[0])?;
                stack.push(AKind::SlotKey(k));
                stack.push(AKind::Loc);
                Some(vec![k])
            } else if !*push_path
                && !path.is_empty()
                && !path.iter().any(|s| matches!(s, PathSegment::Stack))
            {
                if stack.pop()?.is_loc() {
                    stack.push(AKind::Loc);
                    Some(Vec::new())
                } else {
                    None
                }
            } else {
                None
            }
        }
        ImpactVmOp::Ins { n, .. } => {
            let curr = stack.pop()?;
            if !curr.is_loc() || *n == 0 {
                return None;
            }
            for _ in 0..(*n as usize - 1) {
                let k = stack.pop()?;
                let c = stack.pop()?;
                if !(k.is_loc() && c.is_loc()) {
                    return None;
                }
            }
            let key = stack.pop()?;
            let cont = stack.pop()?;
            match (key, cont) {
                (AKind::SlotKey(k), AKind::Eff) => {
                    stack.push(AKind::Eff);
                    Some(vec![k])
                }
                _ if key.is_loc() && cont.is_loc() => {
                    stack.push(AKind::Loc);
                    Some(Vec::new())
                }
                _ => None,
            }
        }
        ImpactVmOp::Ckpt => Some(Vec::new()),
        _ => None,
    }
}

/// Check whether `ops` touches ONLY the `effects` map (`Some(touched_slots_0_to_8)`).
pub fn effects_slots(ops: &[ImpactVmOp]) -> Option<Vec<u8>> {
    if ops.is_empty() || ops.len() > 256 {
        return None;
    }
    // Bottom-at-0, top-at-last: `[Ctx, Eff, State]`
    let mut stack = vec![AKind::Ctx, AKind::Eff, AKind::State];
    // Usually effects blocks start with `Swap { n: 0 }` bringing `Eff` to top and `State` under it!
    // Support both starting with `Swap 0` (`stack` becomes `[Ctx, State, Eff]`) and ending with `Swap 0`!
    let mut slots = Vec::new();
    let mut iter = ops.iter();
    if ops.first() == Some(&ImpactVmOp::Swap { n: 0 }) {
        stack.swap(1, 2);
        iter.next();
    } else {
        return None;
    }
    let body: Vec<&ImpactVmOp> = iter.collect();
    if body.last() != Some(&&ImpactVmOp::Swap { n: 0 }) {
        return None;
    }
    for op in &body[..body.len() - 1] {
        let mut s = step_eff_op(op, &mut stack)?;
        slots.append(&mut s);
    }
    if stack == [AKind::Ctx, AKind::State, AKind::Eff] {
        Some(slots)
    } else {
        None
    }
}

fn can_sink_past(ledger: &CircuitInstr, next: &CircuitInstr) -> bool {
    let CircuitInstr::Ledger { reads, ops, .. } = ledger else {
        return false;
    };
    let l_binds: HashSet<u32> = defined_vars(ledger).into_iter().map(|v| v.id).collect();
    let l_uses = stmt_muses(ledger);
    let mut n_uses = HashSet::new();
    visit_instr_uses(next, |v| {
        if let CircuitVal::Var(var) = v {
            n_uses.insert(var.id);
        }
    });
    let n_binds: HashSet<u32> = defined_vars(next).into_iter().map(|v| v.id).collect();

    if n_uses.iter().any(|id| l_binds.contains(id))
        || n_binds
            .iter()
            .any(|id| l_uses.contains(id) || l_binds.contains(id))
    {
        return false;
    }

    match next {
        CircuitInstr::Witness { target, .. } => {
            is_isolated_witness(target) || (reads.is_empty() && effects_slots(ops).is_some())
        }
        CircuitInstr::Ledger { .. } | CircuitInstr::Output { .. } => false,
        _ => true,
    }
}

/// Sink `Ledger` transactions past independent pure checks & isolated witnesses (`--O3 --ledger-opt`).
pub fn ledger_sink(circuit: &mut ProofCircuit) {
    let mut instrs = std::mem::take(&mut circuit.instructions);
    let mut changed = true;
    let mut passes = 0;
    while changed && passes < 8 {
        changed = false;
        passes += 1;
        let mut i = 0;
        while i + 1 < instrs.len() {
            if matches!(instrs[i], CircuitInstr::Ledger { .. })
                && can_sink_past(&instrs[i], &instrs[i + 1])
            {
                instrs.swap(i, i + 1);
                changed = true;
            }
            i += 1;
        }
    }
    circuit.instructions = instrs;
}
