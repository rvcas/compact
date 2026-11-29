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

//! Stack frame / non-interference analysis for Impact VM ledger programs and witness barriers
//! (`Damp/Optimize/LedgerFrame.lean`).

use std::collections::HashSet;

use super::super::field::{U256, circuit_val_to_fr};
use super::super::ssa::{visit_instr_uses, visit_state_value_vals};
use crate::{
    AlignmentAtom, CircuitInstr, CircuitVal, ImpactStateValue, ImpactVmOp, PathSegment,
    WitnessTarget,
};

/// Constant Midnight `AlignedValue` (`AV`) parsed from `(alignment, values)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstAv {
    pub align: Vec<AlignmentAtom>,
    pub atoms: Vec<Vec<u8>>,
}

impl ConstAv {
    /// Parse a constant aligned value from `(align, vals)`. Returns `None` if any value is
    /// non-constant, alignment contains `Compress`, arity mismatches, or a chunk overflows its byte width.
    pub fn from_cell(align: &[AlignmentAtom], vals: &[CircuitVal]) -> Option<Self> {
        let mut cursor = 0usize;
        let mut atoms = Vec::with_capacity(align.len());
        for atom in align {
            match atom {
                AlignmentAtom::Compress => return None,
                AlignmentAtom::Field => {
                    let f = circuit_val_to_fr(vals.get(cursor)?)?;
                    atoms.push(U256::from_fr(f).to_le_bytes().to_vec());
                    cursor += 1;
                }
                AlignmentAtom::Bytes(n) => {
                    let n = *n as usize;
                    let stray = n % 31;
                    let chunks = n / 31;
                    let expected = chunks + usize::from(stray != 0);
                    if vals.len() < cursor + expected {
                        return None;
                    }
                    let mut off = cursor;
                    let mut stray_bytes = Vec::new();
                    if stray > 0 {
                        let f = circuit_val_to_fr(&vals[off])?;
                        let u = U256::from_fr(f);
                        if u.bit_len() > (8 * stray) as u32 {
                            return None;
                        }
                        stray_bytes.extend_from_slice(&u.to_le_bytes()[..stray]);
                        off += 1;
                    }
                    let mut bytes = Vec::with_capacity(n);
                    let full = &vals[off..off + chunks];
                    let mut full_chunks = Vec::with_capacity(chunks);
                    for v in full {
                        let u = U256::from_fr(circuit_val_to_fr(v)?);
                        if u.bit_len() > 248 {
                            return None;
                        }
                        full_chunks.push(u.to_le_bytes()[..31].to_vec());
                    }
                    for fc in full_chunks.into_iter().rev() {
                        bytes.extend_from_slice(&fc);
                    }
                    bytes.extend_from_slice(&stray_bytes);
                    atoms.push(bytes);
                    cursor += expected;
                }
            }
        }
        if cursor != vals.len() {
            return None;
        }
        Some(Self {
            align: align.to_vec(),
            atoms,
        })
    }

    pub fn from_segment(seg: &PathSegment) -> Option<Self> {
        match seg {
            PathSegment::Static(idx) => {
                if *idx <= u8::MAX as u32 {
                    Some(Self {
                        align: vec![AlignmentAtom::Bytes(1)],
                        atoms: vec![vec![*idx as u8]],
                    })
                } else {
                    None
                }
            }
            PathSegment::Dynamic { alignment, values } => Self::from_cell(alignment, values),
            PathSegment::Stack => None,
        }
    }

    pub fn to_u8(&self) -> Option<u8> {
        if self.align == [AlignmentAtom::Bytes(1)]
            && self.atoms.len() == 1
            && self.atoms[0].len() == 1
        {
            Some(self.atoms[0][0])
        } else {
            None
        }
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.align == [AlignmentAtom::Bytes(8)]
            && self.atoms.len() == 1
            && self.atoms[0].len() == 8
        {
            Some(u64::from_le_bytes(self.atoms[0][..8].try_into().unwrap()))
        } else {
            None
        }
    }

    pub fn is_hash32(&self) -> bool {
        self.atoms.len() == 1 && self.atoms[0].len() == 32
    }
}

/// Convert a `PathSegment` (`Static` or `Dynamic`) into `(alignment, values)` if literal.
pub fn segment_to_cell(seg: &PathSegment) -> Option<(Vec<AlignmentAtom>, Vec<CircuitVal>)> {
    match seg {
        PathSegment::Static(idx) => Some((
            vec![AlignmentAtom::Bytes(1)],
            vec![CircuitVal::Imm(*idx as i128)],
        )),
        PathSegment::Dynamic { alignment, values } => Some((alignment.clone(), values.clone())),
        PathSegment::Stack => None,
    }
}

/// Normalize a `PathSegment::Static(idx)` to canonical `(alignment, values)`.
pub fn path_same(a: &[PathSegment], b: &[PathSegment]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter().zip(b.iter()).all(|(x, y)| match (x, y) {
        (PathSegment::Stack, PathSegment::Stack) => true,
        _ => segment_to_cell(x) == segment_to_cell(y) && segment_to_cell(x).is_some(),
    })
}

/// Longest constant prefix of `path` up to `max_len` segments.
pub fn const_prefix(max_len: usize, path: &[PathSegment]) -> Vec<ConstAv> {
    let mut out = Vec::new();
    for seg in path.iter().take(max_len) {
        match ConstAv::from_segment(seg) {
            Some(av) => out.push(av),
            None => break,
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FTag {
    Pre(usize),
    Key(ConstAv),
    Other,
}

fn seg_tag(seg: &PathSegment) -> FTag {
    ConstAv::from_segment(seg).map_or(FTag::Other, FTag::Key)
}

fn fwalk(pi: &[ConstAv], curr: &FTag, k: &FTag) -> FTag {
    match (curr, k) {
        (FTag::Pre(d), FTag::Key(kv)) if *d + 1 < pi.len() && &pi[*d] == kv => FTag::Pre(d + 1),
        _ => FTag::Other,
    }
}

fn fidx(
    pi: &[ConstAv],
    push: bool,
    ks: &[FTag],
    mut curr: FTag,
    mut stack: Vec<FTag>,
) -> Vec<FTag> {
    for k in ks {
        let next = fwalk(pi, &curr, k);
        if push {
            stack.push(curr);
            stack.push(k.clone());
        }
        curr = next;
    }
    stack.push(curr);
    stack
}

fn fput(pi: &[ConstAv], cont: &FTag, key: &FTag, curr: &FTag) -> Option<FTag> {
    match cont {
        FTag::Pre(d) => match (key, pi.get(*d)) {
            (FTag::Key(kv), Some(j)) => {
                if kv == j {
                    if *curr == FTag::Pre(d + 1) && d + 1 < pi.len() {
                        Some(FTag::Pre(*d))
                    } else {
                        None
                    }
                } else if kv.atoms != j.atoms {
                    Some(FTag::Pre(*d))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => Some(FTag::Other),
    }
}

fn frem(pi: &[ConstAv], cont: &FTag, key: &FTag) -> Option<FTag> {
    match cont {
        FTag::Pre(d) => match (key, pi.get(*d)) {
            (FTag::Key(kv), Some(j)) if kv.atoms != j.atoms => Some(FTag::Pre(*d)),
            _ => None,
        },
        _ => Some(FTag::Other),
    }
}

fn fpop_push(n: usize, stack: &mut Vec<FTag>) -> bool {
    if stack.len() < n {
        return false;
    }
    let new_len = stack.len() - n;
    stack.truncate(new_len);
    stack.push(FTag::Other);
    true
}

fn fstep(pi: &[ConstAv], op: &ImpactVmOp, stack: &mut Vec<FTag>) -> bool {
    match op {
        ImpactVmOp::Dup { n } => {
            let idx = *n as usize;
            if idx >= stack.len() {
                return false;
            }
            let item = stack[stack.len() - 1 - idx].clone();
            stack.push(item);
            true
        }
        ImpactVmOp::Swap { n } => {
            let idx = *n as usize + 1;
            if idx >= stack.len() {
                return false;
            }
            let top = stack.len() - 1;
            let oth = top - idx;
            stack.swap(top, oth);
            true
        }
        ImpactVmOp::Idx {
            push_path, path, ..
        } => {
            if path.iter().any(|s| matches!(s, PathSegment::Stack)) {
                if stack.len() < 2 {
                    return false;
                }
                let curr = stack.pop().unwrap();
                let sk = stack.pop().unwrap();
                let mut ks: Vec<FTag> = path[..path.len() - 1].iter().map(seg_tag).collect();
                ks.push(sk);
                *stack = fidx(pi, false, &ks, curr, std::mem::take(stack));
                return true;
            }
            let Some(curr) = stack.pop() else {
                return false;
            };
            let ks: Vec<FTag> = path.iter().map(seg_tag).collect();
            *stack = fidx(pi, *push_path, &ks, curr, std::mem::take(stack));
            true
        }
        ImpactVmOp::Ins { n, .. } => {
            let Some(mut curr) = stack.pop() else {
                return false;
            };
            for _ in 0..(*n as usize) {
                let (Some(key), Some(cont)) = (stack.pop(), stack.pop()) else {
                    return false;
                };
                let Some(c) = fput(pi, &cont, &key, &curr) else {
                    return false;
                };
                curr = c;
            }
            stack.push(curr);
            true
        }
        ImpactVmOp::Rem { .. } => {
            let (Some(key), Some(cont)) = (stack.pop(), stack.pop()) else {
                return false;
            };
            let Some(c) = frem(pi, &cont, &key) else {
                return false;
            };
            stack.push(c);
            true
        }
        ImpactVmOp::Push { value, .. } => {
            let tag = match value {
                ImpactStateValue::Cell { alignment, values } => {
                    ConstAv::from_cell(alignment, values).map_or(FTag::Other, FTag::Key)
                }
                _ => FTag::Other,
            };
            stack.push(tag);
            true
        }
        ImpactVmOp::Popeq { .. } | ImpactVmOp::Pop | ImpactVmOp::Log => stack.pop().is_some(),
        ImpactVmOp::Lt
        | ImpactVmOp::Eq
        | ImpactVmOp::Add
        | ImpactVmOp::Member
        | ImpactVmOp::Concat { .. } => fpop_push(2, stack),
        ImpactVmOp::Type
        | ImpactVmOp::Size
        | ImpactVmOp::Neg
        | ImpactVmOp::Root
        | ImpactVmOp::Addi { .. }
        | ImpactVmOp::Subi { .. } => fpop_push(1, stack),
        ImpactVmOp::Ckpt => true,
        ImpactVmOp::Branch { .. } | ImpactVmOp::Jmp { .. } => false,
    }
}

fn fcheck(pi: &[ConstAv], ops: &[ImpactVmOp], mut stack: Vec<FTag>, fuel: usize) -> bool {
    if fuel == 0 {
        return false;
    }
    if ops.is_empty() {
        return stack.last() == Some(&FTag::Pre(0));
    }
    match &ops[0] {
        ImpactVmOp::Branch { skip } => {
            if stack.pop().is_none() {
                return false;
            }
            let rest = &ops[1..];
            let s = (*skip as usize).min(rest.len());
            fcheck(pi, rest, stack.clone(), fuel - 1) && fcheck(pi, &rest[s..], stack, fuel - 1)
        }
        ImpactVmOp::Jmp { skip } => {
            let rest = &ops[1..];
            let s = (*skip as usize).min(rest.len());
            fcheck(pi, &rest[s..], stack, fuel - 1)
        }
        op => {
            if !fstep(pi, op, &mut stack) {
                return false;
            }
            fcheck(pi, &ops[1..], stack, fuel - 1)
        }
    }
}

/// Decide whether `ops` leaves contract state path `pi` unmodified (`Damp/Optimize/LedgerFrame.lean`).
/// Note our stack stores bottom-at-0, top-at-last (`[context, effects, state]`).
pub fn frame_keeps(pi: &[ConstAv], ops: &[ImpactVmOp]) -> bool {
    if pi.is_empty() || ops.len() > 64 {
        return false;
    }
    let branches = ops
        .iter()
        .filter(|op| matches!(op, ImpactVmOp::Branch { .. }))
        .count();
    if branches > 6 {
        return false;
    }
    fcheck(
        pi,
        ops,
        vec![FTag::Other, FTag::Other, FTag::Pre(0)],
        ops.len() + 1,
    )
}

/// `createZswapOutput`: modifies call-context slot 1, reads only call context.
pub fn is_ctx_witness(target: &WitnessTarget) -> bool {
    matches!(
        target,
        WitnessTarget::Native(compact_hir::NativeWitnessKind::CreateZswapOutput)
    )
}

/// `ownPublicKey`, `createZswapInput`, and cross-contract calls: isolated from ledger/context state.
pub fn is_isolated_witness(target: &WitnessTarget) -> bool {
    matches!(
        target,
        WitnessTarget::Native(
            compact_hir::NativeWitnessKind::OwnPublicKey
                | compact_hir::NativeWitnessKind::CreateZswapInput
        ) | WitnessTarget::ContractCall { .. }
    )
}

/// User witness: may inspect contract state and call context.
pub fn is_state_witness(target: &WitnessTarget) -> bool {
    matches!(target, WitnessTarget::User(_))
}

/// All variables read by `op` (excluding `Popeq.results`).
pub fn op_operand_vars(op: &ImpactVmOp, out: &mut HashSet<u32>) {
    match op {
        ImpactVmOp::Idx { path, .. } => {
            for seg in path {
                if let PathSegment::Dynamic { values, .. } = seg {
                    for v in values {
                        if let CircuitVal::Var(var) = v {
                            out.insert(var.id);
                        }
                    }
                }
            }
        }
        ImpactVmOp::Push { value, .. } => {
            visit_state_value_vals(value, &mut |v| {
                if let CircuitVal::Var(var) = v {
                    out.insert(var.id);
                }
            });
        }
        ImpactVmOp::Addi { immediate } | ImpactVmOp::Subi { immediate } => {
            if let CircuitVal::Var(var) = immediate {
                out.insert(var.id);
            }
        }
        _ => {}
    }
}

/// All variables read OR written inside `ops` (including `Popeq.results`).
pub fn ops_all_vars(ops: &[ImpactVmOp]) -> HashSet<u32> {
    let mut out = HashSet::new();
    for op in ops {
        op_operand_vars(op, &mut out);
        if let ImpactVmOp::Popeq { results, .. } = op {
            for r in results {
                if let CircuitVal::Var(var) = r {
                    out.insert(var.id);
                }
            }
        }
    }
    out
}

/// Variables read by an instruction `CircuitInstr` (`uses` including `Ledger` operand vars & `Popeq.results`).
pub fn stmt_muses(instr: &CircuitInstr) -> HashSet<u32> {
    let mut out = HashSet::new();
    visit_instr_uses(instr, |v| {
        if let CircuitVal::Var(var) = v {
            out.insert(var.id);
        }
    });
    if let CircuitInstr::Ledger { ops, .. } = instr {
        out.extend(ops_all_vars(ops));
    }
    out
}
