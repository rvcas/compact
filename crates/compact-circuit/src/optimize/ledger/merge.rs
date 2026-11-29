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

//! Merge consecutive ledger statements into a single Impact VM transaction where the VM
//! cannot distinguish them (`Damp/Optimize/LedgerMerge.lean`).

use std::collections::HashSet;

use super::super::ssa::{DefMap, defined_vars};
use super::frame::{
    ConstAv, is_ctx_witness, is_isolated_witness, op_operand_vars, ops_all_vars, stmt_muses,
};
use crate::{
    AlignmentAtom, CircuitInstr, CircuitVal, ImpactStateValue, ImpactVmOp, LedgerRead, PathSegment,
    ProofCircuit,
};

pub const MAX_MERGE_OPS: usize = 1024;
const MAX_MERGE_BRANCHES: usize = 8;
const MERGE_WINDOW: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
enum MVal {
    Orig(usize),
    Key(ConstAv),
    Cell(Vec<AlignmentAtom>),
    Null,
    Dec,
    DMap(u8),
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct MTag {
    v: MVal,
    strong: Option<bool>,
    fc: bool,
    vis: Vec<ConstAv>,
}

impl MTag {
    fn fresh() -> Self {
        Self {
            v: MVal::Other,
            strong: Some(true),
            fc: true,
            vis: Vec::new(),
        }
    }
}

fn seg_mtag(seg: &PathSegment) -> MTag {
    let v = if let Some(av) = ConstAv::from_segment(seg) {
        MVal::Key(av)
    } else {
        match seg {
            PathSegment::Dynamic { alignment, .. } => MVal::Cell(alignment.clone()),
            PathSegment::Static(_) => MVal::Cell(vec![AlignmentAtom::Bytes(1)]),
            PathSegment::Stack => MVal::Other,
        }
    };
    MTag {
        v,
        strong: Some(false),
        fc: true,
        vis: Vec::new(),
    }
}

fn eff_key_ok(i: u8, v: &MVal) -> bool {
    match v {
        MVal::Key(kv) => (i <= 2 || i == 4 || i == 5) && kv.is_hash32(),
        MVal::Cell(al) => (i <= 2 || i == 4 || i == 5) && al == &[AlignmentAtom::Bytes(32)],
        _ => false,
    }
}

fn eff_val_ok(i: u8, v: &MVal) -> bool {
    match v {
        MVal::Null => i <= 3,
        MVal::Key(kv) => (i == 4 || i == 5) && kv.to_u64().is_some(),
        MVal::Cell(al) => (i == 4 || i == 5) && al == &[AlignmentAtom::Bytes(8)],
        _ => false,
    }
}

fn idxv(curr: &MVal, key: &MVal) -> MVal {
    match (curr, key) {
        (MVal::Dec, MVal::Key(kv)) => kv.to_u8().map_or(MVal::Other, MVal::DMap),
        _ => MVal::Other,
    }
}

fn insv(cont: &MVal, key: &MVal, curr: &MVal) -> MVal {
    match (cont, key, curr) {
        (MVal::DMap(i), k, v) => {
            if eff_key_ok(*i, k) && eff_val_ok(*i, v) {
                MVal::DMap(*i)
            } else {
                MVal::Other
            }
        }
        (MVal::Dec, MVal::Key(kv), MVal::DMap(i)) if kv.to_u8() == Some(*i) => MVal::Dec,
        _ => MVal::Other,
    }
}

fn sand(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

fn mhit(cont: &MTag, key: &MTag) -> bool {
    cont.fc
        || match &key.v {
            MVal::Key(kv) => cont.vis.contains(kv),
            _ => false,
        }
}

fn midx(
    check: bool,
    cached: bool,
    push: bool,
    ks: &[MTag],
    mut curr: MTag,
    mut stack: Vec<MTag>,
) -> Option<Vec<MTag>> {
    for k in ks {
        if check && cached && !mhit(&curr, k) {
            return None;
        }
        let next = MTag {
            v: idxv(&curr.v, &k.v),
            strong: curr.strong,
            fc: curr.fc,
            vis: Vec::new(),
        };
        if push {
            let mut pushed_curr = curr;
            if let MVal::Key(kv) = &k.v {
                pushed_curr.vis.push(kv.clone());
            }
            stack.push(pushed_curr);
            stack.push(MTag {
                v: k.v.clone(),
                strong: k.strong,
                fc: true,
                vis: Vec::new(),
            });
        }
        curr = next;
    }
    stack.push(curr);
    Some(stack)
}

fn mins(
    check: bool,
    cached: bool,
    n: usize,
    mut curr: MTag,
    stack: &mut Vec<MTag>,
) -> Option<MTag> {
    for _ in 0..n {
        let (Some(key), Some(cont)) = (stack.pop(), stack.pop()) else {
            return None;
        };
        if check && cached && !mhit(&cont, &key) {
            return None;
        }
        curr = MTag {
            v: insv(&cont.v, &key.v, &curr.v),
            strong: sand(curr.strong, cont.strong),
            fc: curr.fc && cont.fc,
            vis: Vec::new(),
        };
    }
    Some(curr)
}

fn mpop_push(n: usize, stack: &mut Vec<MTag>) -> bool {
    if stack.len() < n {
        return false;
    }
    let new_len = stack.len() - n;
    stack.truncate(new_len);
    stack.push(MTag::fresh());
    true
}

fn mstep(check: bool, op: &ImpactVmOp, stack: &mut Vec<MTag>) -> bool {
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
            stack.swap(top, top - idx);
            true
        }
        ImpactVmOp::Idx {
            cached,
            push_path,
            path,
        } => {
            if path.iter().any(|s| matches!(s, PathSegment::Stack)) {
                if stack.len() < 2 {
                    return false;
                }
                let curr = stack.pop().unwrap();
                let sk = stack.pop().unwrap();
                let mut ks: Vec<MTag> = path[..path.len() - 1].iter().map(seg_mtag).collect();
                ks.push(sk);
                let Some(next) = midx(check, true, false, &ks, curr, std::mem::take(stack)) else {
                    return false;
                };
                *stack = next;
                return true;
            }
            let Some(curr) = stack.pop() else {
                return false;
            };
            let ks: Vec<MTag> = path.iter().map(seg_mtag).collect();
            let Some(next) = midx(check, *cached, *push_path, &ks, curr, std::mem::take(stack))
            else {
                return false;
            };
            *stack = next;
            true
        }
        ImpactVmOp::Ins { cached, n } => {
            let Some(curr) = stack.pop() else {
                return false;
            };
            let Some(mut res) = mins(check, *cached, *n as usize, curr, stack) else {
                return false;
            };
            res.vis.clear();
            stack.push(res);
            true
        }
        ImpactVmOp::Rem { cached } => {
            let (Some(key), Some(mut cont)) = (stack.pop(), stack.pop()) else {
                return false;
            };
            if check && *cached && !mhit(&cont, &key) {
                return false;
            }
            cont.v = MVal::Other;
            stack.push(cont);
            true
        }
        ImpactVmOp::Push { storage, value } => {
            let v = match value {
                ImpactStateValue::Null => MVal::Null,
                ImpactStateValue::Cell { alignment, values } => {
                    ConstAv::from_cell(alignment, values)
                        .map_or_else(|| MVal::Cell(alignment.clone()), MVal::Key)
                }
                _ => MVal::Other,
            };
            stack.push(MTag {
                v,
                strong: Some(*storage),
                fc: true,
                vis: Vec::new(),
            });
            true
        }
        ImpactVmOp::Popeq { .. } | ImpactVmOp::Pop | ImpactVmOp::Log => stack.pop().is_some(),
        ImpactVmOp::Add => {
            if stack.len() < 2 {
                return false;
            }
            let new_len = stack.len() - 2;
            stack.truncate(new_len);
            stack.push(MTag {
                v: MVal::Cell(vec![AlignmentAtom::Bytes(8)]),
                strong: Some(true),
                fc: true,
                vis: Vec::new(),
            });
            true
        }
        ImpactVmOp::Lt | ImpactVmOp::Eq | ImpactVmOp::Member | ImpactVmOp::Concat { .. } => {
            mpop_push(2, stack)
        }
        ImpactVmOp::Type
        | ImpactVmOp::Size
        | ImpactVmOp::Neg
        | ImpactVmOp::Root
        | ImpactVmOp::Addi { .. }
        | ImpactVmOp::Subi { .. } => mpop_push(1, stack),
        ImpactVmOp::Ckpt => true,
        ImpactVmOp::Branch { .. } | ImpactVmOp::Jmp { .. } => false,
    }
}

/// `[context, effects, state]` (bottom-at-0, top-at-last).
fn minit() -> Vec<MTag> {
    vec![
        MTag {
            v: MVal::Orig(0),
            strong: Some(false),
            fc: true,
            vis: Vec::new(),
        },
        MTag {
            v: MVal::Dec,
            strong: Some(false),
            fc: true,
            vis: Vec::new(),
        },
        MTag {
            v: MVal::Orig(2),
            strong: Some(true),
            fc: false,
            vis: Vec::new(),
        },
    ]
}

fn mboundary(stack: &[MTag]) -> bool {
    matches!(
        stack,
        [ctx, eff, st]
            if st.strong == Some(true)
                && eff.v == MVal::Dec
                && eff.strong == Some(false)
                && eff.fc
                && ctx.v == MVal::Orig(0)
                && ctx.strong == Some(false)
                && ctx.fc
    )
}

fn mcheck(
    check: bool,
    check_boundary: bool,
    ops: &[ImpactVmOp],
    mut stack: Vec<MTag>,
    fuel: usize,
) -> bool {
    if fuel == 0 {
        return false;
    }
    if ops.is_empty() {
        return !check_boundary || mboundary(&stack);
    }
    match &ops[0] {
        ImpactVmOp::Branch { skip } => {
            if stack.pop().is_none() {
                return false;
            }
            let rest = &ops[1..];
            let s = *skip as usize;
            s <= rest.len()
                && mcheck(check, check_boundary, rest, stack.clone(), fuel - 1)
                && mcheck(check, check_boundary, &rest[s..], stack, fuel - 1)
        }
        ImpactVmOp::Jmp { skip } => {
            let rest = &ops[1..];
            let s = *skip as usize;
            s <= rest.len() && mcheck(check, check_boundary, &rest[s..], stack, fuel - 1)
        }
        op => {
            if !mstep(check, op, &mut stack) {
                return false;
            }
            mcheck(check, check_boundary, &ops[1..], stack, fuel - 1)
        }
    }
}

pub fn prefix_leaves_mboundary(ops: &[ImpactVmOp]) -> bool {
    ops.len() <= MAX_MERGE_OPS
        && ops
            .iter()
            .filter(|op| matches!(op, ImpactVmOp::Branch { .. }))
            .count()
            <= MAX_MERGE_BRANCHES
        && mcheck(false, true, ops, minit(), ops.len() + 1)
}

pub fn mergeable(ops1: &[ImpactVmOp], ops2: &[ImpactVmOp]) -> bool {
    let total_branches = ops1
        .iter()
        .chain(ops2.iter())
        .filter(|op| matches!(op, ImpactVmOp::Branch { .. }))
        .count();
    ops1.len() + ops2.len() <= MAX_MERGE_OPS
        && total_branches <= MAX_MERGE_BRANCHES
        && mcheck(false, true, ops1, minit(), ops1.len() + 1)
        && mcheck(true, false, ops2, minit(), ops2.len() + 1)
}

/// Whether `s` (a `Ledger` statement) can move above statement `x`.
pub fn lcommutes(ctx_only: bool, s: &CircuitInstr, x: &CircuitInstr) -> bool {
    if let CircuitInstr::Witness { target, .. } = x
        && !(is_isolated_witness(target) || (ctx_only && !is_ctx_witness(target)))
    {
        return false;
    }
    if matches!(x, CircuitInstr::Output { .. }) {
        return false;
    }
    let s_uses = stmt_muses(s);
    let s_binds: HashSet<u32> = defined_vars(s).into_iter().map(|v| v.id).collect();
    let x_uses = stmt_muses(x);
    let x_binds: HashSet<u32> = defined_vars(x).into_iter().map(|v| v.id).collect();

    !s_uses.iter().any(|id| x_binds.contains(id))
        && !s_binds
            .iter()
            .any(|id| x_uses.contains(id) || x_binds.contains(id))
}

fn reads_ids(reads: &[LedgerRead]) -> HashSet<u32> {
    let mut s = HashSet::new();
    for r in reads {
        s.insert(r.var.id);
        for ev in &r.encoded_vars {
            s.insert(ev.id);
        }
    }
    s
}

pub fn try_merge_into(
    g1: &CircuitVal,
    rs1: &[LedgerRead],
    ops1: &[ImpactVmOp],
    second: &CircuitInstr,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> Option<CircuitInstr> {
    let CircuitInstr::Ledger {
        guard: g2,
        reads: rs2,
        ops: ops2,
    } = second
    else {
        return None;
    };
    if defs.resolve_val(circuit, g1) != defs.resolve_val(circuit, g2)
        || ops1.is_empty()
        || ops2.is_empty()
    {
        return None;
    }
    let r1_ids = reads_ids(rs1);
    let r2_ids = reads_ids(rs2);
    if let CircuitVal::Var(gv) = g1
        && (r1_ids.contains(&gv.id) || r2_ids.contains(&gv.id))
    {
        return None;
    }
    if r1_ids.iter().any(|id| r2_ids.contains(id)) {
        return None;
    }
    let o1_vars = ops_all_vars(ops1);
    let o2_vars = ops_all_vars(ops2);
    if o2_vars.iter().any(|id| r1_ids.contains(id)) || o1_vars.iter().any(|id| r2_ids.contains(id))
    {
        return None;
    }
    // Check non-popeq operands of ops1/ops2 don't collide with rs1/rs2.
    let mut op1_operands = HashSet::new();
    for op in ops1 {
        op_operand_vars(op, &mut op1_operands);
    }
    if op1_operands
        .iter()
        .any(|id| r1_ids.contains(id) || r2_ids.contains(id))
    {
        return None;
    }
    if !mergeable(ops1, ops2) {
        return None;
    }
    let mut combined_reads = rs1.to_vec();
    combined_reads.extend_from_slice(rs2);
    let mut combined_ops = ops1.to_vec();
    combined_ops.extend_from_slice(ops2);
    Some(CircuitInstr::Ledger {
        guard: g1.clone(),
        reads: combined_reads,
        ops: combined_ops,
    })
}

/// Merge consecutive compatible `Ledger` statements into combined Impact VM transactions (`--ledger-opt`).
pub fn ledger_merge(circuit: &mut ProofCircuit) {
    for _ in 0..8 {
        if !merge_pass_once(circuit) {
            break;
        }
    }
}

fn merge_pass_once(circuit: &mut ProofCircuit) -> bool {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut instrs = std::mem::take(&mut circuit.instructions);
    let mut changed = false;
    let mut i = 0usize;

    while i < instrs.len() {
        if let CircuitInstr::Ledger {
            guard: g1,
            reads: rs1,
            ops: ops1,
        } = &instrs[i]
        {
            // Look ahead up to MERGE_WINDOW for the next `Ledger` instruction.
            let limit = (i + 1 + MERGE_WINDOW).min(instrs.len());
            if let Some(j) =
                ((i + 1)..limit).find(|&k| matches!(instrs[k], CircuitInstr::Ledger { .. }))
            {
                let gap = &instrs[(i + 1)..j];
                if gap.iter().all(|x| lcommutes(false, &instrs[j], x))
                    && let Some(merged) =
                        try_merge_into(g1, rs1, ops1, &instrs[j], &snapshot, &defs)
                {
                    instrs[i] = merged;
                    instrs.remove(j);
                    changed = true;
                    continue; // greedily try merging the next ledger statement into `instrs[i]`
                }
            }
        }
        i += 1;
    }

    circuit.instructions = instrs;
    changed
}
