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

//! Intra-statement dead-store hoisting & counter constant-folding inside single `Ledger` blocks
//! (`Damp/Optimize/LedgerIntraDeadStore.lean`).

use super::super::field::{U256, circuit_val_to_fr};
use super::batch_path::{is_simple_child_body, no_jumps, rule_c_tail_safe};
use super::frame::ConstAv;
use super::peephole::disjoint_key;
use crate::{
    AlignmentAtom, CircuitInstr, CircuitVal, ImpactStateValue, ImpactVmOp, PathSegment,
    ProofCircuit,
};

fn const_u64(sv: &ImpactStateValue) -> Option<u64> {
    let ImpactStateValue::Cell { alignment, values } = sv else {
        return None;
    };
    ConstAv::from_cell(alignment, values)?.to_u64()
}

fn const_imm_u16(val: &CircuitVal) -> Option<u64> {
    let f = circuit_val_to_fr(val)?;
    let u = U256::from_fr(f).to_u128()?;
    if u < (1u128 << 32) {
        Some(u as u64)
    } else {
        None
    }
}

fn find_overwrite(
    kv: &ConstAv,
    is_hash1: bool,
    ops: &[ImpactVmOp],
) -> Option<(ImpactStateValue, Vec<ImpactVmOp>)> {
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
                value: v2,
            },
            ImpactVmOp::Ins {
                cached: false,
                n: 1,
            },
            tail @ ..,
        ] => {
            let kv2 = ConstAv::from_cell(k_al, k_vals)?;
            if kv2 == *kv {
                if let ImpactStateValue::Cell {
                    alignment: v_al,
                    values: v_vals,
                } = v2
                {
                    let vv2 = ConstAv::from_cell(v_al, v_vals)?;
                    if (vv2.is_hash32() == is_hash1) && rule_c_tail_safe(tail) {
                        return Some((v2.clone(), tail.to_vec()));
                    }
                }
                None
            } else if disjoint_key(kv, &kv2) {
                let (vf, mut tail_out) = find_overwrite(kv, is_hash1, tail)?;
                let mut res = vec![ops[0].clone(), ops[1].clone(), ops[2].clone()];
                res.append(&mut tail_out);
                Some((vf, res))
            } else {
                None
            }
        }
        [
            ImpactVmOp::Idx {
                cached: false,
                push_path: true,
                path,
            },
            op1,
            ImpactVmOp::Ins { cached: true, n: 1 },
            tail @ ..,
        ] if path.len() == 1 && is_simple_child_body(std::slice::from_ref(op1)) => {
            let kv_prime = ConstAv::from_segment(&path[0])?;
            if disjoint_key(kv, &kv_prime) {
                let (vf, mut tail_out) = find_overwrite(kv, is_hash1, tail)?;
                let mut res = vec![ops[0].clone(), op1.clone(), ops[2].clone()];
                res.append(&mut tail_out);
                Some((vf, res))
            } else {
                None
            }
        }
        [
            ImpactVmOp::Idx {
                cached: false,
                push_path: true,
                path,
            },
            op1,
            op2,
            op3,
            ImpactVmOp::Ins { cached: true, n: 1 },
            tail @ ..,
        ] if path.len() == 1 && is_simple_child_body(&[op1.clone(), op2.clone(), op3.clone()]) => {
            let kv_prime = ConstAv::from_segment(&path[0])?;
            if disjoint_key(kv, &kv_prime) {
                let (vf, mut tail_out) = find_overwrite(kv, is_hash1, tail)?;
                let mut res = vec![
                    ops[0].clone(),
                    op1.clone(),
                    op2.clone(),
                    op3.clone(),
                    ops[4].clone(),
                ];
                res.append(&mut tail_out);
                Some((vf, res))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn find_counter_fold(
    kv: &ConstAv,
    c: u64,
    ops: &[ImpactVmOp],
) -> Option<(ImpactStateValue, Vec<ImpactVmOp>)> {
    match ops {
        [
            ImpactVmOp::Idx {
                cached: false,
                push_path: true,
                path,
            },
            step @ (ImpactVmOp::Addi { .. } | ImpactVmOp::Subi { .. }),
            ImpactVmOp::Ins { n: 1, .. },
            tail @ ..,
        ] if path.len() == 1 => {
            if ConstAv::from_segment(&path[0]).as_ref() != Some(kv) {
                return None;
            }
            if !rule_c_tail_safe(tail) {
                return None;
            }
            let new_val = match step {
                ImpactVmOp::Addi { immediate } => c.checked_add(const_imm_u16(immediate)?)?,
                ImpactVmOp::Subi { immediate } => c.checked_sub(const_imm_u16(immediate)?)?,
                _ => return None,
            };
            let cell = ImpactStateValue::Cell {
                alignment: vec![AlignmentAtom::Bytes(8)],
                values: vec![CircuitVal::Imm(new_val as i128)],
            };
            Some((cell, tail.to_vec()))
        }
        _ => None,
    }
}

fn rewrite_ops(ops: Vec<ImpactVmOp>) -> Vec<ImpactVmOp> {
    let mut out = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        if let Some(
            [
                op0 @ ImpactVmOp::Push {
                    storage: false,
                    value:
                        ImpactStateValue::Cell {
                            alignment: k_al,
                            values: k_vals,
                        },
                },
                ImpactVmOp::Push {
                    storage: true,
                    value: v1,
                },
                op2 @ ImpactVmOp::Ins {
                    cached: false,
                    n: 1,
                },
            ],
        ) = ops.get(i..i + 3)
            && let Some(kv) = ConstAv::from_cell(k_al, k_vals)
        {
            if let ImpactStateValue::Cell {
                alignment: v_al,
                values: v_vals,
            } = v1
                && let Some(vv1) = ConstAv::from_cell(v_al, v_vals)
                && let Some((v2, tail)) = find_overwrite(&kv, vv1.is_hash32(), &ops[i + 3..])
            {
                out.push(op0.clone());
                out.push(ImpactVmOp::Push {
                    storage: true,
                    value: v2,
                });
                out.push(op2.clone());
                out.extend(rewrite_ops(tail));
                return out;
            }
            if let Some(c) = const_u64(v1)
                && let Some((v_folded, tail)) = find_counter_fold(&kv, c, &ops[i + 3..])
            {
                out.push(op0.clone());
                out.push(ImpactVmOp::Push {
                    storage: true,
                    value: v_folded,
                });
                out.push(op2.clone());
                out.extend(rewrite_ops(tail));
                return out;
            }
        }
        out.push(ops[i].clone());
        i += 1;
    }
    out
}

/// Eliminate overwritten top-level writes & fold constant counter writes inside `Ledger` blocks
/// (`--O3 --ledger-opt`).
pub fn ledger_intra_dead_store(circuit: &mut ProofCircuit) {
    for instr in &mut circuit.instructions {
        if let CircuitInstr::Ledger { ops, .. } = instr
            && ops.len() <= 10_000
            && no_jumps(ops)
        {
            let mut cur = std::mem::take(ops);
            cur = rewrite_ops(cur);
            *ops = cur;
        }
    }
    let _ = PathSegment::Stack;
}
