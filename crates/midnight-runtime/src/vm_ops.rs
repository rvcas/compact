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

//! Direct Impact VM `GatherOp` materialization and `Popeq` ledger-read decoding.

use compact_ir::{
    AlignmentAtom, FIELD_BYTES, ImpactStateValue, ImpactVmOp, LedgerRead, PathSegment, Val,
};
use midnight_base_crypto::fab::{AlignedValue, Alignment, Value, ValueAtom};
use midnight_core::crypto;
use midnight_core::vm::{GatherOp, MemStateValue};
use midnight_onchain_runtime::ops::{Key, Op, expect_checked, expect_checked_state_value};
use midnight_onchain_runtime::state::StateValue;
use midnight_storage::arena::Sp;
use midnight_storage::storage::HashMap as LedgerHashMap;
use midnight_transient_crypto::merkle_tree::MerkleTree;

use crate::RuntimeError;
use crate::codec::ir_atom_to_fab_segment;
use crate::field::trim_trailing_zeros;
use crate::wire::{WireVal, compress_opaque_bytes, eval_val, pack_alignment_atoms};

/// Build an [`AlignedValue`] directly from MIR alignment + wire values.
fn build_aligned_from_mir(
    alignment: &[AlignmentAtom],
    values: &[Val],
    wires: &[Option<WireVal>],
) -> Result<AlignedValue, RuntimeError> {
    let raw_atoms = pack_alignment_atoms(alignment, values, wires)?;
    let fab_atoms = alignment
        .iter()
        .zip(raw_atoms)
        .map(|(atom, raw)| match atom {
            // Opaque compressed atoms preserve exact byte length (do not trim trailing zeros).
            AlignmentAtom::Compress => ValueAtom(raw),
            AlignmentAtom::Field | AlignmentAtom::Bytes { .. } => {
                ValueAtom(trim_trailing_zeros(&raw))
            }
        })
        .collect();
    let fab_align = Alignment(
        alignment
            .iter()
            .copied()
            .map(ir_atom_to_fab_segment)
            .collect(),
    );
    Ok(AlignedValue {
        value: Value(fab_atoms),
        alignment: fab_align,
    })
}

fn materialize_state_value(
    sv: &ImpactStateValue,
    wires: &[Option<WireVal>],
) -> Result<MemStateValue, RuntimeError> {
    match sv {
        ImpactStateValue::Null => Ok(StateValue::Null),
        ImpactStateValue::Cell { alignment, values } => {
            let av = build_aligned_from_mir(alignment, values, wires)?;
            Ok(StateValue::Cell(Sp::new(av)))
        }
        ImpactStateValue::EmptyMap => Ok(StateValue::Map(LedgerHashMap::new())),
        ImpactStateValue::MerkleTree { depth } => Ok(StateValue::BoundedMerkleTree(
            MerkleTree::blank(*depth as u8),
        )),
        ImpactStateValue::Array { items } => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(materialize_state_value(item, wires)?);
            }
            Ok(StateValue::Array(out.into()))
        }
    }
}

fn eval_u32_imm(val: &Val, wires: &[Option<WireVal>]) -> Result<u32, RuntimeError> {
    let n = eval_val(val, wires)?.as_biguint()?;
    u32::try_from(&n).map_err(|_| {
        RuntimeError::InvalidValue(format!("Impact VM immediate {n} does not fit in u32"))
    })
}

/// Materialize `compact_ir::ImpactVmOp` directly into `midnight_core::vm::GatherOp`
/// with zero JSON serialization overhead.
pub fn materialize_gather_ops(
    ops: &[ImpactVmOp],
    wires: &[Option<WireVal>],
) -> Result<Vec<GatherOp>, RuntimeError> {
    let mut out = Vec::with_capacity(ops.len());
    for op in ops {
        let gop = match op {
            ImpactVmOp::Dup { n } => Op::Dup { n: *n },
            ImpactVmOp::Swap { n } => Op::Swap { n: *n },
            ImpactVmOp::Lt => Op::Lt,
            ImpactVmOp::Eq => Op::Eq,
            ImpactVmOp::Type => Op::Type,
            ImpactVmOp::Size => Op::Size,
            ImpactVmOp::Neg => Op::Neg,
            ImpactVmOp::Log => Op::Log,
            ImpactVmOp::Root => Op::Root,
            ImpactVmOp::Pop => Op::Pop,
            ImpactVmOp::Add => Op::Add,
            ImpactVmOp::Member => Op::Member,
            ImpactVmOp::Ckpt => Op::Ckpt,
            ImpactVmOp::Branch { skip } => Op::Branch { skip: *skip },
            ImpactVmOp::Jmp { skip } => Op::Jmp { skip: *skip },
            ImpactVmOp::Concat { cached, n } => Op::Concat {
                cached: *cached,
                n: u32::try_from(*n).map_err(|_| {
                    RuntimeError::InvalidValue(format!("Concat length {n} does not fit in u32"))
                })?,
            },
            ImpactVmOp::Rem { cached } => Op::Rem { cached: *cached },
            ImpactVmOp::Ins { cached, n } => Op::Ins {
                cached: *cached,
                n: *n,
            },
            ImpactVmOp::Addi { immediate } => Op::Addi {
                immediate: eval_u32_imm(immediate, wires)?,
            },
            ImpactVmOp::Subi { immediate } => Op::Subi {
                immediate: eval_u32_imm(immediate, wires)?,
            },
            ImpactVmOp::Popeq { cached, .. } => Op::Popeq {
                cached: *cached,
                result: (),
            },
            ImpactVmOp::Push { storage, value } => Op::Push {
                storage: *storage,
                value: expect_checked_state_value(materialize_state_value(value, wires)?),
            },
            ImpactVmOp::Idx {
                cached,
                push_path,
                path,
            } => {
                let mut keys = Vec::with_capacity(path.len());
                for seg in path {
                    let key = match seg {
                        PathSegment::Static { index } => {
                            let byte = u8::try_from(*index).map_err(|_| {
                                RuntimeError::InvalidValue(format!(
                                    "static ledger slot {index} out of u8 range"
                                ))
                            })?;
                            Key::Value(expect_checked(byte))
                        }
                        PathSegment::Stack => Key::Stack,
                        PathSegment::Dynamic { alignment, values } => {
                            let av = build_aligned_from_mir(alignment, values, wires)?;
                            Key::Value(expect_checked(av))
                        }
                    };
                    keys.push(key);
                }
                Op::Idx {
                    cached: *cached,
                    push_path: *push_path,
                    path: keys.into(),
                }
            }
        };
        out.push(gop);
    }
    Ok(out)
}

/// Decode gathered `Popeq` [`AlignedValue`] reads into SSA wire registers.
///
/// Mirrors `compact-codegen-ts/src/mir.rs::emit_mir_ledger`.
pub fn decode_popeq_reads(
    reads: &[LedgerRead],
    popeq_alignments: &[&[AlignmentAtom]],
    gathered: &[AlignedValue],
    wires: &mut [Option<WireVal>],
) -> Result<(), RuntimeError> {
    let mut r_cursor = 0usize;
    for (p_idx, al) in popeq_alignments.iter().enumerate() {
        let av = gathered.get(p_idx).ok_or_else(|| {
            RuntimeError::LedgerDecode(format!(
                "missing gathered Popeq result at index {p_idx} (got {})",
                gathered.len()
            ))
        })?;
        let mut wire_vals: Vec<WireVal> = Vec::new();
        for (atom_idx, atom) in al.iter().enumerate() {
            let raw = av
                .value
                .0
                .get(atom_idx)
                .map(|a| a.0.as_slice())
                .unwrap_or(&[]);
            match *atom {
                AlignmentAtom::Field => {
                    wire_vals.push(WireVal::Native(crypto::fr_from_le_bytes(raw)?));
                }
                AlignmentAtom::Compress => {
                    wire_vals.push(WireVal::Opaque {
                        compressed: compress_opaque_bytes(raw),
                        raw: raw.to_vec(),
                    });
                }
                AlignmentAtom::Bytes { len: 0 } => {}
                AlignmentAtom::Bytes { len } => {
                    let n = len as usize;
                    let fb = FIELD_BYTES as usize;
                    let rem = n % fb;
                    let full = n / fb;
                    // Pad trailing zeros back to declared byte width before slicing chunks.
                    let mut padded = vec![0u8; n];
                    let copy_len = raw.len().min(n);
                    padded[..copy_len].copy_from_slice(&raw[..copy_len]);
                    if rem > 0 {
                        wire_vals.push(WireVal::Native(crypto::fr_from_le_bytes(
                            &padded[full * fb..full * fb + rem],
                        )?));
                    }
                    for c in (0..full).rev() {
                        wire_vals.push(WireVal::Native(crypto::fr_from_le_bytes(
                            &padded[c * fb..(c + 1) * fb],
                        )?));
                    }
                }
            }
        }

        let mut n_cursor = 0usize;
        while r_cursor < reads.len() && n_cursor < wire_vals.len() {
            let r = &reads[r_cursor];
            r_cursor += 1;
            if r.encoded_vars.is_empty() {
                let wv = wire_vals[n_cursor].clone();
                n_cursor += 1;
                wires[r.var.0 as usize] = Some(match wv {
                    WireVal::Opaque { .. } if r.wire_type == compact_ir::WireType::Native => wv,
                    other => WireVal::decode_from_natives(r.wire_type, &[other.as_native()?])?,
                });
            } else {
                let mut enc_vals = Vec::with_capacity(r.encoded_vars.len());
                for &ev in &r.encoded_vars {
                    let f = wire_vals
                        .get(n_cursor)
                        .ok_or_else(|| {
                            RuntimeError::LedgerDecode(format!(
                                "insufficient native values while decoding read var %{}",
                                r.var.0
                            ))
                        })?
                        .as_native()?;
                    n_cursor += 1;
                    wires[ev.0 as usize] = Some(WireVal::Native(f));
                    enc_vals.push(f);
                }
                wires[r.var.0 as usize] =
                    Some(WireVal::decode_from_natives(r.wire_type, &enc_vals)?);
            }
        }
    }
    Ok(())
}
