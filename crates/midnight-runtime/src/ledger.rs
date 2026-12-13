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

//! Direct Impact VM op materialization, initial `StateValue` construction,
//! `Popeq` read decoding, and typed `LedgerReader` views over `MemStateValue`.

use compact_ir::{
    AlignmentAtom, ContractBundle, FIELD_BYTES, ImpactStateValue, ImpactVmOp, LedgerAdtDef,
    LedgerFieldDef, LedgerRead, PathSegment, TypeDef, Val,
};
use midnight_base_crypto::fab::{AlignedValue, Alignment, Value, ValueAtom};
use midnight_base_crypto::hash::HashOutput;
use midnight_core::crypto;
use midnight_core::vm::{GatherOp, MemStateValue};
use midnight_onchain_runtime::ops::{Key, Op, expect_checked, expect_checked_state_value};
use midnight_onchain_runtime::state::StateValue;
use midnight_storage::arena::Sp;
use midnight_storage::db::InMemoryDB;
use midnight_storage::storage::HashMap as LedgerHashMap;
use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::merkle_tree::{LEAF_HASH_DOMAIN_SEP, MerkleTree};
use num_bigint::BigUint;

use crate::RuntimeError;
use crate::field::{fr_to_biguint, trim_trailing_zeros};
use crate::value::{
    CompactValue, aligned_to_value, default_value_for_type, ir_atom_to_fab_segment,
    value_to_aligned,
};
use crate::wire::{WireVal, compress_opaque_bytes, eval_val, pack_alignment_atoms};

/// Construct the initial empty [`MemStateValue`] for `bundle`'s ledger fields before running
/// any user constructor body.
pub fn initial_state_for_bundle(bundle: &ContractBundle) -> Result<MemStateValue, RuntimeError> {
    if bundle.ledger.is_empty() {
        return Ok(StateValue::Null);
    }
    let mut tree: Vec<(Vec<u32>, MemStateValue)> = Vec::with_capacity(bundle.ledger.len());
    for field in &bundle.ledger {
        let sv = initial_adt_state(&field.adt)?;
        tree.push((field.path.clone(), sv));
    }
    Ok(build_state_tree(&tree))
}

fn build_state_tree(entries: &[(Vec<u32>, MemStateValue)]) -> MemStateValue {
    let max_idx = entries
        .iter()
        .filter_map(|(path, _)| path.first().copied())
        .max()
        .unwrap_or(0) as usize;
    let mut items = vec![StateValue::Null; max_idx + 1];

    // Group entries by first path index.
    let mut grouped: Vec<Vec<(Vec<u32>, MemStateValue)>> = vec![Vec::new(); max_idx + 1];
    for (path, sv) in entries {
        if let Some((&head, tail)) = path.split_first() {
            if tail.is_empty() {
                items[head as usize] = sv.clone();
            } else {
                grouped[head as usize].push((tail.to_vec(), sv.clone()));
            }
        }
    }
    for (idx, sub) in grouped.into_iter().enumerate() {
        if !sub.is_empty() {
            items[idx] = build_state_tree(&sub);
        }
    }
    StateValue::Array(items.into())
}

/// Construct the initial on-chain [`MemStateValue`] for a single ledger ADT.
pub fn initial_adt_state(adt: &LedgerAdtDef) -> Result<MemStateValue, RuntimeError> {
    match adt {
        LedgerAdtDef::Cell { value } => {
            let def = default_value_for_type(value);
            let av = value_to_aligned(value, &def)?;
            Ok(StateValue::Cell(Sp::new(av)))
        }
        LedgerAdtDef::Counter => Ok(StateValue::Cell(Sp::new(0u64.into()))),
        LedgerAdtDef::Set { .. } | LedgerAdtDef::Map { .. } => {
            Ok(StateValue::Map(LedgerHashMap::new()))
        }
        LedgerAdtDef::List { .. } => Ok(StateValue::Array(
            vec![
                StateValue::Null,
                StateValue::Null,
                StateValue::Cell(Sp::new(0u64.into())),
            ]
            .into(),
        )),
        LedgerAdtDef::MerkleTree { depth, .. } => Ok(StateValue::Array(
            vec![
                StateValue::BoundedMerkleTree(MerkleTree::blank(*depth as u8)),
                StateValue::Cell(Sp::new(0u64.into())),
            ]
            .into(),
        )),
        LedgerAdtDef::HistoricMerkleTree { depth, .. } => Ok(StateValue::Array(
            vec![
                StateValue::BoundedMerkleTree(MerkleTree::blank(*depth as u8)),
                StateValue::Cell(Sp::new(0u64.into())),
                StateValue::Map(LedgerHashMap::new()),
            ]
            .into(),
        )),
    }
}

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

/// Typed read-only view over a contract's on-chain [`MemStateValue`] driven by [`ContractBundle`].
pub struct LedgerReader<'a> {
    bundle: &'a ContractBundle,
    state: &'a MemStateValue,
}

impl<'a> LedgerReader<'a> {
    pub fn new(bundle: &'a ContractBundle, state: &'a MemStateValue) -> Self {
        Self { bundle, state }
    }

    /// Look up a top-level ledger field definition by name.
    pub fn field_def(&self, name: &str) -> Result<&'a LedgerFieldDef, RuntimeError> {
        self.bundle
            .ledger
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| RuntimeError::UnknownLedgerField(name.to_owned()))
    }

    /// Navigate `self.state` down `path`.
    pub fn state_at_path(&self, path: &[u32]) -> Result<&'a MemStateValue, RuntimeError> {
        let mut cur = self.state;
        for &idx in path {
            match cur {
                StateValue::Array(arr) => {
                    cur = arr.get(idx as usize).ok_or_else(|| {
                        RuntimeError::LedgerDecode(format!(
                            "slot {idx} out of bounds (array len {})",
                            arr.len()
                        ))
                    })?;
                }
                other => {
                    return Err(RuntimeError::LedgerDecode(format!(
                        "expected Array at slot {idx}, got {other:?}"
                    )));
                }
            }
        }
        Ok(cur)
    }

    /// Read a `Counter` field as `u64`.
    pub fn counter(&self, name: &str) -> Result<u64, RuntimeError> {
        let field = self.field_def(name)?;
        if !matches!(field.adt, LedgerAdtDef::Counter) {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a Counter"
            )));
        }
        decode_counter_state(self.state_at_path(&field.path)?)
    }

    /// Read a plain `Cell<T>` field as [`CompactValue`].
    pub fn cell(&self, name: &str) -> Result<CompactValue, RuntimeError> {
        let field = self.field_def(name)?;
        let LedgerAdtDef::Cell { value } = &field.adt else {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a Cell"
            )));
        };
        decode_cell_state(value, self.state_at_path(&field.path)?)
    }

    /// Check membership in a `Set<T>` field.
    pub fn set_contains(&self, name: &str, elem: &CompactValue) -> Result<bool, RuntimeError> {
        let field = self.field_def(name)?;
        let LedgerAdtDef::Set { element } = &field.adt else {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a Set"
            )));
        };
        let key = value_to_aligned(element, elem)?;
        match self.state_at_path(&field.path)? {
            StateValue::Map(map) => Ok(map.contains_key(&key)),
            StateValue::Null => Ok(false),
            other => Err(RuntimeError::LedgerDecode(format!(
                "expected Map for Set `{name}`, got {other:?}"
            ))),
        }
    }

    /// Return the cardinality of a `Set<T>` or `Map<K, V>` field.
    pub fn map_or_set_len(&self, name: &str) -> Result<usize, RuntimeError> {
        let field = self.field_def(name)?;
        match self.state_at_path(&field.path)? {
            StateValue::Map(map) => Ok(map.size()),
            StateValue::Null => Ok(0),
            other => Err(RuntimeError::LedgerDecode(format!(
                "expected Map for `{name}`, got {other:?}"
            ))),
        }
    }

    /// Look up a `Cell` value inside a `Map<K, Cell<V>>` field.
    pub fn map_get(
        &self,
        name: &str,
        key: &CompactValue,
    ) -> Result<Option<CompactValue>, RuntimeError> {
        let field = self.field_def(name)?;
        let LedgerAdtDef::Map {
            key: key_ty,
            value: val_adt,
        } = &field.adt
        else {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a Map"
            )));
        };
        let encoded_key = value_to_aligned(key_ty, key)?;
        match self.state_at_path(&field.path)? {
            StateValue::Map(map) => match map.get(&encoded_key) {
                None => Ok(None),
                Some(entry) => match val_adt.as_ref() {
                    LedgerAdtDef::Cell { value } => Ok(Some(decode_cell_state(value, &entry)?)),
                    LedgerAdtDef::Counter => Ok(Some(CompactValue::Uint(BigUint::from(
                        decode_counter_state(&entry)?,
                    )))),
                    other => Err(RuntimeError::LedgerDecode(format!(
                        "nested ADT {other:?} in Map `{name}` requires raw StateValue access"
                    ))),
                },
            },
            StateValue::Null => Ok(None),
            other => Err(RuntimeError::LedgerDecode(format!(
                "expected Map for `{name}`, got {other:?}"
            ))),
        }
    }

    /// Read the root digest (`Fr`) of a `MerkleTree` or `HistoricMerkleTree` field.
    pub fn merkle_root(&self, name: &str) -> Result<Fr, RuntimeError> {
        let (tree, _) = self.merkle_tree_parts(name)?;
        let root = tree
            .rehash()
            .root()
            .ok_or_else(|| RuntimeError::LedgerDecode(format!("empty root on `{name}`")))?;
        Ok(root.0)
    }

    /// Read the leaf count of a `MerkleTree` or `HistoricMerkleTree` field.
    pub fn merkle_count(&self, name: &str) -> Result<u64, RuntimeError> {
        let (_, count) = self.merkle_tree_parts(name)?;
        Ok(count)
    }

    /// Check whether `root` is present in a `HistoricMerkleTree`'s root history.
    pub fn historic_check_root(&self, name: &str, root: Fr) -> Result<bool, RuntimeError> {
        let field = self.field_def(name)?;
        if !matches!(field.adt, LedgerAdtDef::HistoricMerkleTree { .. }) {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a HistoricMerkleTree"
            )));
        }
        let StateValue::Array(arr) = self.state_at_path(&field.path)? else {
            return Err(RuntimeError::LedgerDecode(format!(
                "expected Array for HistoricMerkleTree `{name}`"
            )));
        };
        let key = value_to_aligned(&TypeDef::Field, &CompactValue::Field(root))?;
        match arr.get(2) {
            Some(StateValue::Map(map)) => Ok(map.contains_key(&key)),
            _ => Ok(false),
        }
    }

    /// Compute the Compact `MerkleTreePath<N, T>` value for leaf `leaf` at `index` inside a
    /// `MerkleTree` or `HistoricMerkleTree` field.
    pub fn merkle_path(
        &self,
        name: &str,
        index: u64,
        leaf: CompactValue,
    ) -> Result<CompactValue, RuntimeError> {
        let (tree, _) = self.merkle_tree_parts(name)?;
        let mp = tree.rehash().path_for_leaf(index, ()).map_err(|e| {
            RuntimeError::LedgerDecode(format!(
                "failed to build merkle path at index {index} for `{name}`: {e}"
            ))
        })?;
        Ok(merkle_path_to_compact_value(leaf, &mp.path))
    }

    /// Search a `MerkleTree` or `HistoricMerkleTree` field for `leaf` and return its
    /// `MerkleTreePath<N, T>` if present.
    pub fn find_merkle_path(
        &self,
        name: &str,
        leaf: &CompactValue,
    ) -> Result<Option<CompactValue>, RuntimeError> {
        let field = self.field_def(name)?;
        let elem_ty = match &field.adt {
            LedgerAdtDef::MerkleTree { element, .. }
            | LedgerAdtDef::HistoricMerkleTree { element, .. } => element,
            _ => {
                return Err(RuntimeError::TypeMismatch(format!(
                    "ledger field `{name}` is not a MerkleTree"
                )));
            }
        };
        let (tree, count) = self.merkle_tree_parts(name)?;
        let leaf_hash = merkle_leaf_hash(elem_ty, leaf)?;
        let rehashed = tree.rehash();
        for idx in 0..count {
            if let Some((stored, ())) = rehashed.index(idx)
                && stored == leaf_hash
            {
                let mp = rehashed.path_for_leaf(idx, ()).map_err(|e| {
                    RuntimeError::LedgerDecode(format!(
                        "failed to build merkle path at index {idx} for `{name}`: {e}"
                    ))
                })?;
                return Ok(Some(merkle_path_to_compact_value(leaf.clone(), &mp.path)));
            }
        }
        Ok(None)
    }

    /// Read the length of a `List<T>` field.
    pub fn list_len(&self, name: &str) -> Result<u64, RuntimeError> {
        let field = self.field_def(name)?;
        if !matches!(field.adt, LedgerAdtDef::List { .. }) {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a List"
            )));
        }
        decode_list_len(self.state_at_path(&field.path)?)
    }

    /// Read all elements of a `List<T>` field from head to tail.
    pub fn list_elements(&self, name: &str) -> Result<Vec<CompactValue>, RuntimeError> {
        let field = self.field_def(name)?;
        let LedgerAdtDef::List { element } = &field.adt else {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a List"
            )));
        };
        decode_list_elements(element, self.state_at_path(&field.path)?)
    }

    /// Traverse a chain of one or more `Map` keys starting at `name`, returning the nested
    /// [`MemStateValue`] and its [`LedgerAdtDef`].
    pub fn map_lookup_nested(
        &self,
        name: &str,
        keys: &[CompactValue],
    ) -> Result<Option<(&'a LedgerAdtDef, MemStateValue)>, RuntimeError> {
        let field = self.field_def(name)?;
        let mut cur_adt = &field.adt;
        let mut cur_sv = self.state_at_path(&field.path)?.clone();
        for k in keys {
            let LedgerAdtDef::Map { key: key_ty, value } = cur_adt else {
                return Err(RuntimeError::TypeMismatch(format!(
                    "expected Map while traversing `{name}`, found {cur_adt:?}"
                )));
            };
            let encoded = value_to_aligned(key_ty, k)?;
            match &cur_sv {
                StateValue::Map(map) => match map.get(&encoded) {
                    Some(next) => {
                        cur_sv = (*next).clone();
                        cur_adt = value.as_ref();
                    }
                    None => return Ok(None),
                },
                StateValue::Null => return Ok(None),
                other => {
                    return Err(RuntimeError::LedgerDecode(format!(
                        "expected Map in `{name}`, got {other:?}"
                    )));
                }
            }
        }
        Ok(Some((cur_adt, cur_sv)))
    }

    /// Convenience helper to read a nested `Counter` inside one or more `Map` layers.
    pub fn nested_counter(
        &self,
        name: &str,
        keys: &[CompactValue],
    ) -> Result<Option<u64>, RuntimeError> {
        match self.map_lookup_nested(name, keys)? {
            None => Ok(None),
            Some((LedgerAdtDef::Counter, sv)) => Ok(Some(decode_counter_state(&sv)?)),
            Some((other, _)) => Err(RuntimeError::TypeMismatch(format!(
                "expected nested Counter in `{name}`, found {other:?}"
            ))),
        }
    }

    /// Convenience helper to read all elements of a nested `List<T>` inside one or more `Map` layers.
    pub fn nested_list_elements(
        &self,
        name: &str,
        keys: &[CompactValue],
    ) -> Result<Option<Vec<CompactValue>>, RuntimeError> {
        match self.map_lookup_nested(name, keys)? {
            None => Ok(None),
            Some((LedgerAdtDef::List { element }, sv)) => {
                Ok(Some(decode_list_elements(element, &sv)?))
            }
            Some((other, _)) => Err(RuntimeError::TypeMismatch(format!(
                "expected nested List in `{name}`, found {other:?}"
            ))),
        }
    }

    fn merkle_tree_parts(
        &self,
        name: &str,
    ) -> Result<(&'a MerkleTree<(), InMemoryDB>, u64), RuntimeError> {
        let field = self.field_def(name)?;
        if !matches!(
            field.adt,
            LedgerAdtDef::MerkleTree { .. } | LedgerAdtDef::HistoricMerkleTree { .. }
        ) {
            return Err(RuntimeError::TypeMismatch(format!(
                "ledger field `{name}` is not a MerkleTree"
            )));
        }
        let sv = self.state_at_path(&field.path)?;
        let StateValue::Array(arr) = sv else {
            return Err(RuntimeError::LedgerDecode(format!(
                "expected Array for MerkleTree `{name}`"
            )));
        };
        let Some(StateValue::BoundedMerkleTree(tree)) = arr.get(0) else {
            return Err(RuntimeError::LedgerDecode(format!(
                "expected BoundedMerkleTree at slot 0 of `{name}`"
            )));
        };
        let count = arr
            .get(1)
            .map(decode_counter_state)
            .transpose()?
            .unwrap_or(0);
        Ok((tree, count))
    }

    /// Render a deterministic human-readable summary of all exported ledger fields (for debugging & snapshots).
    pub fn debug_summary(&self) -> Result<String, RuntimeError> {
        let mut lines = Vec::new();
        for field in &self.bundle.ledger {
            let sv = self.state_at_path(&field.path)?;
            let rendered = render_adt_state(&field.adt, sv)?;
            lines.push(format!("{}: {rendered}", field.name));
        }
        Ok(lines.join("\n"))
    }
}

fn decode_counter_state(sv: &MemStateValue) -> Result<u64, RuntimeError> {
    match sv {
        StateValue::Cell(cell) => u64::try_from(&*cell.value)
            .map_err(|e| RuntimeError::LedgerDecode(format!("failed to decode Counter u64: {e}"))),
        StateValue::Null => Ok(0),
        other => Err(RuntimeError::LedgerDecode(format!(
            "expected Cell/Null for Counter, got {other:?}"
        ))),
    }
}

fn decode_cell_state(ty: &TypeDef, sv: &MemStateValue) -> Result<CompactValue, RuntimeError> {
    match sv {
        StateValue::Cell(cell) => aligned_to_value(ty, cell),
        StateValue::Null => Ok(default_value_for_type(ty)),
        other => Err(RuntimeError::LedgerDecode(format!(
            "expected Cell/Null, got {other:?}"
        ))),
    }
}

fn render_adt_state(adt: &LedgerAdtDef, sv: &MemStateValue) -> Result<String, RuntimeError> {
    match adt {
        LedgerAdtDef::Counter => Ok(format!("{}", decode_counter_state(sv)?)),
        LedgerAdtDef::Cell { value } => Ok(format!("{}", decode_cell_state(value, sv)?)),
        LedgerAdtDef::Set { element } => match sv {
            StateValue::Map(map) => {
                let mut entries: Vec<String> = Vec::new();
                for key in map.keys() {
                    entries.push(format!("{}", aligned_to_value(element, &key)?));
                }
                entries.sort();
                Ok(format!("Set{{{}}}", entries.join(", ")))
            }
            StateValue::Null => Ok("Set{}".into()),
            other => Err(RuntimeError::LedgerDecode(format!(
                "unexpected Set: {other:?}"
            ))),
        },
        LedgerAdtDef::Map { key, value } => match sv {
            StateValue::Map(map) => {
                let mut entries: Vec<String> = Vec::new();
                for entry in map.iter() {
                    let (k, v) = &*entry;
                    let ks = format!("{}", aligned_to_value(key, k)?);
                    let vs = render_adt_state(value, v)?;
                    entries.push(format!("{ks} => {vs}"));
                }
                entries.sort();
                Ok(format!("Map{{{}}}", entries.join(", ")))
            }
            StateValue::Null => Ok("Map{}".into()),
            other => Err(RuntimeError::LedgerDecode(format!(
                "unexpected Map: {other:?}"
            ))),
        },
        LedgerAdtDef::List { .. } => match sv {
            StateValue::Array(arr) => {
                let len = arr
                    .get(2)
                    .map(decode_counter_state)
                    .transpose()?
                    .unwrap_or(0);
                Ok(format!("List(len={len})"))
            }
            other => Err(RuntimeError::LedgerDecode(format!(
                "unexpected List: {other:?}"
            ))),
        },
        LedgerAdtDef::MerkleTree { depth, .. } => match sv {
            StateValue::Array(arr) => {
                let count = arr
                    .get(1)
                    .map(decode_counter_state)
                    .transpose()?
                    .unwrap_or(0);
                let root = match arr.get(0) {
                    Some(StateValue::BoundedMerkleTree(t)) => t
                        .rehash()
                        .root()
                        .map(|r| fr_to_biguint(r.0).to_string())
                        .unwrap_or_else(|| "none".into()),
                    _ => "none".into(),
                };
                Ok(format!(
                    "MerkleTree<depth={depth}>(count={count}, root={root})"
                ))
            }
            other => Err(RuntimeError::LedgerDecode(format!(
                "unexpected MerkleTree: {other:?}"
            ))),
        },
        LedgerAdtDef::HistoricMerkleTree { depth, .. } => match sv {
            StateValue::Array(arr) => {
                let count = arr
                    .get(1)
                    .map(decode_counter_state)
                    .transpose()?
                    .unwrap_or(0);
                let root = match arr.get(0) {
                    Some(StateValue::BoundedMerkleTree(t)) => t
                        .rehash()
                        .root()
                        .map(|r| fr_to_biguint(r.0).to_string())
                        .unwrap_or_else(|| "none".into()),
                    _ => "none".into(),
                };
                let history_len = match arr.get(2) {
                    Some(StateValue::Map(m)) => m.size(),
                    _ => 0,
                };
                Ok(format!(
                    "HistoricMerkleTree<depth={depth}>(count={count}, history={history_len}, root={root})"
                ))
            }
            other => Err(RuntimeError::LedgerDecode(format!(
                "unexpected HistoricMerkleTree: {other:?}"
            ))),
        },
    }
}

fn decode_list_len(sv: &MemStateValue) -> Result<u64, RuntimeError> {
    match sv {
        StateValue::Array(arr) => Ok(arr
            .get(2)
            .map(decode_counter_state)
            .transpose()?
            .unwrap_or(0)),
        StateValue::Null => Ok(0),
        other => Err(RuntimeError::LedgerDecode(format!(
            "expected Array/Null for List, got {other:?}"
        ))),
    }
}

fn decode_list_elements(
    elem_ty: &TypeDef,
    sv: &MemStateValue,
) -> Result<Vec<CompactValue>, RuntimeError> {
    let mut out = Vec::new();
    let mut cur = sv;
    while let StateValue::Array(arr) = cur {
        let Some(head) = arr.get(0) else {
            break;
        };
        if matches!(head, StateValue::Null) {
            break;
        }
        out.push(decode_cell_state(elem_ty, head)?);
        match arr.get(1) {
            Some(tail @ StateValue::Array(_)) => cur = tail,
            _ => break,
        }
    }
    Ok(out)
}

fn merkle_leaf_hash(elem_ty: &TypeDef, leaf: &CompactValue) -> Result<HashOutput, RuntimeError> {
    let av = value_to_aligned(elem_ty, leaf)?;
    let align = elem_ty.alignment();
    let mut preimage = Vec::from(LEAF_HASH_DOMAIN_SEP);
    for (atom_def, val_atom) in align.iter().zip(av.value.0.iter()) {
        let width = match *atom_def {
            AlignmentAtom::Field | AlignmentAtom::Compress => 32usize,
            AlignmentAtom::Bytes { len } => len as usize,
        };
        let mut padded = vec![0u8; width];
        let copy_len = val_atom.0.len().min(width);
        padded[..copy_len].copy_from_slice(&val_atom.0[..copy_len]);
        preimage.extend_from_slice(&padded);
    }
    Ok(HashOutput(crypto::persistent_hash(&preimage)))
}

fn merkle_path_to_compact_value(
    leaf: CompactValue,
    entries: &[midnight_transient_crypto::merkle_tree::MerklePathEntry],
) -> CompactValue {
    let path_vec: Vec<CompactValue> = entries
        .iter()
        .map(|entry| {
            CompactValue::struct_fields([
                (
                    "sibling",
                    CompactValue::struct_fields([("field", CompactValue::Field(entry.sibling.0))]),
                ),
                ("goes_left", CompactValue::Bool(entry.goes_left)),
            ])
        })
        .collect();
    CompactValue::struct_fields([("leaf", leaf), ("path", CompactValue::Vector(path_vec))])
}

/// Helper alias for storage `HashMap` key construction.
pub type LedgerStateMap = LedgerHashMap<AlignedValue, MemStateValue, InMemoryDB>;
