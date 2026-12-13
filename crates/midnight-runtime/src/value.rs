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

//! High-level Compact runtime values (`CompactValue`), FAB `AlignedValue` codecs,
//! and SSA wire packing/unpacking.

use std::any::Any;
use std::fmt;
use std::sync::Arc;

use compact_ir::{
    AlignmentAtom as IrAlignmentAtom, CurveFieldKind, CurveKind, FIELD_BYTES, TypeDef,
};
use midnight_base_crypto::fab::{
    AlignedValue, Alignment, AlignmentAtom, AlignmentSegment, Value, ValueAtom,
};
use midnight_core::crypto;
use midnight_transient_crypto::curve::Fr;
use num_bigint::BigUint;

use crate::RuntimeError;
use crate::field::{
    EdwardsPoint, WeierstrassPoint, biguint_to_fixed_le_bytes, biguint_to_fr, curve_field_modulus,
    ed25519_from_natives, ed25519_to_natives, foreign_field_batch_bits, foreign_field_from_natives,
    foreign_field_to_natives, fr_to_biguint, fr_to_fixed_le_bytes, trim_trailing_zeros,
    weierstrass_from_natives, weierstrass_to_natives,
};
use crate::wire::{WireVal, compress_opaque_bytes};

/// Off-circuit opaque host value handle for Compact `Opaque<T>`.
///
/// Carries optional canonical FAB byte payload (UTF-8 for `Opaque<"string">`, raw bytes for
/// `Opaque<"Uint8Array">`) so `ProofPreimage` compression hashes match Midnight's ledger & ZKIR.
#[derive(Clone)]
pub struct OpaqueValue {
    host: Arc<dyn Any + Send + Sync>,
    raw_bytes: Option<Vec<u8>>,
}

impl OpaqueValue {
    pub fn new<T: Any + Send + Sync>(value: T) -> Self {
        Self {
            host: Arc::new(value),
            raw_bytes: None,
        }
    }

    pub fn string(value: impl Into<String>) -> Self {
        let s = value.into();
        let bytes = s.as_bytes().to_vec();
        Self {
            host: Arc::new(s),
            raw_bytes: Some(bytes),
        }
    }

    pub fn bytes(value: impl Into<Vec<u8>>) -> Self {
        let b = value.into();
        Self {
            host: Arc::new(b.clone()),
            raw_bytes: Some(b),
        }
    }

    pub fn empty() -> Self {
        Self {
            host: Arc::new(()),
            raw_bytes: Some(Vec::new()),
        }
    }

    pub fn raw_bytes(&self) -> &[u8] {
        self.raw_bytes.as_deref().unwrap_or(&[])
    }

    pub fn as_str(&self) -> Option<&str> {
        self.host.downcast_ref::<String>().map(String::as_str)
    }

    pub fn downcast_ref<T: Any + Send + Sync>(&self) -> Option<&T> {
        self.host.downcast_ref::<T>()
    }
}

impl fmt::Debug for OpaqueValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(s) = self.as_str() {
            write!(f, "Opaque({s:?})")
        } else if let Some(b) = &self.raw_bytes {
            write!(f, "Opaque(0x{})", hex::encode(b))
        } else {
            f.write_str("Opaque(<host>)")
        }
    }
}

impl PartialEq for OpaqueValue {
    fn eq(&self, other: &Self) -> bool {
        if let (Some(a), Some(b)) = (&self.raw_bytes, &other.raw_bytes) {
            a == b
        } else {
            Arc::ptr_eq(&self.host, &other.host)
        }
    }
}

impl Eq for OpaqueValue {}

/// Typed runtime representation of any Compact value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompactValue {
    Field(Fr),
    Bool(bool),
    Uint(BigUint),
    Bytes(Vec<u8>),
    Contract([u8; 32]),
    CurveField(CurveFieldKind, BigUint),
    JubjubPoint(Fr, Fr),
    WeierstrassPoint(CurveKind, WeierstrassPoint),
    Curve25519Point(EdwardsPoint),
    Enum(u32),
    Vector(Vec<CompactValue>),
    Tuple(Vec<CompactValue>),
    Struct(Vec<(String, CompactValue)>),
    Opaque(OpaqueValue),
}

impl CompactValue {
    pub fn unit() -> Self {
        Self::Tuple(Vec::new())
    }

    pub fn field(v: u64) -> Self {
        Self::Field(Fr::from(v))
    }

    pub fn uint(v: u128) -> Self {
        Self::Uint(BigUint::from(v))
    }

    pub fn bytes(b: impl Into<Vec<u8>>) -> Self {
        Self::Bytes(b.into())
    }

    pub fn contract(addr: [u8; 32]) -> Self {
        Self::Contract(addr)
    }

    pub fn struct_fields(
        fields: impl IntoIterator<Item = (impl Into<String>, CompactValue)>,
    ) -> Self {
        Self::Struct(fields.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    pub fn opaque_string(s: impl Into<String>) -> Self {
        Self::Opaque(OpaqueValue::string(s))
    }

    pub fn opaque_bytes(b: impl Into<Vec<u8>>) -> Self {
        Self::Opaque(OpaqueValue::bytes(b))
    }

    pub fn some(value: CompactValue) -> Self {
        Self::struct_fields([("is_some", Self::Bool(true)), ("value", value)])
    }

    pub fn none(default_val: CompactValue) -> Self {
        Self::struct_fields([("is_some", Self::Bool(false)), ("value", default_val)])
    }

    pub fn as_u64(&self) -> Result<u64, RuntimeError> {
        match self {
            Self::Uint(n) => u64::try_from(n)
                .map_err(|_| RuntimeError::InvalidValue(format!("uint {n} does not fit in u64"))),
            Self::Field(f) => {
                let n = fr_to_biguint(*f);
                u64::try_from(&n).map_err(|_| {
                    RuntimeError::InvalidValue(format!("field {n} does not fit in u64"))
                })
            }
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected Uint/Field, got {other:?}"
            ))),
        }
    }

    pub fn as_bool(&self) -> Result<bool, RuntimeError> {
        match self {
            Self::Bool(b) => Ok(*b),
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected Bool, got {other:?}"
            ))),
        }
    }

    pub fn as_bytes(&self) -> Result<&[u8], RuntimeError> {
        match self {
            Self::Bytes(b) => Ok(b),
            Self::Contract(a) => Ok(a),
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected Bytes/Contract, got {other:?}"
            ))),
        }
    }

    pub fn as_contract(&self) -> Result<[u8; 32], RuntimeError> {
        match self {
            Self::Contract(addr) => Ok(*addr),
            Self::Bytes(b) if b.len() == 32 => {
                let mut out = [0u8; 32];
                out.copy_from_slice(b);
                Ok(out)
            }
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected 32-byte Contract address, got {other:?}"
            ))),
        }
    }

    pub fn field_by_name(&self, name: &str) -> Option<&CompactValue> {
        match self {
            Self::Struct(fields) => fields.iter().find(|(k, _)| k == name).map(|(_, v)| v),
            _ => None,
        }
    }
}

impl fmt::Display for CompactValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Field(fr) => write!(f, "Field({})", fr_to_biguint(*fr)),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Uint(n) => write!(f, "{n}"),
            Self::Bytes(b) => write!(f, "0x{}", hex::encode(b)),
            Self::Contract(a) => write!(f, "Contract(0x{})", hex::encode(a)),
            Self::CurveField(k, v) => write!(f, "{k:?}({v})"),
            Self::JubjubPoint(x, y) => {
                write!(f, "Jubjub({}, {})", fr_to_biguint(*x), fr_to_biguint(*y))
            }
            Self::WeierstrassPoint(c, p) => {
                if p.identity {
                    write!(f, "{c:?}(identity)")
                } else {
                    write!(f, "{c:?}({}, {})", p.x, p.y)
                }
            }
            Self::Curve25519Point(p) => write!(f, "Curve25519({}, {})", p.x, p.y),
            Self::Enum(tag) => write!(f, "Enum({tag})"),
            Self::Vector(items) => {
                f.write_str("[")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str("]")
            }
            Self::Tuple(items) => {
                f.write_str("(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str(")")
            }
            Self::Struct(fields) => {
                f.write_str("{ ")?;
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                f.write_str(" }")
            }
            Self::Opaque(_) => f.write_str("Opaque(<host>)"),
        }
    }
}

/// Construct the zero/default [`CompactValue`] for `ty`.
pub fn default_value_for_type(ty: &TypeDef) -> CompactValue {
    match ty {
        TypeDef::Field => CompactValue::Field(Fr::from(0u64)),
        TypeDef::Boolean => CompactValue::Bool(false),
        TypeDef::Uint { .. } => CompactValue::Uint(BigUint::ZERO),
        TypeDef::Bytes { len } => CompactValue::Bytes(vec![0u8; *len as usize]),
        TypeDef::Contract { .. } => CompactValue::Contract([0u8; 32]),
        TypeDef::CurveField { field } => CompactValue::CurveField(*field, BigUint::ZERO),
        TypeDef::CurvePoint {
            curve: CurveKind::Jubjub,
        } => CompactValue::JubjubPoint(Fr::from(0u64), Fr::from(1u64)),
        TypeDef::CurvePoint {
            curve: curve @ (CurveKind::Secp256k1 | CurveKind::Secp256r1),
        } => CompactValue::WeierstrassPoint(*curve, WeierstrassPoint::identity()),
        TypeDef::CurvePoint {
            curve: CurveKind::Curve25519,
        } => CompactValue::Curve25519Point(EdwardsPoint::identity()),
        TypeDef::Opaque { .. } => CompactValue::Opaque(OpaqueValue::empty()),
        TypeDef::Enum { .. } => CompactValue::Enum(0),
        TypeDef::Vector { len, element } => {
            CompactValue::Vector(vec![default_value_for_type(element); *len as usize])
        }
        TypeDef::Tuple { elements } => {
            CompactValue::Tuple(elements.iter().map(default_value_for_type).collect())
        }
        TypeDef::Struct { fields, .. } => CompactValue::Struct(
            fields
                .iter()
                .map(|f| (f.name.clone(), default_value_for_type(&f.ty)))
                .collect(),
        ),
    }
}

/// Convert a [`compact_ir::AlignmentAtom`] into Midnight's FAB [`AlignmentSegment`].
pub fn ir_atom_to_fab_segment(atom: IrAlignmentAtom) -> AlignmentSegment {
    AlignmentSegment::Atom(match atom {
        IrAlignmentAtom::Bytes { len } => AlignmentAtom::Bytes { length: len },
        IrAlignmentAtom::Field => AlignmentAtom::Field,
        IrAlignmentAtom::Compress => AlignmentAtom::Compress,
    })
}

/// Convert a [`TypeDef`]'s alignment into Midnight's FAB [`Alignment`].
pub fn fab_alignment_for_type(ty: &TypeDef) -> Alignment {
    Alignment(
        ty.alignment()
            .into_iter()
            .map(ir_atom_to_fab_segment)
            .collect(),
    )
}

/// Encode a typed [`CompactValue`] into Midnight's canonical FAB [`AlignedValue`].
pub fn value_to_aligned(ty: &TypeDef, val: &CompactValue) -> Result<AlignedValue, RuntimeError> {
    let mut atoms = Vec::new();
    encode_value_atoms(ty, val, &mut atoms)?;
    Ok(AlignedValue {
        value: Value(atoms),
        alignment: fab_alignment_for_type(ty),
    })
}

/// Encode a tuple of arguments matching `param_types` into a single FAB [`AlignedValue`]
/// (matching `recordCircuitInput` on `CompactTypeTuple`).
pub fn args_to_aligned(
    param_types: &[TypeDef],
    args: &[CompactValue],
) -> Result<AlignedValue, RuntimeError> {
    if param_types.len() != args.len() {
        return Err(RuntimeError::ArityMismatch {
            circuit: "<args>".into(),
            expected: param_types.len(),
            got: args.len(),
        });
    }
    let tuple_ty = TypeDef::Tuple {
        elements: param_types.to_vec(),
    };
    let tuple_val = CompactValue::Tuple(args.to_vec());
    value_to_aligned(&tuple_ty, &tuple_val)
}

fn push_trimmed(out: &mut Vec<ValueAtom>, raw: &[u8]) {
    out.push(ValueAtom(trim_trailing_zeros(raw)));
}

fn encode_value_atoms(
    ty: &TypeDef,
    val: &CompactValue,
    out: &mut Vec<ValueAtom>,
) -> Result<(), RuntimeError> {
    match ty {
        TypeDef::Field => {
            let fr = match val {
                CompactValue::Field(f) => *f,
                CompactValue::Uint(n) => biguint_to_fr(n)?,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Field, got {other:?}"
                    )));
                }
            };
            push_trimmed(out, &crypto::fr_to_le_bytes(fr));
        }
        TypeDef::Boolean => {
            let b = val.as_bool()?;
            out.push(ValueAtom(if b { vec![1] } else { Vec::new() }));
        }
        TypeDef::Uint { bits } => {
            let n = match val {
                CompactValue::Uint(n) => n.clone(),
                CompactValue::Field(f) => fr_to_biguint(*f),
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Uint<{bits}>, got {other:?}"
                    )));
                }
            };
            if *bits == 0 {
                if n != BigUint::ZERO {
                    return Err(RuntimeError::InvalidValue(format!(
                        "Uint<0> value must be 0, got {n}"
                    )));
                }
                out.push(ValueAtom(Vec::new()));
            } else {
                let limit = BigUint::from(1u32) << *bits;
                if n >= limit {
                    return Err(RuntimeError::InvalidValue(format!(
                        "Uint<{bits}> value out of range: {n}"
                    )));
                }
                let byte_len = (*bits).div_ceil(8) as usize;
                let raw = biguint_to_fixed_le_bytes(&n, byte_len)?;
                push_trimmed(out, &raw);
            }
        }
        TypeDef::Bytes { len } => {
            let bytes = val.as_bytes()?;
            if bytes.len() != *len as usize {
                return Err(RuntimeError::InvalidValue(format!(
                    "expected Bytes<{len}>, got {} bytes",
                    bytes.len()
                )));
            }
            push_trimmed(out, bytes);
        }
        TypeDef::Contract { .. } => {
            let addr = val.as_contract()?;
            push_trimmed(out, &addr);
        }
        TypeDef::Enum { variants, .. } => {
            let tag = match val {
                CompactValue::Enum(t) => *t,
                CompactValue::Uint(n) => u32::try_from(n).map_err(|_| {
                    RuntimeError::InvalidValue(format!("enum tag out of range: {n}"))
                })?,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Enum, got {other:?}"
                    )));
                }
            };
            if (tag as usize) >= variants.len() {
                return Err(RuntimeError::InvalidValue(format!(
                    "enum tag {tag} out of range (variants: {})",
                    variants.len()
                )));
            }
            push_trimmed(out, &[tag as u8]);
        }
        TypeDef::CurveField { field } => {
            let v = match val {
                CompactValue::CurveField(k, n) if k == field => n.clone(),
                CompactValue::Uint(n) => n.clone(),
                CompactValue::Field(f) => fr_to_biguint(*f),
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected {field:?}, got {other:?}"
                    )));
                }
            };
            if *field == CurveFieldKind::JubjubScalar {
                let f = biguint_to_fr(&v)?;
                if &v >= curve_field_modulus(*field) {
                    return Err(RuntimeError::InvalidValue(format!(
                        "JubjubScalar out of range: {v}"
                    )));
                }
                push_trimmed(out, &crypto::fr_to_le_bytes(f));
            } else {
                let natives = foreign_field_to_natives(*field, &v)?;
                for (nf, &bits) in natives
                    .into_iter()
                    .zip(foreign_field_batch_bits(*field).iter())
                {
                    let raw = fr_to_fixed_le_bytes(nf, bits.div_ceil(8) as usize)?;
                    push_trimmed(out, &raw);
                }
            }
        }
        TypeDef::CurvePoint { curve } => match (curve, val) {
            (CurveKind::Jubjub, CompactValue::JubjubPoint(x, y)) => {
                push_trimmed(out, &crypto::fr_to_le_bytes(*x));
                push_trimmed(out, &crypto::fr_to_le_bytes(*y));
            }
            (CurveKind::Secp256k1 | CurveKind::Secp256r1, CompactValue::WeierstrassPoint(c, p))
                if c == curve =>
            {
                let natives = weierstrass_to_natives(*curve, p)?;
                let base = match curve {
                    CurveKind::Secp256k1 => CurveFieldKind::Secp256k1Base,
                    CurveKind::Secp256r1 => CurveFieldKind::Secp256r1Base,
                    _ => unreachable!(),
                };
                let bbits = foreign_field_batch_bits(base);
                let n = bbits.len();
                for (nf, &bits) in natives[..n].iter().zip(bbits.iter()) {
                    let raw = fr_to_fixed_le_bytes(*nf, bits.div_ceil(8) as usize)?;
                    push_trimmed(out, &raw);
                }
                for (nf, &bits) in natives[n..2 * n].iter().zip(bbits.iter()) {
                    let raw = fr_to_fixed_le_bytes(*nf, bits.div_ceil(8) as usize)?;
                    push_trimmed(out, &raw);
                }
                push_trimmed(out, &crypto::fr_to_le_bytes(natives[2 * n]));
            }
            (CurveKind::Curve25519, CompactValue::Curve25519Point(p)) => {
                let natives = ed25519_to_natives(p)?;
                let bbits = foreign_field_batch_bits(CurveFieldKind::Curve25519Base);
                let n = bbits.len();
                for (nf, &bits) in natives[..n].iter().zip(bbits.iter()) {
                    let raw = fr_to_fixed_le_bytes(*nf, bits.div_ceil(8) as usize)?;
                    push_trimmed(out, &raw);
                }
                for (nf, &bits) in natives[n..2 * n].iter().zip(bbits.iter()) {
                    let raw = fr_to_fixed_le_bytes(*nf, bits.div_ceil(8) as usize)?;
                    push_trimmed(out, &raw);
                }
            }
            (_, other) => {
                return Err(RuntimeError::TypeMismatch(format!(
                    "expected {curve:?} point, got {other:?}"
                )));
            }
        },
        TypeDef::Opaque { .. } => {
            let raw = match val {
                CompactValue::Opaque(o) => o.raw_bytes().to_vec(),
                CompactValue::Bytes(b) => b.clone(),
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Opaque, got {other:?}"
                    )));
                }
            };
            out.push(ValueAtom(raw));
        }
        TypeDef::Vector { len, element } => {
            let items = match val {
                CompactValue::Vector(v) => v,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Vector<{len}>, got {other:?}"
                    )));
                }
            };
            if items.len() != *len as usize {
                return Err(RuntimeError::InvalidValue(format!(
                    "expected Vector<{len}>, got {} elements",
                    items.len()
                )));
            }
            for item in items {
                encode_value_atoms(element, item, out)?;
            }
        }
        TypeDef::Tuple { elements } => {
            let items = match val {
                CompactValue::Tuple(v) => v,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Tuple({}), got {other:?}",
                        elements.len()
                    )));
                }
            };
            if items.len() != elements.len() {
                return Err(RuntimeError::InvalidValue(format!(
                    "expected Tuple({}), got {} elements",
                    elements.len(),
                    items.len()
                )));
            }
            for (elem_ty, item) in elements.iter().zip(items.iter()) {
                encode_value_atoms(elem_ty, item, out)?;
            }
        }
        TypeDef::Struct { name, fields } => {
            let val_fields = match val {
                CompactValue::Struct(f) => f,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Struct {name}, got {other:?}"
                    )));
                }
            };
            for field in fields {
                let fv = val_fields
                    .iter()
                    .find(|(k, _)| k == &field.name)
                    .map(|(_, v)| v)
                    .ok_or_else(|| {
                        RuntimeError::InvalidValue(format!(
                            "missing field `{}` on struct `{name}`",
                            field.name
                        ))
                    })?;
                encode_value_atoms(&field.ty, fv, out)?;
            }
        }
    }
    Ok(())
}

/// Decode a FAB [`AlignedValue`] back into a typed [`CompactValue`].
pub fn aligned_to_value(ty: &TypeDef, av: &AlignedValue) -> Result<CompactValue, RuntimeError> {
    let mut cursor = 0usize;
    let val = decode_value_atoms(ty, &av.value.0, &mut cursor)?;
    Ok(val)
}

fn next_atom<'a>(atoms: &'a [ValueAtom], cursor: &mut usize) -> Result<&'a [u8], RuntimeError> {
    let atom = atoms
        .get(*cursor)
        .ok_or_else(|| RuntimeError::LedgerDecode(format!("missing FAB atom at index {cursor}")))?;
    *cursor += 1;
    Ok(&atom.0)
}

fn decode_value_atoms(
    ty: &TypeDef,
    atoms: &[ValueAtom],
    cursor: &mut usize,
) -> Result<CompactValue, RuntimeError> {
    match ty {
        TypeDef::Field => {
            let raw = next_atom(atoms, cursor)?;
            Ok(CompactValue::Field(crypto::fr_from_le_bytes(raw)?))
        }
        TypeDef::Boolean => {
            let raw = next_atom(atoms, cursor)?;
            Ok(CompactValue::Bool(raw.first().copied().unwrap_or(0) != 0))
        }
        TypeDef::Uint { .. } => {
            let raw = next_atom(atoms, cursor)?;
            Ok(CompactValue::Uint(BigUint::from_bytes_le(raw)))
        }
        TypeDef::Bytes { len } => {
            let raw = next_atom(atoms, cursor)?;
            let mut buf = vec![0u8; *len as usize];
            let copy_len = raw.len().min(buf.len());
            buf[..copy_len].copy_from_slice(&raw[..copy_len]);
            Ok(CompactValue::Bytes(buf))
        }
        TypeDef::Contract { .. } => {
            let raw = next_atom(atoms, cursor)?;
            let mut addr = [0u8; 32];
            let copy_len = raw.len().min(32);
            addr[..copy_len].copy_from_slice(&raw[..copy_len]);
            Ok(CompactValue::Contract(addr))
        }
        TypeDef::Enum { .. } => {
            let raw = next_atom(atoms, cursor)?;
            Ok(CompactValue::Enum(u32::from(
                raw.first().copied().unwrap_or(0),
            )))
        }
        TypeDef::CurveField { field } => {
            if *field == CurveFieldKind::JubjubScalar {
                let raw = next_atom(atoms, cursor)?;
                let v = BigUint::from_bytes_le(raw);
                Ok(CompactValue::CurveField(*field, v))
            } else {
                let n = foreign_field_batch_bits(*field).len();
                let mut natives = Vec::with_capacity(n);
                for _ in 0..n {
                    let raw = next_atom(atoms, cursor)?;
                    natives.push(crypto::fr_from_le_bytes(raw)?);
                }
                let v = foreign_field_from_natives(*field, &natives)?;
                Ok(CompactValue::CurveField(*field, v))
            }
        }
        TypeDef::CurvePoint { curve } => match curve {
            CurveKind::Jubjub => {
                let x = crypto::fr_from_le_bytes(next_atom(atoms, cursor)?)?;
                let y = crypto::fr_from_le_bytes(next_atom(atoms, cursor)?)?;
                Ok(CompactValue::JubjubPoint(x, y))
            }
            CurveKind::Secp256k1 | CurveKind::Secp256r1 => {
                let base = match curve {
                    CurveKind::Secp256k1 => CurveFieldKind::Secp256k1Base,
                    CurveKind::Secp256r1 => CurveFieldKind::Secp256r1Base,
                    _ => unreachable!(),
                };
                let count = 2 * foreign_field_batch_bits(base).len() + 1;
                let mut natives = Vec::with_capacity(count);
                for _ in 0..count {
                    natives.push(crypto::fr_from_le_bytes(next_atom(atoms, cursor)?)?);
                }
                Ok(CompactValue::WeierstrassPoint(
                    *curve,
                    weierstrass_from_natives(*curve, &natives)?,
                ))
            }
            CurveKind::Curve25519 => {
                let count = 2 * foreign_field_batch_bits(CurveFieldKind::Curve25519Base).len();
                let mut natives = Vec::with_capacity(count);
                for _ in 0..count {
                    natives.push(crypto::fr_from_le_bytes(next_atom(atoms, cursor)?)?);
                }
                Ok(CompactValue::Curve25519Point(ed25519_from_natives(
                    &natives,
                )?))
            }
        },
        TypeDef::Opaque { ts_type } => {
            let raw = next_atom(atoms, cursor)?;
            if ts_type == "string" {
                let s = String::from_utf8_lossy(raw).into_owned();
                Ok(CompactValue::Opaque(OpaqueValue::string(s)))
            } else {
                Ok(CompactValue::Opaque(OpaqueValue::bytes(raw.to_vec())))
            }
        }
        TypeDef::Vector { len, element } => {
            let mut items = Vec::with_capacity(*len as usize);
            for _ in 0..*len {
                items.push(decode_value_atoms(element, atoms, cursor)?);
            }
            Ok(CompactValue::Vector(items))
        }
        TypeDef::Tuple { elements } => {
            let mut items = Vec::with_capacity(elements.len());
            for elem_ty in elements {
                items.push(decode_value_atoms(elem_ty, atoms, cursor)?);
            }
            Ok(CompactValue::Tuple(items))
        }
        TypeDef::Struct { fields, .. } => {
            let mut out = Vec::with_capacity(fields.len());
            for field in fields {
                let v = decode_value_atoms(&field.ty, atoms, cursor)?;
                out.push((field.name.clone(), v));
            }
            Ok(CompactValue::Struct(out))
        }
    }
}

/// Flatten a [`CompactValue`] into its SSA [`WireVal`] sequence and off-circuit [`OpaqueValue`] handles.
///
/// Mirrors `compact-codegen-ts/src/mir.rs::emit_unpack_type`.
pub fn unpack_value_to_wires(
    ty: &TypeDef,
    val: &CompactValue,
    wires: &mut Vec<WireVal>,
    hosts: &mut Vec<OpaqueValue>,
) -> Result<(), RuntimeError> {
    match ty {
        TypeDef::Field => {
            let f = match val {
                CompactValue::Field(f) => *f,
                CompactValue::Uint(n) => biguint_to_fr(n)?,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Field, got {other:?}"
                    )));
                }
            };
            wires.push(WireVal::Native(f));
        }
        TypeDef::Boolean => {
            wires.push(WireVal::Native(Fr::from(u64::from(val.as_bool()?))));
        }
        TypeDef::Uint { bits } => {
            let n = match val {
                CompactValue::Uint(n) => n.clone(),
                CompactValue::Field(f) => fr_to_biguint(*f),
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Uint<{bits}>, got {other:?}"
                    )));
                }
            };
            if *bits == 0 {
                if n != BigUint::ZERO {
                    return Err(RuntimeError::InvalidValue(format!(
                        "Uint<0> out of range: {n}"
                    )));
                }
            } else if n >= (BigUint::from(1u32) << *bits) {
                return Err(RuntimeError::InvalidValue(format!(
                    "Uint<{bits}> out of range: {n}"
                )));
            }
            wires.push(WireVal::Native(biguint_to_fr(&n)?));
        }
        TypeDef::Enum { variants, .. } => {
            let tag = match val {
                CompactValue::Enum(t) => *t,
                CompactValue::Uint(n) => u32::try_from(n).map_err(|_| {
                    RuntimeError::InvalidValue(format!("enum tag out of range: {n}"))
                })?,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Enum, got {other:?}"
                    )));
                }
            };
            if (tag as usize) >= variants.len() {
                return Err(RuntimeError::InvalidValue(format!(
                    "enum tag {tag} out of range (variants: {})",
                    variants.len()
                )));
            }
            wires.push(WireVal::Native(Fr::from(u64::from(tag))));
        }
        TypeDef::Opaque { .. } => {
            let ov = match val {
                CompactValue::Opaque(o) => o.clone(),
                CompactValue::Bytes(b) => OpaqueValue::bytes(b.clone()),
                _ => OpaqueValue::empty(),
            };
            let raw = ov.raw_bytes().to_vec();
            let compressed = compress_opaque_bytes(&raw);
            hosts.push(ov);
            wires.push(WireVal::Opaque { compressed, raw });
        }
        TypeDef::Bytes { len: 0 } => {
            let bytes = val.as_bytes()?;
            if !bytes.is_empty() {
                return Err(RuntimeError::InvalidValue(format!(
                    "expected Bytes<0>, got {} bytes",
                    bytes.len()
                )));
            }
        }
        TypeDef::Bytes { len } => {
            let bytes = val.as_bytes()?;
            if bytes.len() != *len as usize {
                return Err(RuntimeError::InvalidValue(format!(
                    "expected Bytes<{len}>, got {} bytes",
                    bytes.len()
                )));
            }
            unpack_bytes_chunks(bytes, wires)?;
        }
        TypeDef::Contract { .. } => {
            let addr = val.as_contract()?;
            unpack_bytes_chunks(&addr, wires)?;
        }
        TypeDef::CurveField { field } => {
            let n = match val {
                CompactValue::CurveField(k, n) if k == field => n.clone(),
                CompactValue::Uint(n) => n.clone(),
                CompactValue::Field(f) => fr_to_biguint(*f),
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected {field:?}, got {other:?}"
                    )));
                }
            };
            if &n >= curve_field_modulus(*field) {
                return Err(RuntimeError::InvalidValue(format!(
                    "{field:?} value out of range: {n}"
                )));
            }
            wires.push(WireVal::CurveField(*field, n));
        }
        TypeDef::CurvePoint { curve } => match (curve, val) {
            (CurveKind::Jubjub, CompactValue::JubjubPoint(x, y)) => {
                wires.push(WireVal::JubjubPoint(*x, *y));
            }
            (CurveKind::Secp256k1 | CurveKind::Secp256r1, CompactValue::WeierstrassPoint(c, p))
                if c == curve =>
            {
                wires.push(WireVal::WeierstrassPoint(*c, p.clone()));
            }
            (CurveKind::Curve25519, CompactValue::Curve25519Point(p)) => {
                wires.push(WireVal::Curve25519Point(p.clone()));
            }
            (_, other) => {
                return Err(RuntimeError::TypeMismatch(format!(
                    "expected {curve:?} point, got {other:?}"
                )));
            }
        },
        TypeDef::Vector { len, element } => {
            let items = match val {
                CompactValue::Vector(v) => v,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Vector<{len}>, got {other:?}"
                    )));
                }
            };
            if items.len() != *len as usize {
                return Err(RuntimeError::InvalidValue(format!(
                    "expected Vector<{len}>, got {} elements",
                    items.len()
                )));
            }
            for item in items {
                unpack_value_to_wires(element, item, wires, hosts)?;
            }
        }
        TypeDef::Tuple { elements } => {
            let items = match val {
                CompactValue::Tuple(v) => v,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Tuple({}), got {other:?}",
                        elements.len()
                    )));
                }
            };
            if items.len() != elements.len() {
                return Err(RuntimeError::InvalidValue(format!(
                    "expected Tuple({}), got {} elements",
                    elements.len(),
                    items.len()
                )));
            }
            for (elem_ty, item) in elements.iter().zip(items.iter()) {
                unpack_value_to_wires(elem_ty, item, wires, hosts)?;
            }
        }
        TypeDef::Struct { name, fields } => {
            let val_fields = match val {
                CompactValue::Struct(f) => f,
                other => {
                    return Err(RuntimeError::TypeMismatch(format!(
                        "expected Struct {name}, got {other:?}"
                    )));
                }
            };
            for field in fields {
                let fv = val_fields
                    .iter()
                    .find(|(k, _)| k == &field.name)
                    .map(|(_, v)| v)
                    .ok_or_else(|| {
                        RuntimeError::InvalidValue(format!(
                            "missing field `{}` on struct `{name}`",
                            field.name
                        ))
                    })?;
                unpack_value_to_wires(&field.ty, fv, wires, hosts)?;
            }
        }
    }
    Ok(())
}

/// Split fixed-length bytes into Compact's ZKIR wire order: high remainder chunk first,
/// then full 31-byte LE chunks in reverse order.
pub fn unpack_bytes_chunks(bytes: &[u8], wires: &mut Vec<WireVal>) -> Result<(), RuntimeError> {
    let n = bytes.len();
    let fb = FIELD_BYTES as usize;
    let rem = n % fb;
    let full = n / fb;
    if rem > 0 {
        let f = crypto::fr_from_le_bytes(&bytes[full * fb..full * fb + rem])?;
        wires.push(WireVal::Native(f));
    }
    for c in (0..full).rev() {
        let f = crypto::fr_from_le_bytes(&bytes[c * fb..(c + 1) * fb])?;
        wires.push(WireVal::Native(f));
    }
    Ok(())
}

/// Reassemble a typed [`CompactValue`] from SSA [`WireVal`]s and [`OpaqueValue`] handles.
pub fn repack_wires_to_value(
    ty: &TypeDef,
    wires: &[WireVal],
    hosts: &[OpaqueValue],
) -> Result<CompactValue, RuntimeError> {
    let mut w_idx = 0usize;
    let mut h_idx = 0usize;
    repack_inner(ty, wires, hosts, &mut w_idx, &mut h_idx)
}

fn take_wire(wires: &[WireVal], w_idx: &mut usize) -> WireVal {
    let v = wires
        .get(*w_idx)
        .cloned()
        .unwrap_or_else(|| WireVal::Native(Fr::from(0u64)));
    *w_idx += 1;
    v
}

fn repack_inner(
    ty: &TypeDef,
    wires: &[WireVal],
    hosts: &[OpaqueValue],
    w_idx: &mut usize,
    h_idx: &mut usize,
) -> Result<CompactValue, RuntimeError> {
    match ty {
        TypeDef::Field => {
            let f = take_wire(wires, w_idx).as_native()?;
            Ok(CompactValue::Field(f))
        }
        TypeDef::Boolean => {
            let b = take_wire(wires, w_idx).is_truthy()?;
            Ok(CompactValue::Bool(b))
        }
        TypeDef::Uint { .. } => {
            let n = take_wire(wires, w_idx).as_biguint()?;
            Ok(CompactValue::Uint(n))
        }
        TypeDef::Enum { .. } => {
            let n = take_wire(wires, w_idx).as_biguint()?;
            let tag = u32::try_from(&n)
                .map_err(|_| RuntimeError::InvalidValue(format!("enum tag out of range: {n}")))?;
            Ok(CompactValue::Enum(tag))
        }
        TypeDef::Opaque { .. } => {
            let ov = hosts
                .get(*h_idx)
                .cloned()
                .unwrap_or_else(OpaqueValue::empty);
            *h_idx += 1;
            *w_idx += 1;
            Ok(CompactValue::Opaque(ov))
        }
        TypeDef::Bytes { len: 0 } => Ok(CompactValue::Bytes(Vec::new())),
        TypeDef::Bytes { len } => {
            let bytes = repack_bytes_chunks(*len as usize, wires, w_idx)?;
            Ok(CompactValue::Bytes(bytes))
        }
        TypeDef::Contract { .. } => {
            let bytes = repack_bytes_chunks(32, wires, w_idx)?;
            let mut addr = [0u8; 32];
            addr.copy_from_slice(&bytes);
            Ok(CompactValue::Contract(addr))
        }
        TypeDef::CurveField { field } => {
            let n = take_wire(wires, w_idx).as_biguint()?;
            Ok(CompactValue::CurveField(*field, n))
        }
        TypeDef::CurvePoint { curve } => match (curve, take_wire(wires, w_idx)) {
            (CurveKind::Jubjub, WireVal::JubjubPoint(x, y)) => Ok(CompactValue::JubjubPoint(x, y)),
            (CurveKind::Secp256k1 | CurveKind::Secp256r1, WireVal::WeierstrassPoint(c, p))
                if c == *curve =>
            {
                Ok(CompactValue::WeierstrassPoint(c, p))
            }
            (CurveKind::Curve25519, WireVal::Curve25519Point(p)) => {
                Ok(CompactValue::Curve25519Point(p))
            }
            (_, other) => Err(RuntimeError::TypeMismatch(format!(
                "expected {curve:?} point wire, got {other:?}"
            ))),
        },
        TypeDef::Vector { len, element } => {
            let mut out = Vec::with_capacity(*len as usize);
            for _ in 0..*len {
                out.push(repack_inner(element, wires, hosts, w_idx, h_idx)?);
            }
            Ok(CompactValue::Vector(out))
        }
        TypeDef::Tuple { elements } => {
            let mut out = Vec::with_capacity(elements.len());
            for elem_ty in elements {
                out.push(repack_inner(elem_ty, wires, hosts, w_idx, h_idx)?);
            }
            Ok(CompactValue::Tuple(out))
        }
        TypeDef::Struct { fields, .. } => {
            let mut out = Vec::with_capacity(fields.len());
            for field in fields {
                let v = repack_inner(&field.ty, wires, hosts, w_idx, h_idx)?;
                out.push((field.name.clone(), v));
            }
            Ok(CompactValue::Struct(out))
        }
    }
}

fn repack_bytes_chunks(
    len: usize,
    wires: &[WireVal],
    w_idx: &mut usize,
) -> Result<Vec<u8>, RuntimeError> {
    let fb = FIELD_BYTES as usize;
    let rem = len % fb;
    let full = len / fb;
    let stray = if rem > 0 {
        Some((take_wire(wires, w_idx).as_native()?, rem))
    } else {
        None
    };
    let mut full_vals = Vec::with_capacity(full);
    for _ in 0..full {
        full_vals.push(take_wire(wires, w_idx).as_native()?);
    }
    let mut buf = vec![0u8; len];
    let mut off = 0usize;
    for fv in full_vals.into_iter().rev() {
        let chunk = fr_to_fixed_le_bytes(fv, fb)?;
        buf[off..off + fb].copy_from_slice(&chunk);
        off += fb;
    }
    if let Some((sv, slen)) = stray {
        let chunk = fr_to_fixed_le_bytes(sv, slen)?;
        buf[off..off + slen].copy_from_slice(&chunk);
    }
    Ok(buf)
}
