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

//! FAB `AlignedValue` codecs and SSA wire packing/unpacking for [`CompactValue`].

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
    biguint_to_fixed_le_bytes, biguint_to_fr, curve_field_modulus, ed25519_from_natives,
    ed25519_to_natives, foreign_field_batch_bits, foreign_field_from_natives,
    foreign_field_to_natives, fr_to_biguint, fr_to_fixed_le_bytes, trim_trailing_zeros,
    weierstrass_from_natives, weierstrass_to_natives,
};
use crate::value::{CompactValue, OpaqueValue};
use crate::wire::{WireVal, compress_opaque_bytes};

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
