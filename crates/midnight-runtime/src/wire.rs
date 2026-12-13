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

//! Typed SSA wire registers (`WireVal`) and wire-level arithmetic/encoding helpers.

use compact_ir::{AlignmentAtom, CurveFieldKind, CurveKind, FIELD_BYTES, Val, WireType};
use midnight_core::crypto;
use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::hash::transient_commit as tc_transient_commit;
use num_bigint::BigUint;

use crate::RuntimeError;
use crate::field::{
    EdwardsPoint, WeierstrassPoint, biguint_to_embedded_fr, biguint_to_fixed_le_bytes,
    biguint_to_fr, curve_field_modulus, ed25519_add, ed25519_from_coords, ed25519_from_natives,
    ed25519_mul, ed25519_mul_generator, ed25519_neg, ed25519_to_natives,
    foreign_field_from_natives, foreign_field_to_natives, fr_to_biguint, fr_to_fixed_le_bytes,
    i128_to_fr, jubjub_from_coords, mod_add, mod_inv, mod_mul, mod_neg, native_modulus,
    weierstrass_add, weierstrass_from_coords, weierstrass_from_natives, weierstrass_mul,
    weierstrass_mul_generator, weierstrass_neg, weierstrass_to_natives,
};

/// Compute Midnight's canonical `AlignmentAtom::Compress` field representation for opaque bytes:
/// `0` when empty, else `transient_commit(raw, raw.len())`.
pub fn compress_opaque_bytes(raw: &[u8]) -> Fr {
    if raw.is_empty() {
        Fr::from(0u64)
    } else {
        tc_transient_commit(raw, Fr::from(raw.len() as u64))
    }
}

/// Runtime value held in an SSA circuit wire register.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireVal {
    Native(Fr),
    Bytes(Vec<u8>),
    /// Opaque value carrying both its ZKIR compressed `Fr` and raw FAB bytes for ledger cells.
    Opaque {
        compressed: Fr,
        raw: Vec<u8>,
    },
    CurveField(CurveFieldKind, BigUint),
    JubjubPoint(Fr, Fr),
    WeierstrassPoint(CurveKind, WeierstrassPoint),
    Curve25519Point(EdwardsPoint),
}

impl WireVal {
    /// Zero / identity default value for a wire of type `wt`.
    pub fn default_for(wt: WireType) -> Self {
        match wt {
            WireType::Native => Self::Native(Fr::from(0u64)),
            WireType::JubjubScalar => Self::CurveField(CurveFieldKind::JubjubScalar, BigUint::ZERO),
            WireType::Secp256k1Base => {
                Self::CurveField(CurveFieldKind::Secp256k1Base, BigUint::ZERO)
            }
            WireType::Secp256k1Scalar => {
                Self::CurveField(CurveFieldKind::Secp256k1Scalar, BigUint::ZERO)
            }
            WireType::Secp256r1Base => {
                Self::CurveField(CurveFieldKind::Secp256r1Base, BigUint::ZERO)
            }
            WireType::Secp256r1Scalar => {
                Self::CurveField(CurveFieldKind::Secp256r1Scalar, BigUint::ZERO)
            }
            WireType::Curve25519Base => {
                Self::CurveField(CurveFieldKind::Curve25519Base, BigUint::ZERO)
            }
            WireType::Curve25519Scalar => {
                Self::CurveField(CurveFieldKind::Curve25519Scalar, BigUint::ZERO)
            }
            WireType::JubjubPoint => Self::JubjubPoint(Fr::from(0u64), Fr::from(1u64)),
            WireType::Secp256k1Point => {
                Self::WeierstrassPoint(CurveKind::Secp256k1, WeierstrassPoint::identity())
            }
            WireType::Secp256r1Point => {
                Self::WeierstrassPoint(CurveKind::Secp256r1, WeierstrassPoint::identity())
            }
            WireType::Curve25519Point => Self::Curve25519Point(EdwardsPoint::identity()),
        }
    }

    pub fn as_native(&self) -> Result<Fr, RuntimeError> {
        match self {
            Self::Native(f) => Ok(*f),
            Self::Opaque { compressed, .. } => Ok(*compressed),
            Self::CurveField(CurveFieldKind::JubjubScalar, v) => biguint_to_fr(v),
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected native wire, got {other:?}"
            ))),
        }
    }

    pub fn as_bytes(&self) -> Result<&[u8], RuntimeError> {
        match self {
            Self::Bytes(b) => Ok(b),
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected bytes wire, got {other:?}"
            ))),
        }
    }

    pub fn as_biguint(&self) -> Result<BigUint, RuntimeError> {
        match self {
            Self::Native(f) => Ok(fr_to_biguint(*f)),
            Self::Opaque { compressed, .. } => Ok(fr_to_biguint(*compressed)),
            Self::CurveField(_, v) => Ok(v.clone()),
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected scalar/native wire, got {other:?}"
            ))),
        }
    }

    pub fn is_truthy(&self) -> Result<bool, RuntimeError> {
        let f = self.as_native()?;
        Ok(f != Fr::from(0u64))
    }

    pub fn add(&self, other: &Self) -> Result<Self, RuntimeError> {
        match (self, other) {
            (Self::Native(a), Self::Native(b)) => Ok(Self::Native(*a + *b)),
            (Self::CurveField(k, a), Self::CurveField(k2, b)) if k == k2 => {
                Ok(Self::CurveField(*k, mod_add(a, b, curve_field_modulus(*k))))
            }
            (Self::CurveField(k, a), Self::Native(b))
            | (Self::Native(b), Self::CurveField(k, a)) => {
                let b = fr_to_biguint(*b);
                Ok(Self::CurveField(
                    *k,
                    mod_add(a, &b, curve_field_modulus(*k)),
                ))
            }
            (Self::JubjubPoint(ax, ay), Self::JubjubPoint(bx, by)) => {
                let (x, y) = crypto::ec_add((*ax, *ay), (*bx, *by))?;
                Ok(Self::JubjubPoint(x, y))
            }
            (Self::WeierstrassPoint(c1, a), Self::WeierstrassPoint(c2, b)) if c1 == c2 => {
                Ok(Self::WeierstrassPoint(*c1, weierstrass_add(*c1, a, b)?))
            }
            (Self::Curve25519Point(a), Self::Curve25519Point(b)) => {
                Ok(Self::Curve25519Point(ed25519_add(a, b)?))
            }
            (a, b) => Err(RuntimeError::TypeMismatch(format!(
                "cannot add {a:?} and {b:?}"
            ))),
        }
    }

    pub fn mul(&self, other: &Self) -> Result<Self, RuntimeError> {
        match (self, other) {
            (Self::Native(a), Self::Native(b)) => Ok(Self::Native(*a * *b)),
            (Self::CurveField(k, a), Self::CurveField(k2, b)) if k == k2 => {
                Ok(Self::CurveField(*k, mod_mul(a, b, curve_field_modulus(*k))))
            }
            (Self::CurveField(k, a), Self::Native(b))
            | (Self::Native(b), Self::CurveField(k, a)) => {
                let b = fr_to_biguint(*b);
                Ok(Self::CurveField(
                    *k,
                    mod_mul(a, &b, curve_field_modulus(*k)),
                ))
            }
            (a, b) => Err(RuntimeError::TypeMismatch(format!(
                "cannot multiply {a:?} and {b:?}"
            ))),
        }
    }

    pub fn neg(&self) -> Result<Self, RuntimeError> {
        match self {
            Self::Native(a) => Ok(Self::Native(-*a)),
            Self::CurveField(k, a) => Ok(Self::CurveField(*k, mod_neg(a, curve_field_modulus(*k)))),
            Self::JubjubPoint(x, y) => {
                let (nx, ny) = crypto::ec_neg((*x, *y))?;
                Ok(Self::JubjubPoint(nx, ny))
            }
            Self::WeierstrassPoint(c, p) => Ok(Self::WeierstrassPoint(*c, weierstrass_neg(*c, p))),
            Self::Curve25519Point(p) => Ok(Self::Curve25519Point(ed25519_neg(p))),
            other => Err(RuntimeError::TypeMismatch(format!(
                "cannot negate {other:?}"
            ))),
        }
    }

    pub fn inv(&self) -> Result<Self, RuntimeError> {
        match self {
            Self::Native(a) => {
                let inv = mod_inv(&fr_to_biguint(*a), native_modulus())?;
                Ok(Self::Native(biguint_to_fr(&inv)?))
            }
            Self::CurveField(k, a) => {
                Ok(Self::CurveField(*k, mod_inv(a, curve_field_modulus(*k))?))
            }
            other => Err(RuntimeError::TypeMismatch(format!(
                "cannot invert {other:?}"
            ))),
        }
    }

    pub fn eq_wire(&self, other: &Self) -> Result<bool, RuntimeError> {
        match (self, other) {
            (Self::Native(a), Self::Native(b)) => Ok(a == b),
            (Self::Opaque { compressed: a, .. }, Self::Opaque { compressed: b, .. }) => Ok(a == b),
            (Self::Opaque { compressed: a, .. }, Self::Native(b))
            | (Self::Native(b), Self::Opaque { compressed: a, .. }) => Ok(a == b),
            (Self::CurveField(k1, a), Self::CurveField(k2, b)) if k1 == k2 => Ok(a == b),
            (Self::CurveField(_, a), Self::Native(b))
            | (Self::Native(b), Self::CurveField(_, a)) => Ok(*a == fr_to_biguint(*b)),
            (Self::JubjubPoint(ax, ay), Self::JubjubPoint(bx, by)) => Ok(ax == bx && ay == by),
            (Self::WeierstrassPoint(c1, a), Self::WeierstrassPoint(c2, b)) if c1 == c2 => {
                if a.identity || b.identity {
                    Ok(a.identity == b.identity)
                } else {
                    Ok(a.x == b.x && a.y == b.y)
                }
            }
            (Self::Curve25519Point(a), Self::Curve25519Point(b)) => Ok(a == b),
            (Self::Bytes(a), Self::Bytes(b)) => Ok(a == b),
            (a, b) => Err(RuntimeError::TypeMismatch(format!(
                "cannot compare {a:?} and {b:?}"
            ))),
        }
    }

    pub fn ec_mul(&self, scalar: &Self) -> Result<Self, RuntimeError> {
        let k = scalar.as_biguint()?;
        match self {
            Self::JubjubPoint(x, y) => {
                let s = biguint_to_embedded_fr(&k)?;
                let (rx, ry) = crypto::ec_mul((*x, *y), s)?;
                Ok(Self::JubjubPoint(rx, ry))
            }
            Self::WeierstrassPoint(c, p) => {
                Ok(Self::WeierstrassPoint(*c, weierstrass_mul(*c, p, &k)?))
            }
            Self::Curve25519Point(p) => Ok(Self::Curve25519Point(ed25519_mul(p, &k)?)),
            other => Err(RuntimeError::TypeMismatch(format!(
                "ec_mul expects curve point, got {other:?}"
            ))),
        }
    }

    pub fn ec_mul_generator(scalar: &Self) -> Result<Self, RuntimeError> {
        match scalar {
            Self::CurveField(CurveFieldKind::Secp256k1Scalar, k) => Ok(Self::WeierstrassPoint(
                CurveKind::Secp256k1,
                weierstrass_mul_generator(CurveKind::Secp256k1, k)?,
            )),
            Self::CurveField(CurveFieldKind::Secp256r1Scalar, k) => Ok(Self::WeierstrassPoint(
                CurveKind::Secp256r1,
                weierstrass_mul_generator(CurveKind::Secp256r1, k)?,
            )),
            Self::CurveField(CurveFieldKind::Curve25519Scalar, k) => {
                Ok(Self::Curve25519Point(ed25519_mul_generator(k)?))
            }
            Self::CurveField(CurveFieldKind::JubjubScalar, k) => {
                let s = biguint_to_embedded_fr(k)?;
                let (x, y) = crypto::ec_mul_generator(s);
                Ok(Self::JubjubPoint(x, y))
            }
            Self::Native(f) => {
                let s = biguint_to_embedded_fr(&fr_to_biguint(*f))?;
                let (x, y) = crypto::ec_mul_generator(s);
                Ok(Self::JubjubPoint(x, y))
            }
            other => Err(RuntimeError::TypeMismatch(format!(
                "ec_mul_generator expects scalar, got {other:?}"
            ))),
        }
    }

    pub fn into_coordinates(&self) -> Result<(Self, Self), RuntimeError> {
        match self {
            Self::JubjubPoint(x, y) => Ok((Self::Native(*x), Self::Native(*y))),
            Self::WeierstrassPoint(c, p) => {
                if p.identity {
                    return Err(RuntimeError::InvalidValue(format!(
                        "cannot extract coordinates of {c:?} identity point"
                    )));
                }
                let base = match c {
                    CurveKind::Secp256k1 => CurveFieldKind::Secp256k1Base,
                    CurveKind::Secp256r1 => CurveFieldKind::Secp256r1Base,
                    _ => unreachable!(),
                };
                Ok((
                    Self::CurveField(base, p.x.clone()),
                    Self::CurveField(base, p.y.clone()),
                ))
            }
            Self::Curve25519Point(p) => Ok((
                Self::CurveField(CurveFieldKind::Curve25519Base, p.x.clone()),
                Self::CurveField(CurveFieldKind::Curve25519Base, p.y.clone()),
            )),
            other => Err(RuntimeError::TypeMismatch(format!(
                "into_coordinates expects curve point, got {other:?}"
            ))),
        }
    }

    pub fn from_coordinates(x: &Self, y: &Self) -> Result<Self, RuntimeError> {
        match (x, y) {
            (Self::Native(fx), Self::Native(fy)) => {
                let (vx, vy) = jubjub_from_coords(*fx, *fy)?;
                Ok(Self::JubjubPoint(vx, vy))
            }
            (
                Self::CurveField(CurveFieldKind::Secp256k1Base, bx),
                Self::CurveField(CurveFieldKind::Secp256k1Base, by),
            ) => Ok(Self::WeierstrassPoint(
                CurveKind::Secp256k1,
                weierstrass_from_coords(CurveKind::Secp256k1, bx.clone(), by.clone())?,
            )),
            (
                Self::CurveField(CurveFieldKind::Secp256r1Base, bx),
                Self::CurveField(CurveFieldKind::Secp256r1Base, by),
            ) => Ok(Self::WeierstrassPoint(
                CurveKind::Secp256r1,
                weierstrass_from_coords(CurveKind::Secp256r1, bx.clone(), by.clone())?,
            )),
            (
                Self::CurveField(CurveFieldKind::Curve25519Base, bx),
                Self::CurveField(CurveFieldKind::Curve25519Base, by),
            ) => Ok(Self::Curve25519Point(ed25519_from_coords(
                bx.clone(),
                by.clone(),
            )?)),
            (a, b) => Err(RuntimeError::TypeMismatch(format!(
                "from_coordinates mismatch: {a:?}, {b:?}"
            ))),
        }
    }

    /// Encode this wire into its ZKIR native `Fr` representation (`Instruction::Encode`).
    pub fn encode_to_natives(&self) -> Result<Vec<Fr>, RuntimeError> {
        match self {
            Self::Native(f) => Ok(vec![*f]),
            Self::Opaque { compressed, .. } => Ok(vec![*compressed]),
            Self::CurveField(k, v) => foreign_field_to_natives(*k, v),
            Self::JubjubPoint(x, y) => Ok(vec![*x, *y]),
            Self::WeierstrassPoint(c, p) => weierstrass_to_natives(*c, p),
            Self::Curve25519Point(p) => ed25519_to_natives(p),
            Self::Bytes(_) => Err(RuntimeError::TypeMismatch(
                "cannot Encode raw bytes wire directly".into(),
            )),
        }
    }

    /// Reconstruct a typed wire from its ZKIR native `Fr` encoding.
    pub fn decode_from_natives(wt: WireType, natives: &[Fr]) -> Result<Self, RuntimeError> {
        match wt {
            WireType::Native => {
                if natives.len() != 1 {
                    return Err(RuntimeError::InvalidValue(format!(
                        "expected 1 native, got {}",
                        natives.len()
                    )));
                }
                Ok(Self::Native(natives[0]))
            }
            WireType::JubjubScalar => Ok(Self::CurveField(
                CurveFieldKind::JubjubScalar,
                foreign_field_from_natives(CurveFieldKind::JubjubScalar, natives)?,
            )),
            WireType::Secp256k1Base => Ok(Self::CurveField(
                CurveFieldKind::Secp256k1Base,
                foreign_field_from_natives(CurveFieldKind::Secp256k1Base, natives)?,
            )),
            WireType::Secp256k1Scalar => Ok(Self::CurveField(
                CurveFieldKind::Secp256k1Scalar,
                foreign_field_from_natives(CurveFieldKind::Secp256k1Scalar, natives)?,
            )),
            WireType::Secp256r1Base => Ok(Self::CurveField(
                CurveFieldKind::Secp256r1Base,
                foreign_field_from_natives(CurveFieldKind::Secp256r1Base, natives)?,
            )),
            WireType::Secp256r1Scalar => Ok(Self::CurveField(
                CurveFieldKind::Secp256r1Scalar,
                foreign_field_from_natives(CurveFieldKind::Secp256r1Scalar, natives)?,
            )),
            WireType::Curve25519Base => Ok(Self::CurveField(
                CurveFieldKind::Curve25519Base,
                foreign_field_from_natives(CurveFieldKind::Curve25519Base, natives)?,
            )),
            WireType::Curve25519Scalar => Ok(Self::CurveField(
                CurveFieldKind::Curve25519Scalar,
                foreign_field_from_natives(CurveFieldKind::Curve25519Scalar, natives)?,
            )),
            WireType::JubjubPoint => {
                if natives.len() != 2 {
                    return Err(RuntimeError::InvalidValue(format!(
                        "expected 2 natives for JubjubPoint, got {}",
                        natives.len()
                    )));
                }
                Ok(Self::JubjubPoint(natives[0], natives[1]))
            }
            WireType::Secp256k1Point => Ok(Self::WeierstrassPoint(
                CurveKind::Secp256k1,
                weierstrass_from_natives(CurveKind::Secp256k1, natives)?,
            )),
            WireType::Secp256r1Point => Ok(Self::WeierstrassPoint(
                CurveKind::Secp256r1,
                weierstrass_from_natives(CurveKind::Secp256r1, natives)?,
            )),
            WireType::Curve25519Point => Ok(Self::Curve25519Point(ed25519_from_natives(natives)?)),
        }
    }

    /// Decode a wire from little-endian bytes (`Instr::FromBytes`).
    pub fn from_le_bytes(wt: WireType, bytes: &[u8]) -> Result<Self, RuntimeError> {
        let v = BigUint::from_bytes_le(bytes);
        match wt {
            WireType::Native => Ok(Self::Native(biguint_to_fr(&v)?)),
            WireType::JubjubScalar => Ok(Self::CurveField(
                CurveFieldKind::JubjubScalar,
                v % curve_field_modulus(CurveFieldKind::JubjubScalar),
            )),
            WireType::Secp256k1Base => Ok(Self::CurveField(
                CurveFieldKind::Secp256k1Base,
                v % curve_field_modulus(CurveFieldKind::Secp256k1Base),
            )),
            WireType::Secp256k1Scalar => Ok(Self::CurveField(
                CurveFieldKind::Secp256k1Scalar,
                v % curve_field_modulus(CurveFieldKind::Secp256k1Scalar),
            )),
            WireType::Secp256r1Base => Ok(Self::CurveField(
                CurveFieldKind::Secp256r1Base,
                v % curve_field_modulus(CurveFieldKind::Secp256r1Base),
            )),
            WireType::Secp256r1Scalar => Ok(Self::CurveField(
                CurveFieldKind::Secp256r1Scalar,
                v % curve_field_modulus(CurveFieldKind::Secp256r1Scalar),
            )),
            WireType::Curve25519Base => Ok(Self::CurveField(
                CurveFieldKind::Curve25519Base,
                v % curve_field_modulus(CurveFieldKind::Curve25519Base),
            )),
            WireType::Curve25519Scalar => Ok(Self::CurveField(
                CurveFieldKind::Curve25519Scalar,
                v % curve_field_modulus(CurveFieldKind::Curve25519Scalar),
            )),
            other => Err(RuntimeError::TypeMismatch(format!(
                "FromBytes unsupported for {other:?}"
            ))),
        }
    }

    /// Convert this wire into 32-byte little-endian representation (`Instr::ToBytes`).
    pub fn to_le_bytes_32(&self) -> Result<Vec<u8>, RuntimeError> {
        match self {
            Self::Native(f) => Ok(crypto::fr_to_le_bytes(*f).to_vec()),
            Self::CurveField(_, v) => biguint_to_fixed_le_bytes(v, 32),
            other => Err(RuntimeError::TypeMismatch(format!(
                "ToBytes unsupported for {other:?}"
            ))),
        }
    }
}

/// Evaluate an SSA [`Val`] against the register file `wires`.
pub fn eval_val(val: &Val, wires: &[Option<WireVal>]) -> Result<WireVal, RuntimeError> {
    match val {
        Val::Var { id } => wires
            .get(id.0 as usize)
            .and_then(|slot| slot.clone())
            .ok_or(RuntimeError::UninitializedWire(id.0)),
        Val::Imm { value } => Ok(WireVal::Native(i128_to_fr(*value))),
        Val::ImmBytes { bytes } => Ok(WireVal::Native(
            crypto::fr_from_le_bytes(bytes).map_err(RuntimeError::from)?,
        )),
    }
}

/// Pack MIR `values` according to `alignment` into raw byte atoms (one `Vec<u8>` per atom).
///
/// Mirrors `compact-codegen-ts/src/mir.rs::emit_atom_bytes`.
pub fn pack_alignment_atoms(
    alignment: &[AlignmentAtom],
    values: &[Val],
    wires: &[Option<WireVal>],
) -> Result<Vec<Vec<u8>>, RuntimeError> {
    let mut cursor = 0usize;
    let mut out = Vec::with_capacity(alignment.len());
    for atom in alignment {
        match *atom {
            AlignmentAtom::Field => {
                let f = match values.get(cursor) {
                    Some(v) => eval_val(v, wires)?.as_native()?,
                    None => Fr::from(0u64),
                };
                cursor += 1;
                out.push(crypto::fr_to_le_bytes(f).to_vec());
            }
            AlignmentAtom::Compress => {
                let raw = match values.get(cursor) {
                    Some(v) => match eval_val(v, wires)? {
                        WireVal::Opaque { raw, .. } => raw,
                        WireVal::Bytes(b) => b,
                        WireVal::Native(f) if f == Fr::from(0u64) => Vec::new(),
                        WireVal::Native(f) => crypto::fr_to_le_bytes(f).to_vec(),
                        other => {
                            return Err(RuntimeError::TypeMismatch(format!(
                                "expected Opaque/Native wire for Compress atom, got {other:?}"
                            )));
                        }
                    },
                    None => Vec::new(),
                };
                cursor += 1;
                out.push(raw);
            }
            AlignmentAtom::Bytes { len: 0 } => {
                out.push(Vec::new());
            }
            AlignmentAtom::Bytes { len } => {
                let rem = len % FIELD_BYTES;
                let full = (len / FIELD_BYTES) as usize;
                let stray = if rem > 0 {
                    let f = match values.get(cursor) {
                        Some(v) => eval_val(v, wires)?.as_native()?,
                        None => Fr::from(0u64),
                    };
                    cursor += 1;
                    Some((f, rem as usize))
                } else {
                    None
                };
                let mut full_vals = Vec::with_capacity(full);
                for _ in 0..full {
                    let f = match values.get(cursor) {
                        Some(v) => eval_val(v, wires)?.as_native()?,
                        None => Fr::from(0u64),
                    };
                    cursor += 1;
                    full_vals.push(f);
                }
                let mut buf = vec![0u8; len as usize];
                let mut off = 0usize;
                for fv in full_vals.into_iter().rev() {
                    let chunk = fr_to_fixed_le_bytes(fv, FIELD_BYTES as usize)?;
                    buf[off..off + FIELD_BYTES as usize].copy_from_slice(&chunk);
                    off += FIELD_BYTES as usize;
                }
                if let Some((sv, slen)) = stray {
                    let chunk = fr_to_fixed_le_bytes(sv, slen)?;
                    buf[off..off + slen].copy_from_slice(&chunk);
                }
                out.push(buf);
            }
        }
    }
    Ok(out)
}
