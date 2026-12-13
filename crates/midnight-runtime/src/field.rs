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

//! Native BLS12-381 scalar field (`Fr`), foreign prime fields, and elliptic curve arithmetic
//! matching `midnight-circuits` and ZKIR v3.1 wire encodings.

use std::sync::OnceLock;

use compact_ir::{CurveFieldKind, CurveKind};
use midnight_core::crypto;
use midnight_transient_crypto::curve::{EmbeddedFr, Fr};
use num_bigint::BigUint;

use crate::RuntimeError;

/// BLS12-381 scalar field modulus `r`.
pub fn native_modulus() -> &'static BigUint {
    static MOD: OnceLock<BigUint> = OnceLock::new();
    MOD.get_or_init(|| {
        BigUint::parse_bytes(
            b"73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001",
            16,
        )
        .expect("valid BLS12-381 Fr modulus")
    })
}

/// Convert a native `Fr` to an unsigned `BigUint` in `[0, r)`.
pub fn fr_to_biguint(fr: Fr) -> BigUint {
    BigUint::from_bytes_le(&crypto::fr_to_le_bytes(fr))
}

/// Convert a `BigUint` into `Fr` (must be `< r`).
pub fn biguint_to_fr(v: &BigUint) -> Result<Fr, RuntimeError> {
    if v >= native_modulus() {
        return Err(RuntimeError::InvalidValue(format!(
            "Field value out of range: {v}"
        )));
    }
    let bytes = v.to_bytes_le();
    crypto::fr_from_le_bytes(&bytes).map_err(RuntimeError::from)
}

/// Convert a `BigUint` modulo `r` into `Fr`.
pub fn biguint_to_fr_mod(v: &BigUint) -> Fr {
    let reduced = v % native_modulus();
    let bytes = reduced.to_bytes_le();
    crypto::fr_from_le_bytes(&bytes).expect("reduced value fits in Fr")
}

/// Convert an `i128` MIR immediate into `Fr` (negative values map to `r - |n|`).
pub fn i128_to_fr(n: i128) -> Fr {
    if n >= 0 {
        let lo = n as u128;
        let bytes = lo.to_le_bytes();
        crypto::fr_from_le_bytes(&bytes).expect("u128 fits in Fr")
    } else {
        let abs = n.unsigned_abs();
        let bytes = abs.to_le_bytes();
        let f = crypto::fr_from_le_bytes(&bytes).expect("u128 fits in Fr");
        -f
    }
}

/// Encode `Fr` into fixed-length little-endian bytes, checking it fits in `len` bytes.
pub fn fr_to_fixed_le_bytes(fr: Fr, len: usize) -> Result<Vec<u8>, RuntimeError> {
    let raw = crypto::fr_to_le_bytes(fr);
    if len < 32 && raw[len..].iter().any(|&b| b != 0) {
        return Err(RuntimeError::InvalidValue(format!(
            "Field value {} does not fit in {len} bytes",
            fr_to_biguint(fr)
        )));
    }
    let mut out = vec![0u8; len];
    let copy_len = len.min(32);
    out[..copy_len].copy_from_slice(&raw[..copy_len]);
    Ok(out)
}

/// Encode `BigUint` into fixed-length little-endian bytes, checking it fits in `len` bytes.
pub fn biguint_to_fixed_le_bytes(v: &BigUint, len: usize) -> Result<Vec<u8>, RuntimeError> {
    let raw = v.to_bytes_le();
    if raw.len() > len {
        return Err(RuntimeError::InvalidValue(format!(
            "integer {v} does not fit in {len} bytes"
        )));
    }
    let mut out = vec![0u8; len];
    out[..raw.len()].copy_from_slice(&raw);
    Ok(out)
}

/// Trim trailing zero bytes from a little-endian atom into FAB normal form.
pub fn trim_trailing_zeros(bytes: &[u8]) -> Vec<u8> {
    let mut end = bytes.len();
    while end > 0 && bytes[end - 1] == 0 {
        end -= 1;
    }
    bytes[..end].to_vec()
}

/// Convert a `BigUint` into `EmbeddedFr` (JubJub scalar), validating range.
pub fn biguint_to_embedded_fr(v: &BigUint) -> Result<EmbeddedFr, RuntimeError> {
    let modulus = curve_field_modulus(CurveFieldKind::JubjubScalar);
    if v >= modulus {
        return Err(RuntimeError::InvalidValue(format!(
            "JubjubScalar value out of range: {v}"
        )));
    }
    let bytes = v.to_bytes_le();
    crypto::embedded_fr_from_le_bytes(&bytes).map_err(RuntimeError::from)
}

/// Prime modulus of a Compact curve field.
pub fn curve_field_modulus(kind: CurveFieldKind) -> &'static BigUint {
    match kind {
        CurveFieldKind::JubjubScalar => {
            static M: OnceLock<BigUint> = OnceLock::new();
            M.get_or_init(|| {
                BigUint::parse_bytes(
                    b"0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7",
                    16,
                )
                .unwrap()
            })
        }
        CurveFieldKind::Secp256k1Base => {
            static M: OnceLock<BigUint> = OnceLock::new();
            M.get_or_init(|| {
                BigUint::parse_bytes(
                    b"fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f",
                    16,
                )
                .unwrap()
            })
        }
        CurveFieldKind::Secp256k1Scalar => {
            static M: OnceLock<BigUint> = OnceLock::new();
            M.get_or_init(|| {
                BigUint::parse_bytes(
                    b"fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
                    16,
                )
                .unwrap()
            })
        }
        CurveFieldKind::Secp256r1Base => {
            static M: OnceLock<BigUint> = OnceLock::new();
            M.get_or_init(|| {
                BigUint::parse_bytes(
                    b"ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
                    16,
                )
                .unwrap()
            })
        }
        CurveFieldKind::Secp256r1Scalar => {
            static M: OnceLock<BigUint> = OnceLock::new();
            M.get_or_init(|| {
                BigUint::parse_bytes(
                    b"ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
                    16,
                )
                .unwrap()
            })
        }
        CurveFieldKind::Curve25519Base => {
            static M: OnceLock<BigUint> = OnceLock::new();
            M.get_or_init(|| {
                BigUint::parse_bytes(
                    b"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed",
                    16,
                )
                .unwrap()
            })
        }
        CurveFieldKind::Curve25519Scalar => {
            static M: OnceLock<BigUint> = OnceLock::new();
            M.get_or_init(|| {
                BigUint::parse_bytes(
                    b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",
                    16,
                )
                .unwrap()
            })
        }
    }
}

/// Bit widths of packed native elements for a foreign field (least-significant batch first).
pub fn foreign_field_batch_bits(kind: CurveFieldKind) -> &'static [u32] {
    match kind {
        CurveFieldKind::JubjubScalar => &[],
        CurveFieldKind::Curve25519Scalar => &[204, 51],
        CurveFieldKind::Secp256k1Base
        | CurveFieldKind::Secp256k1Scalar
        | CurveFieldKind::Secp256r1Base
        | CurveFieldKind::Secp256r1Scalar
        | CurveFieldKind::Curve25519Base => &[192, 64],
    }
}

/// Modular arithmetic helpers over prime modulus `p`.
pub fn mod_add(a: &BigUint, b: &BigUint, p: &BigUint) -> BigUint {
    (a + b) % p
}

pub fn mod_sub(a: &BigUint, b: &BigUint, p: &BigUint) -> BigUint {
    let a = a % p;
    let b = b % p;
    if a >= b { a - b } else { p - (b - a) }
}

pub fn mod_mul(a: &BigUint, b: &BigUint, p: &BigUint) -> BigUint {
    (a * b) % p
}

pub fn mod_neg(a: &BigUint, p: &BigUint) -> BigUint {
    let a = a % p;
    if a == BigUint::ZERO {
        BigUint::ZERO
    } else {
        p - a
    }
}

pub fn mod_inv(a: &BigUint, p: &BigUint) -> Result<BigUint, RuntimeError> {
    let a = a % p;
    if a == BigUint::ZERO {
        return Err(RuntimeError::DivisionByZero);
    }
    let exp = p - BigUint::from(2u32);
    Ok(a.modpow(&exp, p))
}

/// Encode a foreign field element into packed native `Fr` limbs matching `midnight-circuits`
/// (`(v - 1) mod p` split into little-endian limb batches).
pub fn foreign_field_to_natives(
    kind: CurveFieldKind,
    value: &BigUint,
) -> Result<Vec<Fr>, RuntimeError> {
    let p = curve_field_modulus(kind);
    if value >= p {
        return Err(RuntimeError::InvalidValue(format!(
            "{kind:?} value out of range: {value}"
        )));
    }
    if kind == CurveFieldKind::JubjubScalar {
        return Ok(vec![biguint_to_fr(value)?]);
    }
    let mut shifted = if *value == BigUint::ZERO {
        p - BigUint::from(1u32)
    } else {
        value - BigUint::from(1u32)
    };
    let mut out = Vec::new();
    for &bits in foreign_field_batch_bits(kind) {
        let mask = (BigUint::from(1u32) << bits) - BigUint::from(1u32);
        let batch = &shifted & &mask;
        out.push(biguint_to_fr(&batch)?);
        shifted >>= bits;
    }
    Ok(out)
}

/// Decode packed native `Fr` limbs back into a canonical foreign field element.
pub fn foreign_field_from_natives(
    kind: CurveFieldKind,
    natives: &[Fr],
) -> Result<BigUint, RuntimeError> {
    let p = curve_field_modulus(kind);
    if kind == CurveFieldKind::JubjubScalar {
        if natives.len() != 1 {
            return Err(RuntimeError::InvalidValue(format!(
                "expected 1 native for JubjubScalar, got {}",
                natives.len()
            )));
        }
        let v = fr_to_biguint(natives[0]);
        if &v >= p {
            return Err(RuntimeError::InvalidValue(format!(
                "JubjubScalar out of range: {v}"
            )));
        }
        return Ok(v);
    }
    let batch_bits = foreign_field_batch_bits(kind);
    if natives.len() != batch_bits.len() {
        return Err(RuntimeError::InvalidValue(format!(
            "expected {} natives for {kind:?}, got {}",
            batch_bits.len(),
            natives.len()
        )));
    }
    let mut shifted = BigUint::ZERO;
    let mut offset = 0u32;
    for (&f, &bits) in natives.iter().zip(batch_bits.iter()) {
        let batch = fr_to_biguint(f);
        let limit = BigUint::from(1u32) << bits;
        if batch >= limit {
            return Err(RuntimeError::InvalidValue(format!(
                "non-canonical {kind:?} batch encoding"
            )));
        }
        shifted |= batch << offset;
        offset += bits;
    }
    if &shifted >= p {
        return Err(RuntimeError::InvalidValue(format!(
            "non-canonical {kind:?} encoding"
        )));
    }
    let p_minus_1 = p - BigUint::from(1u32);
    if shifted == p_minus_1 {
        Ok(BigUint::ZERO)
    } else {
        Ok(shifted + BigUint::from(1u32))
    }
}

/// Short-Weierstrass affine point (Secp256k1 / Secp256r1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WeierstrassPoint {
    pub x: BigUint,
    pub y: BigUint,
    pub identity: bool,
}

impl WeierstrassPoint {
    pub fn identity() -> Self {
        Self {
            x: BigUint::ZERO,
            y: BigUint::ZERO,
            identity: true,
        }
    }
}

/// Twisted-Edwards affine point (Curve25519).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdwardsPoint {
    pub x: BigUint,
    pub y: BigUint,
}

impl EdwardsPoint {
    pub fn identity() -> Self {
        Self {
            x: BigUint::ZERO,
            y: BigUint::from(1u32),
        }
    }
}

struct WeierstrassParams {
    base_field: CurveFieldKind,
    a: BigUint,
    b: BigUint,
    gen_x: BigUint,
    gen_y: BigUint,
}

fn weierstrass_params(curve: CurveKind) -> &'static WeierstrassParams {
    match curve {
        CurveKind::Secp256k1 => {
            static P: OnceLock<WeierstrassParams> = OnceLock::new();
            P.get_or_init(|| WeierstrassParams {
                base_field: CurveFieldKind::Secp256k1Base,
                a: BigUint::ZERO,
                b: BigUint::from(7u32),
                gen_x: BigUint::parse_bytes(
                    b"79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
                    16,
                )
                .unwrap(),
                gen_y: BigUint::parse_bytes(
                    b"483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8",
                    16,
                )
                .unwrap(),
            })
        }
        CurveKind::Secp256r1 => {
            static P: OnceLock<WeierstrassParams> = OnceLock::new();
            P.get_or_init(|| {
                let p = curve_field_modulus(CurveFieldKind::Secp256r1Base);
                WeierstrassParams {
                    base_field: CurveFieldKind::Secp256r1Base,
                    a: p - BigUint::from(3u32),
                    b: BigUint::parse_bytes(
                        b"5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b",
                        16,
                    )
                    .unwrap(),
                    gen_x: BigUint::parse_bytes(
                        b"6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
                        16,
                    )
                    .unwrap(),
                    gen_y: BigUint::parse_bytes(
                        b"4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
                        16,
                    )
                    .unwrap(),
                }
            })
        }
        other => panic!("not a short-Weierstrass curve: {other:?}"),
    }
}

pub fn weierstrass_add(
    curve: CurveKind,
    p: &WeierstrassPoint,
    q: &WeierstrassPoint,
) -> Result<WeierstrassPoint, RuntimeError> {
    if p.identity {
        return Ok(if q.identity {
            WeierstrassPoint::identity()
        } else {
            q.clone()
        });
    }
    if q.identity {
        return Ok(p.clone());
    }
    let params = weierstrass_params(curve);
    let m = curve_field_modulus(params.base_field);
    let slope = if p.x == q.x {
        let denom = mod_add(&p.y, &q.y, m);
        if denom == BigUint::ZERO {
            return Ok(WeierstrassPoint::identity());
        }
        let x2 = mod_mul(&p.x, &p.x, m);
        let num = mod_add(&mod_mul(&BigUint::from(3u32), &x2, m), &params.a, m);
        mod_mul(&num, &mod_inv(&denom, m)?, m)
    } else {
        let num = mod_sub(&q.y, &p.y, m);
        let denom = mod_sub(&q.x, &p.x, m);
        mod_mul(&num, &mod_inv(&denom, m)?, m)
    };
    let s2 = mod_mul(&slope, &slope, m);
    let x = mod_sub(&mod_sub(&s2, &p.x, m), &q.x, m);
    let y = mod_sub(&mod_mul(&slope, &mod_sub(&p.x, &x, m), m), &p.y, m);
    Ok(WeierstrassPoint {
        x,
        y,
        identity: false,
    })
}

pub fn weierstrass_neg(curve: CurveKind, p: &WeierstrassPoint) -> WeierstrassPoint {
    if p.identity {
        return WeierstrassPoint::identity();
    }
    let params = weierstrass_params(curve);
    let m = curve_field_modulus(params.base_field);
    WeierstrassPoint {
        x: p.x.clone(),
        y: mod_neg(&p.y, m),
        identity: false,
    }
}

pub fn weierstrass_mul(
    curve: CurveKind,
    p: &WeierstrassPoint,
    k: &BigUint,
) -> Result<WeierstrassPoint, RuntimeError> {
    let mut acc = WeierstrassPoint::identity();
    let mut base = p.clone();
    let bits = k.bits();
    for i in 0..bits {
        if k.bit(i) {
            acc = weierstrass_add(curve, &acc, &base)?;
        }
        base = weierstrass_add(curve, &base, &base)?;
    }
    Ok(acc)
}

pub fn weierstrass_mul_generator(
    curve: CurveKind,
    k: &BigUint,
) -> Result<WeierstrassPoint, RuntimeError> {
    let params = weierstrass_params(curve);
    let g = WeierstrassPoint {
        x: params.gen_x.clone(),
        y: params.gen_y.clone(),
        identity: false,
    };
    weierstrass_mul(curve, &g, k)
}

pub fn weierstrass_from_coords(
    curve: CurveKind,
    x: BigUint,
    y: BigUint,
) -> Result<WeierstrassPoint, RuntimeError> {
    let params = weierstrass_params(curve);
    let m = curve_field_modulus(params.base_field);
    if &x >= m || &y >= m {
        return Err(RuntimeError::InvalidValue(format!(
            "({x}, {y}) coordinates out of range for {curve:?}"
        )));
    }
    let lhs = mod_mul(&y, &y, m);
    let x2 = mod_mul(&x, &x, m);
    let rhs = mod_add(&mod_mul(&mod_add(&x2, &params.a, m), &x, m), &params.b, m);
    if lhs != rhs {
        return Err(RuntimeError::InvalidValue(format!(
            "({x}, {y}) is not on {curve:?}"
        )));
    }
    Ok(WeierstrassPoint {
        x,
        y,
        identity: false,
    })
}

pub fn weierstrass_to_natives(
    curve: CurveKind,
    p: &WeierstrassPoint,
) -> Result<Vec<Fr>, RuntimeError> {
    let params = weierstrass_params(curve);
    let (x, y) = if p.identity {
        (&BigUint::ZERO, &BigUint::ZERO)
    } else {
        (&p.x, &p.y)
    };
    let mut out = foreign_field_to_natives(params.base_field, x)?;
    out.extend(foreign_field_to_natives(params.base_field, y)?);
    out.push(Fr::from(u64::from(p.identity)));
    Ok(out)
}

pub fn weierstrass_from_natives(
    curve: CurveKind,
    natives: &[Fr],
) -> Result<WeierstrassPoint, RuntimeError> {
    let params = weierstrass_params(curve);
    let n = foreign_field_batch_bits(params.base_field).len();
    if natives.len() != 2 * n + 1 {
        return Err(RuntimeError::InvalidValue(format!(
            "expected {} natives for {curve:?} point, got {}",
            2 * n + 1,
            natives.len()
        )));
    }
    let x = foreign_field_from_natives(params.base_field, &natives[..n])?;
    let y = foreign_field_from_natives(params.base_field, &natives[n..2 * n])?;
    let flag = fr_to_biguint(natives[2 * n]);
    if flag == BigUint::ZERO {
        Ok(WeierstrassPoint {
            x,
            y,
            identity: false,
        })
    } else if flag == BigUint::from(1u32) {
        if x != BigUint::ZERO || y != BigUint::ZERO {
            return Err(RuntimeError::InvalidValue(format!(
                "non-canonical {curve:?} identity coordinates"
            )));
        }
        Ok(WeierstrassPoint::identity())
    } else {
        Err(RuntimeError::InvalidValue(format!(
            "non-canonical {curve:?} identity flag: {flag}"
        )))
    }
}

struct EdwardsParams {
    base_field: CurveFieldKind,
    order: BigUint,
    d: BigUint,
    gen_x: BigUint,
    gen_y: BigUint,
}

fn curve25519_params() -> &'static EdwardsParams {
    static P: OnceLock<EdwardsParams> = OnceLock::new();
    P.get_or_init(|| {
        let m = curve_field_modulus(CurveFieldKind::Curve25519Base);
        let d = mod_mul(
            &mod_neg(&BigUint::from(121665u32), m),
            &mod_inv(&BigUint::from(121666u32), m).unwrap(),
            m,
        );
        EdwardsParams {
            base_field: CurveFieldKind::Curve25519Base,
            order: curve_field_modulus(CurveFieldKind::Curve25519Scalar).clone(),
            d,
            gen_x: BigUint::parse_bytes(
                b"216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a",
                16,
            )
            .unwrap(),
            gen_y: BigUint::parse_bytes(
                b"6666666666666666666666666666666666666666666666666666666666666658",
                16,
            )
            .unwrap(),
        }
    })
}

pub fn ed25519_add(p: &EdwardsPoint, q: &EdwardsPoint) -> Result<EdwardsPoint, RuntimeError> {
    let params = curve25519_params();
    let m = curve_field_modulus(params.base_field);
    let one = BigUint::from(1u32);
    let t = mod_mul(
        &params.d,
        &mod_mul(&mod_mul(&p.x, &q.x, m), &mod_mul(&p.y, &q.y, m), m),
        m,
    );
    let x_num = mod_add(&mod_mul(&p.x, &q.y, m), &mod_mul(&p.y, &q.x, m), m);
    let y_num = mod_add(&mod_mul(&p.y, &q.y, m), &mod_mul(&p.x, &q.x, m), m);
    let x = mod_mul(&x_num, &mod_inv(&mod_add(&one, &t, m), m)?, m);
    let y = mod_mul(&y_num, &mod_inv(&mod_sub(&one, &t, m), m)?, m);
    Ok(EdwardsPoint { x, y })
}

pub fn ed25519_neg(p: &EdwardsPoint) -> EdwardsPoint {
    let m = curve_field_modulus(CurveFieldKind::Curve25519Base);
    EdwardsPoint {
        x: mod_neg(&p.x, m),
        y: p.y.clone(),
    }
}

pub fn ed25519_mul(p: &EdwardsPoint, k: &BigUint) -> Result<EdwardsPoint, RuntimeError> {
    let params = curve25519_params();
    let m = curve_field_modulus(params.base_field);
    let add_proj = |p1: &(BigUint, BigUint, BigUint),
                    p2: &(BigUint, BigUint, BigUint)|
     -> (BigUint, BigUint, BigUint) {
        let a = mod_mul(&p1.2, &p2.2, m);
        let b = mod_mul(&a, &a, m);
        let c = mod_mul(&p1.0, &p2.0, m);
        let d = mod_mul(&p1.1, &p2.1, m);
        let e = mod_mul(&params.d, &mod_mul(&c, &d, m), m);
        let fe = mod_sub(&b, &e, m);
        let ge = mod_add(&b, &e, m);
        let cross = mod_sub(
            &mod_sub(
                &mod_mul(&mod_add(&p1.0, &p1.1, m), &mod_add(&p2.0, &p2.1, m), m),
                &c,
                m,
            ),
            &d,
            m,
        );
        let x3 = mod_mul(&mod_mul(&a, &fe, m), &cross, m);
        let y3 = mod_mul(&mod_mul(&a, &ge, m), &mod_add(&d, &c, m), m);
        let z3 = mod_mul(&fe, &ge, m);
        (x3, y3, z3)
    };
    let mut acc = (BigUint::ZERO, BigUint::from(1u32), BigUint::from(1u32));
    let mut base = (p.x.clone(), p.y.clone(), BigUint::from(1u32));
    let bits = k.bits();
    for i in 0..bits {
        if k.bit(i) {
            acc = add_proj(&acc, &base);
        }
        base = add_proj(&base, &base);
    }
    let z_inv = mod_inv(&acc.2, m)?;
    Ok(EdwardsPoint {
        x: mod_mul(&acc.0, &z_inv, m),
        y: mod_mul(&acc.1, &z_inv, m),
    })
}

pub fn ed25519_mul_generator(k: &BigUint) -> Result<EdwardsPoint, RuntimeError> {
    let params = curve25519_params();
    let g = EdwardsPoint {
        x: params.gen_x.clone(),
        y: params.gen_y.clone(),
    };
    ed25519_mul(&g, k)
}

pub fn ed25519_from_coords(x: BigUint, y: BigUint) -> Result<EdwardsPoint, RuntimeError> {
    let params = curve25519_params();
    let m = curve_field_modulus(params.base_field);
    if &x >= m || &y >= m {
        return Err(RuntimeError::InvalidValue(format!(
            "({x}, {y}) out of range for Curve25519Point"
        )));
    }
    let xx = mod_mul(&x, &x, m);
    let yy = mod_mul(&y, &y, m);
    let lhs = mod_sub(&yy, &xx, m);
    let rhs = mod_add(
        &BigUint::from(1u32),
        &mod_mul(&params.d, &mod_mul(&xx, &yy, m), m),
        m,
    );
    let pt = EdwardsPoint { x, y };
    if lhs != rhs || ed25519_mul(&pt, &params.order)? != EdwardsPoint::identity() {
        return Err(RuntimeError::InvalidValue(format!(
            "({}, {}) is not in the Curve25519 prime-order subgroup",
            pt.x, pt.y
        )));
    }
    Ok(pt)
}

pub fn ed25519_to_natives(p: &EdwardsPoint) -> Result<Vec<Fr>, RuntimeError> {
    let mut out = foreign_field_to_natives(CurveFieldKind::Curve25519Base, &p.x)?;
    out.extend(foreign_field_to_natives(
        CurveFieldKind::Curve25519Base,
        &p.y,
    )?);
    Ok(out)
}

pub fn ed25519_from_natives(natives: &[Fr]) -> Result<EdwardsPoint, RuntimeError> {
    let n = foreign_field_batch_bits(CurveFieldKind::Curve25519Base).len();
    if natives.len() != 2 * n {
        return Err(RuntimeError::InvalidValue(format!(
            "expected {} natives for Curve25519Point, got {}",
            2 * n,
            natives.len()
        )));
    }
    let x = foreign_field_from_natives(CurveFieldKind::Curve25519Base, &natives[..n])?;
    let y = foreign_field_from_natives(CurveFieldKind::Curve25519Base, &natives[n..])?;
    Ok(EdwardsPoint { x, y })
}

/// Construct and validate a JubJub point in the prime-order subgroup.
pub fn jubjub_from_coords(x: Fr, y: Fr) -> Result<(Fr, Fr), RuntimeError> {
    // `ec_add(p, (0, 1))` validates `EmbeddedGroupAffine::new(x, y)` (curve + subgroup check).
    crypto::ec_add((x, y), (Fr::from(0u64), Fr::from(1u64))).map_err(RuntimeError::from)
}
