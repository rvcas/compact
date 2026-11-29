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

//! Exact BLS12-381 scalar field (`Fr`), unsigned 256-bit bounds arithmetic, and Midnight hash
//! evaluation helpers matching `Damp/Crypto/Prims.lean`.

use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::hash::transient_hash as tc_transient_hash;
use sha2::{Digest, Sha256};

use crate::{AlignmentAtom, CircuitVal};

/// BLS12-381 scalar field modulus `p` in little-endian 64-bit limbs:
/// `0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`.
pub const FR_MODULUS_LIMBS: [u64; 4] = [
    0xffff_ffff_0000_0001,
    0x53bd_a402_fffe_5bfe,
    0x3339_d808_09a1_d805,
    0x73ed_a753_299d_7d48,
];

/// Exact non-modular 256-bit unsigned integer used for sound integer range analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct U256(pub [u64; 4]);

impl U256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);
    pub const MAX: Self = Self([u64::MAX; 4]);
    /// BLS12-381 scalar field modulus `p`.
    pub const FR_MODULUS: Self = Self(FR_MODULUS_LIMBS);
    /// Largest canonical field element `p - 1`.
    pub const FR_MAX: Self = Self([
        FR_MODULUS_LIMBS[0] - 1,
        FR_MODULUS_LIMBS[1],
        FR_MODULUS_LIMBS[2],
        FR_MODULUS_LIMBS[3],
    ]);

    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    pub const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0])
    }

    pub fn to_u128(self) -> Option<u128> {
        if self.0[2] == 0 && self.0[3] == 0 {
            Some((self.0[0] as u128) | ((self.0[1] as u128) << 64))
        } else {
            None
        }
    }

    /// Compare two canonical values using ordinary ordering (`self < other`).
    pub fn cmp_val(self, other: Self) -> std::cmp::Ordering {
        for i in (0..4).rev() {
            match self.0[i].cmp(&other.0[i]) {
                std::cmp::Ordering::Equal => continue,
                ord => return ord,
            }
        }
        std::cmp::Ordering::Equal
    }

    pub fn lt_val(self, other: Self) -> bool {
        self.cmp_val(other) == std::cmp::Ordering::Less
    }

    pub fn le_val(self, other: Self) -> bool {
        self.cmp_val(other) != std::cmp::Ordering::Greater
    }

    pub fn min_val(self, other: Self) -> Self {
        if self.le_val(other) { self } else { other }
    }

    pub fn max_val(self, other: Self) -> Self {
        if self.le_val(other) { other } else { self }
    }

    pub fn from_fr(fr: Fr) -> Self {
        let raw = fr.as_le_bytes();
        let mut buf = [0u8; 32];
        let n = raw.len().min(32);
        buf[..n].copy_from_slice(&raw[..n]);
        Self([
            u64::from_le_bytes(buf[0..8].try_into().unwrap()),
            u64::from_le_bytes(buf[8..16].try_into().unwrap()),
            u64::from_le_bytes(buf[16..24].try_into().unwrap()),
            u64::from_le_bytes(buf[24..32].try_into().unwrap()),
        ])
    }

    pub fn to_fr(self) -> Option<Fr> {
        if !self.lt_val(Self::FR_MODULUS) {
            return None;
        }
        let mut buf = [0u8; 32];
        for (i, limb) in self.0.iter().enumerate() {
            buf[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        Fr::from_le_bytes(&buf)
    }

    /// `2^bits`, if `bits < 256`.
    pub fn pow2(bits: u32) -> Option<Self> {
        if bits >= 256 {
            return None;
        }
        let mut limbs = [0u64; 4];
        limbs[(bits / 64) as usize] = 1u64 << (bits % 64);
        Some(Self(limbs))
    }

    /// `2^bits - 1` clamped at `U256::MAX` when `bits >= 256`.
    pub fn mask(bits: u32) -> Self {
        if bits >= 256 {
            return Self::MAX;
        }
        if bits == 0 {
            return Self::ZERO;
        }
        let mut limbs = [0u64; 4];
        let full = (bits / 64) as usize;
        for limb in limbs.iter_mut().take(full) {
            *limb = u64::MAX;
        }
        let rem = bits % 64;
        if rem > 0 {
            limbs[full] = (1u64 << rem) - 1;
        }
        Self(limbs)
    }

    /// Inclusive max `(2^bits - 1).min(FR_MAX)` for values fitting in `bits` bits and `< p`.
    pub fn max_for_bits(bits: u32) -> Self {
        Self::mask(bits).min_val(Self::FR_MAX)
    }

    pub fn bit_len(self) -> u32 {
        for i in (0..4).rev() {
            if self.0[i] != 0 {
                return (i as u32) * 64 + (u64::BITS - self.0[i].leading_zeros());
            }
        }
        0
    }

    pub fn fits_fr(self) -> bool {
        self.lt_val(Self::FR_MODULUS)
    }

    pub fn checked_add(self, other: Self) -> Option<Self> {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let sum = (self.0[i] as u128) + (other.0[i] as u128) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        if carry != 0 { None } else { Some(Self(out)) }
    }

    pub fn checked_sub(self, other: Self) -> Option<Self> {
        if self.lt_val(other) {
            return None;
        }
        let mut out = [0u64; 4];
        let mut borrow = 0i128;
        for i in 0..4 {
            let diff = (self.0[i] as i128) - (other.0[i] as i128) - borrow;
            if diff < 0 {
                out[i] = (diff + (1i128 << 64)) as u64;
                borrow = 1;
            } else {
                out[i] = diff as u64;
                borrow = 0;
            }
        }
        Some(Self(out))
    }

    pub fn checked_mul(self, other: Self) -> Option<Self> {
        let mut wide = [0u128; 8];
        for (i, &lhs_limb) in self.0.iter().enumerate() {
            for (j, &rhs_limb) in other.0.iter().enumerate() {
                let prod = (lhs_limb as u128) * (rhs_limb as u128);
                let idx = i + j;
                wide[idx] += prod & 0xffff_ffff_ffff_ffff;
                wide[idx + 1] += prod >> 64;
            }
        }
        for i in 0..7 {
            let carry = wide[i] >> 64;
            wide[i] &= 0xffff_ffff_ffff_ffff;
            wide[i + 1] += carry;
        }
        if wide[4] != 0 || wide[5] != 0 || wide[6] != 0 || wide[7] != 0 {
            return None;
        }
        Some(Self([
            wide[0] as u64,
            wide[1] as u64,
            wide[2] as u64,
            wide[3] as u64,
        ]))
    }

    pub fn div_pow2(self, bits: u32) -> Self {
        if bits >= 256 {
            return Self::ZERO;
        }
        if bits == 0 {
            return self;
        }
        let word_shift = (bits / 64) as usize;
        let bit_shift = bits % 64;
        let mut out = [0u64; 4];
        for (dst, slot) in out.iter_mut().enumerate() {
            let src = dst + word_shift;
            if src >= 4 {
                break;
            }
            let lo = self.0[src] >> bit_shift;
            let hi = if bit_shift > 0 && src + 1 < 4 {
                self.0[src + 1] << (64 - bit_shift)
            } else {
                0
            };
            *slot = lo | hi;
        }
        Self(out)
    }

    pub fn rem_pow2(self, bits: u32) -> Self {
        let mask = Self::mask(bits);
        Self([
            self.0[0] & mask.0[0],
            self.0[1] & mask.0[1],
            self.0[2] & mask.0[2],
            self.0[3] & mask.0[3],
        ])
    }

    pub fn to_le_bytes(self) -> [u8; 32] {
        let mut buf = [0u8; 32];
        for (i, limb) in self.0.iter().enumerate() {
            buf[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
        }
        buf
    }
}

/// Convert a constant [`CircuitVal`] into a BLS12-381 scalar [`Fr`].
pub fn circuit_val_to_fr(val: &CircuitVal) -> Option<Fr> {
    match val {
        CircuitVal::Var(_) => None,
        CircuitVal::Imm(n) => {
            let bytes = n.unsigned_abs().to_le_bytes();
            let f = Fr::from_le_bytes(&bytes)?;
            Some(if *n < 0 { -f } else { f })
        }
        CircuitVal::ImmBytes(bytes) => Fr::from_le_bytes(bytes),
    }
}

/// Convert a field element [`Fr`] into its canonical [`CircuitVal`] constant (`Imm` when
/// `0..=i128::MAX`, otherwise minimally-trimmed `ImmBytes`).
pub fn fr_to_circuit_val(fr: Fr) -> CircuitVal {
    let raw = fr.as_le_bytes();
    let mut trimmed = raw.to_vec();
    while trimmed.last() == Some(&0) && trimmed.len() > 1 {
        trimmed.pop();
    }
    if trimmed.is_empty() || (trimmed.len() == 1 && trimmed[0] == 0) {
        return CircuitVal::Imm(0);
    }
    if trimmed.len() < 16 || (trimmed.len() == 16 && trimmed[15] < 0x80) {
        let mut buf = [0u8; 16];
        buf[..trimmed.len()].copy_from_slice(&trimmed);
        return CircuitVal::Imm(i128::from_le_bytes(buf));
    }
    CircuitVal::ImmBytes(trimmed)
}

/// Convert a non-negative `u128` to [`Fr`].
pub fn fr_from_u128(v: u128) -> Fr {
    Fr::from_le_bytes(&v.to_le_bytes()).expect("all u128 values are below BLS12-381 Fr modulus")
}

/// Convert a small signed `i128` to [`Fr`].
pub fn fr_from_i128(v: i128) -> Option<Fr> {
    let f = Fr::from_le_bytes(&v.unsigned_abs().to_le_bytes())?;
    Some(if v < 0 { -f } else { f })
}

/// Normalize a constant [`CircuitVal`] (`ImmBytes` -> `Imm` when small, strip trailing zeros).
pub fn normalize_const(val: CircuitVal) -> CircuitVal {
    match val {
        CircuitVal::Var(_) => val,
        _ => circuit_val_to_fr(&val).map_or(val, fr_to_circuit_val),
    }
}

/// Bit width of canonical `Fr` (`0` -> `0`, `1` -> `1`, etc.).
pub fn fr_bit_len(fr: Fr) -> u32 {
    U256::from_fr(fr).bit_len()
}

/// Canonical unsigned less-than comparison on `Fr` (`0 <= a < b < p`).
pub fn fr_lt(a: Fr, b: Fr) -> bool {
    U256::from_fr(a).lt_val(U256::from_fr(b))
}

/// Exact ZKIR `div_mod_power_of_two(val, bits)` over canonical `0 <= val < p`.
pub fn fr_div_mod_pow2(val: Fr, bits: u32) -> (Fr, Fr) {
    let u = U256::from_fr(val);
    let q = u.div_pow2(bits);
    let r = u.rem_pow2(bits);
    (
        q.to_fr().expect("quotient <= val < p"),
        r.to_fr().expect("remainder <= val < p"),
    )
}

/// Evaluate Poseidon `transient_hash` using `midnight-transient-crypto`.
pub fn eval_transient_hash(inputs: &[Fr]) -> Fr {
    tc_transient_hash(inputs)
}

fn push_le_u256(k: usize, u: U256, out: &mut Vec<u8>) {
    let bytes = u.to_le_bytes();
    if k <= 32 {
        out.extend_from_slice(&bytes[..k]);
    } else {
        out.extend_from_slice(&bytes);
        out.resize(out.len() + (k - 32), 0);
    }
}

fn parse_bytes_atom(n: usize, rest: &[Fr], repr: &mut Vec<u8>) -> Option<usize> {
    let stray = n % 31;
    let chunks = n / 31;
    let expected = chunks + usize::from(stray != 0);
    if rest.len() < expected {
        return None;
    }
    let mut offset = 0usize;
    let mut stray_val = None;
    if stray != 0 {
        let f = U256::from_fr(rest[0]);
        if f.bit_len() > (8 * stray) as u32 {
            return None;
        }
        stray_val = Some(f);
        offset = 1;
    }
    let full = &rest[offset..offset + chunks];
    for &f in full {
        if U256::from_fr(f).bit_len() > 248 {
            return None;
        }
    }
    for &f in full.iter().rev() {
        push_le_u256(31, U256::from_fr(f), repr);
    }
    if let Some(sv) = stray_val {
        push_le_u256(stray, sv, repr);
    }
    Some(expected)
}

/// Evaluate ZKIR `persistent_hash(alignment, inputs)` matching `Damp/Crypto/Prims.lean` and
/// `midnight-zkir` (`IrSource::preprocess`). Returns `None` if `alignment` contains `Compress`,
/// there are fewer inputs than required, or any byte chunk exceeds its range.
pub fn eval_persistent_hash(alignment: &[AlignmentAtom], inputs: &[Fr]) -> Option<[u8; 32]> {
    let mut repr = Vec::new();
    let mut cursor = 0usize;
    for atom in alignment {
        match atom {
            AlignmentAtom::Compress => return None,
            AlignmentAtom::Field => {
                let &f = inputs.get(cursor)?;
                repr.extend_from_slice(&U256::from_fr(f).to_le_bytes());
                cursor += 1;
            }
            AlignmentAtom::Bytes(n) => {
                let consumed = parse_bytes_atom(*n as usize, &inputs[cursor..], &mut repr)?;
                cursor += consumed;
            }
        }
    }
    Some(Sha256::digest(&repr).into())
}

/// Convert a 32-byte digest into `(lo, hi)` `CircuitVal`s matching ZKIR `bytes_into_natives`:
/// `lo` is the low 248-bit chunk (`digest[0..31]`), `hi` is the high 8-bit chunk (`digest[31]`).
pub fn bytes_to_two_natives(digest: &[u8; 32]) -> (CircuitVal, CircuitVal) {
    let mut lo_bytes = digest[..31].to_vec();
    while lo_bytes.last() == Some(&0) && lo_bytes.len() > 1 {
        lo_bytes.pop();
    }
    let lo = if lo_bytes.len() == 1 && lo_bytes[0] == 0 {
        CircuitVal::Imm(0)
    } else {
        normalize_const(CircuitVal::ImmBytes(lo_bytes))
    };
    let hi = CircuitVal::Imm(digest[31] as i128);
    (lo, hi)
}

#[cfg(test)]
mod tests {
    use super::*;
    use midnight_base_crypto::hash::persistent_hash as base_persistent_hash;

    #[test]
    fn modulus_constant_matches_runtime_fr() {
        let neg_one = U256::from_fr(-Fr::from(1u64));
        assert_eq!(neg_one, U256::FR_MAX);
        assert_eq!(neg_one.checked_add(U256::ONE), Some(U256::FR_MODULUS));
    }

    #[test]
    fn persistent_hash_matches_base_crypto() {
        let field_val = Fr::from(42u64);
        let bytes = b"hello-compact-optimizer-32bytes!".to_vec();
        let f_le = U256::from_fr(field_val).to_le_bytes().to_vec();
        let mut expected_bytes = Vec::new();
        expected_bytes.extend_from_slice(&f_le);
        expected_bytes.extend_from_slice(&bytes);
        let expected = base_persistent_hash(&expected_bytes).0;

        // ZKIR wire order for Bytes(32): stray (1 byte) first, then full 31-byte chunk.
        let stray = CircuitVal::Imm(bytes[31] as i128);
        let lo = CircuitVal::ImmBytes(bytes[..31].to_vec());
        let got = eval_persistent_hash(
            &[AlignmentAtom::Field, AlignmentAtom::Bytes(32)],
            &[
                field_val,
                circuit_val_to_fr(&stray).unwrap(),
                circuit_val_to_fr(&lo).unwrap(),
            ],
        )
        .expect("valid alignment");
        assert_eq!(got, expected);

        let (native_lo, native_hi) = bytes_to_two_natives(&got);
        assert_eq!(
            circuit_val_to_fr(&native_hi),
            Some(Fr::from(got[31] as u64))
        );
        assert_eq!(circuit_val_to_fr(&native_lo), Fr::from_le_bytes(&got[..31]));
    }

    #[test]
    fn persistent_hash_rejects_out_of_range_bytes() {
        let too_big = Fr::from(256u64);
        assert_eq!(
            eval_persistent_hash(&[AlignmentAtom::Bytes(1)], &[too_big]),
            None
        );
        assert_eq!(
            eval_persistent_hash(&[AlignmentAtom::Compress], &[Fr::from(1u64)]),
            None
        );
    }

    #[test]
    fn div_mod_pow2_exact() {
        let v = Fr::from(0x1234_5678u64);
        let (q, r) = fr_div_mod_pow2(v, 16);
        assert_eq!(q, Fr::from(0x1234u64));
        assert_eq!(r, Fr::from(0x5678u64));
    }

    #[test]
    fn transient_hash_deterministic() {
        let h1 = eval_transient_hash(&[Fr::from(1u64), Fr::from(2u64)]);
        let h2 = eval_transient_hash(&[Fr::from(1u64), Fr::from(2u64)]);
        let h3 = eval_transient_hash(&[Fr::from(2u64), Fr::from(1u64)]);
        assert_eq!(h1, h2);
        assert_ne!(h1, h3);
    }
}
