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

//! Pure `no_std` BLS12-381 `Fr` Montgomery arithmetic, Midnight Poseidon sponge,
//! SVDW `hash_to_curve`, and Jubjub twisted Edwards elliptic-curve operations for
//! `zkir-vm-guest`.
//!
//! Optimized for minimal Nightstream (`neo-wasm`) execution trace rows:
//! - 4×`u64` unrolled field addition/subtraction/comparison (zero loops).
//! - Unrolled WASM-locals CIOS Montgomery multiplication (zero inner loops or stack spills).
//! - Witness-assisted (non-absorbing advice) `fr_inv0` and `fr_sqrt`, verified in-circuit
//!   with 1–2 multiplications (`a * y == 1` and `y^2 == x` or `y^2 == NQR * x`) for 100%
//!   mathematical soundness at ~200x lower trace cost than in-VM exponentiation.

use core::arch::wasm32::unreachable as trap;

use crate::poseidon_consts::{
    EDWARDS_D2, FrLimbs, JUBJUB_GEN_U, JUBJUB_GEN_V, JUBJUB_R, MODULUS, MONT_J_DIV_3, MONT_K,
    NQR_MONT, POSEIDON_MDS, POSEIDON_RC, R_MONT, R2_MONT, SVDW_A, SVDW_B, SVDW_C1, SVDW_C2,
    SVDW_C3, SVDW_C4, SVDW_Z, TWO_64_MONT,
};
use crate::{hint_fr, read_hint_limb};

pub const FR_ZERO: FrLimbs = [0; 8];
const ONE_RAW: FrLimbs = [1, 0, 0, 0, 0, 0, 0, 0];

const M0: u64 = 0xffff_ffff_0000_0001;
const M1: u64 = 0x53bd_a402_fffe_5bfe;
const M2: u64 = 0x3339_d808_09a1_d805;
const M3: u64 = 0x73ed_a753_299d_7d48;

const MASK32: u64 = 0xffff_ffff;

#[inline(always)]
fn pack_u64(a: &FrLimbs) -> (u64, u64, u64, u64) {
    (
        (a[0] as u64) | ((a[1] as u64) << 32),
        (a[2] as u64) | ((a[3] as u64) << 32),
        (a[4] as u64) | ((a[5] as u64) << 32),
        (a[6] as u64) | ((a[7] as u64) << 32),
    )
}

#[inline(always)]
fn unpack_u64(w0: u64, w1: u64, w2: u64, w3: u64) -> FrLimbs {
    [
        w0 as u32,
        (w0 >> 32) as u32,
        w1 as u32,
        (w1 >> 32) as u32,
        w2 as u32,
        (w2 >> 32) as u32,
        w3 as u32,
        (w3 >> 32) as u32,
    ]
}

#[inline(always)]
fn sub_mod_if_ge_u64(s0: u64, s1: u64, s2: u64, s3: u64) -> FrLimbs {
    let (d0, b0) = s0.overflowing_sub(M0);
    let (u1, b1a) = s1.overflowing_sub(M1);
    let (d1, b1b) = u1.overflowing_sub(b0 as u64);
    let b1 = (b1a as u64) + (b1b as u64);
    let (u2, b2a) = s2.overflowing_sub(M2);
    let (d2, b2b) = u2.overflowing_sub(b1);
    let b2 = (b2a as u64) + (b2b as u64);
    let (u3, b3a) = s3.overflowing_sub(M3);
    let (d3, b3b) = u3.overflowing_sub(b2);
    if b3a | b3b {
        unpack_u64(s0, s1, s2, s3)
    } else {
        unpack_u64(d0, d1, d2, d3)
    }
}

/// Returns `true` iff `a >= b` (unsigned 256-bit little-endian comparison).
#[inline(never)]
pub fn cmp_ge(a: &FrLimbs, b: &FrLimbs) -> bool {
    let (a0, a1, a2, a3) = pack_u64(a);
    let (b0, b1, b2, b3) = pack_u64(b);
    if a3 != b3 {
        return a3 > b3;
    }
    if a2 != b2 {
        return a2 > b2;
    }
    if a1 != b1 {
        return a1 > b1;
    }
    a0 >= b0
}

#[inline(never)]
pub fn is_zero(a: &FrLimbs) -> bool {
    let (a0, a1, a2, a3) = pack_u64(a);
    (a0 | a1 | a2 | a3) == 0
}

#[inline(never)]
pub fn eq_limbs(a: &FrLimbs, b: &FrLimbs) -> bool {
    let (a0, a1, a2, a3) = pack_u64(a);
    let (b0, b1, b2, b3) = pack_u64(b);
    ((a0 ^ b0) | (a1 ^ b1) | (a2 ^ b2) | (a3 ^ b3)) == 0
}

/// Modular addition in BLS12-381 `Fr` (unrolled 4×`u64`, zero loops).
#[inline(never)]
pub fn fr_add(a: FrLimbs, b: FrLimbs) -> FrLimbs {
    let (a0, a1, a2, a3) = pack_u64(&a);
    let (b0, b1, b2, b3) = pack_u64(&b);
    let (s0, c0) = a0.overflowing_add(b0);
    let (t1, c1a) = a1.overflowing_add(b1);
    let (s1, c1b) = t1.overflowing_add(c0 as u64);
    let c1 = (c1a as u64) + (c1b as u64);
    let (t2, c2a) = a2.overflowing_add(b2);
    let (s2, c2b) = t2.overflowing_add(c1);
    let c2 = (c2a as u64) + (c2b as u64);
    let s3 = a3.wrapping_add(b3).wrapping_add(c2);
    sub_mod_if_ge_u64(s0, s1, s2, s3)
}

/// Modular doubling `2 * a mod p`.
#[inline(always)]
pub fn fr_double(a: FrLimbs) -> FrLimbs {
    fr_add(a, a)
}

/// Modular subtraction `a - b mod p` (unrolled 4×`u64`, zero loops).
#[inline(never)]
pub fn fr_sub(a: FrLimbs, b: FrLimbs) -> FrLimbs {
    let (a0, a1, a2, a3) = pack_u64(&a);
    let (b0, b1, b2, b3) = pack_u64(&b);
    let (d0, br0) = a0.overflowing_sub(b0);
    let (u1, br1a) = a1.overflowing_sub(b1);
    let (d1, br1b) = u1.overflowing_sub(br0 as u64);
    let br1 = (br1a as u64) + (br1b as u64);
    let (u2, br2a) = a2.overflowing_sub(b2);
    let (d2, br2b) = u2.overflowing_sub(br1);
    let br2 = (br2a as u64) + (br2b as u64);
    let (u3, br3a) = a3.overflowing_sub(b3);
    let (d3, br3b) = u3.overflowing_sub(br2);
    if br3a | br3b {
        let (s0, c0) = d0.overflowing_add(M0);
        let (t1, c1a) = d1.overflowing_add(M1);
        let (s1, c1b) = t1.overflowing_add(c0 as u64);
        let c1 = (c1a as u64) + (c1b as u64);
        let (t2, c2a) = d2.overflowing_add(M2);
        let (s2, c2b) = t2.overflowing_add(c1);
        let c2 = (c2a as u64) + (c2b as u64);
        let s3 = d3.wrapping_add(M3).wrapping_add(c2);
        unpack_u64(s0, s1, s2, s3)
    } else {
        unpack_u64(d0, d1, d2, d3)
    }
}

/// Modular negation `-a mod p`.
#[inline(never)]
pub fn fr_neg(a: FrLimbs) -> FrLimbs {
    if is_zero(&a) {
        FR_ZERO
    } else {
        fr_sub(FR_ZERO, a)
    }
}

/// Unrolled WASM-locals 32-bit CIOS Montgomery multiplication `a * b * R^{-1} mod p`.
///
/// Keeps `b0..b7` and `t0..t7` purely in WASM `i64` locals across all 8 outer iterations,
/// eliminating all inner loops, linear-memory traffic for `t`, and `MODULUS` table loads.
#[inline(never)]
pub fn fr_mul(a: FrLimbs, b: FrLimbs) -> FrLimbs {
    let b0 = b[0] as u64;
    let b1 = b[1] as u64;
    let b2 = b[2] as u64;
    let b3 = b[3] as u64;
    let b4 = b[4] as u64;
    let b5 = b[5] as u64;
    let b6 = b[6] as u64;
    let b7 = b[7] as u64;

    let mut t0 = 0u64;
    let mut t1 = 0u64;
    let mut t2 = 0u64;
    let mut t3 = 0u64;
    let mut t4 = 0u64;
    let mut t5 = 0u64;
    let mut t6 = 0u64;
    let mut t7 = 0u64;

    let mut i = 0usize;
    while i < 8 {
        let ai = a[i] as u64;

        let s = t0 + ai * b0;
        t0 = s & MASK32;
        let c = s >> 32;
        let s = t1 + ai * b1 + c;
        t1 = s & MASK32;
        let c = s >> 32;
        let s = t2 + ai * b2 + c;
        t2 = s & MASK32;
        let c = s >> 32;
        let s = t3 + ai * b3 + c;
        t3 = s & MASK32;
        let c = s >> 32;
        let s = t4 + ai * b4 + c;
        t4 = s & MASK32;
        let c = s >> 32;
        let s = t5 + ai * b5 + c;
        t5 = s & MASK32;
        let c = s >> 32;
        let s = t6 + ai * b6 + c;
        t6 = s & MASK32;
        let c = s >> 32;
        let s = t7 + ai * b7 + c;
        t7 = s & MASK32;
        let t8 = s >> 32;

        let m = (t0 as u32).wrapping_neg() as u64;
        let c = (t0 + m) >> 32;
        let s = t1 + m * 0xffff_ffffu64 + c;
        t0 = s & MASK32;
        let c = s >> 32;
        let s = t2 + m * 0xfffe_5bfeu64 + c;
        t1 = s & MASK32;
        let c = s >> 32;
        let s = t3 + m * 0x53bd_a402u64 + c;
        t2 = s & MASK32;
        let c = s >> 32;
        let s = t4 + m * 0x09a1_d805u64 + c;
        t3 = s & MASK32;
        let c = s >> 32;
        let s = t5 + m * 0x3339_d808u64 + c;
        t4 = s & MASK32;
        let c = s >> 32;
        let s = t6 + m * 0x299d_7d48u64 + c;
        t5 = s & MASK32;
        let c = s >> 32;
        let s = t7 + m * 0x73ed_a753u64 + c;
        t6 = s & MASK32;
        let c = s >> 32;
        t7 = t8 + c;

        i += 1;
    }

    sub_mod_if_ge_u64(
        t0 | (t1 << 32),
        t2 | (t3 << 32),
        t4 | (t5 << 32),
        t6 | (t7 << 32),
    )
}

#[inline(always)]
pub fn fr_sqr(a: FrLimbs) -> FrLimbs {
    fr_mul(a, a)
}

/// Convert canonical BLS12-381 `Fr` limbs (`< MODULUS`) into Montgomery form.
#[inline(never)]
pub fn fr_to_mont(canonical: FrLimbs) -> FrLimbs {
    if cmp_ge(&canonical, &MODULUS) {
        trap();
    }
    fr_mul(canonical, R2_MONT)
}

/// Convert Montgomery form back into canonical BLS12-381 `Fr` limbs (`< MODULUS`).
#[inline(never)]
pub fn fr_from_mont(mont: FrLimbs) -> FrLimbs {
    fr_mul(mont, ONE_RAW)
}

/// Convert a small `u32` into Montgomery form.
#[inline(never)]
pub fn fr_from_u32(v: u32) -> FrLimbs {
    fr_mul([v, 0, 0, 0, 0, 0, 0, 0], R2_MONT)
}

#[inline(never)]
fn read_hint_fr() -> FrLimbs {
    let w0 = unsafe { read_hint_limb() };
    let w1 = unsafe { read_hint_limb() };
    let w2 = unsafe { read_hint_limb() };
    let w3 = unsafe { read_hint_limb() };
    let y = unpack_u64(w0, w1, w2, w3);
    if cmp_ge(&y, &MODULUS) {
        trap();
    }
    y
}

/// Witness-assisted multiplicative inverse in `Fr` (`inv0`: returns `0` when `a == 0`).
///
/// Obtains `y` via non-absorbing prover advice and verifies `a * y == 1 (mod p)` in 1 `fr_mul`.
#[inline(never)]
pub fn fr_inv0(a: FrLimbs) -> FrLimbs {
    if is_zero(&a) {
        return FR_ZERO;
    }
    let (a0, a1, a2, a3) = pack_u64(&a);
    let _ = unsafe { hint_fr(0, a0, a1, a2, a3) };
    let y = read_hint_fr();
    if !eq_limbs(&fr_mul(a, y), &R_MONT) {
        trap();
    }
    y
}

/// Witness-assisted square root / quadratic-residuosity check in BLS12-381 `Fr`.
///
/// - If `is_sq != 0`: verifies `y^2 == x` in 1 `fr_mul` and returns `Some(y)`.
/// - If `is_sq == 0`: verifies `y^2 == NQR * x` in 2 `fr_mul`s (proving `x` is a non-square)
///   and returns `None`.
#[inline(never)]
pub fn fr_sqrt(x: FrLimbs) -> Option<FrLimbs> {
    if is_zero(&x) {
        return Some(FR_ZERO);
    }
    let (x0, x1, x2, x3) = pack_u64(&x);
    let is_sq = unsafe { hint_fr(1, x0, x1, x2, x3) };
    let y = read_hint_fr();
    let y2 = fr_sqr(y);
    if is_sq != 0 {
        if !eq_limbs(&y2, &x) {
            trap();
        }
        Some(y)
    } else {
        if !eq_limbs(&y2, &fr_mul(NQR_MONT, x)) {
            trap();
        }
        None
    }
}

/// Reduce a canonical BLS12-381 `Fr` (`< MODULUS`) modulo the Jubjub prime-order subgroup `JUBJUB_R`.
///
/// Since `MODULUS / JUBJUB_R == 8`, at most 8 subtractions are required.
#[inline(never)]
pub fn jubjub_scalar_from_native(x: FrLimbs) -> FrLimbs {
    if cmp_ge(&x, &MODULUS) {
        trap();
    }
    let (mut x0, mut x1, mut x2, mut x3) = pack_u64(&x);
    let (r0, r1, r2, r3) = pack_u64(&JUBJUB_R);
    loop {
        let (d0, b0) = x0.overflowing_sub(r0);
        let (u1, b1a) = x1.overflowing_sub(r1);
        let (d1, b1b) = u1.overflowing_sub(b0 as u64);
        let b1 = (b1a as u64) + (b1b as u64);
        let (u2, b2a) = x2.overflowing_sub(r2);
        let (d2, b2b) = u2.overflowing_sub(b1);
        let b2 = (b2a as u64) + (b2b as u64);
        let (u3, b3a) = x3.overflowing_sub(r3);
        let (d3, b3b) = u3.overflowing_sub(b2);
        if b3a | b3b {
            break;
        }
        x0 = d0;
        x1 = d1;
        x2 = d2;
        x3 = d3;
    }
    unpack_u64(x0, x1, x2, x3)
}

// ============================================================================
// Midnight Poseidon Sponge (WIDTH = 3, RATE = 2, Rf = 8, Rp = 60, alpha = 5)
// ============================================================================

#[inline(never)]
fn sbox5(x: FrLimbs) -> FrLimbs {
    let x2 = fr_sqr(x);
    let x4 = fr_sqr(x2);
    fr_mul(x4, x)
}

#[inline(never)]
fn poseidon_permute(state: &mut [FrLimbs; 3]) {
    state[0] = fr_add(state[0], POSEIDON_RC[0][0]);
    state[1] = fr_add(state[1], POSEIDON_RC[0][1]);
    state[2] = fr_add(state[2], POSEIDON_RC[0][2]);

    let mut r = 0usize;
    while r < 68 {
        if !(4..64).contains(&r) {
            state[0] = sbox5(state[0]);
            state[1] = sbox5(state[1]);
            state[2] = sbox5(state[2]);
        } else {
            state[2] = sbox5(state[2]);
        }

        let s0 = state[0];
        let s1 = state[1];
        let s2 = state[2];

        let mut row = 0usize;
        while row < 3 {
            let mut acc = if r == 67 {
                FR_ZERO
            } else {
                POSEIDON_RC[r + 1][row]
            };
            acc = fr_add(acc, fr_mul(POSEIDON_MDS[row][0], s0));
            acc = fr_add(acc, fr_mul(POSEIDON_MDS[row][1], s1));
            acc = fr_add(acc, fr_mul(POSEIDON_MDS[row][2], s2));
            state[row] = acc;
            row += 1;
        }
        r += 1;
    }
}

static mut POSEIDON_STATE: [FrLimbs; 3] = [[0; 8]; 3];
static mut SCRATCH_NIELS: NielsPoint = NielsPoint {
    v_plus_u: [0; 8],
    v_minus_u: [0; 8],
    z: [0; 8],
    t2d: [0; 8],
};
static mut SCRATCH_PT: ExtPoint = ExtPoint {
    u: [0; 8],
    v: [0; 8],
    z: [0; 8],
    t1: [0; 8],
    t2: [0; 8],
};

/// Variable-length Midnight Poseidon sponge (`init(None)`, absorb `inputs`, squeeze 2 field elements).
#[inline(never)]
fn poseidon_squeeze2(inputs: &[FrLimbs]) -> (FrLimbs, FrLimbs) {
    let state = unsafe { &mut *core::ptr::addr_of_mut!(POSEIDON_STATE) };
    copy_limbs(&mut state[0], &FR_ZERO);
    copy_limbs(&mut state[1], &FR_ZERO);
    copy_limbs(&mut state[2], &TWO_64_MONT);
    let len = inputs.len();
    let pad = fr_from_u32(len as u32);
    let total = len + 1;

    let mut idx = 0usize;
    while idx < total {
        let e0 = if idx < len { inputs[idx] } else { pad };
        state[0] = fr_add(state[0], e0);
        if idx + 1 < total {
            let e1 = if idx + 1 < len { inputs[idx + 1] } else { pad };
            state[1] = fr_add(state[1], e1);
        }
        poseidon_permute(state);
        idx += 2;
    }

    (state[0], state[1])
}

// ============================================================================
// Jubjub Extended Twisted Edwards Coordinates (u, v, z, t1, t2) with a = -1
// ============================================================================

/// Jubjub point in extended twisted Edwards coordinates `(u, v, z, t1, t2)`
/// representing affine `(u/z, v/z)` with `t1 * t2 == u * v / z`, matching `midnight-curves`.
pub struct ExtPoint {
    pub u: FrLimbs,
    pub v: FrLimbs,
    pub z: FrLimbs,
    pub t1: FrLimbs,
    pub t2: FrLimbs,
}

struct NielsPoint {
    v_plus_u: FrLimbs,
    v_minus_u: FrLimbs,
    z: FrLimbs,
    t2d: FrLimbs,
}

#[inline(never)]
fn copy_limbs(dst: &mut FrLimbs, src: &FrLimbs) {
    let d = dst.as_mut_ptr() as *mut u64;
    let s = src.as_ptr() as *const u64;
    unsafe {
        *d = *s;
        *d.add(1) = *s.add(1);
        *d.add(2) = *s.add(2);
        *d.add(3) = *s.add(3);
    }
}

impl ExtPoint {
    #[inline(never)]
    pub fn set_identity(&mut self) {
        copy_limbs(&mut self.u, &FR_ZERO);
        copy_limbs(&mut self.v, &R_MONT);
        copy_limbs(&mut self.z, &R_MONT);
        copy_limbs(&mut self.t1, &FR_ZERO);
        copy_limbs(&mut self.t2, &FR_ZERO);
    }

    #[inline(never)]
    pub fn set_affine(&mut self, u: &FrLimbs, v: &FrLimbs) {
        copy_limbs(&mut self.u, u);
        copy_limbs(&mut self.v, v);
        copy_limbs(&mut self.z, &R_MONT);
        copy_limbs(&mut self.t1, u);
        copy_limbs(&mut self.t2, v);
    }

    #[inline(never)]
    pub fn assign_from(&mut self, src: &Self) {
        copy_limbs(&mut self.u, &src.u);
        copy_limbs(&mut self.v, &src.v);
        copy_limbs(&mut self.z, &src.z);
        copy_limbs(&mut self.t1, &src.t1);
        copy_limbs(&mut self.t2, &src.t2);
    }

    #[inline(never)]
    fn write_niels(&self, out: &mut NielsPoint) {
        out.v_plus_u = fr_add(self.v, self.u);
        out.v_minus_u = fr_sub(self.v, self.u);
        copy_limbs(&mut out.z, &self.z);
        out.t2d = fr_mul(fr_mul(self.t1, self.t2), EDWARDS_D2);
    }

    #[inline(never)]
    pub fn dbl_in_place(&mut self) {
        let uu = fr_sqr(self.u);
        let vv = fr_sqr(self.v);
        let zz2 = fr_double(fr_sqr(self.z));
        let uv2 = fr_sqr(fr_add(self.u, self.v));
        let vv_plus_uu = fr_add(vv, uu);
        let vv_minus_uu = fr_sub(vv, uu);

        let cu = fr_sub(uv2, vv_plus_uu);
        let cv = vv_plus_uu;
        let cz = vv_minus_uu;
        let ct = fr_sub(zz2, vv_minus_uu);

        self.u = fr_mul(cu, ct);
        self.v = fr_mul(cv, cz);
        self.z = fr_mul(cz, ct);
        self.t1 = cu;
        self.t2 = cv;
    }

    #[inline(never)]
    fn add_niels_in_place(&mut self, other: &NielsPoint) {
        let a = fr_mul(fr_sub(self.v, self.u), other.v_minus_u);
        let b = fr_mul(fr_add(self.v, self.u), other.v_plus_u);
        let c = fr_mul(fr_mul(self.t1, self.t2), other.t2d);
        let d = fr_double(fr_mul(self.z, other.z));

        let cu = fr_sub(b, a);
        let cv = fr_add(b, a);
        let cz = fr_add(d, c);
        let ct = fr_sub(d, c);

        self.u = fr_mul(cu, ct);
        self.v = fr_mul(cv, cz);
        self.z = fr_mul(cz, ct);
        self.t1 = cu;
        self.t2 = cv;
    }

    #[inline(never)]
    pub fn add_into(a: &Self, b: &Self, out: &mut Self) {
        let n = unsafe { &mut *core::ptr::addr_of_mut!(SCRATCH_NIELS) };
        b.write_niels(n);
        out.assign_from(a);
        out.add_niels_in_place(n);
    }

    /// Clear Jubjub cofactor `h = 8` via 3 point doublings.
    #[inline(never)]
    pub fn clear_cofactor_in_place(&mut self) {
        self.dbl_in_place();
        self.dbl_in_place();
        self.dbl_in_place();
    }

    /// Scalar multiplication `out = [scalar] * self` where `scalar` is canonical `< JUBJUB_R`.
    #[inline(never)]
    pub fn mul_scalar_into(&self, scalar: &FrLimbs, out: &mut Self) {
        if cmp_ge(scalar, &JUBJUB_R) {
            trap();
        }
        let mut top = 8usize;
        while top > 0 && scalar[top - 1] == 0 {
            top -= 1;
        }
        if top == 0 {
            out.set_identity();
            return;
        }
        let niels = unsafe { &mut *core::ptr::addr_of_mut!(SCRATCH_NIELS) };
        self.write_niels(niels);
        out.set_identity();
        let mut started = false;
        let mut i = top;
        while i > 0 {
            i -= 1;
            let word = scalar[i];
            let mut bit = 32u32;
            while bit > 0 {
                bit -= 1;
                let set = ((word >> bit) & 1) != 0;
                if started {
                    out.dbl_in_place();
                    if set {
                        out.add_niels_in_place(niels);
                    }
                } else if set {
                    out.assign_from(self);
                    started = true;
                }
            }
        }
    }

    /// Normalize to canonical (non-Montgomery) affine coordinates `(u, v)`.
    #[inline(never)]
    pub fn to_affine_canonical(&self) -> (FrLimbs, FrLimbs) {
        let z_inv = fr_inv0(self.z);
        (
            fr_from_mont(fr_mul(self.u, z_inv)),
            fr_from_mont(fr_mul(self.v, z_inv)),
        )
    }
}

/// Multiply the Jubjub prime-order subgroup generator by canonical scalar `< JUBJUB_R`.
#[inline(never)]
pub fn ec_mul_generator_into(scalar: &FrLimbs, out: &mut ExtPoint) {
    let generator = unsafe { &mut *core::ptr::addr_of_mut!(SCRATCH_PT) };
    generator.set_affine(&JUBJUB_GEN_U, &JUBJUB_GEN_V);
    generator.mul_scalar_into(scalar, out);
}

// ============================================================================
// Midnight SVDW Hash-to-Curve (BLS12-381 Fr -> JubjubSubgroup)
// ============================================================================

#[inline(never)]
fn weierstrass_gx(x: FrLimbs) -> FrLimbs {
    fr_add(fr_mul(fr_add(fr_sqr(x), SVDW_A), x), SVDW_B)
}

#[inline(never)]
fn map_to_curve_into(u: FrLimbs, out: &mut ExtPoint) {
    let tv1_sq = fr_mul(fr_sqr(u), SVDW_C1);
    let tv2 = fr_add(R_MONT, tv1_sq);
    let tv1 = fr_sub(R_MONT, tv1_sq);
    let tv3 = fr_inv0(fr_mul(tv1, tv2));
    let tv4 = fr_mul(fr_mul(fr_mul(u, tv1), tv3), SVDW_C3);

    let x1 = fr_sub(SVDW_C2, tv4);
    let gx1 = weierstrass_gx(x1);
    let (wx, mut wy) = if let Some(y) = fr_sqrt(gx1) {
        (x1, y)
    } else {
        let x2 = fr_add(SVDW_C2, tv4);
        let gx2 = weierstrass_gx(x2);
        if let Some(y) = fr_sqrt(gx2) {
            (x2, y)
        } else {
            let x3_t = fr_mul(fr_sqr(tv2), tv3);
            let x3 = fr_add(fr_mul(fr_sqr(x3_t), SVDW_C4), SVDW_Z);
            let gx3 = weierstrass_gx(x3);
            let y = match fr_sqrt(gx3) {
                Some(y) => y,
                None => trap(),
            };
            (x3, y)
        }
    };

    // Match sign bit (LSB of canonical non-Montgomery representation): sgn0(u) == sgn0(wy).
    let u_odd = fr_from_mont(u)[0] & 1;
    let y_odd = fr_from_mont(wy)[0] & 1;
    if u_odd != y_odd {
        wy = fr_neg(wy);
    }

    // Weierstrass -> Montgomery: (wx * K - J/3, wy * K).
    let mx = fr_sub(fr_mul(wx, MONT_K), MONT_J_DIV_3);
    let my = fr_mul(wy, MONT_K);

    // Montgomery -> Twisted Edwards.
    let s_plus_1 = fr_add(mx, R_MONT);
    let mut denom = fr_mul(s_plus_1, my);
    denom = fr_inv0(denom);
    let ed_u = fr_mul(fr_mul(denom, s_plus_1), mx);
    let ed_v = if is_zero(&denom) {
        R_MONT
    } else {
        fr_mul(fr_mul(denom, my), fr_sub(mx, R_MONT))
    };

    out.set_affine(&ed_u, &ed_v);
    out.clear_cofactor_in_place();
}

/// Midnight `HashToCurveGadget`: Poseidon sponge -> 2 elements -> SVDW map -> Jubjub subgroup sum.
#[inline(never)]
pub fn hash_to_curve_into(inputs_mont: &[FrLimbs], out: &mut ExtPoint) {
    let (x1, x2) = poseidon_squeeze2(inputs_mont);
    let p2 = unsafe { &mut *core::ptr::addr_of_mut!(SCRATCH_PT) };
    let n = unsafe { &mut *core::ptr::addr_of_mut!(SCRATCH_NIELS) };
    map_to_curve_into(x1, out);
    map_to_curve_into(x2, p2);
    p2.write_niels(n);
    out.add_niels_in_place(n);
}
