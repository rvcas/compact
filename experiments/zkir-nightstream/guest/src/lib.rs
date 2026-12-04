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

//! Minimal `no_std` WebAssembly ZKIR zkVM guest for Nightstream (`neo-wasm`).
//!
//! This single fixed `.wasm` binary validates and executes canonical ZKIR v3 bytecode
//! (including 256-bit wires, multi-block SHA-256 `persistent_hash`, `bytes_into_natives`,
//! `impact` public transcript emissions, `public_input`, Midnight Poseidon + SVDW
//! `hash_to_curve`, and Jubjub twisted Edwards EC arithmetic) streamed through
//! Nightstream host-event imports:
//! - `read_program_word` (absorbing) commits the exact ZKIR bytecode into `CommChainState`.
//! - `read_public_input` (absorbing) commits public inputs & public transcript outputs.
//! - `read_private_input` (non-absorbing advice) supplies private ZK witnesses.
//! - `write_output` (absorbing) commits public outputs into `CommChainState`.
//! - `write_impact` (absorbing) commits Impact VM public transcript values into `CommChainState`.
//!
//! Any malformed bytecode, SSA violation, type mismatch, unknown opcode, invalid bounds,
//! or failed runtime constraint executes `unreachable`, trapping the VM so Nightstream
//! refuses to produce a valid proof.

#![no_std]

mod crypto;
mod poseidon_consts;

use core::arch::wasm32::unreachable as trap;
use core::panic::PanicInfo;

use crate::crypto::ExtPoint;
use crate::poseidon_consts::FrLimbs;

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    trap()
}

pub const MAGIC: u32 = 0x5A4B_4952; // "ZKIR"
pub const VERSION: u32 = 3;

pub const FLAG_INPUTS_PRIVATE: u32 = 1 << 0;
pub const FLAG_WIDE_IO: u32 = 1 << 1;

pub const MAX_REGS: usize = 32;
pub const MAX_PUB_OUTS: u32 = 4;
pub const MAX_OUTPUTS: u32 = 4;
pub const MAX_IMPACTS: usize = 96;
pub const MAX_HASH_BYTES: usize = 192;
pub const MAX_H2C_INPUTS: usize = 8;

// Canonical ZKIR VM opcodes (1..=24).
pub const OP_ADD: u32 = 1;
pub const OP_MUL: u32 = 2;
pub const OP_NEG: u32 = 3;
pub const OP_NOT: u32 = 4;
pub const OP_COPY: u32 = 5;
pub const OP_TEST_EQ: u32 = 6;
pub const OP_LESS_THAN: u32 = 7;
pub const OP_COND_SELECT: u32 = 8;
pub const OP_ASSERT: u32 = 9;
pub const OP_CONSTRAIN_EQ: u32 = 10;
pub const OP_CONSTRAIN_BOOL: u32 = 11;
pub const OP_CONSTRAIN_BITS: u32 = 12;
pub const OP_PRIVATE_INPUT: u32 = 13;
pub const OP_OUTPUT: u32 = 14;
pub const OP_PERSISTENT_HASH: u32 = 15;
pub const OP_BYTES_INTO_NATIVES: u32 = 16;
pub const OP_IMPACT: u32 = 17;
pub const OP_PUBLIC_INPUT: u32 = 18;
pub const OP_HASH_TO_CURVE: u32 = 19;
pub const OP_EC_MUL_GENERATOR: u32 = 20;
pub const OP_JUBJUB_SCALAR_FROM_NATIVE: u32 = 21;
pub const OP_EC_MUL: u32 = 22;
pub const OP_EC_ADD: u32 = 23;
pub const OP_ENCODE_POINT: u32 = 24;

pub const OPERAND_VAR: u32 = 0;
pub const OPERAND_IMM: u32 = 1;
pub const OPERAND_IMM256: u32 = 2;

#[link(wasm_import_module = "zkir")]
unsafe extern "C" {
    fn read_program_word() -> u32;
    fn read_public_input() -> u64;
    fn read_private_input() -> u64;
    fn write_output(val: u64);
    fn write_impact(val: u64);
    pub(crate) fn hint_fr(op: u32, a0: u64, a1: u64, a2: u64, a3: u64) -> u32;
    pub(crate) fn read_hint_limb() -> u64;
}

type Word256 = [u64; 4];

static H_INIT: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

static K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

// Unified flat 8-byte aligned zero-initialized BSS table:
// - `0..32`   : SSA scalar registers (each written at most once -> upper limbs start zero!)
// - `32..34`  : operand scratch `SLOT_A`, `SLOT_B` (adjacent so `b = a.add(4)`)
// - `34..38`  : preloaded `PUB_OUTS` (`public_input` transcript values, 4)
// - `38..42`  : `OUTS` (4)
// - `42..138` : `IMPACTS` (96)
const SLOT_A: usize = MAX_REGS;
const SLOT_B: usize = MAX_REGS + 1;
const SLOT_PUB_OUTS: usize = MAX_REGS + 2;
const SLOT_OUTS: usize = SLOT_PUB_OUTS + MAX_PUB_OUTS as usize;
const SLOT_IMPACTS: usize = SLOT_OUTS + MAX_OUTPUTS as usize;
const TOTAL_SLOTS: usize = SLOT_IMPACTS + MAX_IMPACTS;

static mut SLOTS: [Word256; TOTAL_SLOTS] = [[0; 4]; TOTAL_SLOTS];
static mut POINTS: [ExtPoint; MAX_REGS] = [const {
    ExtPoint {
        u: [0; 8],
        v: [0; 8],
        z: [0; 8],
        t1: [0; 8],
        t2: [0; 8],
    }
}; MAX_REGS];
static mut REG_IS_POINT: [u8; MAX_REGS] = [0; MAX_REGS];
static mut H2C_BUF: [FrLimbs; MAX_H2C_INPUTS] = [[0; 8]; MAX_H2C_INPUTS];
static mut SHA_BUF: [u8; MAX_HASH_BYTES] = [0; MAX_HASH_BYTES];
static mut SHA_W: [u32; 64] = [0; 64];
static mut SHA_H: [u32; 8] = [0; 8];
static mut SHA_S: [u32; 8] = [0; 8];
static mut NEXT_REG: u32 = 0;
static mut IO_STEP: usize = 4;

#[inline(always)]
fn next_word() -> u32 {
    unsafe { read_program_word() }
}

#[inline(never)]
fn check(ok: bool) {
    if !ok {
        trap();
    }
}

#[inline(never)]
fn slot_ptr(idx: usize) -> *mut u64 {
    unsafe { (core::ptr::addr_of_mut!(SLOTS) as *mut u64).add(idx * 4) }
}

#[inline(never)]
fn copy_w256(dst: *mut u64, src: *const u64) {
    unsafe {
        *dst = *src;
        *dst.add(1) = *src.add(1);
        *dst.add(2) = *src.add(2);
        *dst.add(3) = *src.add(3);
    }
}

#[inline(never)]
fn read_limbs_from_slot(p: *const u64) -> FrLimbs {
    let p32 = p as *const u32;
    let mut out = [0u32; 8];
    let mut i = 0usize;
    while i < 8 {
        out[i] = unsafe { *p32.add(i) };
        i += 1;
    }
    out
}

#[inline(never)]
fn write_limbs_to_slot(dst: *mut u64, val: FrLimbs) {
    let dst32 = dst as *mut u32;
    let mut i = 0usize;
    while i < 8 {
        unsafe { *dst32.add(i) = val[i] };
        i += 1;
    }
}

#[inline(never)]
fn read_operand_into(dst: *mut u64) {
    let tag = next_word();
    if tag == OPERAND_VAR {
        let idx = next_word();
        check((idx < unsafe { NEXT_REG }) & (unsafe { REG_IS_POINT[idx as usize] } == 0));
        copy_w256(dst, slot_ptr(idx as usize));
    } else if tag == OPERAND_IMM {
        unsafe {
            *dst = next_word() as u64;
            *dst.add(1) = 0;
            *dst.add(2) = 0;
            *dst.add(3) = 0;
        }
    } else {
        check(tag == OPERAND_IMM256);
        let dst32 = dst as *mut u32;
        let mut i = 0usize;
        while i < 8 {
            unsafe { *dst32.add(i) = next_word() };
            i += 1;
        }
    }
}

#[inline(never)]
fn read_a() -> *mut u64 {
    let p = slot_ptr(SLOT_A);
    read_operand_into(p);
    p
}

#[inline(never)]
fn read_ab() -> *mut u64 {
    let a = read_a();
    read_operand_into(unsafe { a.add(4) });
    a
}

#[inline(never)]
fn read_u64_op() -> u64 {
    unsafe { *read_a() }
}

#[inline(never)]
fn read_point_idx() -> usize {
    let idx = next_word();
    check((idx < unsafe { NEXT_REG }) & (unsafe { REG_IS_POINT[idx as usize] } == 1));
    idx as usize
}

#[inline(never)]
fn alloc_ssa_idx() -> usize {
    let cur = unsafe { NEXT_REG };
    check((next_word() == cur) & ((cur as usize) < MAX_REGS));
    unsafe { NEXT_REG = cur + 1 };
    cur as usize
}

#[inline(never)]
fn alloc_ssa() -> *mut u64 {
    slot_ptr(alloc_ssa_idx())
}

#[inline(never)]
fn alloc_point_ssa() -> &'static mut ExtPoint {
    let idx = alloc_ssa_idx();
    unsafe {
        REG_IS_POINT[idx] = 1;
        &mut (*core::ptr::addr_of_mut!(POINTS))[idx]
    }
}

#[inline(never)]
fn write_u64_ssa(val: u64) {
    unsafe { *alloc_ssa() = val };
}

#[inline(never)]
fn read_eq_ab() -> u32 {
    let a = read_ab();
    let diff = unsafe {
        (*a ^ *a.add(4))
            | (*a.add(1) ^ *a.add(5))
            | (*a.add(2) ^ *a.add(6))
            | (*a.add(3) ^ *a.add(7))
    };
    u32::from(diff == 0)
}

#[inline(never)]
fn check_bits(a: *const u64, mut bits: u32) {
    check(bits <= 256);
    let mut i = 0usize;
    while i < 4 {
        let w = unsafe { *a.add(i) };
        if bits < 64 {
            if (w >> bits) != 0 {
                trap();
            }
            bits = 0;
        } else {
            bits -= 64;
        }
        i += 1;
    }
}

#[inline(never)]
fn read_bool_a() -> u32 {
    let a = read_a();
    unsafe {
        check((*a <= 1) & ((*a.add(1) | *a.add(2) | *a.add(3)) == 0));
        *a as u32
    }
}

#[inline(never)]
fn read_many(slot_base: usize, count: usize, active: u32) {
    let mut k = 0usize;
    while k < count {
        read_operand_into(slot_ptr(if active != 0 { slot_base + k } else { SLOT_A }));
        k += 1;
    }
}

/// Single-loop unified host I/O across `SLOTS[slot_base..slot_base + count]`.
/// `IO_STEP == 1` visits all 4 limbs per slot (wide 256-bit I/O);
/// `IO_STEP == 4` visits limb 0 of each slot (narrow 64-bit I/O).
/// `mode`: 0 = read_public, 1 = read_private, 2 = write_impact, 3 = write_output.
#[inline(never)]
fn io_slots(p: *mut u64, count: usize, mode: u32) {
    let step = unsafe { IO_STEP };
    let end = count * 4;
    let mut i = 0usize;
    while i < end {
        unsafe {
            let ptr = p.add(i);
            match mode {
                0 => *ptr = read_public_input(),
                1 => *ptr = read_private_input(),
                2 => write_impact(*ptr),
                _ => write_output(*ptr),
            }
        }
        i += step;
    }
}

#[inline(never)]
fn bswap32(x: u32) -> u32 {
    x.swap_bytes()
}

/// Multi-block SHA-256 over `SHA_BUF[0..msg_len]` (`msg_len <= MAX_HASH_BYTES - 9`).
#[inline(never)]
fn sha256_finish_into(msg_len: usize, dst: *mut u64) {
    let buf = core::ptr::addr_of_mut!(SHA_BUF) as *mut u8;
    let padded_len = (msg_len + 9).div_ceil(64) * 64;

    unsafe {
        *buf.add(msg_len) = 0x80;
        let mut p = msg_len + 1;
        while p < padded_len {
            *buf.add(p) = 0;
            p += 1;
        }
        *(buf.add(padded_len - 4) as *mut u32) = bswap32((msg_len as u32) * 8);
    }

    let h_ptr = core::ptr::addr_of_mut!(SHA_H) as *mut u32;
    let w_ptr = core::ptr::addr_of_mut!(SHA_W) as *mut u32;
    let k_ptr = K.as_ptr();
    copy_w256(h_ptr as *mut u64, H_INIT.as_ptr() as *const u64);

    let mut base = 0usize;
    while base < padded_len {
        let mut a = unsafe { *h_ptr };
        let mut b = unsafe { *h_ptr.add(1) };
        let mut c = unsafe { *h_ptr.add(2) };
        let mut d = unsafe { *h_ptr.add(3) };
        let mut e = unsafe { *h_ptr.add(4) };
        let mut f = unsafe { *h_ptr.add(5) };
        let mut g = unsafe { *h_ptr.add(6) };
        let mut h = unsafe { *h_ptr.add(7) };

        let mut r = 0usize;
        while r < 64 {
            let w_r = if r < 16 {
                bswap32(unsafe { *(buf.add(base + r * 4) as *const u32) })
            } else {
                let w15 = unsafe { *w_ptr.add(r - 15) };
                let w2 = unsafe { *w_ptr.add(r - 2) };
                let s0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3);
                let s1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10);
                unsafe {
                    (*w_ptr.add(r - 16))
                        .wrapping_add(s0)
                        .wrapping_add(*w_ptr.add(r - 7))
                        .wrapping_add(s1)
                }
            };
            unsafe { *w_ptr.add(r) = w_r };

            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(g ^ (e & (f ^ g)))
                .wrapping_add(unsafe { *k_ptr.add(r) })
                .wrapping_add(w_r);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) | (c & (a | b)));

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
            r += 1;
        }

        let s_ptr = core::ptr::addr_of_mut!(SHA_S) as *mut u32;
        unsafe {
            *s_ptr = a;
            *s_ptr.add(1) = b;
            *s_ptr.add(2) = c;
            *s_ptr.add(3) = d;
            *s_ptr.add(4) = e;
            *s_ptr.add(5) = f;
            *s_ptr.add(6) = g;
            *s_ptr.add(7) = h;
        }
        let mut j = 8usize;
        while j > 0 {
            j -= 1;
            let hv = unsafe { (*h_ptr.add(j)).wrapping_add(*s_ptr.add(j)) };
            unsafe {
                *h_ptr.add(j) = hv;
                *(dst as *mut u32).add(j) = bswap32(hv);
            }
        }
        base += 64;
    }
}

/// Entry point of the universal ZKIR zkVM guest.
#[unsafe(no_mangle)]
pub extern "C" fn run() {
    let magic = next_word();
    let ver = next_word();
    let flags = next_word();
    let num_inputs = next_word();
    let num_pub_outs = next_word();
    let num_outputs = next_word();
    let num_instrs = next_word();

    check(
        (magic == MAGIC)
            & (ver == VERSION)
            & (flags <= (FLAG_INPUTS_PRIVATE | FLAG_WIDE_IO))
            & ((num_inputs as usize) <= MAX_REGS)
            & (num_pub_outs <= MAX_PUB_OUTS)
            & (num_outputs <= MAX_OUTPUTS)
            & (num_instrs != 0),
    );

    unsafe { IO_STEP = if (flags & FLAG_WIDE_IO) != 0 { 1 } else { 4 } };
    // 1. Load circuit inputs (either public or non-absorbing private advice).
    io_slots(
        slot_ptr(0),
        num_inputs as usize,
        flags & FLAG_INPUTS_PRIVATE,
    );
    // 2. Preload all `public_input` transcript values upfront so `CommChainState` stays opcode-agnostic.
    io_slots(slot_ptr(SLOT_PUB_OUTS), num_pub_outs as usize, 0);

    unsafe { NEXT_REG = num_inputs };
    let mut pub_out_pos = 0usize;
    let mut impact_count = 0usize;

    let mut pc = 0u32;
    while pc < num_instrs {
        let op = next_word();
        check((op == OP_OUTPUT) == ((num_outputs > 0) & (pc + 1 == num_instrs)));

        match op {
            OP_ADD => write_u64_ssa(read_u64_op().wrapping_add(read_u64_op())),
            OP_MUL => write_u64_ssa(read_u64_op().wrapping_mul(read_u64_op())),
            OP_NEG => write_u64_ssa(0u64.wrapping_sub(read_u64_op())),
            OP_NOT => write_u64_ssa((1 - read_bool_a()) as u64),
            OP_COPY => {
                let a = read_a();
                copy_w256(alloc_ssa(), a);
            }
            OP_TEST_EQ => write_u64_ssa(read_eq_ab() as u64),
            OP_LESS_THAN => {
                let a = read_ab();
                let b = unsafe { a.add(4) };
                let bits = next_word();
                check(bits.wrapping_sub(1) < 64);
                check_bits(a, bits);
                check_bits(b, bits);
                write_u64_ssa(u64::from(unsafe { *a < *b }));
            }
            OP_COND_SELECT => {
                let bit = read_bool_a();
                let _ = read_ab();
                copy_w256(
                    alloc_ssa(),
                    slot_ptr(if bit != 0 { SLOT_A } else { SLOT_B }),
                );
            }
            OP_ASSERT => check(read_bool_a() != 0),
            OP_CONSTRAIN_EQ => check(read_eq_ab() != 0),
            OP_CONSTRAIN_BOOL => {
                let _ = read_bool_a();
            }
            OP_CONSTRAIN_BITS => {
                let a = read_a();
                check_bits(a, next_word());
            }
            OP_PRIVATE_INPUT => {
                let g = next_word();
                check(g <= 1);
                let active = if g == 0 { 1 } else { read_bool_a() };
                io_slots(alloc_ssa(), active as usize, 1);
            }
            OP_OUTPUT => {
                check(next_word() == num_outputs);
                read_many(SLOT_OUTS, num_outputs as usize, 1);
            }
            OP_PERSISTENT_HASH => {
                let mut atoms = next_word();
                let mut msg_len = 0usize;
                let buf = core::ptr::addr_of_mut!(SHA_BUF) as *mut u8;
                while atoms > 0 {
                    atoms -= 1;
                    let byte_len = next_word() as usize;
                    check((byte_len != 0) & (msg_len + byte_len <= MAX_HASH_BYTES - 9));
                    let mut rem = byte_len;
                    while rem > 0 {
                        let n = rem % 31;
                        let chunk = if n != 0 { n } else { 31 };
                        rem -= chunk;
                        let src = read_a();
                        check_bits(src, (chunk as u32) * 8);
                        let src_b = src as *const u8;
                        let dst_b = unsafe { buf.add(msg_len + rem) };
                        let mut ci = chunk;
                        while ci > 0 {
                            ci -= 1;
                            unsafe { *dst_b.add(ci) = *src_b.add(ci) };
                        }
                    }
                    msg_len += byte_len;
                }
                sha256_finish_into(msg_len, alloc_ssa());
            }
            OP_BYTES_INTO_NATIVES => {
                let a = read_a();
                check(next_word() == 2);
                let dst0 = alloc_ssa();
                copy_w256(dst0, a);
                unsafe { *(dst0 as *mut u8).add(31) = 0 };
                write_u64_ssa(unsafe { *(a as *const u8).add(31) as u64 });
            }
            OP_IMPACT => {
                let guard = read_bool_a();
                let count = next_word() as usize;
                check(impact_count + count <= MAX_IMPACTS);
                read_many(SLOT_IMPACTS + impact_count, count, guard);
                impact_count += count;
            }
            OP_PUBLIC_INPUT => {
                let g = next_word();
                check(g <= 1);
                let active = if g == 0 { 1 } else { read_bool_a() };
                let dst = alloc_ssa();
                if active != 0 {
                    check(pub_out_pos < (num_pub_outs as usize));
                    copy_w256(dst, slot_ptr(SLOT_PUB_OUTS + pub_out_pos));
                    pub_out_pos += 1;
                }
            }
            OP_HASH_TO_CURVE => {
                let count = next_word() as usize;
                check((count > 0) & (count <= MAX_H2C_INPUTS));
                let mut k = 0usize;
                while k < count {
                    let a = read_a();
                    let limbs = read_limbs_from_slot(a);
                    unsafe { H2C_BUF[k] = crypto::fr_to_mont(limbs) };
                    k += 1;
                }
                let dst = alloc_point_ssa();
                crypto::hash_to_curve_into(
                    unsafe {
                        core::slice::from_raw_parts(
                            core::ptr::addr_of!(H2C_BUF) as *const FrLimbs,
                            count,
                        )
                    },
                    dst,
                );
            }
            OP_EC_MUL_GENERATOR => {
                let scalar = read_limbs_from_slot(read_a());
                let dst = alloc_point_ssa();
                crypto::ec_mul_generator_into(&scalar, dst);
            }
            OP_JUBJUB_SCALAR_FROM_NATIVE => {
                let val = read_limbs_from_slot(read_a());
                let s = crypto::jubjub_scalar_from_native(val);
                write_limbs_to_slot(alloc_ssa(), s);
            }
            OP_EC_MUL => {
                let pt_idx = read_point_idx();
                let scalar = read_limbs_from_slot(read_a());
                let dst = alloc_point_ssa();
                let src = unsafe { &(*core::ptr::addr_of!(POINTS))[pt_idx] };
                src.mul_scalar_into(&scalar, dst);
            }
            OP_EC_ADD => {
                let a_idx = read_point_idx();
                let b_idx = read_point_idx();
                let dst = alloc_point_ssa();
                let a = unsafe { &(*core::ptr::addr_of!(POINTS))[a_idx] };
                let b = unsafe { &(*core::ptr::addr_of!(POINTS))[b_idx] };
                ExtPoint::add_into(a, b, dst);
            }
            OP_ENCODE_POINT => {
                let pt_idx = read_point_idx();
                let pt = unsafe { &(*core::ptr::addr_of!(POINTS))[pt_idx] };
                let (u, v) = pt.to_affine_canonical();
                write_limbs_to_slot(alloc_ssa(), u);
                write_limbs_to_slot(alloc_ssa(), v);
            }
            _ => trap(),
        }

        pc += 1;
    }

    check(pub_out_pos == (num_pub_outs as usize));
    io_slots(slot_ptr(SLOT_IMPACTS), impact_count, 2);
    io_slots(slot_ptr(SLOT_OUTS), num_outputs as usize, 3);
}
