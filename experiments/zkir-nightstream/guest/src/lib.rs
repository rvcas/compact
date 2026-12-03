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
//! This single fixed `.wasm` binary validates and executes arbitrary canonical ZKIR bytecode
//! streamed through Nightstream host-event imports:
//! - `read_program_word` (absorbing) commits the exact ZKIR bytecode into `CommChainState`.
//! - `read_public_input` (absorbing) commits public inputs into `CommChainState`.
//! - `read_private_input` (non-absorbing advice) supplies private ZK witnesses.
//! - `write_output` (absorbing) commits public outputs into `CommChainState`.
//!
//! Any malformed bytecode, SSA violation, unknown opcode, missing `Output` terminator, or
//! failed runtime constraint executes `unreachable`, trapping the VM so Nightstream refuses
//! to produce a valid proof.

#![no_std]

use core::arch::wasm32::unreachable as trap;
use core::panic::PanicInfo;

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    trap()
}

pub const MAGIC: u32 = 0x5A4B_4952; // "ZKIR"
pub const VERSION: u32 = 1;
pub const MAX_REGS: usize = 32;
pub const MAX_OUTPUTS: u32 = 8;

// Canonical ZKIR VM opcodes (1..=14).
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

// Operand tags.
pub const OPERAND_VAR: u32 = 0;
pub const OPERAND_IMM: u32 = 1;

#[link(wasm_import_module = "zkir")]
unsafe extern "C" {
    fn read_program_word() -> u32;
    fn read_public_input() -> u64;
    fn read_private_input() -> u64;
    fn write_output(val: u64);
}

// Zero-initialized linear memory BSS register file (avoids stack memset overhead in trace rows).
static mut REGS: [u64; MAX_REGS] = [0; MAX_REGS];
static mut OUTS: [u64; MAX_OUTPUTS as usize] = [0; MAX_OUTPUTS as usize];

#[inline(always)]
fn get_reg(idx: u32) -> u64 {
    unsafe { (*core::ptr::addr_of!(REGS))[idx as usize] }
}

#[inline(always)]
fn set_reg(idx: u32, val: u64) {
    unsafe { (*core::ptr::addr_of_mut!(REGS))[idx as usize] = val }
}

#[inline(always)]
fn next_word() -> u32 {
    unsafe { read_program_word() }
}

#[inline(never)]
fn read_operand(next_reg: u32) -> u64 {
    let tag = next_word();
    if tag == OPERAND_VAR {
        let idx = next_word();
        if idx >= next_reg {
            trap();
        }
        get_reg(idx)
    } else if tag == OPERAND_IMM {
        let lo = next_word() as u64;
        let hi = next_word() as u64;
        lo | (hi << 32)
    } else {
        trap()
    }
}

#[inline(never)]
fn write_ssa_reg(next_reg: u32, val: u64) -> u32 {
    let dst = next_word();
    if dst != next_reg || (next_reg as usize) >= MAX_REGS {
        trap();
    }
    set_reg(next_reg, val);
    next_reg + 1
}

/// Entry point of the universal ZKIR zkVM guest.
#[unsafe(no_mangle)]
pub extern "C" fn run() {
    // 1. Validate canonical ZKIR bytecode header.
    let magic = next_word();
    if magic != MAGIC {
        trap();
    }
    let version = next_word();
    if version != VERSION {
        trap();
    }
    let num_inputs = next_word();
    let num_outputs = next_word();
    let num_instrs = next_word();

    if (num_inputs as usize) > MAX_REGS || num_outputs > MAX_OUTPUTS || num_instrs == 0 {
        trap();
    }

    // 2. Load public inputs into registers 0..num_inputs.
    let mut i = 0u32;
    while i < num_inputs {
        set_reg(i, unsafe { read_public_input() });
        i += 1;
    }
    let mut next_reg = num_inputs;

    // 3. Decode, validate, and execute each ZKIR instruction in strict SSA order.
    let mut saw_output = false;
    let mut pc = 0u32;
    while pc < num_instrs {
        let op = next_word();
        let is_last = pc + 1 == num_instrs;

        // `OP_OUTPUT` must appear if and only if this is the final instruction.
        if (op == OP_OUTPUT) != is_last {
            trap();
        }

        if op == OP_ADD {
            let a = read_operand(next_reg);
            let b = read_operand(next_reg);
            next_reg = write_ssa_reg(next_reg, a.wrapping_add(b));
        } else if op == OP_MUL {
            let a = read_operand(next_reg);
            let b = read_operand(next_reg);
            next_reg = write_ssa_reg(next_reg, a.wrapping_mul(b));
        } else if op == OP_NEG {
            let a = read_operand(next_reg);
            next_reg = write_ssa_reg(next_reg, 0u64.wrapping_sub(a));
        } else if op == OP_NOT {
            let a = read_operand(next_reg);
            if a > 1 {
                trap();
            }
            next_reg = write_ssa_reg(next_reg, if a == 0 { 1 } else { 0 });
        } else if op == OP_COPY {
            let v = read_operand(next_reg);
            next_reg = write_ssa_reg(next_reg, v);
        } else if op == OP_TEST_EQ {
            let a = read_operand(next_reg);
            let b = read_operand(next_reg);
            next_reg = write_ssa_reg(next_reg, if a == b { 1 } else { 0 });
        } else if op == OP_LESS_THAN {
            let a = read_operand(next_reg);
            let b = read_operand(next_reg);
            let bits = next_word();
            if bits == 0 || bits > 64 {
                trap();
            }
            if bits < 64 && ((a >> bits) != 0 || (b >> bits) != 0) {
                trap();
            }
            next_reg = write_ssa_reg(next_reg, if a < b { 1 } else { 0 });
        } else if op == OP_COND_SELECT {
            let bit = read_operand(next_reg);
            let a = read_operand(next_reg);
            let b = read_operand(next_reg);
            if bit > 1 {
                trap();
            }
            next_reg = write_ssa_reg(next_reg, if bit == 1 { a } else { b });
        } else if op == OP_ASSERT {
            let cond = read_operand(next_reg);
            if cond != 1 {
                trap();
            }
        } else if op == OP_CONSTRAIN_EQ {
            let a = read_operand(next_reg);
            let b = read_operand(next_reg);
            if a != b {
                trap();
            }
        } else if op == OP_CONSTRAIN_BOOL {
            let v = read_operand(next_reg);
            if v > 1 {
                trap();
            }
        } else if op == OP_CONSTRAIN_BITS {
            let v = read_operand(next_reg);
            let bits = next_word();
            if bits > 64 {
                trap();
            }
            if bits < 64 && (v >> bits) != 0 {
                trap();
            }
        } else if op == OP_PRIVATE_INPUT {
            let has_guard = next_word();
            let active = if has_guard == 0 {
                true
            } else if has_guard == 1 {
                let g = read_operand(next_reg);
                if g > 1 {
                    trap();
                }
                g == 1
            } else {
                trap()
            };
            let val = if active {
                unsafe { read_private_input() }
            } else {
                0
            };
            next_reg = write_ssa_reg(next_reg, val);
        } else if op == OP_OUTPUT {
            let count = next_word();
            if count != num_outputs {
                trap();
            }
            let mut k = 0u32;
            while k < count {
                let v = read_operand(next_reg);
                unsafe { (*core::ptr::addr_of_mut!(OUTS))[k as usize] = v };
                k += 1;
            }
            saw_output = true;
        } else {
            trap();
        }

        pc += 1;
    }

    if !saw_output {
        trap();
    }

    // 4. Emit all public outputs after the entire bytecode stream has been absorbed.
    let mut k = 0u32;
    while k < num_outputs {
        let v = unsafe { (*core::ptr::addr_of!(OUTS))[k as usize] };
        unsafe { write_output(v) };
        k += 1;
    }
}
