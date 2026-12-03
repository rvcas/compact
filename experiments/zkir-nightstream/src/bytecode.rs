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

//! Canonical binary bytecode encoder from Midnight ZKIR (`IrSource`) to the `zkir-vm-guest`
//! WebAssembly zkVM wire format.

use std::collections::HashMap;

use midnight_transient_crypto::curve::Fr;
use midnight_zkir::ir::Operand;
use midnight_zkir::ir_types::IrType;
use midnight_zkir::{Identifier, Instruction, IrSource};
use serde::Deserialize;
use thiserror::Error;

pub const MAGIC: u32 = 0x5A4B_4952; // "ZKIR"
pub const VERSION: u32 = 1;
pub const MAX_REGS: usize = 32;
pub const MAX_OUTPUTS: usize = 8;

// Must stay in exact lockstep with `guest/src/lib.rs`.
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

pub const OPERAND_VAR: u32 = 0;
pub const OPERAND_IMM: u32 = 1;

#[derive(Debug, Error)]
pub enum BytecodeError {
    #[error("failed to read ZKIR input metadata: {0}")]
    InputMetadata(String),

    #[error("unsupported ZKIR input type `{ty:?}` for `{name}` (zkVM PoC supports `Native`)")]
    UnsupportedInputType { name: String, ty: IrType },

    #[error("unsupported ZKIR output type `{0:?}` (zkVM PoC supports `Native`)")]
    UnsupportedOutputType(IrType),

    #[error("unsupported ZKIR instruction in zkVM PoC: {0}")]
    UnsupportedInstruction(String),

    #[error("immediate {0} does not fit in a 64-bit wire")]
    ImmediateOutOfRange(String),

    #[error("undefined ZKIR variable `{0}`")]
    UndefinedVariable(String),

    #[error("circuit exceeds zkVM register limit ({MAX_REGS})")]
    RegisterLimitExceeded,

    #[error("circuit exceeds zkVM output limit ({MAX_OUTPUTS})")]
    OutputLimitExceeded,
}

/// Encoded canonical ZKIR VM bytecode stream (`Vec<u32>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZkirBytecode {
    pub words: Vec<u32>,
    pub num_inputs: usize,
    pub num_outputs: usize,
    pub num_instrs: usize,
}

#[derive(Deserialize)]
struct InputMeta {
    name: String,
    #[serde(rename = "type")]
    val_t: IrType,
}

fn fr_to_u64(fr: Fr) -> Result<u64, BytecodeError> {
    let le = fr.as_le_bytes();
    if le.len() > 8 && le[8..].iter().any(|&b| b != 0) {
        let neg = (-fr).as_le_bytes();
        if neg.len() <= 8 || neg[8..].iter().all(|&b| b == 0) {
            let mut buf = [0u8; 8];
            let n = neg.len().min(8);
            buf[..n].copy_from_slice(&neg[..n]);
            let mag = u64::from_le_bytes(buf);
            if mag <= i64::MAX as u64 {
                return Ok((-(mag as i64)) as u64);
            }
        }
        return Err(BytecodeError::ImmediateOutOfRange(format!("{fr:?}")));
    }
    let mut buf = [0u8; 8];
    let n = le.len().min(8);
    buf[..n].copy_from_slice(&le[..n]);
    Ok(u64::from_le_bytes(buf))
}

/// Encode a Midnight ZKIR `IrSource` into canonical `u32` bytecode for `zkir-vm-guest`.
pub fn encode_zkir_to_bytecode(ir: &IrSource) -> Result<ZkirBytecode, BytecodeError> {
    let inputs: Vec<InputMeta> = serde_json::from_value(
        serde_json::to_value(&ir.inputs)
            .map_err(|e| BytecodeError::InputMetadata(e.to_string()))?,
    )
    .map_err(|e| BytecodeError::InputMetadata(e.to_string()))?;

    for inp in &inputs {
        if inp.val_t != IrType::Native {
            return Err(BytecodeError::UnsupportedInputType {
                name: inp.name.clone(),
                ty: inp.val_t.clone(),
            });
        }
    }
    if ir.outputs.len() > MAX_OUTPUTS {
        return Err(BytecodeError::OutputLimitExceeded);
    }
    for ty in &ir.outputs {
        if *ty != IrType::Native {
            return Err(BytecodeError::UnsupportedOutputType(ty.clone()));
        }
    }

    let mut regs: HashMap<String, u32> = HashMap::new();
    let mut next_reg: u32 = 0;
    for inp in &inputs {
        if (next_reg as usize) >= MAX_REGS {
            return Err(BytecodeError::RegisterLimitExceeded);
        }
        regs.insert(inp.name.clone(), next_reg);
        next_reg += 1;
    }

    // Canonical 5-word header.
    let mut words = vec![
        MAGIC,
        VERSION,
        inputs.len() as u32,
        ir.outputs.len() as u32,
        ir.instructions.len() as u32,
    ];

    let push_operand = |words: &mut Vec<u32>,
                        regs: &HashMap<String, u32>,
                        op: &Operand|
     -> Result<(), BytecodeError> {
        match op {
            Operand::Variable(id) => {
                let idx = regs
                    .get(&id.0)
                    .copied()
                    .ok_or_else(|| BytecodeError::UndefinedVariable(id.0.clone()))?;
                words.push(OPERAND_VAR);
                words.push(idx);
            }
            Operand::Immediate(fr) => {
                let val = fr_to_u64(*fr)?;
                words.push(OPERAND_IMM);
                words.push(val as u32);
                words.push((val >> 32) as u32);
            }
        }
        Ok(())
    };

    let alloc_ssa = |words: &mut Vec<u32>,
                     regs: &mut HashMap<String, u32>,
                     next_reg: &mut u32,
                     out: &Identifier|
     -> Result<(), BytecodeError> {
        if (*next_reg as usize) >= MAX_REGS {
            return Err(BytecodeError::RegisterLimitExceeded);
        }
        let dst = *next_reg;
        regs.insert(out.0.clone(), dst);
        *next_reg += 1;
        words.push(dst);
        Ok(())
    };

    for instr in ir.instructions.iter() {
        match instr {
            Instruction::Add { a, b, output } => {
                words.push(OP_ADD);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::Mul { a, b, output } => {
                words.push(OP_MUL);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::Neg { a, output } => {
                words.push(OP_NEG);
                push_operand(&mut words, &regs, a)?;
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::Not { a, output } => {
                words.push(OP_NOT);
                push_operand(&mut words, &regs, a)?;
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::Copy { val, output } => {
                words.push(OP_COPY);
                push_operand(&mut words, &regs, val)?;
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::TestEq { a, b, output } => {
                words.push(OP_TEST_EQ);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::LessThan { a, b, bits, output } => {
                words.push(OP_LESS_THAN);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                words.push(*bits);
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::CondSelect { bit, a, b, output } => {
                words.push(OP_COND_SELECT);
                push_operand(&mut words, &regs, bit)?;
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::Assert { cond } => {
                words.push(OP_ASSERT);
                push_operand(&mut words, &regs, cond)?;
            }
            Instruction::ConstrainEq { a, b } => {
                words.push(OP_CONSTRAIN_EQ);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
            }
            Instruction::ConstrainToBoolean { val } => {
                words.push(OP_CONSTRAIN_BOOL);
                push_operand(&mut words, &regs, val)?;
            }
            Instruction::ConstrainBits { val, bits } => {
                words.push(OP_CONSTRAIN_BITS);
                push_operand(&mut words, &regs, val)?;
                words.push(*bits);
            }
            Instruction::PrivateInput {
                guard,
                val_t,
                output,
            } => {
                if *val_t != IrType::Native {
                    return Err(BytecodeError::UnsupportedInputType {
                        name: output.0.clone(),
                        ty: val_t.clone(),
                    });
                }
                words.push(OP_PRIVATE_INPUT);
                match guard {
                    None => words.push(0),
                    Some(g) => {
                        words.push(1);
                        push_operand(&mut words, &regs, g)?;
                    }
                }
                alloc_ssa(&mut words, &mut regs, &mut next_reg, output)?;
            }
            Instruction::Output { vals } => {
                words.push(OP_OUTPUT);
                words.push(vals.len() as u32);
                for v in vals {
                    push_operand(&mut words, &regs, v)?;
                }
            }
            other => {
                return Err(BytecodeError::UnsupportedInstruction(format!("{other:?}")));
            }
        }
    }

    Ok(ZkirBytecode {
        words,
        num_inputs: inputs.len(),
        num_outputs: ir.outputs.len(),
        num_instrs: ir.instructions.len(),
    })
}
