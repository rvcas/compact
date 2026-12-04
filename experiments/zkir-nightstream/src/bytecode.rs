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
pub const VERSION: u32 = 3;

pub const FLAG_INPUTS_PRIVATE: u32 = 1 << 0;
pub const FLAG_WIDE_IO: u32 = 1 << 1;

pub const MAX_REGS: usize = 32;
pub const MAX_PUB_OUTS: usize = 4;
pub const MAX_OUTPUTS: usize = 4;
pub const MAX_IMPACTS: usize = 96;
pub const MAX_HASH_BYTES: usize = 192;
pub const MAX_H2C_INPUTS: usize = 8;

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RegKind {
    Scalar,
    JubjubPoint,
}

#[derive(Debug, Error)]
pub enum BytecodeError {
    #[error("failed to read ZKIR metadata: {0}")]
    Metadata(String),

    #[error("unsupported ZKIR input type `{ty:?}` for `{name}`")]
    UnsupportedInputType { name: String, ty: IrType },

    #[error("unsupported ZKIR output type `{0:?}` (zkVM PoC supports `Native`)")]
    UnsupportedOutputType(IrType),

    #[error("unsupported ZKIR instruction in zkVM PoC: {0}")]
    UnsupportedInstruction(String),

    #[error("unsupported persistent_hash alignment segment: {0}")]
    UnsupportedAlignment(String),

    #[error("undefined ZKIR variable `{0}`")]
    UndefinedVariable(String),

    #[error("expected Jubjub point variable for `{0}`")]
    ExpectedPointRegister(String),

    #[error("circuit exceeds zkVM register limit ({MAX_REGS})")]
    RegisterLimitExceeded,

    #[error("circuit exceeds zkVM public_input limit ({MAX_PUB_OUTS})")]
    PublicInputLimitExceeded,

    #[error("circuit exceeds zkVM output limit ({MAX_OUTPUTS})")]
    OutputLimitExceeded,
}

/// Encoded canonical ZKIR VM bytecode stream (`Vec<u32>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZkirBytecode {
    pub words: Vec<u32>,
    pub flags: u32,
    pub num_inputs: usize,
    pub num_pub_outs: usize,
    pub num_outputs: usize,
    pub num_instrs: usize,
}

#[derive(Deserialize)]
struct InputMeta {
    name: String,
    #[serde(rename = "type")]
    val_t: IrType,
}

#[derive(Deserialize)]
#[serde(tag = "tag", content = "value", rename_all = "snake_case")]
enum AlignmentSegMeta {
    Atom(AlignmentAtomMeta),
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case")]
enum AlignmentAtomMeta {
    Bytes {
        length: u32,
    },
    #[serde(other)]
    Other,
}

/// Convert a BLS12-381 scalar `Fr` into 4 little-endian `u64` limbs (256 bits).
pub fn fr_to_u64_limbs(fr: Fr) -> [u64; 4] {
    let le = fr.as_le_bytes();
    let mut buf = [0u8; 32];
    let n = le.len().min(32);
    buf[..n].copy_from_slice(&le[..n]);
    [
        u64::from_le_bytes(buf[0..8].try_into().unwrap()),
        u64::from_le_bytes(buf[8..16].try_into().unwrap()),
        u64::from_le_bytes(buf[16..24].try_into().unwrap()),
        u64::from_le_bytes(buf[24..32].try_into().unwrap()),
    ]
}

/// Flatten a slice of `Fr` field elements into `u64` limbs (`4` limbs per `Fr`, little-endian).
pub fn frs_to_wide_limbs(frs: &[Fr]) -> Vec<u64> {
    let mut out = Vec::with_capacity(frs.len() * 4);
    for &fr in frs {
        out.extend_from_slice(&fr_to_u64_limbs(fr));
    }
    out
}

/// Encode a Midnight ZKIR `IrSource` with default flags (`0`: 64-bit public I/O).
pub fn encode_zkir_to_bytecode(ir: &IrSource) -> Result<ZkirBytecode, BytecodeError> {
    encode_zkir_to_bytecode_with_flags(ir, 0)
}

/// Encode a Midnight ZKIR `IrSource` into canonical `u32` bytecode for `zkir-vm-guest`
/// with explicit header `flags` (`FLAG_INPUTS_PRIVATE`, `FLAG_WIDE_IO`).
pub fn encode_zkir_to_bytecode_with_flags(
    ir: &IrSource,
    flags: u32,
) -> Result<ZkirBytecode, BytecodeError> {
    let inputs: Vec<InputMeta> = serde_json::from_value(
        serde_json::to_value(&ir.inputs).map_err(|e| BytecodeError::Metadata(e.to_string()))?,
    )
    .map_err(|e| BytecodeError::Metadata(e.to_string()))?;

    for inp in &inputs {
        if !matches!(inp.val_t, IrType::Native | IrType::JubjubScalar) {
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

    let num_pub_outs = ir
        .instructions
        .iter()
        .filter(|i| matches!(i, Instruction::PublicInput { .. }))
        .count();
    if num_pub_outs > MAX_PUB_OUTS {
        return Err(BytecodeError::PublicInputLimitExceeded);
    }

    let mut regs: HashMap<String, (u32, RegKind)> = HashMap::new();
    let mut next_reg: u32 = 0;
    for inp in &inputs {
        if (next_reg as usize) >= MAX_REGS {
            return Err(BytecodeError::RegisterLimitExceeded);
        }
        regs.insert(inp.name.clone(), (next_reg, RegKind::Scalar));
        next_reg += 1;
    }

    // Canonical 7-word header.
    let mut words = vec![
        MAGIC,
        VERSION,
        flags,
        inputs.len() as u32,
        num_pub_outs as u32,
        ir.outputs.len() as u32,
        ir.instructions.len() as u32,
    ];

    let push_operand = |words: &mut Vec<u32>,
                        regs: &HashMap<String, (u32, RegKind)>,
                        op: &Operand|
     -> Result<(), BytecodeError> {
        match op {
            Operand::Variable(id) => {
                let (idx, _) = regs
                    .get(&id.0)
                    .copied()
                    .ok_or_else(|| BytecodeError::UndefinedVariable(id.0.clone()))?;
                words.push(OPERAND_VAR);
                words.push(idx);
            }
            Operand::Immediate(fr) => {
                let limbs = fr_to_u64_limbs(*fr);
                if limbs[0] <= u64::from(u32::MAX)
                    && limbs[1] == 0
                    && limbs[2] == 0
                    && limbs[3] == 0
                {
                    words.push(OPERAND_IMM);
                    words.push(limbs[0] as u32);
                } else {
                    words.push(OPERAND_IMM256);
                    for limb in limbs {
                        words.push(limb as u32);
                        words.push((limb >> 32) as u32);
                    }
                }
            }
        }
        Ok(())
    };

    let point_reg_idx =
        |regs: &HashMap<String, (u32, RegKind)>, op: &Operand| -> Result<u32, BytecodeError> {
            match op {
                Operand::Variable(id) => match regs.get(&id.0).copied() {
                    Some((idx, RegKind::JubjubPoint)) => Ok(idx),
                    Some(_) => Err(BytecodeError::ExpectedPointRegister(id.0.clone())),
                    None => Err(BytecodeError::UndefinedVariable(id.0.clone())),
                },
                Operand::Immediate(imm) => {
                    Err(BytecodeError::ExpectedPointRegister(format!("{imm:?}")))
                }
            }
        };

    let is_point_operand = |regs: &HashMap<String, (u32, RegKind)>, op: &Operand| -> bool {
        matches!(
            op,
            Operand::Variable(id) if matches!(regs.get(&id.0), Some((_, RegKind::JubjubPoint)))
        )
    };

    let alloc_ssa = |words: &mut Vec<u32>,
                     regs: &mut HashMap<String, (u32, RegKind)>,
                     next_reg: &mut u32,
                     out: &Identifier,
                     kind: RegKind|
     -> Result<(), BytecodeError> {
        if (*next_reg as usize) >= MAX_REGS {
            return Err(BytecodeError::RegisterLimitExceeded);
        }
        let dst = *next_reg;
        regs.insert(out.0.clone(), (dst, kind));
        *next_reg += 1;
        words.push(dst);
        Ok(())
    };

    for instr in ir.instructions.iter() {
        match instr {
            Instruction::Add { a, b, output } => {
                if is_point_operand(&regs, a) && is_point_operand(&regs, b) {
                    words.push(OP_EC_ADD);
                    words.push(point_reg_idx(&regs, a)?);
                    words.push(point_reg_idx(&regs, b)?);
                    alloc_ssa(
                        &mut words,
                        &mut regs,
                        &mut next_reg,
                        output,
                        RegKind::JubjubPoint,
                    )?;
                } else {
                    words.push(OP_ADD);
                    push_operand(&mut words, &regs, a)?;
                    push_operand(&mut words, &regs, b)?;
                    alloc_ssa(
                        &mut words,
                        &mut regs,
                        &mut next_reg,
                        output,
                        RegKind::Scalar,
                    )?;
                }
            }
            Instruction::Mul { a, b, output } => {
                words.push(OP_MUL);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::Neg { a, output } => {
                words.push(OP_NEG);
                push_operand(&mut words, &regs, a)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::Not { a, output } => {
                words.push(OP_NOT);
                push_operand(&mut words, &regs, a)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::Copy { val, output } => {
                words.push(OP_COPY);
                push_operand(&mut words, &regs, val)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::TestEq { a, b, output } => {
                words.push(OP_TEST_EQ);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::LessThan { a, b, bits, output } => {
                words.push(OP_LESS_THAN);
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                words.push(*bits);
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::CondSelect { bit, a, b, output } => {
                words.push(OP_COND_SELECT);
                push_operand(&mut words, &regs, bit)?;
                push_operand(&mut words, &regs, a)?;
                push_operand(&mut words, &regs, b)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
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
                if !matches!(val_t, IrType::Native | IrType::JubjubScalar) {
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
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::PublicInput {
                guard,
                val_t,
                output,
            } => {
                if !matches!(val_t, IrType::Native | IrType::JubjubScalar) {
                    return Err(BytecodeError::UnsupportedInputType {
                        name: output.0.clone(),
                        ty: val_t.clone(),
                    });
                }
                words.push(OP_PUBLIC_INPUT);
                match guard {
                    None => words.push(0),
                    Some(g) => {
                        words.push(1);
                        push_operand(&mut words, &regs, g)?;
                    }
                }
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::Output { vals } => {
                words.push(OP_OUTPUT);
                words.push(vals.len() as u32);
                for v in vals {
                    push_operand(&mut words, &regs, v)?;
                }
            }
            Instruction::PersistentHash {
                alignment,
                inputs: hash_inputs,
                output,
            } => {
                let segs: Vec<AlignmentSegMeta> = serde_json::from_value(
                    serde_json::to_value(alignment)
                        .map_err(|e| BytecodeError::Metadata(e.to_string()))?,
                )
                .map_err(|e| BytecodeError::Metadata(e.to_string()))?;

                words.push(OP_PERSISTENT_HASH);
                words.push(segs.len() as u32);
                let mut inp_idx = 0usize;
                for seg in segs {
                    let byte_len = match seg {
                        AlignmentSegMeta::Atom(AlignmentAtomMeta::Bytes { length }) => length,
                        _ => {
                            return Err(BytecodeError::UnsupportedAlignment(format!(
                                "{alignment:?}"
                            )));
                        }
                    };
                    words.push(byte_len);
                    let field_count =
                        (byte_len / 31) as usize + usize::from(!byte_len.is_multiple_of(31));
                    if inp_idx + field_count > hash_inputs.len() {
                        return Err(BytecodeError::UnsupportedAlignment(
                            "persistent_hash input count shorter than alignment".into(),
                        ));
                    }
                    for op in &hash_inputs[inp_idx..inp_idx + field_count] {
                        push_operand(&mut words, &regs, op)?;
                    }
                    inp_idx += field_count;
                }
                if inp_idx != hash_inputs.len() {
                    return Err(BytecodeError::UnsupportedAlignment(
                        "persistent_hash has trailing inputs beyond alignment".into(),
                    ));
                }
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::BytesIntoNatives { bytes, outputs } => {
                words.push(OP_BYTES_INTO_NATIVES);
                push_operand(&mut words, &regs, bytes)?;
                words.push(outputs.len() as u32);
                for out in outputs {
                    alloc_ssa(&mut words, &mut regs, &mut next_reg, out, RegKind::Scalar)?;
                }
            }
            Instruction::Impact {
                guard,
                inputs: impact_inputs,
            } => {
                words.push(OP_IMPACT);
                push_operand(&mut words, &regs, guard)?;
                words.push(impact_inputs.len() as u32);
                for op in impact_inputs {
                    push_operand(&mut words, &regs, op)?;
                }
            }
            Instruction::HashToCurve {
                inputs: h2c_inputs,
                output,
            } => {
                if h2c_inputs.is_empty() || h2c_inputs.len() > MAX_H2C_INPUTS {
                    return Err(BytecodeError::UnsupportedInstruction(format!(
                        "hash_to_curve input count {} out of range 1..={MAX_H2C_INPUTS}",
                        h2c_inputs.len()
                    )));
                }
                words.push(OP_HASH_TO_CURVE);
                words.push(h2c_inputs.len() as u32);
                for op in h2c_inputs {
                    push_operand(&mut words, &regs, op)?;
                }
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::JubjubPoint,
                )?;
            }
            Instruction::EcMulGenerator { scalar, output } => {
                words.push(OP_EC_MUL_GENERATOR);
                push_operand(&mut words, &regs, scalar)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::JubjubPoint,
                )?;
            }
            Instruction::JubjubScalarFromNative { native, output } => {
                words.push(OP_JUBJUB_SCALAR_FROM_NATIVE);
                push_operand(&mut words, &regs, native)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::Scalar,
                )?;
            }
            Instruction::EcMul { a, scalar, output } => {
                words.push(OP_EC_MUL);
                words.push(point_reg_idx(&regs, a)?);
                push_operand(&mut words, &regs, scalar)?;
                alloc_ssa(
                    &mut words,
                    &mut regs,
                    &mut next_reg,
                    output,
                    RegKind::JubjubPoint,
                )?;
            }
            Instruction::Encode { input, outputs } => {
                if !is_point_operand(&regs, input) || outputs.len() != 2 {
                    return Err(BytecodeError::UnsupportedInstruction(format!(
                        "encode expects JubjubPoint -> 2 outputs, got {input:?} -> {outputs:?}"
                    )));
                }
                words.push(OP_ENCODE_POINT);
                words.push(point_reg_idx(&regs, input)?);
                for out in outputs {
                    alloc_ssa(&mut words, &mut regs, &mut next_reg, out, RegKind::Scalar)?;
                }
            }
            other => {
                return Err(BytecodeError::UnsupportedInstruction(format!("{other:?}")));
            }
        }
    }

    Ok(ZkirBytecode {
        words,
        flags,
        num_inputs: inputs.len(),
        num_pub_outs,
        num_outputs: ir.outputs.len(),
        num_instrs: ir.instructions.len(),
    })
}
