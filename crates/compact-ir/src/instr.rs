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

//! Self-contained SSA instruction set for off-chain Compact circuit execution.

use serde::{Deserialize, Serialize};

use crate::types::{AlignmentAtom, TypeDef, WireConstraint, WireType};

/// SSA wire register index inside a circuit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct VarId(pub u32);

/// Off-circuit host value handle index for `Opaque<T>` pass-through.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct HostVarId(pub u32);

/// SSA operand: a wire register, small signed integer immediate, or LE byte immediate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Val {
    Var {
        id: VarId,
    },
    Imm {
        #[serde(with = "crate::serde_int::serde_i128")]
        value: i128,
    },
    ImmBytes {
        bytes: Vec<u8>,
    },
}

impl Val {
    pub const TRUE: Self = Self::Imm { value: 1 };
    pub const FALSE: Self = Self::Imm { value: 0 };

    pub const fn is_const_true(&self) -> bool {
        matches!(self, Self::Imm { value: 1 })
    }

    pub const fn is_const_false(&self) -> bool {
        matches!(self, Self::Imm { value: 0 })
    }
}

/// Built-in runtime witness oracle provided by the host environment.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NativeWitness {
    OwnPublicKey,
    CreateZswapInput,
    CreateZswapOutput,
}

/// What private oracle a [`Instr::Witness`] instruction invokes.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum WitnessTarget {
    User { name: String },
    Native { op: NativeWitness },
    ContractCall { contract: String, method: String },
}

/// One typed output wire bound by a witness call.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessOut {
    pub var: VarId,
    pub wire_type: WireType,
    pub constraint: WireConstraint,
}

/// One typed argument passed to a witness or cross-contract call.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedVal {
    #[serde(rename = "type")]
    pub ty: TypeDef,
    pub wires: Vec<Val>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub host_vars: Vec<HostVarId>,
}

/// One typed value decoded from a `Popeq` inside an [`Instr::Ledger`] transaction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LedgerRead {
    pub var: VarId,
    pub wire_type: WireType,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub encoded_vars: Vec<VarId>,
}

/// Single segment of an Impact VM ledger state path.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PathSegment {
    Static {
        index: u32,
    },
    Dynamic {
        alignment: Vec<AlignmentAtom>,
        values: Vec<Val>,
    },
    Stack,
}

/// Structured Impact VM `StateValue` literal for `push` / `pushs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ImpactStateValue {
    Null,
    Cell {
        alignment: Vec<AlignmentAtom>,
        values: Vec<Val>,
    },
    EmptyMap,
    MerkleTree {
        depth: u32,
    },
    Array {
        items: Vec<ImpactStateValue>,
    },
}

/// Single Impact VM instruction executed during an [`Instr::Ledger`] transaction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum ImpactVmOp {
    Dup {
        n: u8,
    },
    Swap {
        n: u8,
    },
    Idx {
        cached: bool,
        push_path: bool,
        path: Vec<PathSegment>,
    },
    Popeq {
        cached: bool,
        alignment: Vec<AlignmentAtom>,
        results: Vec<Val>,
    },
    Push {
        storage: bool,
        value: ImpactStateValue,
    },
    Lt,
    Eq,
    Type,
    Size,
    Neg,
    Log,
    Root,
    Pop,
    Branch {
        skip: u32,
    },
    Jmp {
        skip: u32,
    },
    Add,
    Concat {
        cached: bool,
        n: u64,
    },
    Member,
    Rem {
        cached: bool,
    },
    Addi {
        immediate: Val,
    },
    Subi {
        immediate: Val,
    },
    Ins {
        cached: bool,
        n: u8,
    },
    Ckpt,
}

/// Structured SSA instruction for off-chain Compact circuit rehearsal.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Instr {
    Witness {
        guard: Val,
        target: WitnessTarget,
        args: Vec<TypedVal>,
        ret_type: TypeDef,
        outs: Vec<WitnessOut>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        host_outs: Vec<HostVarId>,
    },
    Ledger {
        guard: Val,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        reads: Vec<LedgerRead>,
        ops: Vec<ImpactVmOp>,
    },
    ConstrainToBoolean {
        val: Val,
    },
    ConstrainBits {
        val: Val,
        bits: u32,
    },
    ConstrainEq {
        a: Val,
        b: Val,
    },
    LessThan {
        a: Val,
        b: Val,
        bits: u32,
        output: VarId,
    },
    Copy {
        val: Val,
        output: VarId,
    },
    Encode {
        input: Val,
        outputs: Vec<VarId>,
    },
    PersistentHash {
        alignment: Vec<AlignmentAtom>,
        inputs: Vec<Val>,
        output: VarId,
    },
    Keccak256 {
        alignment: Vec<AlignmentAtom>,
        inputs: Vec<Val>,
        output: VarId,
    },
    Sha512 {
        alignment: Vec<AlignmentAtom>,
        inputs: Vec<Val>,
        output: VarId,
    },
    TransientHash {
        inputs: Vec<Val>,
        output: VarId,
    },
    BytesIntoNatives {
        bytes: VarId,
        outputs: Vec<VarId>,
    },
    BytesFromNatives {
        inputs: Vec<Val>,
        len: u32,
        output: VarId,
    },
    ToBytes {
        input: Val,
        output: VarId,
    },
    FromBytes {
        bytes: VarId,
        wire_type: WireType,
        output: VarId,
    },
    Slice {
        bytes: VarId,
        start: u32,
        len: u32,
        output: VarId,
    },
    JubjubScalarFromNative {
        native: Val,
        output: VarId,
    },
    DivModPowerOfTwo {
        val: Val,
        bits: u32,
        quotient: VarId,
        remainder: VarId,
    },
    TestEq {
        a: Val,
        b: Val,
        output: VarId,
    },
    Not {
        a: Val,
        output: VarId,
    },
    Add {
        a: Val,
        b: Val,
        output: VarId,
    },
    Mul {
        a: Val,
        b: Val,
        output: VarId,
    },
    Neg {
        a: Val,
        output: VarId,
    },
    Inv {
        a: Val,
        output: VarId,
    },
    EcMul {
        a: Val,
        scalar: Val,
        output: VarId,
    },
    EcMulGenerator {
        scalar: Val,
        output: VarId,
    },
    HashToCurve {
        inputs: Vec<Val>,
        output: VarId,
    },
    IntoCoordinates {
        point: Val,
        x: VarId,
        y: VarId,
    },
    FromCoordinates {
        x: Val,
        y: Val,
        output: VarId,
    },
    CondSelect {
        bit: Val,
        a: Val,
        b: Val,
        output: VarId,
    },
    Assert {
        cond: Val,
        message: String,
    },
    Output {
        vals: Vec<Val>,
    },
}
