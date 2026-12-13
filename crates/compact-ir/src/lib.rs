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

//! Versioned, language-agnostic off-chain IR for compiled Compact contracts.
//!
//! `compact-ir` has zero compiler or cryptographic dependencies so both the compiler
//! (`compact-artifacts` / `compact-driver`) and native/WASM runtimes (`midnight-runtime`)
//! can share a single self-contained representation of contract schemas and executable
//! circuit bodies.

pub mod error;
pub mod instr;
pub mod types;

pub(crate) mod serde_i128 {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(v: &i128, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&v.to_string())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<i128, D::Error> {
        let s = String::deserialize(d)?;
        s.parse::<i128>().map_err(serde::de::Error::custom)
    }
}

pub(crate) mod serde_u128 {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(v: &u128, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&v.to_string())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u128, D::Error> {
        let s = String::deserialize(d)?;
        s.parse::<u128>().map_err(serde::de::Error::custom)
    }
}

pub use error::IrError;
pub use instr::{
    HostVarId, ImpactStateValue, ImpactVmOp, Instr, LedgerRead, NativeWitness, PathSegment,
    TypedVal, Val, VarId, WitnessOut, WitnessTarget,
};
pub use types::{
    AlignmentAtom, CurveFieldKind, CurveKind, FIELD_BYTES, LedgerAdtDef, LedgerFieldDef,
    StructFieldDef, TypeDef, WireConstraint, WireType,
};

use serde::{Deserialize, Serialize};

/// Current schema version for [`ContractBundle`].
pub const IR_FORMAT_VERSION: u32 = 1;

/// Execution mode of a compiled circuit entry in [`ContractBundle`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CircuitKind {
    /// Exported impure circuit backed by a Halo2 proof (`.bzkir` / `.prover` / `.verifier`).
    Proof,
    /// Exported impure circuit without a proof artifact.
    Impure,
    /// Exported pure circuit (no ledger state or proof).
    Pure,
    /// Contract constructor initializing ledger state at deployment.
    Constructor,
}

/// Parameter metadata mapping high-level arguments to SSA wire & host registers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamDef {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeDef,
    pub wires: Vec<VarId>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub host_vars: Vec<HostVarId>,
}

/// Signature of a declared user witness function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessDef {
    pub name: String,
    pub params: Vec<WitnessParamDef>,
    pub ret_type: TypeDef,
}

/// Named parameter of a declared user witness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessParamDef {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeDef,
}

/// Self-contained executable MIR for a single circuit or constructor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CircuitDef {
    pub name: String,
    pub kind: CircuitKind,
    pub params: Vec<ParamDef>,
    pub ret_type: TypeDef,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ret_host_vars: Vec<HostVarId>,
    pub inputs: Vec<(VarId, WireType)>,
    pub output_types: Vec<WireType>,
    pub instructions: Vec<Instr>,
}

/// Self-contained compiled Compact contract artifact (`contract/contract.ir.json`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractBundle {
    pub format_version: u32,
    pub ledger: Vec<LedgerFieldDef>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witnesses: Vec<WitnessDef>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub constructor: Option<CircuitDef>,
    pub circuits: Vec<CircuitDef>,
}

impl ContractBundle {
    /// Serialize this contract bundle as deterministic pretty-printed JSON.
    pub fn to_json_pretty(&self) -> Result<String, IrError> {
        Ok(serde_json::to_string_pretty(self)?)
    }

    /// Deserialize and version-check a contract bundle from JSON.
    pub fn from_json(json: &str) -> Result<Self, IrError> {
        let bundle: Self = serde_json::from_str(json)?;
        if bundle.format_version != IR_FORMAT_VERSION {
            return Err(IrError::UnsupportedVersion {
                found: bundle.format_version,
                supported: IR_FORMAT_VERSION,
            });
        }
        Ok(bundle)
    }

    /// Look up any circuit (`proof`, `impure`, or `pure`) by name.
    pub fn circuit(&self, name: &str) -> Option<&CircuitDef> {
        self.circuits.iter().find(|c| c.name == name)
    }

    /// Look up an impure (`proof` or `impure`) circuit by name.
    pub fn impure_circuit(&self, name: &str) -> Option<&CircuitDef> {
        self.circuits
            .iter()
            .find(|c| c.name == name && matches!(c.kind, CircuitKind::Proof | CircuitKind::Impure))
    }

    /// Look up a pure circuit by name.
    pub fn pure_circuit(&self, name: &str) -> Option<&CircuitDef> {
        self.circuits
            .iter()
            .find(|c| c.name == name && c.kind == CircuitKind::Pure)
    }

    /// Iterate over proof-backed circuit names (in declaration order).
    pub fn proof_circuit_names(&self) -> impl Iterator<Item = &str> {
        self.circuits
            .iter()
            .filter(|c| c.kind == CircuitKind::Proof)
            .map(|c| c.name.as_str())
    }
}
