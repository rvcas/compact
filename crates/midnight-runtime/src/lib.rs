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

//! Pure-Rust Compact contract execution & off-chain rehearsal runtime.
//!
//! Executes versioned [`compact_ir::ContractBundle`] artifacts natively against
//! [`midnight_core`]'s Impact VM and crypto primitives — zero JavaScript, zero Node.js,
//! and ready for both direct Rust SDK usage and future MIP-0025 capsule isolation.

pub mod codec;
pub mod error;
pub mod field;
pub mod interp;
pub mod ledger;
pub mod value;
pub mod vm_ops;
pub mod wire;
pub mod witness;

use std::sync::Arc;

pub use codec::{aligned_to_value, value_to_aligned};
pub use compact_ir::ContractBundle;
pub use error::RuntimeError;
pub use field::{EdwardsPoint, WeierstrassPoint};
pub use interp::{
    RehearsalOptions, RehearsalResult, dry_run_missing_witnesses, execute_constructor,
    execute_pure, rehearse_impure,
};
pub use ledger::{LedgerReader, initial_state_for_bundle};
pub use midnight_core::vm::{GasSummary, MemLogItem, MemStateValue};
pub use value::{CompactValue, OpaqueValue, default_value_for_type};
pub use witness::{
    ContractCallRecord, ContractResolver, MemoryContractResolver, MissingWitnessInfo, NoWitnesses,
    ResolvedContract, WitnessHost, WitnessMap,
};

/// High-level pure-Rust runner for a compiled [`ContractBundle`].
#[derive(Debug, Clone)]
pub struct ContractRuntime {
    bundle: Arc<ContractBundle>,
}

impl ContractRuntime {
    pub fn new(bundle: ContractBundle) -> Self {
        Self {
            bundle: Arc::new(bundle),
        }
    }

    pub fn from_arc(bundle: Arc<ContractBundle>) -> Self {
        Self { bundle }
    }

    pub fn from_json(json: &str) -> Result<Self, RuntimeError> {
        Ok(Self::new(ContractBundle::from_json(json)?))
    }

    pub fn bundle(&self) -> &ContractBundle {
        &self.bundle
    }

    pub fn bundle_arc(&self) -> Arc<ContractBundle> {
        Arc::clone(&self.bundle)
    }

    /// Construct initial on-chain ledger state and run the contract's constructor (if present).
    pub fn initial_state(
        &self,
        args: &[CompactValue],
        witnesses: &mut dyn WitnessHost,
        contract_address: [u8; 32],
        coin_public_key: [u8; 32],
    ) -> Result<MemStateValue, RuntimeError> {
        let base = initial_state_for_bundle(&self.bundle)?;
        match &self.bundle.constructor {
            Some(ctor) => execute_constructor(
                ctor,
                args,
                base,
                contract_address,
                coin_public_key,
                witnesses,
            ),
            None => {
                if !args.is_empty() {
                    return Err(RuntimeError::ArityMismatch {
                        circuit: "constructor".into(),
                        expected: 0,
                        got: args.len(),
                    });
                }
                Ok(base)
            }
        }
    }

    /// Execute an exported pure circuit directly.
    pub fn call_pure(
        &self,
        name: &str,
        args: &[CompactValue],
    ) -> Result<CompactValue, RuntimeError> {
        let circuit = self
            .bundle
            .circuit(name)
            .ok_or_else(|| RuntimeError::UnknownCircuit(name.to_owned()))?;
        execute_pure(circuit, args)
    }

    /// Rehearse an exported impure (`proof` or `impure`) circuit against `state`.
    pub fn rehearse(
        &self,
        name: &str,
        args: &[CompactValue],
        state: MemStateValue,
        witnesses: &mut dyn WitnessHost,
        opts: &RehearsalOptions<'_>,
    ) -> Result<RehearsalResult, RuntimeError> {
        let circuit = self
            .bundle
            .circuit(name)
            .ok_or_else(|| RuntimeError::UnknownCircuit(name.to_owned()))?;
        rehearse_impure(circuit, args, state, witnesses, opts)
    }

    /// Dry-run the contract constructor (if present) to collect all missing witnesses.
    pub fn dry_run_missing_witnesses_constructor(
        &self,
        args: &[CompactValue],
        witnesses: &mut dyn WitnessHost,
        contract_address: [u8; 32],
        coin_public_key: [u8; 32],
    ) -> Result<Vec<MissingWitnessInfo>, RuntimeError> {
        let Some(ctor) = &self.bundle.constructor else {
            return Ok(Vec::new());
        };
        let base = initial_state_for_bundle(&self.bundle)?;
        let opts = RehearsalOptions {
            contract_address,
            coin_public_key,
            ..Default::default()
        };
        dry_run_missing_witnesses(ctor, args, base, witnesses, &opts)
    }

    /// Dry-run an exported impure circuit to collect all reachable missing witnesses.
    pub fn dry_run_missing_witnesses(
        &self,
        name: &str,
        args: &[CompactValue],
        state: MemStateValue,
        witnesses: &mut dyn WitnessHost,
        opts: &RehearsalOptions<'_>,
    ) -> Result<Vec<MissingWitnessInfo>, RuntimeError> {
        let circuit = self
            .bundle
            .circuit(name)
            .ok_or_else(|| RuntimeError::UnknownCircuit(name.to_owned()))?;
        dry_run_missing_witnesses(circuit, args, state, witnesses, opts)
    }

    /// Create a typed [`LedgerReader`] view over `state`.
    pub fn ledger<'a>(&'a self, state: &'a MemStateValue) -> LedgerReader<'a> {
        LedgerReader::new(&self.bundle, state)
    }
}
