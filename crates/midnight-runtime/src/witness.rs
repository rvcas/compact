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

//! Witness host abstractions, built-in native witnesses, and cross-contract resolution.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use compact_ir::{ContractBundle, NativeWitness};
use midnight_base_crypto::fab::AlignedValue;
use midnight_core::tx::ContractCallInput;
use midnight_core::vm::{GasSummary, MemLogItem, MemStateValue, VerifyOp, serialize_state_value};
use midnight_transient_crypto::curve::Fr;

use crate::RuntimeError;
use crate::value::CompactValue;

/// Recorded cross-contract callee execution (ordered in call-tree pre-order).
#[derive(Debug, Clone)]
pub struct ContractCallRecord {
    pub address: [u8; 32],
    pub entry_point: String,
    pub caller: [u8; 32],
    pub initial_state: MemStateValue,
    pub final_state: MemStateValue,
    pub input: AlignedValue,
    pub output: AlignedValue,
    pub verified_ops: Vec<VerifyOp>,
    pub private_transcript_outputs: Vec<AlignedValue>,
    pub events: Vec<MemLogItem>,
    pub comm_comm_rand: Fr,
    pub gas: GasSummary,
}

impl ContractCallRecord {
    /// Convert this callee record into a `midnight-core` [`ContractCallInput`] ready for `build_calls_tx`.
    pub fn to_contract_call_input(
        &self,
        verifier_key_bytes: Vec<u8>,
        key_location: impl Into<String>,
    ) -> Result<ContractCallInput, RuntimeError> {
        Ok(ContractCallInput {
            contract_address: self.address,
            entry_point: self.entry_point.clone(),
            contract_state_bytes: serialize_state_value(&self.initial_state)?,
            verifier_key_bytes,
            verified_ops: self.verified_ops.clone(),
            input: self.input.clone(),
            output: self.output.clone(),
            private_transcript_outputs: self.private_transcript_outputs.clone(),
            comm_comm_rand: self.comm_comm_rand,
            key_location: key_location.into(),
        })
    }
}

/// A missing user witness discovered during a read-only dry-run pass.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MissingWitnessInfo {
    /// Declared witness name in the contract IR.
    pub name: String,
    /// `true` when this witness sits behind a non-constant branch guard evaluated after an
    /// earlier missing witness was substituted with a default value.
    pub conditional: bool,
}

/// Host callback interface supplying user-defined `witness` implementations during rehearsal.
pub trait WitnessHost {
    fn call(&mut self, name: &str, args: &[CompactValue]) -> Result<CompactValue, RuntimeError>;

    /// Optional non-invoking check used during missing-witness dry-runs to tell whether a
    /// witness on a skipped guarded branch is already supplied.
    fn is_defined(&self, _name: &str) -> Option<bool> {
        None
    }
}

/// Default witness host that rejects any witness invocation.
#[derive(Debug, Default, Clone, Copy)]
pub struct NoWitnesses;

impl WitnessHost for NoWitnesses {
    fn call(&mut self, name: &str, _args: &[CompactValue]) -> Result<CompactValue, RuntimeError> {
        Err(RuntimeError::MissingWitness(name.to_owned()))
    }

    fn is_defined(&self, _name: &str) -> Option<bool> {
        Some(false)
    }
}

/// Witness host used for cross-contract callees (callees cannot invoke caller-supplied witnesses).
pub(crate) struct CalleeWitnessGuard {
    address_hex: String,
    circuit: String,
}

impl CalleeWitnessGuard {
    pub(crate) fn new(address: [u8; 32], circuit: impl Into<String>) -> Self {
        Self {
            address_hex: hex::encode(address),
            circuit: circuit.into(),
        }
    }
}

impl WitnessHost for CalleeWitnessGuard {
    fn call(&mut self, name: &str, _args: &[CompactValue]) -> Result<CompactValue, RuntimeError> {
        Err(RuntimeError::ContractCall {
            address: self.address_hex.clone(),
            method: self.circuit.clone(),
            reason: format!("callee invoked witness `{name}`; callees cannot use witnesses"),
        })
    }
}

type WitnessCallback = Box<dyn FnMut(&[CompactValue]) -> Result<CompactValue, RuntimeError> + Send>;

/// Closure-backed witness host mapping witness names to Rust callbacks.
#[derive(Default)]
pub struct WitnessMap {
    handlers: HashMap<String, WitnessCallback>,
}

impl WitnessMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with<F>(mut self, name: impl Into<String>, handler: F) -> Self
    where
        F: FnMut(&[CompactValue]) -> Result<CompactValue, RuntimeError> + Send + 'static,
    {
        self.handlers.insert(name.into(), Box::new(handler));
        self
    }

    pub fn insert<F>(&mut self, name: impl Into<String>, handler: F)
    where
        F: FnMut(&[CompactValue]) -> Result<CompactValue, RuntimeError> + Send + 'static,
    {
        self.handlers.insert(name.into(), Box::new(handler));
    }
}

impl WitnessHost for WitnessMap {
    fn call(&mut self, name: &str, args: &[CompactValue]) -> Result<CompactValue, RuntimeError> {
        let handler = self
            .handlers
            .get_mut(name)
            .ok_or_else(|| RuntimeError::MissingWitness(name.to_owned()))?;
        handler(args)
    }

    fn is_defined(&self, name: &str) -> Option<bool> {
        Some(self.handlers.contains_key(name))
    }
}

/// Resolved callee contract bundle and current on-chain state for cross-contract execution.
#[derive(Debug, Clone)]
pub struct ResolvedContract {
    pub bundle: Arc<ContractBundle>,
    pub state: MemStateValue,
}

/// Resolves deployed contracts by their 32-byte Midnight address for cross-contract calls.
///
/// Designed as a clean capsule-ready boundary: in-memory directories, local ledgers, or future
/// governed on-chain canonical executable registries all implement this trait.
pub trait ContractResolver {
    fn resolve(&self, address: [u8; 32]) -> Result<Option<ResolvedContract>, RuntimeError>;
}

/// In-memory address-to-contract registry for local simulation and testing.
#[derive(Debug, Default, Clone)]
pub struct MemoryContractResolver {
    entries: HashMap<[u8; 32], ResolvedContract>,
}

impl MemoryContractResolver {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register(
        &mut self,
        address: [u8; 32],
        bundle: Arc<ContractBundle>,
        state: MemStateValue,
    ) {
        self.entries
            .insert(address, ResolvedContract { bundle, state });
    }

    pub fn state(&self, address: [u8; 32]) -> Option<&MemStateValue> {
        self.entries.get(&address).map(|e| &e.state)
    }

    /// Commit every callee's final state from a root rehearsal call trace.
    pub fn commit(&mut self, calls: &[ContractCallRecord]) {
        for call in calls {
            if let Some(entry) = self.entries.get_mut(&call.address) {
                entry.state = call.final_state.clone();
            }
        }
    }
}

impl ContractResolver for MemoryContractResolver {
    fn resolve(&self, address: [u8; 32]) -> Result<Option<ResolvedContract>, RuntimeError> {
        Ok(self.entries.get(&address).cloned())
    }
}

/// Mutable per-root-call session state guarding against reentrancy and threading callee state updates.
pub(crate) struct CrossContractSession<'a> {
    resolver: &'a dyn ContractResolver,
    active: HashSet<[u8; 32]>,
    callees: HashMap<[u8; 32], ResolvedContract>,
}

impl<'a> CrossContractSession<'a> {
    pub(crate) fn new(root_address: [u8; 32], resolver: &'a dyn ContractResolver) -> Self {
        let mut active = HashSet::new();
        active.insert(root_address);
        Self {
            resolver,
            active,
            callees: HashMap::new(),
        }
    }

    pub(crate) fn begin_call(
        &mut self,
        address: [u8; 32],
        method: &str,
    ) -> Result<ResolvedContract, RuntimeError> {
        if !self.active.insert(address) {
            return Err(RuntimeError::ContractCall {
                address: hex::encode(address),
                method: method.to_owned(),
                reason: "reentrant cross-contract call is forbidden".into(),
            });
        }
        if let Some(cached) = self.callees.get(&address) {
            return Ok(cached.clone());
        }
        match self.resolver.resolve(address)? {
            Some(resolved) => Ok(resolved),
            None => {
                self.active.remove(&address);
                Err(RuntimeError::ContractCall {
                    address: hex::encode(address),
                    method: method.to_owned(),
                    reason: "contract address not found in resolver".into(),
                })
            }
        }
    }

    pub(crate) fn finish_call(
        &mut self,
        address: [u8; 32],
        bundle: Arc<ContractBundle>,
        final_state: MemStateValue,
    ) {
        self.active.remove(&address);
        self.callees.insert(
            address,
            ResolvedContract {
                bundle,
                state: final_state,
            },
        );
    }

    pub(crate) fn abort_call(&mut self, address: [u8; 32]) {
        self.active.remove(&address);
    }
}

/// Execute a built-in native Compact runtime witness (`ownPublicKey`, etc.).
pub(crate) fn eval_native_witness(
    op: NativeWitness,
    coin_public_key: [u8; 32],
    _args: &[CompactValue],
) -> Result<CompactValue, RuntimeError> {
    match op {
        NativeWitness::OwnPublicKey => Ok(CompactValue::struct_fields([(
            "bytes",
            CompactValue::bytes(coin_public_key.to_vec()),
        )])),
        NativeWitness::CreateZswapInput | NativeWitness::CreateZswapOutput => {
            Ok(CompactValue::unit())
        }
    }
}
