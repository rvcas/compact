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

//! Canonical Midnight v9 transaction construction, proving, sealing, hashing, and local ledger
//! verification/execution backed directly by `midnight-ledger-v9`.

use std::borrow::Cow;
use std::io;
use std::sync::{Arc, RwLock};

use midnight_base_crypto::fab::AlignedValue;
use midnight_base_crypto::hash::HashOutput;
use midnight_base_crypto::time::Timestamp;
use midnight_coin_structure::contract::ContractAddress;
use midnight_ledger_v9::construct::{PrePartitionContractCall, PreTranscript, SegmentSpecifier};
use midnight_ledger_v9::semantics::{TransactionContext, TransactionResult};
use midnight_ledger_v9::structure::{
    ContractDeploy, INITIAL_PARAMETERS, Intent, LedgerState, ProofMarker, ProofPreimageMarker,
    Signature, StandardTransaction, Transaction,
};
use midnight_ledger_v9::verify::WellFormedStrictness;
use midnight_onchain_runtime::context::{BlockContext, QueryContext};
use midnight_onchain_runtime::cost_model::INITIAL_COST_MODEL;
use midnight_onchain_runtime::state::{
    ChargedState, ContractOperation, ContractState, EntryPointBuf, StateValue,
};
use midnight_serialize::{tagged_deserialize, tagged_serialize};
use midnight_storage::db::InMemoryDB;
use midnight_storage::storage::HashMap as LedgerHashMap;
use midnight_transient_crypto::commitment::{PedersenRandomness, PureGeneratorPedersen};
use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::proofs::{
    KeyLocation, ParamsProver, ParamsProverProvider, Proof, ProofPreimage, ProverKey,
    ProvingKeyMaterial, ProvingProvider, Resolver, VerifierKey, Zkir,
};
use midnight_zkir::IrSource;
use rand::SeedableRng;
use rand::rngs::{OsRng, StdRng};

use crate::MidnightError;
use crate::prover::{NativeProver, poll_ready_now};
use crate::vm::VerifyOp;

/// Canonical unproven Midnight v9 transaction type.
pub type UnprovenTransaction =
    Transaction<Signature, ProofPreimageMarker, PedersenRandomness, InMemoryDB>;

/// Canonical proven & sealed Midnight v9 transaction type (ready for submission / ledger apply).
pub type SealedTransaction = Transaction<Signature, ProofMarker, PureGeneratorPedersen, InMemoryDB>;

/// Output of building a sealed contract deployment transaction.
#[derive(Debug, Clone)]
pub struct BuiltDeployTx {
    /// Deterministic 32-byte Midnight [`ContractAddress`] for the deployed contract.
    pub contract_address: [u8; 32],
    /// Tagged-serialized canonical sealed `Transaction` bytes.
    pub tx_bytes: Vec<u8>,
    /// Canonical 32-byte Midnight `TransactionHash`.
    pub tx_hash: [u8; 32],
}

/// Output of proving & sealing a Midnight v9 transaction.
#[derive(Debug, Clone)]
pub struct ProvenTx {
    /// Tagged-serialized canonical sealed `Transaction` bytes.
    pub tx_bytes: Vec<u8>,
    /// Canonical 32-byte Midnight `TransactionHash`.
    pub tx_hash: [u8; 32],
}

/// Inputs for building an unproven contract-call transaction.
#[derive(Debug, Clone)]
pub struct CallTxInput {
    pub network_id: String,
    pub contract_address: [u8; 32],
    pub entry_point: String,
    pub contract_state_bytes: Vec<u8>,
    pub verifier_key_bytes: Vec<u8>,
    pub verified_ops: Vec<VerifyOp>,
    pub input: AlignedValue,
    pub output: AlignedValue,
    pub private_transcript_outputs: Vec<AlignedValue>,
    pub comm_comm_rand: Fr,
    pub key_location: String,
    pub ttl_secs: u64,
}

/// Result of applying a transaction to [`LocalLedger`].
#[derive(Debug, Clone)]
pub struct LocalApplyResult {
    pub tx_hash: [u8; 32],
    pub status: LocalTxStatus,
    pub error: Option<String>,
}

/// Finalized status of a transaction applied to [`LocalLedger`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalTxStatus {
    Succeed,
    Partial,
    Fail,
}

impl LocalTxStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Succeed => "succeed",
            Self::Partial => "partial",
            Self::Fail => "fail",
        }
    }
}

fn contract_operation_from_vk_bytes(vk_bytes: &[u8]) -> Result<ContractOperation, MidnightError> {
    let mut op = ContractOperation::new(None, None);
    if let Ok(vk) = tagged_deserialize::<VerifierKey>(&mut &vk_bytes[..]) {
        op.v3 = Some(vk);
        return Ok(op);
    }
    let vk_v2 = tagged_deserialize(&mut &vk_bytes[..])
        .map_err(|e| MidnightError::Serialization(format!("invalid verifier key: {e}")))?;
    op.v2 = Some(vk_v2);
    Ok(op)
}

fn splittable_rng() -> Result<StdRng, MidnightError> {
    StdRng::from_rng(OsRng).map_err(|e| MidnightError::Transaction(format!("rng init failed: {e}")))
}

#[derive(Clone)]
struct NativeProverAdapter {
    prover: NativeProver,
}

impl ParamsProverProvider for NativeProverAdapter {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        self.prover
            .get_or_fetch_params(k)
            .map_err(|e| io::Error::other(e.to_string()))
    }
}

impl Resolver for NativeProverAdapter {
    async fn resolve_key(&self, key: KeyLocation) -> io::Result<Option<ProvingKeyMaterial>> {
        Ok(self.prover.get_registered_key(key.0.as_ref()))
    }
}

impl ProvingProvider for NativeProverAdapter {
    async fn check(&self, preimage: &ProofPreimage) -> Result<Vec<Option<usize>>, anyhow::Error> {
        let material = self
            .prover
            .get_registered_key(preimage.key_location.0.as_ref())
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "no proving key material registered for '{}'",
                    preimage.key_location.0
                )
            })?;
        let ir: IrSource = tagged_deserialize(&mut &material.ir_source[..])
            .map_err(|e| anyhow::anyhow!("failed to deserialize ZKIR: {e}"))?;
        preimage.check(&ir)
    }

    async fn prove(
        self,
        preimage: &ProofPreimage,
        overwrite_binding_input: Option<Fr>,
    ) -> Result<Proof, anyhow::Error> {
        let material = self
            .prover
            .get_registered_key(preimage.key_location.0.as_ref())
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "no proving key material registered for '{}'",
                    preimage.key_location.0
                )
            })?;
        let mut preimage = preimage.clone();
        if let Some(bi) = overwrite_binding_input {
            preimage.binding_input = bi;
        }
        let ir: IrSource = tagged_deserialize(&mut &material.ir_source[..])
            .map_err(|e| anyhow::anyhow!("failed to deserialize ZKIR: {e}"))?;
        let pk: ProverKey<IrSource> =
            IrSource::load_prover_key_from_tagged(io::Cursor::new(&material.prover_key))
                .map_err(|e| anyhow::anyhow!("failed to deserialize prover key: {e}"))?;
        let (proof, _pis, _skips) = ir.prove(OsRng, &self, pk, &preimage).await?;
        Ok(proof)
    }

    fn split(&mut self) -> Self {
        self.clone()
    }

    fn resolver(&self) -> &impl Resolver {
        self
    }
}

/// Build a canonical, sealed Midnight v9 contract deployment transaction.
///
/// `operations` maps each exported proof circuit name to its tagged-serialized `VerifierKey` bytes.
pub fn build_deploy_tx(
    network_id: &str,
    initial_state_bytes: &[u8],
    operations: &[(String, Vec<u8>)],
    ttl_secs: u64,
) -> Result<BuiltDeployTx, MidnightError> {
    let state_value: StateValue<InMemoryDB> = tagged_deserialize(&mut &initial_state_bytes[..])
        .map_err(|e| MidnightError::Serialization(format!("invalid initial StateValue: {e}")))?;

    let mut ops_map: LedgerHashMap<EntryPointBuf, ContractOperation, InMemoryDB> =
        LedgerHashMap::new();
    for (name, vk_bytes) in operations {
        let op = contract_operation_from_vk_bytes(vk_bytes)?;
        ops_map = ops_map.insert(EntryPointBuf(name.as_bytes().to_vec()), op);
    }

    let contract_state = ContractState::new(state_value, ops_map, Default::default());
    let mut rng = splittable_rng()?;
    let deploy = ContractDeploy::new(&mut rng, contract_state);
    let contract_address = deploy.address().0.0;

    let intent: Intent<Signature, ProofPreimageMarker, PedersenRandomness, InMemoryDB> =
        Intent::new(
            &mut rng,
            None,
            None,
            vec![],
            vec![],
            vec![deploy],
            None,
            Timestamp::from_secs(ttl_secs),
        );
    let intents = LedgerHashMap::new().insert(1u16, intent);
    let unproven: UnprovenTransaction = Transaction::from_intents(network_id, intents);

    // Pure ContractDeploy intents require zero ZK proofs; `prove` converts marker types directly.
    let adapter = NativeProverAdapter {
        prover: NativeProver::new(),
    };
    let proven = poll_ready_now(unproven.prove(adapter, &INITIAL_COST_MODEL))?
        .map_err(|e| MidnightError::Transaction(e.to_string()))?;
    let sealed: SealedTransaction = proven.seal(rng);
    let tx_hash = sealed.transaction_hash().0.0;

    let mut tx_bytes = Vec::new();
    tagged_serialize(&sealed, &mut tx_bytes)
        .map_err(|e| MidnightError::Serialization(e.to_string()))?;

    Ok(BuiltDeployTx {
        contract_address,
        tx_bytes,
        tx_hash,
    })
}

/// Build an unproven canonical Midnight v9 contract-call transaction with real transcript partitioning.
pub fn build_call_tx(input: &CallTxInput) -> Result<Vec<u8>, MidnightError> {
    let state_value: StateValue<InMemoryDB> =
        tagged_deserialize(&mut &input.contract_state_bytes[..])
            .map_err(|e| MidnightError::Serialization(format!("invalid StateValue: {e}")))?;
    let op = contract_operation_from_vk_bytes(&input.verifier_key_bytes)?;
    let address = ContractAddress(HashOutput(input.contract_address));
    let pre_transcript = PreTranscript {
        context: QueryContext::new(ChargedState::new(state_value), address),
        program: input.verified_ops.clone(),
        comm_comm: None,
    };
    let call = PrePartitionContractCall {
        address,
        entry_point: EntryPointBuf(input.entry_point.as_bytes().to_vec()),
        op,
        pre_transcript,
        private_transcript_outputs: input.private_transcript_outputs.clone(),
        input: input.input.clone(),
        output: input.output.clone(),
        communication_commitment_rand: input.comm_comm_rand,
        key_location: KeyLocation(Cow::Owned(input.key_location.clone())),
    };

    let mut rng = splittable_rng()?;
    let empty_stx: StandardTransaction<
        Signature,
        ProofPreimageMarker,
        PedersenRandomness,
        InMemoryDB,
    > = StandardTransaction::new(
        input.network_id.as_str(),
        LedgerHashMap::new(),
        None,
        LedgerHashMap::new(),
    );
    let stx = empty_stx
        .add_calls::<ProofPreimage>(
            &mut rng,
            SegmentSpecifier::Random,
            &[call],
            &INITIAL_PARAMETERS,
            Timestamp::from_secs(input.ttl_secs),
            &[],
            &[],
            &[],
        )
        .map_err(|e| {
            MidnightError::Transaction(format!("transcript partitioning failed: {e:?}"))
        })?;

    let tx: UnprovenTransaction = Transaction::Standard(stx);
    let mut tx_bytes = Vec::new();
    tagged_serialize(&tx, &mut tx_bytes)
        .map_err(|e| MidnightError::Serialization(e.to_string()))?;
    Ok(tx_bytes)
}

/// Prove all contract calls inside an unproven Midnight v9 transaction using `prover` (in-process
/// Halo2 proving + automatic noop padding + binding input) and seal Pedersen commitments.
pub fn prove_tx(
    prover: &NativeProver,
    unproven_tx_bytes: &[u8],
) -> Result<ProvenTx, MidnightError> {
    let unproven: UnprovenTransaction = tagged_deserialize(&mut &unproven_tx_bytes[..])
        .map_err(|e| MidnightError::Serialization(format!("invalid unproven transaction: {e}")))?;

    let adapter = NativeProverAdapter {
        prover: prover.clone(),
    };
    let proven = poll_ready_now(unproven.prove(adapter, &INITIAL_COST_MODEL))?
        .map_err(|e| MidnightError::Proving(e.to_string()))?;

    let rng = splittable_rng()?;
    let sealed: SealedTransaction = proven.seal(rng);
    let tx_hash = sealed.transaction_hash().0.0;

    let mut tx_bytes = Vec::new();
    tagged_serialize(&sealed, &mut tx_bytes)
        .map_err(|e| MidnightError::Serialization(e.to_string()))?;

    Ok(ProvenTx { tx_bytes, tx_hash })
}

/// Compute the canonical 32-byte Midnight `TransactionHash` of a sealed transaction.
pub fn tx_hash(sealed_tx_bytes: &[u8]) -> Result<[u8; 32], MidnightError> {
    let sealed: SealedTransaction = tagged_deserialize(&mut &sealed_tx_bytes[..])
        .map_err(|e| MidnightError::Serialization(format!("invalid sealed transaction: {e}")))?;
    Ok(sealed.transaction_hash().0.0)
}

/// Thread-safe in-memory Midnight v9 ledger (`LedgerState<InMemoryDB>`) for zero-Docker local
/// integration testing of real deploy + call transactions.
#[derive(Clone)]
pub struct LocalLedger {
    state: Arc<RwLock<LedgerState<InMemoryDB>>>,
}

impl LocalLedger {
    /// Create a fresh empty Midnight v9 `LedgerState` for `network_id`.
    pub fn new(network_id: impl Into<String>) -> Self {
        Self {
            state: Arc::new(RwLock::new(LedgerState::new(network_id))),
        }
    }

    /// Validate (`well_formed`) and apply a sealed Midnight v9 transaction to the ledger state.
    pub fn apply_tx(
        &self,
        sealed_tx_bytes: &[u8],
        now_secs: u64,
        verify_proofs: bool,
        enforce_balancing: bool,
    ) -> Result<LocalApplyResult, MidnightError> {
        let sealed: SealedTransaction =
            tagged_deserialize(&mut &sealed_tx_bytes[..]).map_err(|e| {
                MidnightError::Serialization(format!("invalid sealed transaction: {e}"))
            })?;
        let hash = sealed.transaction_hash().0.0;

        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = enforce_balancing;
        strictness.verify_contract_proofs = verify_proofs;
        strictness.verify_native_proofs = verify_proofs;

        let mut guard = self.state.write().expect("LocalLedger lock not poisoned");
        let now = Timestamp::from_secs(now_secs);
        let verified = sealed
            .well_formed(&*guard, strictness, now)
            .map_err(|e| MidnightError::Transaction(format!("malformed transaction: {e:?}")))?;

        let ctx = TransactionContext {
            ref_state: guard.clone(),
            block_context: BlockContext {
                tblock: now,
                tblock_err: 0,
                parent_block_hash: HashOutput([0u8; 32]),
                last_block_time: now,
            },
            whitelist: None,
        };

        let (next_state, result) = guard.apply(&verified, &ctx);
        *guard = next_state;

        let (status, error) = match result {
            TransactionResult::Success(_) => (LocalTxStatus::Succeed, None),
            TransactionResult::PartialSuccess(_, _) => (LocalTxStatus::Partial, None),
            TransactionResult::Failure(err) => (LocalTxStatus::Fail, Some(format!("{err:?}"))),
        };

        Ok(LocalApplyResult {
            tx_hash: hash,
            status,
            error,
        })
    }

    /// Read the current tagged-serialized `StateValue` bytes for a deployed contract address.
    pub fn contract_state_bytes(
        &self,
        contract_address: [u8; 32],
    ) -> Result<Option<Vec<u8>>, MidnightError> {
        let guard = self.state.read().expect("LocalLedger lock not poisoned");
        let addr = ContractAddress(HashOutput(contract_address));
        let Some(cstate) = guard.index(addr) else {
            return Ok(None);
        };
        let state_val = cstate.data.get();
        let mut buf = Vec::new();
        tagged_serialize(&*state_val, &mut buf)
            .map_err(|e| MidnightError::Serialization(e.to_string()))?;
        Ok(Some(buf))
    }
}
