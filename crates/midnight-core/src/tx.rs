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
use std::ops::Deref;
use std::sync::{Arc, RwLock};

use midnight_base_crypto::fab::AlignedValue;
use midnight_base_crypto::hash::HashOutput;
use midnight_base_crypto::time::Timestamp;
use midnight_coin_structure::coin::PublicAddress;
use midnight_coin_structure::contract::ContractAddress;
use midnight_ledger_v9::construct::{PrePartitionContractCall, PreTranscript, SegmentSpecifier};
use midnight_ledger_v9::error::MalformedTransaction;
use midnight_ledger_v9::semantics::{TransactionContext, TransactionResult};
use midnight_ledger_v9::structure::{
    ContractDeploy, INITIAL_PARAMETERS, Intent, LedgerState, PedersenDowngradeable, ProofMarker,
    ProofPreimageMarker, ProofVersioned, Signature, StandardTransaction, Transaction,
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
    KeyLocation, ParamsProver, ParamsProverProvider, ParamsVerifier, Proof, ProofPreimage,
    ProverKey, ProvingKeyMaterial, ProvingProvider, Resolver, VerifierKey, Zkir,
};
use midnight_zkir::IrSource;
use rand::SeedableRng;
use rand::rngs::{OsRng, StdRng};

use crate::MidnightError;
use crate::crypto::communication_commitment;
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

/// One contract call carried by a [`CallsTxInput`] transaction.
#[derive(Debug, Clone)]
pub struct ContractCallInput {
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
}

/// Inputs for building an unproven transaction carrying one or more contract calls.
///
/// `calls[0]` is the root caller; callees follow in call-tree pre-order (claim order).
#[derive(Debug, Clone)]
pub struct CallsTxInput {
    pub network_id: String,
    pub ttl_secs: u64,
    pub calls: Vec<ContractCallInput>,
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

fn pre_partition_call(
    call: &ContractCallInput,
) -> Result<PrePartitionContractCall<InMemoryDB>, MidnightError> {
    let state_value: StateValue<InMemoryDB> =
        tagged_deserialize(&mut &call.contract_state_bytes[..])
            .map_err(|e| MidnightError::Serialization(format!("invalid StateValue: {e}")))?;
    let op = contract_operation_from_vk_bytes(&call.verifier_key_bytes)?;
    let address = ContractAddress(HashOutput(call.contract_address));
    let pre_transcript = PreTranscript {
        context: QueryContext::new(ChargedState::new(state_value), address),
        program: call.verified_ops.clone(),
        // `add_calls` derives it from `input`, `output` and the rand.
        comm_comm: None,
    };
    Ok(PrePartitionContractCall {
        address,
        entry_point: EntryPointBuf(call.entry_point.as_bytes().to_vec()),
        op,
        pre_transcript,
        private_transcript_outputs: call.private_transcript_outputs.clone(),
        input: call.input.clone(),
        output: call.output.clone(),
        communication_commitment_rand: call.comm_comm_rand,
        key_location: KeyLocation(Cow::Owned(call.key_location.clone())),
    })
}

/// Set each claimed callee's `kernel.caller` the way the ledger will (calls run in pre-order).
fn assign_callers(calls: &mut [PrePartitionContractCall<InMemoryDB>]) -> Result<(), MidnightError> {
    let keys: Vec<(ContractAddress, HashOutput, Fr)> = calls
        .iter()
        .map(|call| {
            (
                call.address,
                call.entry_point.ep_hash(),
                communication_commitment(
                    call.input.clone(),
                    call.output.clone(),
                    call.communication_commitment_rand,
                ),
            )
        })
        .collect();
    let cost_model = &INITIAL_PARAMETERS.cost_model.runtime_cost_model;
    for i in 0..calls.len() {
        let pre = &calls[i].pre_transcript;
        let run = pre
            .context
            .query(&pre.program, None, cost_model)
            .map_err(|e| {
                MidnightError::Transaction(format!("contract call {i} transcript rejected: {e:?}"))
            })?;
        let caller = PublicAddress::Contract(calls[i].address);
        for claim in run.context.effects.claimed_contract_calls.iter() {
            let (_seq, addr, ep_hash, comm) = (*claim).deref().into_inner();
            if let Some(j) = keys.iter().position(|key| *key == (addr, ep_hash, comm)) {
                calls[j].pre_transcript.context.call_context.caller = Some(caller);
            }
        }
    }
    Ok(())
}

/// Build an unproven Midnight v9 transaction carrying every call in `input.calls` in one intent.
pub fn build_calls_tx(input: &CallsTxInput) -> Result<Vec<u8>, MidnightError> {
    if input.calls.is_empty() {
        return Err(MidnightError::NoContractCalls);
    }
    let mut calls = input
        .calls
        .iter()
        .map(pre_partition_call)
        .collect::<Result<Vec<_>, _>>()?;
    assign_callers(&mut calls)?;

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
            &calls,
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

/// How [`LocalLedger::apply_tx`] checks contract-call proofs.
#[derive(Clone)]
pub enum ProofVerification {
    Skip,
    MidnightParams,
    /// Test-only. Native (zswap/dust) proofs are not checked: their keys belong to Midnight's SRS.
    TestSrs(ParamsVerifier),
}

impl ProofVerification {
    /// Verifier for proofs made with params downsized from `srs_bytes` (any `k`).
    pub fn test_srs(srs_bytes: &[u8]) -> Result<Self, MidnightError> {
        ParamsVerifier::read(srs_bytes)
            .map(Self::TestSrs)
            .map_err(|e| MidnightError::DataProvider(format!("invalid test SRS: {e}")))
    }
}

/// `ContractCall::well_formed`'s proof check with a caller-chosen SRS.
fn verify_contract_proofs(
    tx: &SealedTransaction,
    state: &LedgerState<InMemoryDB>,
    params: &ParamsVerifier,
) -> Result<(), MalformedTransaction<InMemoryDB>> {
    for (_, intent) in tx.intents() {
        let binding_commitment =
            PedersenDowngradeable::<InMemoryDB>::downgrade(&intent.binding_commitment);
        for call in intent.calls() {
            let op = state
                .index(call.address)
                .ok_or(MalformedTransaction::ContractNotPresent(call.address))?
                .operations
                .get(&call.entry_point)
                .ok_or_else(|| MalformedTransaction::VerifierKeyNotPresent {
                    address: call.address,
                    operation: call.entry_point.clone(),
                })?;
            let ProofVersioned::V3(proof) = &call.proof else {
                return Err(MalformedTransaction::InvalidProof(anyhow::anyhow!(
                    "v2 proofs cannot be verified against a test SRS"
                )));
            };
            let vk = op
                .v3_vk()
                .ok_or_else(|| MalformedTransaction::VerifierKeyNotPresent {
                    address: call.address,
                    operation: call.entry_point.clone(),
                })?;
            let pis = call.public_inputs(binding_commitment)?;
            vk.verify(params, proof, pis.into_iter())
                .map_err(MalformedTransaction::InvalidProof)?;
        }
    }
    Ok(())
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

    /// Validate and apply a sealed transaction; validation errors leave state unchanged.
    pub fn apply_tx(
        &self,
        sealed_tx_bytes: &[u8],
        now_secs: u64,
        proofs: &ProofVerification,
        enforce_balancing: bool,
    ) -> Result<LocalApplyResult, MidnightError> {
        let sealed: SealedTransaction =
            tagged_deserialize(&mut &sealed_tx_bytes[..]).map_err(|e| {
                MidnightError::Serialization(format!("invalid sealed transaction: {e}"))
            })?;
        let hash = sealed.transaction_hash().0.0;

        let ledger_verifies = matches!(proofs, ProofVerification::MidnightParams);
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = enforce_balancing;
        strictness.verify_contract_proofs = ledger_verifies;
        strictness.verify_native_proofs = ledger_verifies;

        let mut guard = self.state.write().expect("LocalLedger lock not poisoned");
        let now = Timestamp::from_secs(now_secs);
        let malformed = |e| MidnightError::Transaction(format!("malformed transaction: {e:?}"));
        let verified = sealed
            .well_formed(&*guard, strictness, now)
            .map_err(malformed)?;
        if let ProofVerification::TestSrs(params) = proofs {
            verify_contract_proofs(&sealed, &guard, params).map_err(malformed)?;
        }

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

#[cfg(test)]
mod tests {
    use midnight_base_crypto::fab::{Aligned, Value};
    use midnight_ledger_v9::structure::ContractCall;
    use midnight_onchain_runtime::ops::{Key, Op, expect_checked};
    use midnight_storage::arena::Sp;

    use super::*;
    use crate::prover::{MAX_TEST_PARAMS_K, downsize_test_srs, generate_unsafe_test_params, ir_k};
    use crate::vm::{
        GatherOp, query_gather, serialize_state_value, state_value_array, state_value_counter,
    };

    const NETWORK: &str = "undeployed";

    fn counter_increment_bzkir() -> Vec<u8> {
        let src = include_str!("../../../examples/counter.compact");
        let file =
            compact_span::SourceFile::new(compact_span::FileId(0), "counter.compact", None, src);
        let parsed = compact_parser::parse(&file);
        let checked = compact_sema::check(&file, &parsed.ast);
        let circuits = compact_circuit::lower_to_circuits(&checked.program).circuits;
        let inc = circuits
            .iter()
            .find(|c| c.name == "increment")
            .expect("increment circuit");
        compact_codegen_zkir::generate_zkir(inc).unwrap().bzkir
    }

    /// `increment`'s verifier key under a test SRS; tx building never checks it.
    fn counter_increment_vk() -> Vec<u8> {
        let bzkir = counter_increment_bzkir();
        let k = ir_k(&bzkir).unwrap();
        let prover = NativeProver::new();
        prover
            .insert_params(k, &generate_unsafe_test_params(k).unwrap())
            .unwrap();
        prover.compile_keys(&bzkir).unwrap().1
    }

    fn unit() -> AlignedValue {
        AlignedValue {
            value: Value(vec![]),
            alignment: <()>::alignment(),
        }
    }

    fn counter_state_bytes() -> Vec<u8> {
        serialize_state_value(&state_value_array(vec![state_value_counter(0)])).unwrap()
    }

    fn increment_ops<M: midnight_onchain_runtime::result_mode::ResultMode<InMemoryDB>>()
    -> Vec<Op<M, InMemoryDB>> {
        vec![
            Op::Idx {
                cached: false,
                push_path: true,
                path: vec![Key::Value(expect_checked(0u8))].into(),
            },
            Op::Addi { immediate: 1 },
            Op::Ins { cached: true, n: 1 },
        ]
    }

    /// `kernel.claimContractCall(address, ep_hash, comm)` as `compact-circuit` emits it.
    fn claim_contract_call_ops(address: [u8; 32], ep_hash: HashOutput, comm: Fr) -> Vec<GatherOp> {
        let claim = (ContractAddress(HashOutput(address)), ep_hash, comm);
        vec![
            Op::Swap { n: 0 },
            Op::Idx {
                cached: true,
                push_path: true,
                path: vec![Key::Value(expect_checked(3u8))].into(),
            },
            Op::Dup { n: 0 },
            Op::Size,
            Op::Push {
                storage: false,
                value: StateValue::Cell(Sp::new(expect_checked(claim))),
            },
            Op::Concat {
                cached: true,
                n: 160,
            },
            Op::Push {
                storage: false,
                value: StateValue::Null,
            },
            Op::Ins { cached: true, n: 2 },
            Op::Swap { n: 0 },
        ]
    }

    fn deploy(ledger: &LocalLedger, entry_point: &str, vk: &[u8]) -> [u8; 32] {
        let built = build_deploy_tx(
            NETWORK,
            &counter_state_bytes(),
            &[(entry_point.to_string(), vk.to_vec())],
            1_000,
        )
        .unwrap();
        let res = ledger
            .apply_tx(&built.tx_bytes, 100, &ProofVerification::Skip, false)
            .unwrap();
        assert_eq!(res.status, LocalTxStatus::Succeed, "{res:?}");
        built.contract_address
    }

    fn calls_of(
        tx_bytes: &[u8],
    ) -> (
        UnprovenTransaction,
        Vec<ContractCall<ProofPreimageMarker, InMemoryDB>>,
    ) {
        let tx: UnprovenTransaction = tagged_deserialize(&mut &tx_bytes[..]).unwrap();
        let calls = tx.calls().map(|(_, call)| call).collect();
        (tx, calls)
    }

    fn claims(
        call: &ContractCall<ProofPreimageMarker, InMemoryDB>,
    ) -> Vec<(u64, ContractAddress, HashOutput, Fr)> {
        call.guaranteed_transcript
            .iter()
            .chain(call.fallible_transcript.iter())
            .flat_map(|t| {
                t.effects
                    .claimed_contract_calls
                    .iter()
                    .map(|claim| (*claim).deref().into_inner())
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    fn well_formed(ledger: &LocalLedger, tx: &UnprovenTransaction) {
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        strictness.verify_contract_proofs = false;
        strictness.verify_native_proofs = false;
        strictness.verify_signatures = false;
        let state = ledger.state.read().unwrap();
        tx.well_formed(&*state, strictness, Timestamp::from_secs(100))
            .expect("multi-call transaction is well-formed");
    }

    #[test]
    fn build_calls_tx_rejects_empty_calls() {
        let err = build_calls_tx(&CallsTxInput {
            network_id: NETWORK.into(),
            ttl_secs: 1_000,
            calls: vec![],
        })
        .unwrap_err();
        assert!(matches!(err, MidnightError::NoContractCalls), "{err:?}");
    }

    #[test]
    fn build_calls_tx_single_call_and_root_with_callee() {
        let vk = counter_increment_vk();
        let ledger = LocalLedger::new(NETWORK);
        let caller_address = deploy(&ledger, "swap", &vk);
        let callee_address = deploy(&ledger, "transfer", &vk);

        // Single call: same shape as the former single-call builder.
        let single_rand = Fr::from(42u64);
        let single = build_calls_tx(&CallsTxInput {
            network_id: NETWORK.into(),
            ttl_secs: 1_000,
            calls: vec![ContractCallInput {
                contract_address: callee_address,
                entry_point: "transfer".into(),
                contract_state_bytes: counter_state_bytes(),
                verifier_key_bytes: vk.clone(),
                verified_ops: increment_ops(),
                input: unit(),
                output: unit(),
                private_transcript_outputs: vec![],
                comm_comm_rand: single_rand,
                key_location: "callee/transfer".into(),
            }],
        })
        .unwrap();
        let (single_tx, single_calls) = calls_of(&single);
        assert_eq!(single_calls.len(), 1);
        assert_eq!(single_calls[0].address.0.0, callee_address);
        assert_eq!(
            single_calls[0].communication_commitment,
            communication_commitment(unit(), unit(), single_rand)
        );
        well_formed(&ledger, &single_tx);

        // Root caller claiming one callee that reads `kernel.caller`.
        let callee_input = AlignedValue::from(7u64);
        let callee_output = AlignedValue::from(8u64);
        let callee_rand = Fr::from(9u64);
        let callee_ep = EntryPointBuf(b"transfer".to_vec()).ep_hash();
        let comm =
            communication_commitment(callee_input.clone(), callee_output.clone(), callee_rand);
        let caller_state = crate::vm::deserialize_state_value(&counter_state_bytes()).unwrap();
        let caller_ops = claim_contract_call_ops(callee_address, callee_ep, comm);
        let caller_run = query_gather(&caller_state, caller_address, None, &caller_ops).unwrap();

        let mut callee_ops: Vec<GatherOp> = vec![
            Op::Dup { n: 2 },
            Op::Idx {
                cached: true,
                push_path: false,
                path: vec![Key::Value(expect_checked(6u8))].into(),
            },
            Op::Popeq {
                cached: true,
                result: (),
            },
        ];
        callee_ops.extend(increment_ops());
        let callee_run = query_gather(
            &caller_state,
            callee_address,
            Some(caller_address),
            &callee_ops,
        )
        .unwrap();
        assert_eq!(
            callee_run.reads,
            vec![AlignedValue::from(PublicAddress::Contract(
                ContractAddress(HashOutput(caller_address))
            ))]
        );
        let callee_ops = callee_run.verified_ops;

        let multi = build_calls_tx(&CallsTxInput {
            network_id: NETWORK.into(),
            ttl_secs: 1_000,
            calls: vec![
                ContractCallInput {
                    contract_address: caller_address,
                    entry_point: "swap".into(),
                    contract_state_bytes: counter_state_bytes(),
                    verifier_key_bytes: vk.clone(),
                    verified_ops: caller_run.verified_ops,
                    input: unit(),
                    output: unit(),
                    private_transcript_outputs: vec![],
                    comm_comm_rand: Fr::from(1u64),
                    key_location: "caller/swap".into(),
                },
                ContractCallInput {
                    contract_address: callee_address,
                    entry_point: "transfer".into(),
                    contract_state_bytes: counter_state_bytes(),
                    verifier_key_bytes: vk,
                    verified_ops: callee_ops,
                    input: callee_input,
                    output: callee_output,
                    private_transcript_outputs: vec![],
                    comm_comm_rand: callee_rand,
                    key_location: "callee/transfer".into(),
                },
            ],
        })
        .unwrap();

        let (multi_tx, calls) = calls_of(&multi);
        assert_eq!(calls.len(), 2);
        assert_eq!(calls[0].address.0.0, caller_address);
        assert_eq!(calls[1].address.0.0, callee_address);
        assert_eq!(calls[1].communication_commitment, comm);
        assert_eq!(
            claims(&calls[0]),
            vec![(
                0,
                ContractAddress(HashOutput(callee_address)),
                callee_ep,
                comm
            )]
        );
        assert!(calls[0].calls(&calls[1]));
        assert!(calls[1].guaranteed_transcript.is_some() && calls[1].fallible_transcript.is_none());
        well_formed(&ledger, &multi_tx);
    }

    #[test]
    fn downsize_test_srs_rejects_larger_k() {
        let srs = generate_unsafe_test_params(3).unwrap();
        assert!(downsize_test_srs(&srs, 2).is_ok());
        assert_eq!(downsize_test_srs(&srs, 3).unwrap(), srs);
        assert!(matches!(
            downsize_test_srs(&srs, 4),
            Err(MidnightError::DataProvider(_))
        ));
    }

    #[test]
    fn generate_unsafe_test_params_rejects_oversized_k() {
        assert!(matches!(
            generate_unsafe_test_params(MAX_TEST_PARAMS_K + 1),
            Err(MidnightError::TestParamsDegree(k)) if k == MAX_TEST_PARAMS_K + 1
        ));
        assert!(matches!(
            generate_unsafe_test_params(u8::MAX),
            Err(MidnightError::TestParamsDegree(_))
        ));
    }

    #[test]
    fn apply_tx_verifies_contract_proofs_against_test_srs() {
        // Prove `increment` with params downsized from one test SRS of a larger degree.
        let bzkir = counter_increment_bzkir();
        let k = ir_k(&bzkir).unwrap();
        let srs = generate_unsafe_test_params(k + 1).unwrap();
        let prover = NativeProver::new();
        prover
            .insert_params(k, &downsize_test_srs(&srs, k).unwrap())
            .unwrap();
        let (pk, vk, _) = prover.compile_keys(&bzkir).unwrap();
        prover.register_key("counter/increment", pk, vk.clone(), bzkir);

        let ledger = LocalLedger::new(NETWORK);
        let address = deploy(&ledger, "increment", &vk);
        let state_0 = ledger.contract_state_bytes(address).unwrap().unwrap();
        let gather = query_gather(
            &crate::vm::deserialize_state_value(&state_0).unwrap(),
            address,
            None,
            &increment_ops(),
        )
        .unwrap();
        let unproven = build_calls_tx(&CallsTxInput {
            network_id: NETWORK.into(),
            ttl_secs: 1_000,
            calls: vec![ContractCallInput {
                contract_address: address,
                entry_point: "increment".into(),
                contract_state_bytes: state_0.clone(),
                verifier_key_bytes: vk,
                verified_ops: gather.verified_ops,
                input: unit(),
                output: unit(),
                private_transcript_outputs: vec![],
                comm_comm_rand: Fr::from(42u64),
                key_location: "counter/increment".into(),
            }],
        })
        .unwrap();
        let proven = prove_tx(&prover, &unproven).unwrap().tx_bytes;

        let assert_invalid_proof = |tx: &[u8], proofs: &ProofVerification| {
            let err = ledger.apply_tx(tx, 100, proofs, false).unwrap_err();
            assert!(
                matches!(&err, MidnightError::Transaction(msg) if msg.contains("InvalidProof")),
                "{err:?}"
            );
            assert_eq!(
                ledger.contract_state_bytes(address).unwrap().unwrap(),
                state_0,
                "rejected transaction must leave the contract state unchanged"
            );
        };

        // A different test SRS (different tau) rejects the proof.
        let other = ProofVerification::test_srs(&generate_unsafe_test_params(k).unwrap()).unwrap();
        assert_invalid_proof(&proven, &other);

        // A tampered proof is rejected by the right SRS.
        let sealed: SealedTransaction = tagged_deserialize(&mut &proven[..]).unwrap();
        let (_, call) = sealed.calls().next().unwrap();
        let ProofVersioned::V3(proof) = &call.proof else {
            panic!("expected a v3 proof");
        };
        let at = proven
            .windows(proof.0.len())
            .position(|w| w == &proof.0[..])
            .expect("proof bytes inside the transaction");
        let mut tampered = proven.clone();
        tampered[at + proof.0.len() / 2] ^= 1;
        let test_srs = ProofVerification::test_srs(&srs).unwrap();
        assert_invalid_proof(&tampered, &test_srs);

        // The SRS the params were downsized from accepts it, and the call applies.
        let res = ledger.apply_tx(&proven, 100, &test_srs, false).unwrap();
        assert_eq!(res.status, LocalTxStatus::Succeed, "{res:?}");
        let state_1 = ledger.contract_state_bytes(address).unwrap().unwrap();
        assert_eq!(
            crate::vm::read_counter_at(&crate::vm::deserialize_state_value(&state_1).unwrap(), 0)
                .unwrap(),
            1
        );
    }
}
