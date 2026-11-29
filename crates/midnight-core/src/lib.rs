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

//! Pure-Rust Midnight protocol core (Impact VM, Ledger v9, crypto, and native ZKIR proving).
//!
//! Shared foundation for the native Rust SDK, Node.js `napi-rs` bindings (`midnight-napi`),
//! and browser WASM bindings (`midnight-wasm`).

pub mod crypto;
pub mod error;
pub mod prover;
pub mod tx;
pub mod vm;

pub use error::MidnightError;

#[cfg(test)]
mod tests {
    use midnight_base_crypto::fab::{Aligned, AlignedValue, Value};
    use midnight_onchain_runtime::ops::{Key, Op, expect_checked};
    use midnight_transient_crypto::curve::{EmbeddedFr, Fr};

    use crate::crypto;
    use crate::prover::{
        ContractProofData, build_contract_proof_preimage, check_preimage, ir_k, serialize_preimage,
    };
    use crate::vm::{query_gather, read_counter_at, state_value_array, state_value_counter};

    #[test]
    fn crypto_primitives_round_trip() {
        // Poseidon transient hash is deterministic.
        let h1 = crypto::transient_hash(&[Fr::from(1u64), Fr::from(2u64)]);
        let h2 = crypto::transient_hash(&[Fr::from(1u64), Fr::from(2u64)]);
        assert_eq!(h1, h2);
        assert_ne!(
            h1,
            crypto::transient_hash(&[Fr::from(2u64), Fr::from(1u64)])
        );

        // Embedded curve arithmetic: 2*G == G + G.
        let g = crypto::ec_mul_generator(EmbeddedFr::from(1u64));
        let g2_mul = crypto::ec_mul_generator(EmbeddedFr::from(2u64));
        let g2_add = crypto::ec_add(g, g).unwrap();
        assert_eq!(g2_mul, g2_add);

        // Schnorr BIP-340 sign + verify.
        let sk = crypto::sample_signing_key().unwrap();
        let vk = crypto::signature_verifying_key(&sk).unwrap();
        let sig = crypto::sign_data(&sk, b"midnight-core").unwrap();
        assert!(crypto::verify_signature(&vk, b"midnight-core", &sig).unwrap());
        assert!(!crypto::verify_signature(&vk, b"tampered", &sig).unwrap());
    }

    #[test]
    fn impact_vm_counter_increment_and_zkir_preimage_check() {
        // 1. Initialize contract state with a single Counter at slot 0 initialized to 0.
        let initial = state_value_array(vec![state_value_counter(0)]);
        assert_eq!(read_counter_at(&initial, 0).unwrap(), 0);

        // 2. Run Impact VM ops mirroring `round.increment(1)` in counter.compact.
        let ops = vec![
            Op::Idx {
                cached: false,
                push_path: true,
                path: vec![Key::Value(expect_checked(0u8))].into(),
            },
            Op::Addi { immediate: 1 },
            Op::Ins { cached: true, n: 1 },
        ];
        let out = query_gather(&initial, [0u8; 32], None, &ops).unwrap();
        assert_eq!(read_counter_at(&out.state, 0).unwrap(), 1);
        assert!(out.gas.compute_time_ps > 0);

        // Increment a second time to verify state persistence.
        let out2 = query_gather(&out.state, [0u8; 32], None, &ops).unwrap();
        assert_eq!(read_counter_at(&out2.state, 0).unwrap(), 2);

        // 3. Compile `examples/counter.compact` through our compiler and check the ProofPreimage
        //    against the real compiled `.bzkir` using `midnight-zkir`!
        let src = include_str!("../../../examples/counter.compact");
        let file =
            compact_span::SourceFile::new(compact_span::FileId(0), "counter.compact", None, src);
        let parsed = compact_parser::parse(&file);
        assert!(!parsed.diagnostics.has_errors());
        let checked = compact_sema::check(&file, &parsed.ast);
        assert!(!checked.diagnostics.has_errors());
        let circuits = compact_circuit::lower_to_circuits(&checked.program).circuits;
        let inc = circuits
            .iter()
            .find(|c| c.name == "increment")
            .expect("increment circuit");
        let zkir = compact_codegen_zkir::generate_zkir(inc).unwrap();

        let k = ir_k(&zkir.bzkir).unwrap();
        assert!((1..=14).contains(&k), "unexpected k={k}");

        let empty_val = AlignedValue {
            value: Value(vec![]),
            alignment: <()>::alignment(),
        };
        let preimage = build_contract_proof_preimage(&ContractProofData {
            input: empty_val.clone(),
            output: empty_val,
            private_transcript_outputs: vec![],
            public_transcript_ops: out.verified_ops,
            binding_input: Fr::from(0u64),
            comm_comm_rand: crypto::sample_communication_commitment_randomness(),
            key_location: "increment".into(),
        });
        let preimage_bytes = serialize_preimage(&preimage).unwrap();
        let skips = check_preimage(&preimage_bytes, &zkir.bzkir).unwrap();
        assert!(
            skips.iter().all(Option::is_none),
            "expected no skipped public inputs for counter.increment, got {skips:?}"
        );

        // 4. Real offline Halo2 keygen -> prove -> verify using an ephemeral k-degree test SRS!
        let test_srs = crate::prover::generate_unsafe_test_params(k).unwrap();
        let prover = crate::prover::NativeProver::new();
        prover.insert_params(k, &test_srs).unwrap();
        let (pk_bytes, vk_bytes, compiled_k) = prover.compile_keys(&zkir.bzkir).unwrap();
        assert_eq!(compiled_k, k);

        let proved = prover
            .prove_with_material(&preimage_bytes, &pk_bytes, &zkir.bzkir, None)
            .unwrap();
        assert!(!proved.proof_bytes.is_empty());

        // Valid proof verifies cleanly.
        crate::prover::verify_proof_with_params(
            &proved.proof_bytes,
            &vk_bytes,
            &proved.public_inputs,
            &test_srs,
        )
        .expect("real Halo2 proof should verify");

        // Tampering with a public input must fail verification.
        let mut tampered_pis = proved.public_inputs.clone();
        tampered_pis[0] = Fr::from(999_999u64);
        assert!(
            crate::prover::verify_proof_with_params(
                &proved.proof_bytes,
                &vk_bytes,
                &tampered_pis,
                &test_srs,
            )
            .is_err(),
            "tampered statement must fail Halo2 verification"
        );
    }

    #[test]
    fn ledger_v9_deploy_prove_call_and_apply() {
        use crate::prover::NativeProver;
        use crate::tx::{
            CallsTxInput, ContractCallInput, LocalLedger, LocalTxStatus, ProofVerification,
            build_calls_tx, build_deploy_tx, prove_tx, tx_hash,
        };
        use crate::vm::{deserialize_state_value, serialize_state_value};

        // 1. Compile counter.compact -> .bzkir and offline test (pk, vk).
        let src = include_str!("../../../examples/counter.compact");
        let file =
            compact_span::SourceFile::new(compact_span::FileId(0), "counter.compact", None, src);
        let parsed = compact_parser::parse(&file);
        assert!(!parsed.diagnostics.has_errors());
        let checked = compact_sema::check(&file, &parsed.ast);
        assert!(!checked.diagnostics.has_errors());
        let circuits = compact_circuit::lower_to_circuits(&checked.program).circuits;
        let inc = circuits
            .iter()
            .find(|c| c.name == "increment")
            .expect("increment circuit");
        let zkir = compact_codegen_zkir::generate_zkir(inc).unwrap();
        let k = ir_k(&zkir.bzkir).unwrap();
        let test_srs = crate::prover::generate_unsafe_test_params(k).unwrap();

        let prover = NativeProver::new();
        prover.insert_params(k, &test_srs).unwrap();
        let (pk_bytes, vk_bytes, _) = prover.compile_keys(&zkir.bzkir).unwrap();
        prover.register_key(
            "increment",
            pk_bytes.clone(),
            vk_bytes.clone(),
            zkir.bzkir.clone(),
        );

        // 2. Build a real sealed Midnight v9 ContractDeploy transaction & apply to LocalLedger.
        let initial_state = state_value_array(vec![state_value_counter(0)]);
        let initial_state_bytes = serialize_state_value(&initial_state).unwrap();
        let deployed = build_deploy_tx(
            "undeployed",
            &initial_state_bytes,
            &[("increment".to_string(), vk_bytes.clone())],
            1_000,
        )
        .unwrap();
        assert_eq!(tx_hash(&deployed.tx_bytes).unwrap(), deployed.tx_hash);

        let ledger = LocalLedger::new("undeployed");
        let deploy_res = ledger
            .apply_tx(&deployed.tx_bytes, 100, &ProofVerification::Skip, false)
            .unwrap();
        assert_eq!(deploy_res.status, LocalTxStatus::Succeed);

        let onchain_state_0_bytes = ledger
            .contract_state_bytes(deployed.contract_address)
            .unwrap()
            .expect("deployed contract must exist in LedgerState");
        let onchain_state_0 = deserialize_state_value(&onchain_state_0_bytes).unwrap();
        assert_eq!(read_counter_at(&onchain_state_0, 0).unwrap(), 0);

        // 3. Execute increment ops in gather mode -> build unproven ContractCall tx -> prove & seal!
        let ops = vec![
            Op::Idx {
                cached: false,
                push_path: true,
                path: vec![Key::Value(expect_checked(0u8))].into(),
            },
            Op::Addi { immediate: 1 },
            Op::Ins { cached: true, n: 1 },
        ];
        let gather = query_gather(&onchain_state_0, deployed.contract_address, None, &ops).unwrap();
        assert_eq!(read_counter_at(&gather.state, 0).unwrap(), 1);

        let unproven_call = build_calls_tx(&CallsTxInput {
            network_id: "undeployed".into(),
            ttl_secs: 1_000,
            calls: vec![ContractCallInput {
                contract_address: deployed.contract_address,
                entry_point: "increment".into(),
                contract_state_bytes: onchain_state_0_bytes,
                verifier_key_bytes: vk_bytes,
                verified_ops: gather.verified_ops,
                input: AlignedValue {
                    value: Value(vec![]),
                    alignment: <() as Aligned>::alignment(),
                },
                output: AlignedValue {
                    value: Value(vec![]),
                    alignment: <() as Aligned>::alignment(),
                },
                private_transcript_outputs: vec![],
                comm_comm_rand: Fr::from(42u64),
                key_location: "increment".into(),
            }],
        })
        .unwrap();

        let proven_call = prove_tx(&prover, &unproven_call).unwrap();
        assert!(!proven_call.tx_bytes.is_empty());
        assert_eq!(tx_hash(&proven_call.tx_bytes).unwrap(), proven_call.tx_hash);

        // 4. Apply the proven & sealed ContractCall tx to LocalLedger -> on-chain round == 1!
        let call_res = ledger
            .apply_tx(&proven_call.tx_bytes, 100, &ProofVerification::Skip, false)
            .unwrap();
        assert_eq!(call_res.status, LocalTxStatus::Succeed, "{call_res:?}");

        let onchain_state_1_bytes = ledger
            .contract_state_bytes(deployed.contract_address)
            .unwrap()
            .expect("contract state after call");
        let onchain_state_1 = deserialize_state_value(&onchain_state_1_bytes).unwrap();
        assert_eq!(read_counter_at(&onchain_state_1, 0).unwrap(), 1);
    }
}
