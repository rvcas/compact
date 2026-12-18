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

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use compact_artifacts::build_contract_bundle;
use compact_circuit::lower_to_circuits;
use compact_codegen_zkir::generate_zkir;
use compact_ir::{ContractBundle, CurveFieldKind, CurveKind};
use compact_parser::parse;
use compact_sema::check;
use compact_span::{FileId, SourceFile};
use compact_test_utils::assert_compact_snapshot;
use midnight_core::crypto;
use midnight_core::prover::{
    NativeProver, downsize_test_srs, generate_unsafe_test_params, ir_k, json_ir_to_binary,
};
use midnight_core::tx::{
    CallsTxInput, LocalLedger, LocalTxStatus, ProofVerification, build_calls_tx, build_deploy_tx,
    prove_tx,
};
use midnight_core::vm::{deserialize_state_value, serialize_state_value};
use midnight_runtime::{
    CompactValue, ContractRuntime, MemoryContractResolver, NoWitnesses, RehearsalOptions,
    RuntimeError, WitnessMap,
};
use num_bigint::BigUint;

struct CompiledTestContract {
    runtime: ContractRuntime,
    bzkir: HashMap<String, Vec<u8>>,
}

fn compile_contract(src: &str) -> CompiledTestContract {
    let sf = SourceFile::new(FileId(0), "test.compact", None, src);
    let parsed = parse(&sf);
    assert!(
        !parsed.diagnostics.has_errors(),
        "parse errors: {:?}",
        parsed.diagnostics
    );
    let checked = check(&sf, &parsed.ast);
    assert!(
        !checked.diagnostics.has_errors(),
        "sema errors: {:?}",
        checked.diagnostics
    );
    let circuits = lower_to_circuits(&checked.program);
    let bundle = build_contract_bundle(&checked.program, &circuits);
    let json = bundle.to_json_pretty().unwrap();
    let round_tripped = ContractBundle::from_json(&json).unwrap();
    let bzkir = circuits
        .circuits
        .iter()
        .map(|c| {
            let z = generate_zkir(c).expect("valid ZKIR");
            let bin = json_ir_to_binary(&z.json).expect("valid ZKIR JSON");
            (c.name.clone(), bin)
        })
        .collect();
    CompiledTestContract {
        runtime: ContractRuntime::new(round_tripped),
        bzkir,
    }
}

// ---------------------------------------------------------------------------
// Snapshot tests (Compact source + execution trace/output only)
// ---------------------------------------------------------------------------

#[test]
fn snapshot_counter_execution() {
    assert_compact_snapshot!(
        r#"
            import CompactStandardLibrary;

            export ledger round: Counter;

            export circuit increment(): [] {
              round.increment(1);
            }
        "#,
        |src| {
            let compiled = compile_contract(src);
            let mut no_w = NoWitnesses;
            let state0 = compiled
                .runtime
                .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
                .unwrap();
            let r1 = compiled
                .runtime
                .rehearse(
                    "increment",
                    &[],
                    state0.clone(),
                    &mut no_w,
                    &RehearsalOptions::default(),
                )
                .unwrap();
            let r2 = compiled
                .runtime
                .rehearse(
                    "increment",
                    &[],
                    r1.final_state.clone(),
                    &mut no_w,
                    &RehearsalOptions::default(),
                )
                .unwrap();
            format!(
                "initial:\n{}\nafter increment #1 (result={}):\n{}\nafter increment #2 (result={}):\n{}",
                compiled.runtime.ledger(&state0).debug_summary().unwrap(),
                r1.output,
                compiled
                    .runtime
                    .ledger(&r1.final_state)
                    .debug_summary()
                    .unwrap(),
                r2.output,
                compiled
                    .runtime
                    .ledger(&r2.final_state)
                    .debug_summary()
                    .unwrap(),
            )
        }
    );
}

#[test]
fn snapshot_witness_hashes_and_pure_execution() {
    assert_compact_snapshot!(
        r#"
            import CompactStandardLibrary;

            export ledger commitment: Bytes<32>;
            export ledger keccak_out: Bytes<32>;
            export ledger sha512_out: Bytes<64>;
            export ledger poseidon_out: Field;

            witness secret_preimage(): Bytes<32>;

            export pure circuit add_fields(a: Field, b: Field): Field {
              return a + b;
            }

            export circuit commit(payload: Bytes<32>): Bytes<32> {
              const sk = secret_preimage();
              const cm = disclose(persistentHash<Bytes<32>>(sk));
              commitment = cm;
              keccak_out = disclose(keccak256<Bytes<32>>(payload));
              sha512_out = disclose(sha512<Bytes<32>>(payload));
              poseidon_out = disclose(transientHash<Vector<2, Field>>([7, 11]));
              return cm;
            }
        "#,
        |src| {
            let compiled = compile_contract(src);
            let sum = compiled
                .runtime
                .call_pure(
                    "add_fields",
                    &[CompactValue::field(19), CompactValue::field(23)],
                )
                .unwrap();

            let mut witnesses = WitnessMap::new()
                .with("secret_preimage", |_| Ok(CompactValue::bytes([0x42u8; 32])));
            let state0 = compiled
                .runtime
                .initial_state(&[], &mut witnesses, [0u8; 32], [0u8; 32])
                .unwrap();
            let payload = CompactValue::bytes([0x11u8; 32]);
            let res = compiled
                .runtime
                .rehearse(
                    "commit",
                    &[payload],
                    state0,
                    &mut witnesses,
                    &RehearsalOptions::default(),
                )
                .unwrap();

            format!(
                "pure add_fields(19, 23) = {sum}\ncommit() = {}\nprivate_transcript_len = {}\nledger:\n{}",
                res.output,
                res.private_transcript_outputs.len(),
                compiled
                    .runtime
                    .ledger(&res.final_state)
                    .debug_summary()
                    .unwrap(),
            )
        }
    );
}

#[test]
fn snapshot_adts_execution() {
    assert_compact_snapshot!(
        r#"
            import CompactStandardLibrary;

            export ledger active: Boolean;
            export ledger total: Counter;
            export ledger members: Set<Uint<64>>;
            export ledger balances: Map<Uint<64>, Uint<64>>;
            export ledger tree: MerkleTree<4, Bytes<32>>;

            constructor(initial_active: Boolean) {
              active = disclose(initial_active);
            }

            export circuit record(id: Uint<64>, amount: Uint<64>, leaf: Bytes<32>): Boolean {
              assert(active, "contract inactive");
              total.increment(1);
              members.insert(disclose(id));
              balances.insert(disclose(id), disclose(amount));
              tree.insert(disclose(leaf));
              return members.member(disclose(id));
            }
        "#,
        |src| {
            let compiled = compile_contract(src);
            let mut no_w = NoWitnesses;
            let state0 = compiled
                .runtime
                .initial_state(&[CompactValue::Bool(true)], &mut no_w, [0u8; 32], [0u8; 32])
                .unwrap();
            let r1 = compiled
                .runtime
                .rehearse(
                    "record",
                    &[
                        CompactValue::uint(1),
                        CompactValue::uint(500),
                        CompactValue::bytes([0xaau8; 32]),
                    ],
                    state0.clone(),
                    &mut no_w,
                    &RehearsalOptions::default(),
                )
                .unwrap();
            let r2 = compiled
                .runtime
                .rehearse(
                    "record",
                    &[
                        CompactValue::uint(2),
                        CompactValue::uint(750),
                        CompactValue::bytes([0xbbu8; 32]),
                    ],
                    r1.final_state.clone(),
                    &mut no_w,
                    &RehearsalOptions::default(),
                )
                .unwrap();

            format!(
                "after constructor:\n{}\nafter record #1 (is_member={}):\n{}\nafter record #2 (is_member={}):\n{}",
                compiled.runtime.ledger(&state0).debug_summary().unwrap(),
                r1.output,
                compiled
                    .runtime
                    .ledger(&r1.final_state)
                    .debug_summary()
                    .unwrap(),
                r2.output,
                compiled
                    .runtime
                    .ledger(&r2.final_state)
                    .debug_summary()
                    .unwrap(),
            )
        }
    );
}

#[test]
fn snapshot_curves_pure_execution() {
    assert_compact_snapshot!(
        r#"
            import CompactStandardLibrary;

            export pure circuit jubjub_double(s: JubjubScalar): JubjubPoint {
              const g = ecMulGenerator(s);
              return ecAdd(g, g);
            }

            export pure circuit secp256k1_double(s: Secp256k1Scalar): Secp256k1Point {
              const p = ecMulGenerator(s);
              return ecAdd(p, p);
            }

            export pure circuit curve25519_double(s: Curve25519Scalar): Curve25519Point {
              const p = ecMulGenerator(s);
              return ecAdd(p, p);
            }
        "#,
        |src| {
            let compiled = compile_contract(src);
            let jj = compiled
                .runtime
                .call_pure(
                    "jubjub_double",
                    &[CompactValue::CurveField(
                        CurveFieldKind::JubjubScalar,
                        BigUint::from(3u32),
                    )],
                )
                .unwrap();
            let k1 = compiled
                .runtime
                .call_pure(
                    "secp256k1_double",
                    &[CompactValue::CurveField(
                        CurveFieldKind::Secp256k1Scalar,
                        BigUint::from(5u32),
                    )],
                )
                .unwrap();
            let ed = compiled
                .runtime
                .call_pure(
                    "curve25519_double",
                    &[CompactValue::CurveField(
                        CurveFieldKind::Curve25519Scalar,
                        BigUint::from(7u32),
                    )],
                )
                .unwrap();
            assert!(matches!(
                k1,
                CompactValue::WeierstrassPoint(CurveKind::Secp256k1, _)
            ));
            assert!(matches!(ed, CompactValue::Curve25519Point(_)));
            format!(
                "jubjub_double(3) = {jj}\nsecp256k1_double(5) = {k1}\ncurve25519_double(7) = {ed}"
            )
        }
    );
}

// ---------------------------------------------------------------------------
// Offline Halo2 proving + LocalLedger verification E2E tests (pure Rust!)
// ---------------------------------------------------------------------------

fn setup_test_prover(
    contracts: &[(&str, &CompiledTestContract)],
) -> (NativeProver, ProofVerification, HashMap<String, Vec<u8>>) {
    let max_k = contracts
        .iter()
        .flat_map(|(_, c)| c.bzkir.values())
        .map(|ir| ir_k(ir).unwrap())
        .max()
        .unwrap_or(10);
    let srs = generate_unsafe_test_params(max_k).unwrap();
    let prover = NativeProver::new();
    let mut loaded_k = HashSet::new();
    let mut vks = HashMap::new();

    for (prefix, compiled) in contracts {
        for (name, ir) in &compiled.bzkir {
            let k = ir_k(ir).unwrap();
            if loaded_k.insert(k) {
                let params = downsize_test_srs(&srs, k).unwrap();
                prover.insert_params(k, &params).unwrap();
            }
            let (pk, vk, _) = prover.compile_keys(ir).unwrap();
            let key_loc = format!("{prefix}/{name}");
            prover.register_key(&key_loc, pk, vk.clone(), ir.clone());
            vks.insert(key_loc, vk);
        }
    }

    let verification = ProofVerification::test_srs(&srs).unwrap();
    (prover, verification, vks)
}

#[test]
fn e2e_counter_deploy_rehearse_prove_verify_on_local_ledger() {
    let src = include_str!("../../../examples/counter.compact");
    let compiled = compile_contract(src);
    let (prover, verification, vks) = setup_test_prover(&[("counter", &compiled)]);

    let mut no_w = NoWitnesses;
    let init_state = compiled
        .runtime
        .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
        .unwrap();
    let init_bytes = serialize_state_value(&init_state).unwrap();
    let inc_vk = vks["counter/increment"].clone();

    let deploy_tx = build_deploy_tx(
        "undeployed",
        &init_bytes,
        &[("increment".to_owned(), inc_vk.clone())],
        1_000,
    )
    .unwrap();
    let ledger = LocalLedger::new("undeployed");
    let deploy_res = ledger
        .apply_tx(&deploy_tx.tx_bytes, 100, &verification, false)
        .unwrap();
    assert_eq!(deploy_res.status, LocalTxStatus::Succeed);

    // Fetch on-chain state, rehearse `increment` via pure-Rust MIR interpreter, prove, and verify!
    let onchain_0_bytes = ledger
        .contract_state_bytes(deploy_tx.contract_address)
        .unwrap()
        .expect("deployed counter state");
    let onchain_0 = deserialize_state_value(&onchain_0_bytes).unwrap();
    assert_eq!(
        compiled
            .runtime
            .ledger(&onchain_0)
            .counter("round")
            .unwrap(),
        0
    );

    let rehearsal = compiled
        .runtime
        .rehearse(
            "increment",
            &[],
            onchain_0,
            &mut no_w,
            &RehearsalOptions {
                contract_address: deploy_tx.contract_address,
                ..Default::default()
            },
        )
        .unwrap();

    let call_input = rehearsal
        .to_contract_call_input(
            deploy_tx.contract_address,
            "increment",
            inc_vk,
            crypto::sample_communication_commitment_randomness(),
            "counter/increment",
        )
        .unwrap();
    let unproven = build_calls_tx(CallsTxInput {
        network_id: "undeployed".into(),
        ttl_secs: 1_000,
        calls: vec![call_input],
    })
    .unwrap();
    let proven = prove_tx(&prover, &unproven).unwrap();

    let apply_res = ledger
        .apply_tx(&proven.tx_bytes, 100, &verification, false)
        .unwrap();
    assert_eq!(apply_res.status, LocalTxStatus::Succeed, "{apply_res:?}");

    let onchain_1_bytes = ledger
        .contract_state_bytes(deploy_tx.contract_address)
        .unwrap()
        .expect("updated counter state");
    let onchain_1 = deserialize_state_value(&onchain_1_bytes).unwrap();
    assert_eq!(
        compiled
            .runtime
            .ledger(&onchain_1)
            .counter("round")
            .unwrap(),
        1
    );
}

#[test]
fn e2e_witness_private_transcript_prove_and_verify() {
    let src = r#"
        import CompactStandardLibrary;

        export ledger owner_hash: Bytes<32>;
        export ledger unlocks: Counter;

        witness secret_key(): Bytes<32>;

        constructor(expected_hash: Bytes<32>) {
          owner_hash = disclose(expected_hash);
        }

        export circuit unlock(): Uint<64> {
          const sk = secret_key();
          assert(persistentHash<Bytes<32>>(sk) == owner_hash, "invalid secret key");
          unlocks.increment(1);
          return unlocks.read();
        }
    "#;
    let compiled = compile_contract(src);
    let (prover, verification, vks) = setup_test_prover(&[("vault", &compiled)]);

    let secret = [0x7bu8; 32];
    let expected_hash = crypto::persistent_hash(&secret);
    let mut no_w = NoWitnesses;
    let init_state = compiled
        .runtime
        .initial_state(
            &[CompactValue::bytes(expected_hash.to_vec())],
            &mut no_w,
            [0u8; 32],
            [0u8; 32],
        )
        .unwrap();

    let unlock_vk = vks["vault/unlock"].clone();
    let deploy_tx = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&init_state).unwrap(),
        &[("unlock".to_owned(), unlock_vk.clone())],
        1_000,
    )
    .unwrap();
    let ledger = LocalLedger::new("undeployed");
    assert_eq!(
        ledger
            .apply_tx(&deploy_tx.tx_bytes, 100, &verification, false)
            .unwrap()
            .status,
        LocalTxStatus::Succeed
    );

    let onchain_0 = deserialize_state_value(
        &ledger
            .contract_state_bytes(deploy_tx.contract_address)
            .unwrap()
            .unwrap(),
    )
    .unwrap();

    // Wrong witness must fail assertion cleanly during rehearsal.
    let mut bad_witnesses =
        WitnessMap::new().with("secret_key", |_| Ok(CompactValue::bytes([0x00u8; 32])));
    let err = compiled
        .runtime
        .rehearse(
            "unlock",
            &[],
            onchain_0.clone(),
            &mut bad_witnesses,
            &RehearsalOptions {
                contract_address: deploy_tx.contract_address,
                ..Default::default()
            },
        )
        .unwrap_err();
    assert!(
        matches!(err, RuntimeError::AssertionFailed(ref msg) if msg == "invalid secret key"),
        "expected invalid secret key assertion failure, got {err:?}"
    );

    // Valid witness rehearses, proves, and verifies with Halo2 on LocalLedger.
    let mut good_witnesses = WitnessMap::new().with("secret_key", move |_| {
        Ok(CompactValue::bytes(secret.to_vec()))
    });
    let rehearsal = compiled
        .runtime
        .rehearse(
            "unlock",
            &[],
            onchain_0,
            &mut good_witnesses,
            &RehearsalOptions {
                contract_address: deploy_tx.contract_address,
                ..Default::default()
            },
        )
        .unwrap();
    assert_eq!(rehearsal.output.as_u64().unwrap(), 1);

    let unproven = build_calls_tx(CallsTxInput {
        network_id: "undeployed".into(),
        ttl_secs: 1_000,
        calls: vec![
            rehearsal
                .to_contract_call_input(
                    deploy_tx.contract_address,
                    "unlock",
                    unlock_vk,
                    crypto::sample_communication_commitment_randomness(),
                    "vault/unlock",
                )
                .unwrap(),
        ],
    })
    .unwrap();
    let proven = prove_tx(&prover, &unproven).unwrap();
    let apply_res = ledger
        .apply_tx(&proven.tx_bytes, 100, &verification, false)
        .unwrap();
    assert_eq!(apply_res.status, LocalTxStatus::Succeed, "{apply_res:?}");

    let onchain_1 = deserialize_state_value(
        &ledger
            .contract_state_bytes(deploy_tx.contract_address)
            .unwrap()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        compiled
            .runtime
            .ledger(&onchain_1)
            .counter("unlocks")
            .unwrap(),
        1
    );
}

#[test]
fn e2e_cross_contract_call_prove_and_verify() {
    let callee_src = r#"
        import CompactStandardLibrary;

        export ledger hits: Counter;
        export ledger last_caller: Bytes<32>;

        export circuit bump(delta: Uint<16>): Uint<64> {
          const caller = kernel.caller();
          assert(caller.is_some && caller.value.is_left, "must be called by contract");
          last_caller = caller.value.left.bytes;
          hits.increment(disclose(delta));
          return hits.read();
        }
    "#;
    let caller_src = r#"
        import CompactStandardLibrary;

        contract Callee {
          circuit bump(delta: Uint<16>): Uint<64>;
        }

        export ledger target: Callee;
        export ledger last_result: Uint<64>;

        constructor(callee_addr: Callee) {
          target = disclose(callee_addr);
        }

        export circuit forward(delta: Uint<16>): Uint<64> {
          const res = target.bump(disclose(delta));
          last_result = disclose(res);
          return res;
        }
    "#;

    let callee = compile_contract(callee_src);
    let caller = compile_contract(caller_src);
    let (prover, verification, vks) =
        setup_test_prover(&[("callee", &callee), ("caller", &caller)]);

    let ledger = LocalLedger::new("undeployed");
    let mut no_w = NoWitnesses;

    // 1. Deploy callee.
    let callee_init = callee
        .runtime
        .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
        .unwrap();
    let callee_vk = vks["callee/bump"].clone();
    let callee_deploy = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&callee_init).unwrap(),
        &[("bump".to_owned(), callee_vk.clone())],
        1_000,
    )
    .unwrap();
    assert_eq!(
        ledger
            .apply_tx(&callee_deploy.tx_bytes, 100, &verification, false)
            .unwrap()
            .status,
        LocalTxStatus::Succeed
    );

    // 2. Deploy caller pointing at callee's address.
    let caller_init = caller
        .runtime
        .initial_state(
            &[CompactValue::contract(callee_deploy.contract_address)],
            &mut no_w,
            [0u8; 32],
            [0u8; 32],
        )
        .unwrap();
    let caller_vk = vks["caller/forward"].clone();
    let caller_deploy = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&caller_init).unwrap(),
        &[("forward".to_owned(), caller_vk.clone())],
        1_000,
    )
    .unwrap();
    assert_eq!(
        ledger
            .apply_tx(&caller_deploy.tx_bytes, 100, &verification, false)
            .unwrap()
            .status,
        LocalTxStatus::Succeed
    );

    // 3. Rehearse `caller.forward(5)` with callee registered in MemoryContractResolver.
    let callee_state_0 = deserialize_state_value(
        &ledger
            .contract_state_bytes(callee_deploy.contract_address)
            .unwrap()
            .unwrap(),
    )
    .unwrap();
    let caller_state_0 = deserialize_state_value(
        &ledger
            .contract_state_bytes(caller_deploy.contract_address)
            .unwrap()
            .unwrap(),
    )
    .unwrap();

    let mut resolver = MemoryContractResolver::new();
    resolver.register(
        callee_deploy.contract_address,
        Arc::clone(&callee.runtime.bundle_arc()),
        callee_state_0,
    );

    let rehearsal = caller
        .runtime
        .rehearse(
            "forward",
            &[CompactValue::uint(5)],
            caller_state_0,
            &mut no_w,
            &RehearsalOptions {
                contract_address: caller_deploy.contract_address,
                resolver: Some(&resolver),
                ..Default::default()
            },
        )
        .unwrap();
    assert_eq!(rehearsal.output.as_u64().unwrap(), 5);
    assert_eq!(rehearsal.contract_calls.len(), 1);

    // 4. Build multi-call transaction (root caller + callee), prove both circuits, and verify!
    let mut tx_calls = vec![
        rehearsal
            .to_contract_call_input(
                caller_deploy.contract_address,
                "forward",
                caller_vk,
                crypto::sample_communication_commitment_randomness(),
                "caller/forward",
            )
            .unwrap(),
    ];
    for c in &rehearsal.contract_calls {
        tx_calls.push(
            c.to_contract_call_input(callee_vk.clone(), "callee/bump")
                .unwrap(),
        );
    }

    let unproven = build_calls_tx(CallsTxInput {
        network_id: "undeployed".into(),
        ttl_secs: 1_000,
        calls: tx_calls,
    })
    .unwrap();
    let proven = prove_tx(&prover, &unproven).unwrap();
    let apply_res = ledger
        .apply_tx(&proven.tx_bytes, 100, &verification, false)
        .unwrap();
    assert_eq!(apply_res.status, LocalTxStatus::Succeed, "{apply_res:?}");

    // 5. Verify both contracts' on-chain states updated and callee recorded caller's address!
    let callee_state_1 = deserialize_state_value(
        &ledger
            .contract_state_bytes(callee_deploy.contract_address)
            .unwrap()
            .unwrap(),
    )
    .unwrap();
    let caller_state_1 = deserialize_state_value(
        &ledger
            .contract_state_bytes(caller_deploy.contract_address)
            .unwrap()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        callee
            .runtime
            .ledger(&callee_state_1)
            .counter("hits")
            .unwrap(),
        5
    );
    assert_eq!(
        callee
            .runtime
            .ledger(&callee_state_1)
            .cell("last_caller")
            .unwrap(),
        CompactValue::bytes(caller_deploy.contract_address.to_vec())
    );
    assert_eq!(
        caller
            .runtime
            .ledger(&caller_state_1)
            .cell("last_result")
            .unwrap()
            .as_u64()
            .unwrap(),
        5
    );
}

#[test]
fn dry_run_collects_multiple_and_conditional_missing_witnesses() {
    let compiled = compile_contract(
        r#"
        import CompactStandardLibrary;

        export ledger out: Field;

        witness primary(): Field;
        witness secondary(): Field;
        witness conditional_branch(): Field;

        export circuit run(flag: Boolean): Field {
          const a = primary();
          assert(a != 0, "primary must be non-zero");
          const b = secondary();
          const c = (flag && a == 9) ? conditional_branch() : 0;
          out = disclose(a + b + c);
          return disclose(a + b + c);
        }
        "#,
    );

    let state = compiled
        .runtime
        .initial_state(&[], &mut NoWitnesses, [0u8; 32], [0u8; 32])
        .unwrap();
    let opts = RehearsalOptions::default();

    // 1. With `flag = true` and no witnesses: `primary` & `secondary` unconditional,
    //    `conditional_branch` flagged conditional because its guard depends on substituted `a`.
    let missing = compiled
        .runtime
        .dry_run_missing_witnesses(
            "run",
            &[CompactValue::Bool(true)],
            state.clone(),
            &mut NoWitnesses,
            &opts,
        )
        .unwrap();
    assert_eq!(
        missing,
        vec![
            midnight_runtime::MissingWitnessInfo {
                name: "primary".into(),
                conditional: false,
            },
            midnight_runtime::MissingWitnessInfo {
                name: "secondary".into(),
                conditional: false,
            },
            midnight_runtime::MissingWitnessInfo {
                name: "conditional_branch".into(),
                conditional: true,
            },
        ]
    );

    // 2. When `primary` is supplied as `9` and `flag = true`, `conditional_branch`'s guard is
    //    concretely true before any substitution -> reported as non-conditional alongside `secondary`.
    let mut partial = WitnessMap::new().with("primary", |_| Ok(CompactValue::field(9)));
    let missing_partial = compiled
        .runtime
        .dry_run_missing_witnesses(
            "run",
            &[CompactValue::Bool(true)],
            state,
            &mut partial,
            &opts,
        )
        .unwrap();
    assert_eq!(
        missing_partial,
        vec![
            midnight_runtime::MissingWitnessInfo {
                name: "secondary".into(),
                conditional: false,
            },
            midnight_runtime::MissingWitnessInfo {
                name: "conditional_branch".into(),
                conditional: false,
            },
        ]
    );
}
