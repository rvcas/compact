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

//! Full showcase conformance & offline Halo2 E2E parity tests for `midnight-runtime`,
//! exercising every contract in `examples/` without JavaScript or Node.js.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use compact_artifacts::build_contract_bundle;
use compact_circuit::{OptLevel, OptOptions, lower_to_circuits_with_options};
use compact_codegen_zkir::generate_zkir;
use compact_ir::{ContractBundle, CurveFieldKind, CurveKind};
use compact_parser::parse;
use compact_sema::check;
use compact_span::{FileId, SourceFile};
use midnight_core::crypto;
use midnight_core::prover::{
    NativeProver, check_preimage, downsize_test_srs, generate_unsafe_test_params, ir_k,
    json_ir_to_binary, serialize_preimage,
};
use midnight_core::tx::{
    CallsTxInput, LocalLedger, LocalTxStatus, ProofVerification, build_calls_tx, build_deploy_tx,
    prove_tx,
};
use midnight_core::vm::{deserialize_state_value, serialize_state_value};
use midnight_runtime::field::{ed25519_mul_generator, weierstrass_mul_generator};
use midnight_runtime::{
    CompactValue, ContractRuntime, MemoryContractResolver, NoWitnesses, RehearsalOptions,
    RehearsalResult, RuntimeError, WeierstrassPoint, WitnessMap,
};
use midnight_transient_crypto::curve::{EmbeddedFr, Fr};
use num_bigint::BigUint;

struct CompiledContract {
    runtime: ContractRuntime,
    bzkir: HashMap<String, Vec<u8>>,
}

fn compile_with_opts(src: &str, opt: OptOptions) -> CompiledContract {
    let sf = SourceFile::new(FileId(0), "showcase.compact", None, src);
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
    let circuits = lower_to_circuits_with_options(&checked.program, opt);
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
    CompiledContract {
        runtime: ContractRuntime::new(round_tripped),
        bzkir,
    }
}

fn compile(src: &str) -> CompiledContract {
    compile_with_opts(src, OptOptions::default())
}

fn check_zkir(compiled: &CompiledContract, circuit: &str, res: &RehearsalResult) {
    let preimage = res.to_proof_preimage(
        circuit,
        Fr::from(0u64),
        crypto::sample_communication_commitment_randomness(),
    );
    let bytes = serialize_preimage(&preimage).unwrap();
    let ir = compiled
        .bzkir
        .get(circuit)
        .unwrap_or_else(|| panic!("missing .bzkir for circuit `{circuit}`"));
    check_preimage(&bytes, ir)
        .unwrap_or_else(|e| panic!("ZKIR check failed for circuit `{circuit}`: {e}"));
}

fn setup_test_prover(
    contracts: &[(&str, &CompiledContract)],
    circuit_filter: Option<&[(&str, &str)]>,
) -> (NativeProver, ProofVerification, HashMap<String, Vec<u8>>) {
    let selected: Vec<(&str, &str, &[u8])> = contracts
        .iter()
        .flat_map(|(prefix, c)| {
            c.bzkir.iter().filter_map(move |(name, ir)| {
                let keep = match circuit_filter {
                    None => true,
                    Some(list) => list.iter().any(|(p, n)| p == prefix && n == name),
                };
                keep.then_some((*prefix, name.as_str(), ir.as_slice()))
            })
        })
        .collect();

    let max_k = selected
        .iter()
        .map(|(_, _, ir)| ir_k(ir).unwrap())
        .max()
        .unwrap_or(10);
    let srs = generate_unsafe_test_params(max_k).unwrap();
    let prover = NativeProver::new();
    let mut loaded_k = HashSet::new();
    let mut vks = HashMap::new();

    for (prefix, name, ir) in selected {
        let k = ir_k(ir).unwrap();
        if loaded_k.insert(k) {
            let params = downsize_test_srs(&srs, k).unwrap();
            prover.insert_params(k, &params).unwrap();
        }
        let (pk, vk, _) = prover.compile_keys(ir).unwrap();
        let key_loc = format!("{prefix}/{name}");
        prover.register_key(&key_loc, pk, vk.clone(), ir.to_vec());
        vks.insert(key_loc, vk);
    }

    let verification = ProofVerification::test_srs(&srs).unwrap();
    (prover, verification, vks)
}

fn pad32(s: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    let bytes = s.as_bytes();
    out[..bytes.len()].copy_from_slice(bytes);
    out
}

#[allow(clippy::too_many_arguments)]
fn prove_and_apply_single(
    ledger: &LocalLedger,
    prover: &NativeProver,
    verification: &ProofVerification,
    addr: [u8; 32],
    entry_point: &str,
    vk: Vec<u8>,
    key_location: &str,
    rehearsal: &RehearsalResult,
) {
    let unproven = build_calls_tx(CallsTxInput {
        network_id: "undeployed".into(),
        ttl_secs: 1_000,
        calls: vec![
            rehearsal
                .to_contract_call_input(
                    addr,
                    entry_point,
                    vk,
                    crypto::sample_communication_commitment_randomness(),
                    key_location,
                )
                .unwrap(),
        ],
    })
    .unwrap();
    let proven = prove_tx(prover, &unproven).unwrap();
    let res = ledger
        .apply_tx(&proven.tx_bytes, 100, verification, false)
        .unwrap();
    assert_eq!(res.status, LocalTxStatus::Succeed, "{res:?}");
}

// ---------------------------------------------------------------------------
// 1. examples/tiny.compact (constructor, witnesses, auth, enums, Halo2 proof)
// ---------------------------------------------------------------------------

#[test]
fn showcase_tiny_lifecycle_and_halo2_proof() {
    let compiled = compile(include_str!("../../../examples/tiny.compact"));
    let (prover, verification, vks) = setup_test_prover(
        &[("tiny", &compiled)],
        Some(&[("tiny", "get"), ("tiny", "clear"), ("tiny", "set")]),
    );

    let sk_alice = [0x11u8; 32];
    let sk_bob = [0x22u8; 32];

    let mut alice_w = WitnessMap::new().with("private$secret_key", move |_| {
        Ok(CompactValue::bytes(sk_alice.to_vec()))
    });
    let mut bob_w = WitnessMap::new().with("private$secret_key", move |_| {
        Ok(CompactValue::bytes(sk_bob.to_vec()))
    });

    // Constructor sets value = 42 and authority = public_key(sk_alice).
    let init_state = compiled
        .runtime
        .initial_state(
            &[CompactValue::field(42)],
            &mut alice_w,
            [0u8; 32],
            [0u8; 32],
        )
        .unwrap();
    assert_eq!(
        compiled.runtime.ledger(&init_state).cell("value").unwrap(),
        CompactValue::field(42)
    );

    let deploy_ops = vec![
        ("get".to_owned(), vks["tiny/get"].clone()),
        ("clear".to_owned(), vks["tiny/clear"].clone()),
        ("set".to_owned(), vks["tiny/set"].clone()),
    ];
    let deploy_tx = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&init_state).unwrap(),
        &deploy_ops,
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
    let addr = deploy_tx.contract_address;
    let opts = RehearsalOptions {
        contract_address: addr,
        ..Default::default()
    };

    // 1. `get()` returns Some(42), proves & verifies on LocalLedger.
    let s0 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let r_get = compiled
        .runtime
        .rehearse("get", &[], s0, &mut alice_w, &opts)
        .unwrap();
    assert_eq!(r_get.output, CompactValue::some(CompactValue::field(42)));
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "get",
        vks["tiny/get"].clone(),
        "tiny/get",
        &r_get,
    );

    // 2. Unauthorized `clear()` by Bob fails assertion.
    let s1 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let err = compiled
        .runtime
        .rehearse("clear", &[], s1.clone(), &mut bob_w, &opts)
        .unwrap_err();
    assert!(
        matches!(err, RuntimeError::AssertionFailed(ref m) if m.contains("without proper authorization")),
        "unexpected err: {err:?}"
    );

    // 3. Authorized `clear()` by Alice succeeds, proves & verifies.
    let r_clear = compiled
        .runtime
        .rehearse("clear", &[], s1, &mut alice_w, &opts)
        .unwrap();
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "clear",
        vks["tiny/clear"].clone(),
        "tiny/clear",
        &r_clear,
    );

    // 4. `set(99)` by Bob now succeeds, proves & verifies.
    let s2 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let r_set = compiled
        .runtime
        .rehearse("set", &[CompactValue::field(99)], s2, &mut bob_w, &opts)
        .unwrap();
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "set",
        vks["tiny/set"].clone(),
        "tiny/set",
        &r_set,
    );

    let s3 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    assert_eq!(
        compiled.runtime.ledger(&s3).cell("value").unwrap(),
        CompactValue::field(99)
    );
}

// ---------------------------------------------------------------------------
// 2. examples/proof_io.compact (curves, foreign fields, opaque, bytes, witnesses)
// ---------------------------------------------------------------------------

#[test]
fn showcase_proof_io_all_types_and_halo2_proof() {
    let compiled = compile(include_str!("../../../examples/proof_io.compact"));
    let (prover, verification, vks) = setup_test_prover(
        &[("pio", &compiled)],
        Some(&[
            ("pio", "scaled_sum"),
            ("pio", "add_secret_point"),
            ("pio", "store_foreign"),
            ("pio", "read_foreign"),
        ]),
    );

    let g1 = crypto::ec_mul_generator(EmbeddedFr::from(3u64));
    let g2 = crypto::ec_mul_generator(EmbeddedFr::from(5u64));
    let k1_pt = weierstrass_mul_generator(CurveKind::Secp256k1, &BigUint::from(7u32)).unwrap();
    let r1_pt = weierstrass_mul_generator(CurveKind::Secp256r1, &BigUint::from(9u32)).unwrap();

    let mut witnesses = WitnessMap::new()
        .with("secret_point", move |_| {
            Ok(CompactValue::JubjubPoint(g2.0, g2.1))
        })
        .with("secret_scalar", |_| Ok(CompactValue::field(10)));

    let init_state = compiled
        .runtime
        .initial_state(&[], &mut witnesses, [0u8; 32], [0u8; 32])
        .unwrap();

    // Check ZKIR preimage for every single circuit in proof_io.compact!
    let r_double = compiled
        .runtime
        .rehearse(
            "double_point",
            &[CompactValue::JubjubPoint(g1.0, g1.1)],
            init_state.clone(),
            &mut witnesses,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "double_point", &r_double);

    let r_hash = compiled
        .runtime
        .rehearse(
            "hash_bytes",
            &[
                CompactValue::bytes([0xabu8; 32]),
                CompactValue::bytes([0xcdu8; 20]),
            ],
            init_state.clone(),
            &mut witnesses,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "hash_bytes", &r_hash);

    let r_mul = compiled
        .runtime
        .rehearse(
            "mul_base",
            &[
                CompactValue::CurveField(CurveFieldKind::Secp256k1Base, BigUint::from(123u32)),
                CompactValue::CurveField(CurveFieldKind::Secp256k1Base, BigUint::from(456u32)),
            ],
            init_state.clone(),
            &mut witnesses,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "mul_base", &r_mul);

    // Test both affine and identity Secp256k1Point!
    for pt in [k1_pt.clone(), WeierstrassPoint::identity()] {
        let r_echo = compiled
            .runtime
            .rehearse(
                "echo_secp",
                &[CompactValue::WeierstrassPoint(CurveKind::Secp256k1, pt)],
                init_state.clone(),
                &mut witnesses,
                &RehearsalOptions::default(),
            )
            .unwrap();
        check_zkir(&compiled, "echo_secp", &r_echo);
    }

    let r_p256 = compiled
        .runtime
        .rehearse(
            "echo_p256",
            &[CompactValue::WeierstrassPoint(CurveKind::Secp256r1, r1_pt)],
            init_state.clone(),
            &mut witnesses,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "echo_p256", &r_p256);

    let r_ed = compiled
        .runtime
        .rehearse(
            "add_ed_scalar",
            &[
                CompactValue::CurveField(CurveFieldKind::Curve25519Scalar, BigUint::from(11u32)),
                CompactValue::CurveField(CurveFieldKind::Curve25519Scalar, BigUint::from(31u32)),
            ],
            init_state.clone(),
            &mut witnesses,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "add_ed_scalar", &r_ed);

    // Deploy & verify real Halo2 proofs on LocalLedger for Opaque + Witness + Foreign Ledger R/W!
    let deploy_ops = vec![
        ("scaled_sum".to_owned(), vks["pio/scaled_sum"].clone()),
        (
            "add_secret_point".to_owned(),
            vks["pio/add_secret_point"].clone(),
        ),
        ("store_foreign".to_owned(), vks["pio/store_foreign"].clone()),
        ("read_foreign".to_owned(), vks["pio/read_foreign"].clone()),
    ];
    let deploy_tx = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&init_state).unwrap(),
        &deploy_ops,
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
    let addr = deploy_tx.contract_address;
    let opts = RehearsalOptions {
        contract_address: addr,
        ..Default::default()
    };

    // `scaled_sum(7, 3, Opaque<"string">("hello"))` = 7 + 3 * 10 = 37
    let s0 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let r_sum = compiled
        .runtime
        .rehearse(
            "scaled_sum",
            &[
                CompactValue::field(7),
                CompactValue::field(3),
                CompactValue::opaque_string("hello"),
            ],
            s0,
            &mut witnesses,
            &opts,
        )
        .unwrap();
    assert_eq!(r_sum.output, CompactValue::field(37));
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "scaled_sum",
        vks["pio/scaled_sum"].clone(),
        "pio/scaled_sum",
        &r_sum,
    );

    // `add_secret_point(3*G)` = 8*G
    let s1 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let r_pt = compiled
        .runtime
        .rehearse(
            "add_secret_point",
            &[CompactValue::JubjubPoint(g1.0, g1.1)],
            s1,
            &mut witnesses,
            &opts,
        )
        .unwrap();
    let g8 = crypto::ec_mul_generator(EmbeddedFr::from(8u64));
    assert_eq!(r_pt.output, CompactValue::JubjubPoint(g8.0, g8.1));
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "add_secret_point",
        vks["pio/add_secret_point"].clone(),
        "pio/add_secret_point",
        &r_pt,
    );

    // `store_foreign` then `read_foreign` round-trip through real LedgerState!
    let s2 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let ed_s = CompactValue::CurveField(CurveFieldKind::Curve25519Scalar, BigUint::from(99u32));
    let k1_val = CompactValue::WeierstrassPoint(CurveKind::Secp256k1, k1_pt);
    let r_store = compiled
        .runtime
        .rehearse(
            "store_foreign",
            &[k1_val.clone(), ed_s.clone()],
            s2,
            &mut witnesses,
            &opts,
        )
        .unwrap();
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "store_foreign",
        vks["pio/store_foreign"].clone(),
        "pio/store_foreign",
        &r_store,
    );

    let s3 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let r_read = compiled
        .runtime
        .rehearse("read_foreign", &[], s3, &mut witnesses, &opts)
        .unwrap();
    assert_eq!(r_read.output, CompactValue::Tuple(vec![k1_val, ed_s]));
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "read_foreign",
        vks["pio/read_foreign"].clone(),
        "pio/read_foreign",
        &r_read,
    );
}

// ---------------------------------------------------------------------------
// 3. examples/curve_ops.compact (all 4 curves, eq, coordinates, casts)
// ---------------------------------------------------------------------------

#[test]
fn showcase_curve_ops_all_curves_zkir_check() {
    let compiled = compile(include_str!("../../../examples/curve_ops.compact"));
    let mut no_w = NoWitnesses;
    let init = compiled
        .runtime
        .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
        .unwrap();

    let k1_pt = weierstrass_mul_generator(CurveKind::Secp256k1, &BigUint::from(4u32)).unwrap();
    let r1_pt = weierstrass_mul_generator(CurveKind::Secp256r1, &BigUint::from(6u32)).unwrap();
    let ed_pt = ed25519_mul_generator(&BigUint::from(5u32)).unwrap();
    let jj_pt = crypto::ec_mul_generator(EmbeddedFr::from(7u64));

    let r1 = compiled
        .runtime
        .rehearse(
            "secp256k1_ops",
            &[
                CompactValue::CurveField(CurveFieldKind::Secp256k1Scalar, BigUint::from(3u32)),
                CompactValue::WeierstrassPoint(CurveKind::Secp256k1, k1_pt),
            ],
            init.clone(),
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "secp256k1_ops", &r1);

    let r2 = compiled
        .runtime
        .rehearse(
            "p256_ops",
            &[
                CompactValue::CurveField(CurveFieldKind::Secp256r1Scalar, BigUint::from(6u32)),
                CompactValue::WeierstrassPoint(CurveKind::Secp256r1, r1_pt),
            ],
            init.clone(),
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "p256_ops", &r2);

    let r3 = compiled
        .runtime
        .rehearse(
            "ed25519_ops",
            &[
                CompactValue::CurveField(CurveFieldKind::Curve25519Scalar, BigUint::from(5u32)),
                CompactValue::Curve25519Point(ed_pt),
            ],
            init.clone(),
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "ed25519_ops", &r3);

    let r4 = compiled
        .runtime
        .rehearse(
            "jubjub_eq",
            &[
                CompactValue::JubjubPoint(jj_pt.0, jj_pt.1),
                CompactValue::JubjubPoint(jj_pt.0, jj_pt.1),
            ],
            init.clone(),
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    assert_eq!(r4.output, CompactValue::Bool(true));
    check_zkir(&compiled, "jubjub_eq", &r4);

    let r5 = compiled
        .runtime
        .rehearse(
            "jubjub_scalar_mul",
            &[CompactValue::field(13), CompactValue::field(17)],
            init.clone(),
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    assert_eq!(
        r5.output,
        CompactValue::CurveField(CurveFieldKind::JubjubScalar, BigUint::from(221u32))
    );
    check_zkir(&compiled, "jubjub_scalar_mul", &r5);

    let mut raw = [0u8; 32];
    raw[0] = 42;
    raw[1] = 1;
    let r6 = compiled
        .runtime
        .rehearse(
            "bytes_to_ed_base",
            &[CompactValue::bytes(raw.to_vec())],
            init.clone(),
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    assert_eq!(
        r6.output,
        CompactValue::CurveField(CurveFieldKind::Curve25519Base, BigUint::from(298u32))
    );
    check_zkir(&compiled, "bytes_to_ed_base", &r6);

    let r7 = compiled
        .runtime
        .rehearse(
            "jubjub_from_coordinates",
            &[CompactValue::Field(jj_pt.0), CompactValue::Field(jj_pt.1)],
            init,
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    assert_eq!(r7.output, CompactValue::JubjubPoint(jj_pt.0, jj_pt.1));
    check_zkir(&compiled, "jubjub_from_coordinates", &r7);
}

// ---------------------------------------------------------------------------
// 4. examples/dex (3-contract swap verified with real Halo2 proofs on LocalLedger)
// ---------------------------------------------------------------------------

#[test]
fn showcase_dex_three_contract_swap_halo2_verified() {
    let token = compile(include_str!("../../../examples/dex/fungible_token.compact"));
    let dex = compile(include_str!("../../../examples/dex/dex.compact"));

    let (prover, verification, vks) = setup_test_prover(
        &[("token", &token), ("dex", &dex)],
        Some(&[
            ("token", "transfer"),
            ("token", "multi_transfer"),
            ("dex", "swap"),
        ]),
    );

    let ledger = LocalLedger::new("undeployed");
    let mut no_w = NoWitnesses;
    let trader = pad32("trader");
    let fee_addr = pad32("fee-recipient");

    let token_ops = vec![
        ("transfer".to_owned(), vks["token/transfer"].clone()),
        (
            "multi_transfer".to_owned(),
            vks["token/multi_transfer"].clone(),
        ),
    ];

    // Deploy Token A with trader owning 1000.
    let tok_a_init = token
        .runtime
        .initial_state(
            &[
                CompactValue::bytes(trader.to_vec()),
                CompactValue::uint(1_000),
            ],
            &mut no_w,
            [0u8; 32],
            [0u8; 32],
        )
        .unwrap();
    let tok_a_deploy = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&tok_a_init).unwrap(),
        &token_ops,
        1_000,
    )
    .unwrap();
    assert_eq!(
        ledger
            .apply_tx(&tok_a_deploy.tx_bytes, 100, &verification, false)
            .unwrap()
            .status,
        LocalTxStatus::Succeed
    );

    // Deploy DEX first so we know its address, or fund Token B to trader and transfer?
    // Even cleaner: deploy Token B with a placeholder, wait — we can deploy Token B with DEX's
    // deterministic address OR just deploy DEX with Token A & Token B, where Token B starts with
    // trader owning 1000 and we fund DEX via `token_b.transfer` first! Let's do that — it tests
    // standalone token transfer too!
    let tok_b_init = token
        .runtime
        .initial_state(
            &[
                CompactValue::bytes(trader.to_vec()),
                CompactValue::uint(1_000),
            ],
            &mut no_w,
            [0u8; 32],
            [0u8; 32],
        )
        .unwrap();
    let tok_b_deploy = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&tok_b_init).unwrap(),
        &token_ops,
        1_000,
    )
    .unwrap();
    assert_eq!(
        ledger
            .apply_tx(&tok_b_deploy.tx_bytes, 100, &verification, false)
            .unwrap()
            .status,
        LocalTxStatus::Succeed
    );

    // Deploy DEX referencing Token A & Token B.
    let dex_init = dex
        .runtime
        .initial_state(
            &[
                CompactValue::contract(tok_a_deploy.contract_address),
                CompactValue::contract(tok_b_deploy.contract_address),
                CompactValue::bytes(fee_addr.to_vec()),
            ],
            &mut no_w,
            [0u8; 32],
            [0u8; 32],
        )
        .unwrap();
    let dex_deploy = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&dex_init).unwrap(),
        &[("swap".to_owned(), vks["dex/swap"].clone())],
        1_000,
    )
    .unwrap();
    assert_eq!(
        ledger
            .apply_tx(&dex_deploy.tx_bytes, 100, &verification, false)
            .unwrap()
            .status,
        LocalTxStatus::Succeed
    );
    let dex_addr = dex_deploy.contract_address;
    let tok_a_addr = tok_a_deploy.contract_address;
    let tok_b_addr = tok_b_deploy.contract_address;

    // Seed DEX liquidity with 500 Token B via a real proven `token_b.transfer`.
    let tok_b_s0 =
        deserialize_state_value(&ledger.contract_state_bytes(tok_b_addr).unwrap().unwrap())
            .unwrap();
    let seed_res = token
        .runtime
        .rehearse(
            "transfer",
            &[
                CompactValue::bytes(trader.to_vec()),
                CompactValue::bytes(dex_addr.to_vec()),
                CompactValue::uint(500),
            ],
            tok_b_s0,
            &mut no_w,
            &RehearsalOptions {
                contract_address: tok_b_addr,
                ..Default::default()
            },
        )
        .unwrap();
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        tok_b_addr,
        "transfer",
        vks["token/transfer"].clone(),
        "token/transfer",
        &seed_res,
    );

    // Rehearse `dex.swap(a_for_b=true, trader, in=100, out=80, fee=5)` across all 3 contracts!
    let tok_a_s0 =
        deserialize_state_value(&ledger.contract_state_bytes(tok_a_addr).unwrap().unwrap())
            .unwrap();
    let tok_b_s1 =
        deserialize_state_value(&ledger.contract_state_bytes(tok_b_addr).unwrap().unwrap())
            .unwrap();
    let dex_s0 =
        deserialize_state_value(&ledger.contract_state_bytes(dex_addr).unwrap().unwrap()).unwrap();

    let mut resolver = MemoryContractResolver::new();
    resolver.register(
        tok_a_addr,
        Arc::clone(&token.runtime.bundle_arc()),
        tok_a_s0,
    );
    resolver.register(
        tok_b_addr,
        Arc::clone(&token.runtime.bundle_arc()),
        tok_b_s1,
    );

    let swap_res = dex
        .runtime
        .rehearse(
            "swap",
            &[
                CompactValue::Bool(true),
                CompactValue::bytes(trader.to_vec()),
                CompactValue::uint(100),
                CompactValue::uint(80),
                CompactValue::uint(5),
            ],
            dex_s0,
            &mut no_w,
            &RehearsalOptions {
                contract_address: dex_addr,
                resolver: Some(&resolver),
                ..Default::default()
            },
        )
        .unwrap();
    // received (100) + paid (80 + 5) = 185
    assert_eq!(swap_res.output.as_u64().unwrap(), 185);
    assert_eq!(swap_res.contract_calls.len(), 2);

    // Build single 3-call tx, prove all 3 circuits, and verify all 3 proofs on LocalLedger!
    let mut tx_calls = vec![
        swap_res
            .to_contract_call_input(
                dex_addr,
                "swap",
                vks["dex/swap"].clone(),
                crypto::sample_communication_commitment_randomness(),
                "dex/swap",
            )
            .unwrap(),
    ];
    for c in &swap_res.contract_calls {
        let key_loc = format!("token/{}", c.entry_point);
        tx_calls.push(
            c.to_contract_call_input(vks[&key_loc].clone(), key_loc)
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

    // Verify final on-chain balances on both Token A and Token B!
    let tok_a_final =
        deserialize_state_value(&ledger.contract_state_bytes(tok_a_addr).unwrap().unwrap())
            .unwrap();
    let tok_b_final =
        deserialize_state_value(&ledger.contract_state_bytes(tok_b_addr).unwrap().unwrap())
            .unwrap();
    let ra = token.runtime.ledger(&tok_a_final);
    let rb = token.runtime.ledger(&tok_b_final);

    assert_eq!(
        ra.map_get("balances", &CompactValue::bytes(trader.to_vec()))
            .unwrap()
            .unwrap()
            .as_u64()
            .unwrap(),
        900
    );
    assert_eq!(
        ra.map_get("balances", &CompactValue::bytes(dex_addr.to_vec()))
            .unwrap()
            .unwrap()
            .as_u64()
            .unwrap(),
        100
    );
    assert_eq!(
        rb.map_get("balances", &CompactValue::bytes(trader.to_vec()))
            .unwrap()
            .unwrap()
            .as_u64()
            .unwrap(),
        580
    );
    assert_eq!(
        rb.map_get("balances", &CompactValue::bytes(fee_addr.to_vec()))
            .unwrap()
            .unwrap()
            .as_u64()
            .unwrap(),
        5
    );
    assert_eq!(
        rb.map_get("balances", &CompactValue::bytes(dex_addr.to_vec()))
            .unwrap()
            .unwrap()
            .as_u64()
            .unwrap(),
        415
    );
}

// ---------------------------------------------------------------------------
// 5. examples/adt_showcase.compact (nested Maps, Lists, Sets, resetToDefault)
// ---------------------------------------------------------------------------

#[test]
fn showcase_adt_showcase_nested_maps_lists_sets_and_reset() {
    let compiled = compile(include_str!("../../../examples/adt_showcase.compact"));
    let mut no_w = NoWitnesses;
    let s0 = compiled
        .runtime
        .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
        .unwrap();

    let r1 = compiled
        .runtime
        .rehearse(
            "init_nested",
            &[],
            s0,
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "init_nested", &r1);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r1.final_state)
            .nested_counter(
                "nested",
                &[CompactValue::Bool(false), CompactValue::field(2)]
            )
            .unwrap(),
        Some(6)
    );

    let r2 = compiled
        .runtime
        .rehearse(
            "enqueue_batch",
            &[CompactValue::Vector(vec![
                CompactValue::field(10),
                CompactValue::field(20),
                CompactValue::field(30),
            ])],
            r1.final_state,
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    assert_eq!(r2.output.as_u64().unwrap(), 3);
    check_zkir(&compiled, "enqueue_batch", &r2);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r2.final_state)
            .list_len("queue")
            .unwrap(),
        3
    );
    assert_eq!(
        compiled
            .runtime
            .ledger(&r2.final_state)
            .list_elements("queue")
            .unwrap(),
        vec![
            CompactValue::field(30),
            CompactValue::field(20),
            CompactValue::field(10),
        ]
    );

    let r3 = compiled
        .runtime
        .rehearse(
            "seed_range",
            &[],
            r2.final_state,
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "seed_range", &r3);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r3.final_state)
            .map_or_set_len("members")
            .unwrap(),
        4
    );

    let bounds = compiled
        .runtime
        .call_pure(
            "check_bounds",
            &[
                CompactValue::uint(3),
                CompactValue::uint(5),
                CompactValue::uint(20),
            ],
        )
        .unwrap();
    assert_eq!(bounds, CompactValue::Bool(true));

    let r4 = compiled
        .runtime
        .rehearse(
            "manage_queue",
            &[CompactValue::field(7), CompactValue::field(99)],
            r3.final_state,
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    assert_eq!(r4.output, CompactValue::some(CompactValue::field(99)));
    check_zkir(&compiled, "manage_queue", &r4);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r4.final_state)
            .list_len("queue")
            .unwrap(),
        2
    );
    assert_eq!(
        compiled
            .runtime
            .ledger(&r4.final_state)
            .nested_list_elements("queues_by_key", &[CompactValue::field(7)])
            .unwrap(),
        Some(vec![CompactValue::field(99)])
    );

    let r5 = compiled
        .runtime
        .rehearse(
            "reset_all",
            &[],
            r4.final_state,
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "reset_all", &r5);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r5.final_state)
            .list_len("queue")
            .unwrap(),
        0
    );
    assert_eq!(
        compiled
            .runtime
            .ledger(&r5.final_state)
            .map_or_set_len("members")
            .unwrap(),
        0
    );
}

// ---------------------------------------------------------------------------
// 6. examples/composable_events.compact (events Log, cross-contract, serialize)
// ---------------------------------------------------------------------------

#[test]
fn showcase_composable_events_logs_and_serialize() {
    let inner_src = r#"
        import CompactStandardLibrary;

        export ledger acc: Field;
        export ledger last_nullifier: Bytes<32>;

        export circuit add(value: Field): Field {
          acc = disclose(acc + value);
          return acc;
        }

        export circuit notify(nullifier: Bytes<32>): [] {
          last_nullifier = disclose(nullifier);
        }
    "#;
    let inner = compile(inner_src);
    let outer = compile(include_str!("../../../examples/composable_events.compact"));

    let inner_addr = [0xaa; 32];
    let outer_addr = [0xbb; 32];
    let mut no_w = NoWitnesses;
    let inner_s0 = inner
        .runtime
        .initial_state(&[], &mut no_w, inner_addr, [0u8; 32])
        .unwrap();
    let outer_s0 = outer
        .runtime
        .initial_state(
            &[CompactValue::contract(inner_addr)],
            &mut no_w,
            outer_addr,
            [0u8; 32],
        )
        .unwrap();

    let mut resolver = MemoryContractResolver::new();
    resolver.register(
        inner_addr,
        Arc::clone(&inner.runtime.bundle_arc()),
        inner_s0,
    );

    let opts = RehearsalOptions {
        contract_address: outer_addr,
        resolver: Some(&resolver),
        ..Default::default()
    };

    // 1. `relay_add(12)` calls `inner.add(12)` and records `last_total = 12`.
    let r_relay = outer
        .runtime
        .rehearse(
            "relay_add",
            &[CompactValue::field(12)],
            outer_s0,
            &mut no_w,
            &opts,
        )
        .unwrap();
    assert_eq!(r_relay.output, CompactValue::field(12));
    check_zkir(&outer, "relay_add", &r_relay);
    resolver.commit(&r_relay.contract_calls);

    // 2. `emit_and_forward` emits 3 events (ShieldedSpend, ShieldedBurn, Paused) + calls `inner.notify`.
    let r_emit = outer
        .runtime
        .rehearse(
            "emit_and_forward",
            &[CompactValue::bytes([0x55u8; 32]), CompactValue::uint(777)],
            r_relay.final_state,
            &mut no_w,
            &RehearsalOptions {
                contract_address: outer_addr,
                resolver: Some(&resolver),
                ..Default::default()
            },
        )
        .unwrap();
    assert_eq!(r_emit.events.len(), 3, "expected 3 emitted events");
    check_zkir(&outer, "emit_and_forward", &r_emit);
    resolver.commit(&r_emit.contract_calls);

    // 3. `register_and_call` stores contract handle in Map + MerkleTree and calls it.
    let r_reg = outer
        .runtime
        .rehearse(
            "register_and_call",
            &[
                CompactValue::field(1),
                CompactValue::contract(inner_addr),
                CompactValue::field(30),
            ],
            r_emit.final_state,
            &mut no_w,
            &RehearsalOptions {
                contract_address: outer_addr,
                resolver: Some(&resolver),
                ..Default::default()
            },
        )
        .unwrap();
    // inner.acc was 12, + 30 = 42!
    assert_eq!(r_reg.output, CompactValue::field(42));
    check_zkir(&outer, "register_and_call", &r_reg);

    // 4. `roundtrip_serialize(123456, true)`
    let r_ser = outer
        .runtime
        .rehearse(
            "roundtrip_serialize",
            &[CompactValue::uint(123_456), CompactValue::Bool(true)],
            r_reg.final_state,
            &mut no_w,
            &RehearsalOptions {
                contract_address: outer_addr,
                ..Default::default()
            },
        )
        .unwrap();
    assert_eq!(
        r_ser.output,
        CompactValue::Tuple(vec![CompactValue::uint(123_456), CompactValue::Bool(true)])
    );
    check_zkir(&outer, "roundtrip_serialize", &r_ser);
}

// ---------------------------------------------------------------------------
// 7. examples/election.compact (MerkleTreePath, Opaque, private state machine)
// ---------------------------------------------------------------------------

#[test]
fn showcase_election_full_vote_flow_with_merkle_paths() {
    let compiled = compile(include_str!("../../../examples/election.compact"));
    let mut no_w = NoWitnesses;
    let s0 = compiled
        .runtime
        .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
        .unwrap();

    // Note: election.compact has no constructor, so `authority` starts at [0u8; 32].
    // Wait: `authority` is compared against `public_key(sk)`! Let's verify `set_topic` requires
    // authority == public_key(sk) — so we initialize slot 0 (`authority`) to `public_key(admin_sk)`
    // just like a deployed election initialized with an admin authority!
    let admin_sk = [0x01u8; 32];
    let voter_sk = [0x02u8; 32];
    let mut pk_preimage = Vec::with_capacity(64);
    pk_preimage.extend_from_slice(&pad32("lares:election:pk:"));
    pk_preimage.extend_from_slice(&admin_sk);
    let admin_pk = crypto::persistent_hash(&pk_preimage);

    let mut voter_pk_pre = Vec::with_capacity(64);
    voter_pk_pre.extend_from_slice(&pad32("lares:election:pk:"));
    voter_pk_pre.extend_from_slice(&voter_sk);
    let voter_pk = crypto::persistent_hash(&voter_pk_pre);

    // Seed authority cell (slot 0) to admin_pk in initial StateValue.
    let mut s_arr = match &s0 {
        midnight_onchain_runtime::state::StateValue::Array(arr) => {
            arr.iter().map(|sp| (*sp).clone()).collect::<Vec<_>>()
        }
        other => panic!("expected Array state, got {other:?}"),
    };
    s_arr[0] = midnight_core::vm::state_value_cell(
        midnight_runtime::value_to_aligned(
            &compact_ir::TypeDef::Bytes { len: 32 },
            &CompactValue::bytes(admin_pk.to_vec()),
        )
        .unwrap(),
    );
    let s_seeded = midnight_core::vm::state_value_array(s_arr);

    let default_merkle_path = || {
        let entry = CompactValue::struct_fields([
            (
                "sibling",
                CompactValue::struct_fields([("field", CompactValue::field(0))]),
            ),
            ("goes_left", CompactValue::Bool(false)),
        ]);
        CompactValue::struct_fields([
            ("leaf", CompactValue::bytes([0u8; 32])),
            ("path", CompactValue::Vector(vec![entry; 10])),
        ])
    };

    // 1. Admin sets topic.
    let mut admin_w = WitnessMap::new()
        .with("private$secret_key", move |_| {
            Ok(CompactValue::bytes(admin_sk.to_vec()))
        })
        .with("context$eligible_voters$path_of", move |_| {
            Ok(CompactValue::none(default_merkle_path()))
        });
    let r_topic = compiled
        .runtime
        .rehearse(
            "set_topic",
            &[CompactValue::opaque_string("Ship pure Rust SDK?")],
            s_seeded,
            &mut admin_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "set_topic", &r_topic);

    // 2. Admin adds voter.
    let r_add = compiled
        .runtime
        .rehearse(
            "add_voter",
            &[CompactValue::bytes(voter_pk.to_vec())],
            r_topic.final_state,
            &mut admin_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "add_voter", &r_add);

    // 3. Admin advances PublicState: setup -> commit.
    let r_adv1 = compiled
        .runtime
        .rehearse(
            "advance",
            &[],
            r_add.final_state,
            &mut admin_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "advance", &r_adv1);

    // 4. Voter commits `yes` using `LedgerReader::find_merkle_path`!
    let eligible_path = compiled
        .runtime
        .ledger(&r_adv1.final_state)
        .find_merkle_path("eligible_voters", &CompactValue::bytes(voter_pk.to_vec()))
        .unwrap()
        .expect("voter_pk must be found in eligible_voters MerkleTree");

    let mut voter_commit_w = WitnessMap::new()
        .with("private$secret_key", move |_| {
            Ok(CompactValue::bytes(voter_sk.to_vec()))
        })
        .with("private$state", |_| Ok(CompactValue::Enum(0))) // PrivateState.initial
        .with("private$vote$record", |_| Ok(CompactValue::unit()))
        .with("private$state$advance", |_| Ok(CompactValue::unit()))
        .with("context$eligible_voters$path_of", move |_| {
            Ok(CompactValue::some(eligible_path.clone()))
        });
    let r_commit = compiled
        .runtime
        .rehearse(
            "vote$commit",
            &[CompactValue::Enum(0)], // PermissibleVotes.yes
            r_adv1.final_state,
            &mut voter_commit_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "vote$commit", &r_commit);

    // 5. Admin advances PublicState: commit -> reveal.
    let r_adv2 = compiled
        .runtime
        .rehearse(
            "advance",
            &[],
            r_commit.final_state,
            &mut admin_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "advance", &r_adv2);

    // 6. Voter reveals `yes` using `LedgerReader::find_merkle_path` on `committed_votes`!
    let mut cm_pre = Vec::with_capacity(64);
    cm_pre.extend_from_slice(&pad32("yes"));
    cm_pre.extend_from_slice(&voter_sk);
    let cm = crypto::persistent_hash(&cm_pre);
    let committed_path = compiled
        .runtime
        .ledger(&r_adv2.final_state)
        .find_merkle_path("committed_votes", &CompactValue::bytes(cm.to_vec()))
        .unwrap()
        .expect("commitment must be found in committed_votes MerkleTree");

    let mut voter_reveal_w = WitnessMap::new()
        .with("private$secret_key", move |_| {
            Ok(CompactValue::bytes(voter_sk.to_vec()))
        })
        .with("private$state", |_| Ok(CompactValue::Enum(1))) // PrivateState.committed
        .with("private$vote", |_| Ok(CompactValue::Enum(0))) // PermissibleVotes.yes
        .with("private$state$advance", |_| Ok(CompactValue::unit()))
        .with("context$committed_votes$path_of", move |_| {
            Ok(CompactValue::some(committed_path.clone()))
        });
    let r_reveal = compiled
        .runtime
        .rehearse(
            "vote$reveal",
            &[],
            r_adv2.final_state,
            &mut voter_reveal_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "vote$reveal", &r_reveal);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r_reveal.final_state)
            .counter("tally_yes")
            .unwrap(),
        1
    );
    assert_eq!(
        compiled
            .runtime
            .ledger(&r_reveal.final_state)
            .counter("tally_no")
            .unwrap(),
        0
    );
}

// ---------------------------------------------------------------------------
// 8. examples/functional_patterns.compact & examples/crypto_curves.compact
// ---------------------------------------------------------------------------

#[test]
fn showcase_functional_patterns_and_crypto_curves() {
    let fp = compile(include_str!(
        "../../../examples/functional_patterns.compact"
    ));
    let mut w = WitnessMap::new()
        .with("secret_val", |_| Ok(CompactValue::field(77)))
        .with("secret_rand", |_| Ok(CompactValue::bytes([0x33u8; 32])))
        .with("secret_tr", |_| Ok(CompactValue::field(99)));
    let s0 = fp
        .runtime
        .initial_state(&[], &mut w, [0u8; 32], [0u8; 32])
        .unwrap();
    let pt =
        CompactValue::struct_fields([("x", CompactValue::field(2)), ("y", CompactValue::field(3))]);
    let res = fp
        .runtime
        .rehearse(
            "transform_and_commit",
            &[
                pt,
                CompactValue::Vector(vec![CompactValue::field(10), CompactValue::field(20)]),
                CompactValue::Vector(vec![CompactValue::field(1), CompactValue::field(2)]),
                CompactValue::bytes(vec![1, 2, 3, 4]),
                CompactValue::Bool(true),
            ],
            s0,
            &mut w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&fp, "transform_and_commit", &res);
    assert_eq!(
        fp.runtime.ledger(&res.final_state).counter("ops").unwrap(),
        1
    );

    let cc = compile(include_str!("../../../examples/crypto_curves.compact"));
    let mut no_w = NoWitnesses;
    let cc_s0 = cc
        .runtime
        .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
        .unwrap();
    let r_ff = cc
        .runtime
        .rehearse(
            "foreign_field_and_hashes",
            &[
                CompactValue::CurveField(CurveFieldKind::Secp256k1Base, BigUint::from(100u32)),
                CompactValue::CurveField(CurveFieldKind::Secp256k1Base, BigUint::from(7u32)),
                CompactValue::bytes([0xeeu8; 32]),
            ],
            cc_s0,
            &mut no_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&cc, "foreign_field_and_hashes", &r_ff);
}

// ---------------------------------------------------------------------------
// 9. examples/token_vault.compact (block time, native ownPublicKey, kernel ops)
// ---------------------------------------------------------------------------

#[test]
fn showcase_token_vault_block_time_and_native_witnesses() {
    let compiled = compile(include_str!("../../../examples/token_vault.compact"));
    let mut no_w = NoWitnesses;
    let s0 = compiled
        .runtime
        .initial_state(
            &[CompactValue::uint(1_000)],
            &mut no_w,
            [0u8; 32],
            [0u8; 32],
        )
        .unwrap();

    // Too early (tblock=500 < deadline=1000) fails assertion.
    let err = compiled
        .runtime
        .rehearse(
            "check_time_window",
            &[CompactValue::uint(2_000)],
            s0.clone(),
            &mut no_w,
            &RehearsalOptions {
                block_time_secs: Some(500),
                ..Default::default()
            },
        )
        .unwrap_err();
    assert!(
        matches!(err, RuntimeError::AssertionFailed(ref m) if m == "too early"),
        "expected too early assertion, got {err:?}"
    );

    // Inside window (tblock=1500, deadline=1000, now_bound=2000) passes & satisfies ZKIR!
    let r_time = compiled
        .runtime
        .rehearse(
            "check_time_window",
            &[CompactValue::uint(2_000)],
            s0.clone(),
            &mut no_w,
            &RehearsalOptions {
                block_time_secs: Some(1_500),
                ..Default::default()
            },
        )
        .unwrap();
    assert_eq!(r_time.output, CompactValue::Bool(true));
    check_zkir(&compiled, "check_time_window", &r_time);

    // `mint_shielded_reward` exercises `ownPublicKey`, `evolveNonce`, `mintShieldedToken`, `checkpoint`.
    let r_mint = compiled
        .runtime
        .rehearse(
            "mint_shielded_reward",
            &[
                CompactValue::bytes(pad32("reward").to_vec()),
                CompactValue::uint(500),
                CompactValue::bytes([0x99u8; 32]),
            ],
            s0,
            &mut no_w,
            &RehearsalOptions {
                coin_public_key: [0x44u8; 32],
                ..Default::default()
            },
        )
        .unwrap();
    check_zkir(&compiled, "mint_shielded_reward", &r_mint);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r_mint.final_state)
            .counter("minted_batches")
            .unwrap(),
        1
    );
}

// ---------------------------------------------------------------------------
// 10. examples/zerocash.compact (HistoricMerkleTree, depth=32 path, Opaque)
// ---------------------------------------------------------------------------

#[test]
fn showcase_zerocash_mint_and_spend_historic_merkle_tree() {
    let compiled = compile(include_str!("../../../examples/zerocash.compact"));
    let mut no_w = NoWitnesses;
    let s0 = compiled
        .runtime
        .initial_state(&[], &mut no_w, [0u8; 32], [0u8; 32])
        .unwrap();

    let sk_bytes = [0x5au8; 32];
    let pk_bytes = crypto::persistent_hash(&sk_bytes);
    let coin1_nonce = [0x11u8; 32];
    let coin1_opening = [0x22u8; 32];
    let coin2_nonce = [0x33u8; 32];
    let coin2_opening = [0x44u8; 32];

    let make_coin = |nonce: [u8; 32], opening: [u8; 32]| {
        CompactValue::struct_fields([
            (
                "nonce",
                CompactValue::struct_fields([("bytes", CompactValue::bytes(nonce.to_vec()))]),
            ),
            (
                "opening",
                CompactValue::struct_fields([("bytes", CompactValue::bytes(opening.to_vec()))]),
            ),
        ])
    };
    let coin1 = make_coin(coin1_nonce, coin1_opening);
    let coin2 = make_coin(coin2_nonce, coin2_opening);

    // 1. Mint coin1 into `commitments: HistoricMerkleTree<32, commitment>`.
    let coin1_for_mint = coin1.clone();
    let mut mint_w = WitnessMap::new()
        .with("context$new_coin_info", move |_| Ok(coin1_for_mint.clone()))
        .with("private$zk_public_key", move |_| {
            Ok(CompactValue::struct_fields([(
                "bytes",
                CompactValue::bytes(pk_bytes.to_vec()),
            )]))
        })
        .with("private$add_coin", |_| Ok(CompactValue::unit()));
    let r_mint = compiled
        .runtime
        .rehearse(
            "zerocash_mint",
            &[],
            s0,
            &mut mint_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "zerocash_mint", &r_mint);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r_mint.final_state)
            .merkle_count("commitments")
            .unwrap(),
        1
    );

    // 2. Compute coin1's commitment and look up its depth-32 MerkleTreePath directly from state!
    let mut cm_pre = Vec::with_capacity(128);
    cm_pre.extend_from_slice(&pad32("lares:zerocash:commit"));
    cm_pre.extend_from_slice(&coin1_nonce);
    cm_pre.extend_from_slice(&coin1_opening);
    cm_pre.extend_from_slice(&pk_bytes);
    let cm_val = CompactValue::struct_fields([(
        "bytes",
        CompactValue::bytes(crypto::persistent_hash(&cm_pre).to_vec()),
    )]);
    let cm_path = compiled
        .runtime
        .ledger(&r_mint.final_state)
        .find_merkle_path("commitments", &cm_val)
        .unwrap()
        .expect("minted commitment must be in HistoricMerkleTree");

    // 3. Spend coin1 -> coin2!
    let dest_pk = CompactValue::struct_fields([
        (
            "zk",
            CompactValue::struct_fields([("bytes", CompactValue::bytes(pk_bytes.to_vec()))]),
        ),
        ("encryption", CompactValue::opaque_bytes(vec![1, 2, 3, 4])),
    ]);
    let mut spend_w = WitnessMap::new()
        .with("private$zk_secret_key", move |_| {
            Ok(CompactValue::struct_fields([(
                "bytes",
                CompactValue::bytes(sk_bytes.to_vec()),
            )]))
        })
        .with("context$path_of", move |_| Ok(cm_path.clone()))
        .with("context$new_coin_info", move |_| Ok(coin2.clone()))
        .with("context$encrypt", |_| {
            Ok(CompactValue::opaque_bytes(vec![0xde, 0xad, 0xbe, 0xef]))
        })
        .with("private$remove_coin", |_| Ok(CompactValue::unit()));
    let r_spend = compiled
        .runtime
        .rehearse(
            "spend",
            &[dest_pk, coin1],
            r_mint.final_state,
            &mut spend_w,
            &RehearsalOptions::default(),
        )
        .unwrap();
    check_zkir(&compiled, "spend", &r_spend);
    assert_eq!(
        compiled
            .runtime
            .ledger(&r_spend.final_state)
            .merkle_count("commitments")
            .unwrap(),
        2
    );
    assert_eq!(
        compiled
            .runtime
            .ledger(&r_spend.final_state)
            .map_or_set_len("nullifiers")
            .unwrap(),
        1
    );
}

// ---------------------------------------------------------------------------
// 11. Optimizer parity (-O O3 --ledger-opt) with real Halo2 proofs
// ---------------------------------------------------------------------------

#[test]
fn showcase_o3_ledger_opt_halo2_parity() {
    let opt = OptOptions {
        level: OptLevel::O3,
        ledger_opt: true,
    };
    let compiled = compile_with_opts(include_str!("../../../examples/tiny.compact"), opt);
    let (prover, verification, vks) = setup_test_prover(
        &[("tiny_opt", &compiled)],
        Some(&[("tiny_opt", "clear"), ("tiny_opt", "set")]),
    );

    let sk = [0x33u8; 32];
    let mut w = WitnessMap::new().with("private$secret_key", move |_| {
        Ok(CompactValue::bytes(sk.to_vec()))
    });
    let init_state = compiled
        .runtime
        .initial_state(&[CompactValue::field(123)], &mut w, [0u8; 32], [0u8; 32])
        .unwrap();
    let deploy_tx = build_deploy_tx(
        "undeployed",
        &serialize_state_value(&init_state).unwrap(),
        &[
            ("clear".to_owned(), vks["tiny_opt/clear"].clone()),
            ("set".to_owned(), vks["tiny_opt/set"].clone()),
        ],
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
    let addr = deploy_tx.contract_address;
    let opts = RehearsalOptions {
        contract_address: addr,
        ..Default::default()
    };

    let s0 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let r_clear = compiled
        .runtime
        .rehearse("clear", &[], s0, &mut w, &opts)
        .unwrap();
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "clear",
        vks["tiny_opt/clear"].clone(),
        "tiny_opt/clear",
        &r_clear,
    );

    let s1 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    let r_set = compiled
        .runtime
        .rehearse("set", &[CompactValue::field(456)], s1, &mut w, &opts)
        .unwrap();
    prove_and_apply_single(
        &ledger,
        &prover,
        &verification,
        addr,
        "set",
        vks["tiny_opt/set"].clone(),
        "tiny_opt/set",
        &r_set,
    );

    let s2 = deserialize_state_value(&ledger.contract_state_bytes(addr).unwrap().unwrap()).unwrap();
    assert_eq!(
        compiled.runtime.ledger(&s2).cell("value").unwrap(),
        CompactValue::field(456)
    );
}
