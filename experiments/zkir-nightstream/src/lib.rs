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

//! Experimental PoC: validate and execute Midnight ZKIR (`IrSource`) inside a single fixed
//! `no_std` WebAssembly zkVM (`zkir_vm_guest.wasm`) and prove execution traces through
//! Nightstream (`neo-wasm` + `nightstream::nebula`).

pub mod bytecode;
pub mod runtime;

pub use bytecode::{
    BytecodeError, FLAG_INPUTS_PRIVATE, FLAG_WIDE_IO, ZkirBytecode, encode_zkir_to_bytecode,
    encode_zkir_to_bytecode_with_flags, fr_to_u64_limbs, frs_to_wide_limbs,
};
pub use nightstream::Engine as NightstreamEngine;
pub use runtime::{
    NebulaProfile, ProofSummary, RuntimeError, TracedVmRun, ZkirVm, check_trace_sat,
    expected_vm_comm_chain, prove_and_verify,
};

#[cfg(test)]
mod tests {
    use std::borrow::Cow;
    use std::io::Cursor;

    use compact_circuit::lower_to_circuits;
    use compact_codegen_zkir::generate_zkir;
    use compact_parser::parse;
    use compact_sema::check;
    use compact_span::{FileId, SourceFile};
    use midnight_transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};
    use midnight_transient_crypto::hash::hash_to_curve;
    use midnight_transient_crypto::proofs::{KeyLocation, ProofPreimage, Zkir};
    use midnight_transient_crypto::repr::FieldRepr;
    use midnight_zkir::IrSource;

    use crate::{
        FLAG_INPUTS_PRIVATE, FLAG_WIDE_IO, NightstreamEngine, ZkirVm, bytecode, check_trace_sat,
        encode_zkir_to_bytecode, encode_zkir_to_bytecode_with_flags, frs_to_wide_limbs,
        prove_and_verify,
    };

    fn compact_to_zkir(src: &str, circuit_name: &str) -> IrSource {
        let file = SourceFile::new(FileId(0), "poc.compact", None, src);
        let parsed = parse(&file);
        assert!(
            !parsed.diagnostics.has_errors(),
            "parse errors: {:?}",
            parsed.diagnostics
        );
        let checked = check(&file, &parsed.ast);
        assert!(
            !checked.diagnostics.has_errors(),
            "sema errors: {:?}",
            checked.diagnostics
        );
        let lowered = lower_to_circuits(&checked.program);
        let circuit = lowered
            .circuits
            .iter()
            .chain(&lowered.extra_impure_circuits)
            .chain(&lowered.pure_circuits)
            .find(|c| c.name == circuit_name)
            .unwrap_or_else(|| panic!("circuit `{circuit_name}` not found"));
        generate_zkir(circuit).expect("ZKIR codegen").ir
    }

    fn zswap_sign_test_vector() -> (Vec<Fr>, Vec<Fr>) {
        // Secret key = [1, 2, ..., 32]; expected pk = SHA-256("midnight:zswap-pk[v1]" || sk).
        let sk: [u8; 32] = core::array::from_fn(|i| (i + 1) as u8);
        let pk: [u8; 32] = [
            0x8a, 0x04, 0x64, 0x80, 0x19, 0xac, 0x12, 0x8c, 0x8c, 0xf0, 0x30, 0x58, 0xfa, 0x19,
            0x15, 0xa7, 0xf5, 0x13, 0xdb, 0x76, 0x0b, 0x59, 0x83, 0x76, 0xba, 0x72, 0x9c, 0x09,
            0xaa, 0x54, 0x8d, 0x16,
        ];

        let mut sk_frs = Vec::new();
        sk.field_repr(&mut sk_frs);
        let mut pk_frs = Vec::new();
        pk.field_repr(&mut pk_frs);

        let public_transcript = vec![
            Fr::from(0x10u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x04u64),
            Fr::from(0x11u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x20u64),
            pk_frs[0],
            pk_frs[1],
            Fr::from(0x91u64),
        ];
        (sk_frs, public_transcript)
    }

    #[test]
    fn zkir_vm_executes_and_validates_compact_circuits_through_one_fixed_wasm() {
        let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");

        // 1. Same fixed `zkir_vm_guest.wasm` runs `add_one(41) -> [42]` and passes neo-wasm SAT.
        let add_ir = compact_to_zkir(
            r#"
                export circuit add_one(x: Uint<32>): Uint<32> {
                    return (x + 1) as Uint<32>;
                }
            "#,
            "add_one",
        );
        let add_bc = encode_zkir_to_bytecode(&add_ir).expect("encode add_one");
        let traced = vm
            .execute_and_trace(&add_bc, &[41], &[])
            .expect("zkir_vm runs add_one");
        assert_eq!(traced.outputs, vec![42]);
        let size = check_trace_sat(&traced).expect("neo-wasm SAT for zkir_vm add_one");
        eprintln!(
            "zkir_vm add_one(41) = {:?} | guest_wasm={} bytes | bytecode={} words | trace_rows={} | profile={:?}",
            traced.outputs,
            vm.wasm_bytes.len(),
            add_bc.words.len(),
            traced.trace.len(),
            size
        );

        // 2. Same fixed `zkir_vm_guest.wasm` runs a completely different circuit with a
        //    private witness (`PrivateInput`), keeping the secret out of `CommChainState`!
        let wit_ir = compact_to_zkir(
            r#"
                witness secret(): Uint<32>;
                export circuit prove_preimage(target: Uint<32>): Uint<32> {
                    const s = secret();
                    assert((s + 1) == target, "wrong secret");
                    return target;
                }
            "#,
            "prove_preimage",
        );
        let wit_bc = encode_zkir_to_bytecode(&wit_ir).expect("encode prove_preimage");
        let wit_run = vm
            .execute_and_trace(&wit_bc, &[42], &[41])
            .expect("zkir_vm runs prove_preimage with private witness");
        assert_eq!(wit_run.outputs, vec![42]);
        check_trace_sat(&wit_run).expect("neo-wasm SAT for zkir_vm prove_preimage");

        // Wrong private witness must trap inside the VM!
        assert!(
            vm.execute_and_trace(&wit_bc, &[42], &[99]).is_err(),
            "wrong private witness must trap"
        );
    }

    #[test]
    fn zkir_vm_executes_zswap_sign_v3_and_passes_neo_wasm_sat() {
        let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");
        let json = include_bytes!("../circuits/zswap/sign.zkir");
        let ir = IrSource::load(Cursor::new(json.as_slice())).expect("load zswap/sign.zkir");

        let bc = encode_zkir_to_bytecode_with_flags(&ir, FLAG_INPUTS_PRIVATE | FLAG_WIDE_IO)
            .expect("encode zswap/sign.zkir");
        let (sk_frs, expected_transcript_frs) = zswap_sign_test_vector();
        let sk_limbs = frs_to_wide_limbs(&sk_frs);
        let expected_impacts = frs_to_wide_limbs(&expected_transcript_frs);

        // `secretKey` is passed strictly as non-absorbing `private_inputs` (`public_inputs = &[]`).
        let traced = vm
            .execute_and_trace(&bc, &[], &sk_limbs)
            .expect("zkir_vm executes zswap/sign.zkir");
        assert!(traced.outputs.is_empty());
        assert_eq!(
            traced.impacts, expected_impacts,
            "Impact transcript emitted by zkir_vm_guest.wasm must match SHA-256('midnight:zswap-pk[v1]' || sk)"
        );

        let size = check_trace_sat(&traced).expect("neo-wasm SAT for zswap/sign.zkir");
        eprintln!(
            "zkir_vm zswap/sign | guest_wasm={} bytes | bytecode={} words | impact_limbs={} | trace_rows={} | profile={:?}",
            vm.wasm_bytes.len(),
            bc.words.len(),
            traced.impacts.len(),
            traced.trace.len(),
            size
        );

        // Out-of-range secretKey high limb (violates `constrain_bits 8`) must trap in-circuit!
        let mut bad_sk_limbs = sk_limbs;
        bad_sk_limbs[0] = 0x100; // > 8 bits
        assert!(
            vm.execute_and_trace(&bc, &[], &bad_sk_limbs).is_err(),
            "secretKey violating constrain_bits(8) must trap"
        );
    }

    #[test]
    fn zkir_vm_rejects_invalid_zkir_bytecode_in_circuit() {
        let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");

        // Bad magic
        assert!(
            vm.execute_raw_words(&[0xDEAD_BEEF, bytecode::VERSION, 0, 0, 0, 0, 1], &[], &[])
                .is_err()
        );

        // Unknown header flags
        assert!(
            vm.execute_raw_words(
                &[bytecode::MAGIC, bytecode::VERSION, 0x80, 0, 0, 0, 1],
                &[],
                &[]
            )
            .is_err()
        );

        // Unknown opcode (999)
        assert!(
            vm.execute_raw_words(
                &[bytecode::MAGIC, bytecode::VERSION, 0, 0, 0, 0, 1, 999],
                &[],
                &[]
            )
            .is_err()
        );

        // Reading uninitialized SSA register (reg 5 when num_inputs == 1)
        assert!(
            vm.execute_raw_words(
                &[
                    bytecode::MAGIC,
                    bytecode::VERSION,
                    0,
                    1,
                    0,
                    1,
                    2,
                    bytecode::OP_ADD,
                    bytecode::OPERAND_VAR,
                    5, // invalid: >= next_reg (1)
                    bytecode::OPERAND_IMM,
                    1,
                    1,
                    bytecode::OP_OUTPUT,
                    1,
                    bytecode::OPERAND_VAR,
                    1,
                ],
                &[41],
                &[]
            )
            .is_err()
        );

        // Missing OP_OUTPUT terminator when num_outputs == 1
        assert!(
            vm.execute_raw_words(
                &[
                    bytecode::MAGIC,
                    bytecode::VERSION,
                    0,
                    1,
                    0,
                    1,
                    1,
                    bytecode::OP_ADD,
                    bytecode::OPERAND_VAR,
                    0,
                    bytecode::OPERAND_IMM,
                    1,
                    1,
                ],
                &[41],
                &[]
            )
            .is_err()
        );
    }

    #[test]
    fn inlined_zswap_sign_v3_loads_and_checks_in_midnight_zkir() {
        let json = include_bytes!("../circuits/zswap/sign.zkir");
        let ir = IrSource::load(Cursor::new(json.as_slice()))
            .expect("circuits/zswap/sign.zkir must parse as valid ZKIR v3");
        assert!(!ir.do_communications_commitment);
        assert_eq!(ir.instructions.len(), 7);

        let (inputs, public_transcript_inputs) = zswap_sign_test_vector();
        let preimage = ProofPreimage {
            inputs,
            private_transcript: Vec::new(),
            public_transcript_inputs,
            public_transcript_outputs: Vec::new(),
            binding_input: Fr::from(0u64),
            communications_commitment: None,
            key_location: KeyLocation(Cow::Borrowed("midnight/zswap/sign")),
        };

        let pi_skips = ir
            .check(&preimage)
            .expect("valid zswap/sign preimage must pass upstream midnight-zkir check");
        assert_eq!(pi_skips, vec![None, None, None]);

        // Tampered public key in transcript must fail!
        let mut bad_preimage = preimage;
        bad_preimage.public_transcript_inputs[9] = Fr::from(0u64);
        assert!(
            ir.check(&bad_preimage).is_err(),
            "wrong public key in transcript must fail midnight-zkir check"
        );
    }

    fn zswap_output_test_vector() -> (Vec<Fr>, Vec<Fr>, Vec<Fr>) {
        let pk_left = [0x11u8; 32];
        let pk_right = [0x00u8; 32];
        let nonce = [0x22u8; 32];
        let color = [0x33u8; 32];
        let value: u128 = 1000;
        let rc_u64: u64 = 42;
        let segment: u16 = 0;

        let coin_com: [u8; 32] = [
            0x8d, 0xad, 0xb0, 0xfe, 0x59, 0xbc, 0xdb, 0x77, 0x42, 0x4d, 0xad, 0x9b, 0x18, 0x61,
            0x76, 0x4d, 0xc6, 0x4d, 0xdd, 0xee, 0xa8, 0x66, 0x6b, 0xb0, 0xca, 0x97, 0x95, 0x3c,
            0xc8, 0x64, 0x98, 0x33,
        ];

        let mut inputs = vec![Fr::from(1u64)]; // pk.is_left = true
        pk_left.field_repr(&mut inputs);
        pk_right.field_repr(&mut inputs);
        nonce.field_repr(&mut inputs);
        color.field_repr(&mut inputs);
        inputs.push(Fr::from(value));
        inputs.push(Fr::from(rc_u64));
        assert_eq!(inputs.len(), 11);

        let mut coin_com_frs = Vec::new();
        coin_com.field_repr(&mut coin_com_frs);

        let color_base = hash_to_curve(&(color, segment));
        let value_com = EmbeddedGroupAffine::generator() * EmbeddedFr::from(rc_u64)
            + color_base * EmbeddedFr::from(value);
        let vx = value_com.x().expect("affine x");
        let vy = value_com.y().expect("affine y");

        let neg_two = -Fr::from(2u64);
        // Matches the 26 Impact instructions in `circuits/zswap/output.zkir` (when pk.is_left == true,
        // the 3 contractAddr impacts are guarded off by `!pk.is_left == 0`).
        let public_transcript_inputs = vec![
            // merkleTree.insertHash(coinCom)
            Fr::from(0x70u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x00u64),
            Fr::from(0x70u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x00u64),
            Fr::from(0x32u64),
            Fr::from(0x50u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x11u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x20u64),
            coin_com_frs[0],
            coin_com_frs[1],
            Fr::from(0x91u64),
            Fr::from(0xa1u64),
            Fr::from(0x70u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x0eu64),
            Fr::from(0x01u64),
            Fr::from(0xa1u64),
            Fr::from(0x70u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x02u64),
            Fr::from(0x32u64),
            Fr::from(0x50u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x00u64),
            Fr::from(0x0au64),
            Fr::from(0x11u64),
            Fr::from(0x00u64),
            Fr::from(0x91u64),
            Fr::from(0xa2u64),
            // segment read
            Fr::from(0x30u64),
            Fr::from(0x50u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x05u64),
            Fr::from(0x0cu64),
            Fr::from(0x01u64),
            Fr::from(0x02u64),
            Fr::from(u64::from(segment)),
            // valueCom write
            Fr::from(0x10u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x01u64),
            Fr::from(0x02u64),
            Fr::from(0x11u64),
            Fr::from(0x01u64),
            Fr::from(0x02u64),
            neg_two,
            neg_two,
            vx,
            vy,
            Fr::from(0x91u64),
        ];
        let public_transcript_outputs = vec![Fr::from(u64::from(segment))];
        (inputs, public_transcript_inputs, public_transcript_outputs)
    }

    #[test]
    fn inlined_zswap_output_v3_loads_and_checks_in_midnight_zkir() {
        let json = include_bytes!("../circuits/zswap/output.zkir");
        let ir = IrSource::load(Cursor::new(json.as_slice()))
            .expect("circuits/zswap/output.zkir must parse as valid ZKIR v3");
        assert!(!ir.do_communications_commitment);

        let (inputs, public_transcript_inputs, public_transcript_outputs) =
            zswap_output_test_vector();
        let preimage = ProofPreimage {
            inputs,
            private_transcript: Vec::new(),
            public_transcript_inputs,
            public_transcript_outputs,
            binding_input: Fr::from(0u64),
            communications_commitment: None,
            key_location: KeyLocation(Cow::Borrowed("midnight/zswap/output")),
        };

        let pi_skips = ir
            .check(&preimage)
            .expect("valid zswap/output preimage must pass upstream midnight-zkir check");
        // The 3 contractAddr impact instructions (indices 17..=19) are skipped because pk.is_left == 1.
        assert_eq!(pi_skips.iter().filter(|s| s.is_some()).count(), 3);

        // Tampered value commitment x-coordinate must fail!
        let mut bad = preimage;
        let vx_idx = bad.public_transcript_inputs.len() - 3;
        bad.public_transcript_inputs[vx_idx] = Fr::from(0u64);
        assert!(
            ir.check(&bad).is_err(),
            "tampered value commitment must fail midnight-zkir check"
        );
    }

    #[test]
    fn zkir_vm_executes_zswap_output_v3_and_passes_neo_wasm_sat() {
        let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");
        let json = include_bytes!("../circuits/zswap/output.zkir");
        let ir = IrSource::load(Cursor::new(json.as_slice())).expect("load zswap/output.zkir");

        let bc = encode_zkir_to_bytecode_with_flags(&ir, FLAG_INPUTS_PRIVATE | FLAG_WIDE_IO)
            .expect("encode zswap/output.zkir");
        assert_eq!(bc.num_inputs, 11);
        assert_eq!(bc.num_pub_outs, 1);

        let (inputs, public_transcript_inputs, public_transcript_outputs) =
            zswap_output_test_vector();
        let private_limbs = frs_to_wide_limbs(&inputs);
        let public_limbs = frs_to_wide_limbs(&public_transcript_outputs);

        // In-circuit, the 3 guarded-off contractAddr impact instructions (12 Fr elements total
        // at offset 42) emit zeroed slots so the impact stream has fixed length 76 Fr = 304 limbs.
        let mut expected_transcript = Vec::with_capacity(public_transcript_inputs.len() + 12);
        expected_transcript.extend_from_slice(&public_transcript_inputs[..42]);
        expected_transcript.extend(core::iter::repeat_n(Fr::from(0u64), 12));
        expected_transcript.extend_from_slice(&public_transcript_inputs[42..]);
        let expected_impacts = frs_to_wide_limbs(&expected_transcript);

        let traced = vm
            .execute_and_trace(&bc, &public_limbs, &private_limbs)
            .expect("zkir_vm executes zswap/output.zkir");
        assert!(traced.outputs.is_empty());
        assert_eq!(
            traced.impacts, expected_impacts,
            "Impact transcript (coinCom + Jubjub Pedersen valueCom) emitted by zkir_vm_guest.wasm must match Midnight L1 bit-for-bit!"
        );

        let profile = check_trace_sat(&traced).expect("neo-wasm SAT for zswap/output.zkir");
        eprintln!(
            "zkir_vm zswap/output | guest_wasm={} bytes | bytecode={} words | impact_frs={} ({} limbs) | trace_rows={} | profile={:?}",
            vm.wasm_bytes.len(),
            bc.words.len(),
            traced.impacts.len() / 4,
            traced.impacts.len(),
            traced.trace.len(),
            profile
        );

        // Invalid boolean `pk.is_left = 2` must trap on `constrain_to_boolean`!
        let mut bad_pk = private_limbs.clone();
        bad_pk[0] = 2;
        assert!(
            vm.execute_and_trace(&bc, &public_limbs, &bad_pk).is_err(),
            "non-boolean pk.is_left must trap"
        );

        // `coin.value >= 2^128` must trap on `constrain_bits(128)`!
        let mut bad_val = private_limbs;
        bad_val[9 * 4 + 2] = 1; // bit 128 set on %coin.9
        assert!(
            vm.execute_and_trace(&bc, &public_limbs, &bad_val).is_err(),
            "coin.value >= 2^128 must trap"
        );
    }

    #[test]
    #[ignore = "Full Nightstream Nebula cryptographic proof; run explicitly with -- --ignored --nocapture"]
    fn zkir_vm_full_nightstream_proof_verifies() {
        let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");
        let ir = compact_to_zkir(
            r#"
                export circuit add_one(x: Uint<32>): Uint<32> {
                    return (x + 1) as Uint<32>;
                }
            "#,
            "add_one",
        );
        let bc = encode_zkir_to_bytecode(&ir).expect("encode add_one");
        let traced = vm
            .execute_and_trace(&bc, &[41], &[])
            .expect("trace in zkir_vm_guest.wasm");
        assert_eq!(traced.outputs, vec![42]);

        #[cfg(feature = "metal")]
        let engine = NightstreamEngine::Metal;
        #[cfg(not(feature = "metal"))]
        let engine = NightstreamEngine::Optimized;

        let summary = prove_and_verify(&traced, engine).expect("Nightstream proof must verify");
        eprintln!("Nightstream zkir_vm proof VERIFIED: {summary:#?}");
    }
}
