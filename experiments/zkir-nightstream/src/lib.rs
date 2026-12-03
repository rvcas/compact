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

pub use bytecode::{BytecodeError, ZkirBytecode, encode_zkir_to_bytecode};
pub use nightstream::Engine as NightstreamEngine;
pub use runtime::{
    ProofSummary, RuntimeError, TracedVmRun, ZkirVm, check_trace_sat, expected_vm_comm_chain,
    prove_and_verify,
};

#[cfg(test)]
mod tests {
    use compact_circuit::lower_to_circuits;
    use compact_codegen_zkir::generate_zkir;
    use compact_parser::parse;
    use compact_sema::check;
    use compact_span::{FileId, SourceFile};
    use midnight_zkir::IrSource;

    use crate::{
        NightstreamEngine, ZkirVm, bytecode, check_trace_sat, encode_zkir_to_bytecode,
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
    fn zkir_vm_rejects_invalid_zkir_bytecode_in_circuit() {
        let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");

        // Bad magic
        assert!(
            vm.execute_raw_words(&[0xDEAD_BEEF, 1, 0, 0, 1], &[], &[])
                .is_err()
        );

        // Unknown opcode (999)
        assert!(
            vm.execute_raw_words(&[bytecode::MAGIC, 1, 0, 0, 1, 999], &[], &[])
                .is_err()
        );

        // Reading uninitialized SSA register (reg 5 when num_inputs == 1)
        assert!(
            vm.execute_raw_words(
                &[
                    bytecode::MAGIC,
                    1,
                    1,
                    1,
                    2,
                    bytecode::OP_ADD,
                    bytecode::OPERAND_VAR,
                    5, // invalid: >= next_reg (1)
                    bytecode::OPERAND_IMM,
                    1,
                    0,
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

        // Missing OP_OUTPUT terminator (last instruction is OP_ADD)
        assert!(
            vm.execute_raw_words(
                &[
                    bytecode::MAGIC,
                    1,
                    1,
                    1,
                    1,
                    bytecode::OP_ADD,
                    bytecode::OPERAND_VAR,
                    0,
                    bytecode::OPERAND_IMM,
                    1,
                    0,
                    1,
                ],
                &[41],
                &[]
            )
            .is_err()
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
