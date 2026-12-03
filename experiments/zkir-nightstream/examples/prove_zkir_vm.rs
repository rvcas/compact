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

//! Prove a Compact circuit through the ONE fixed `zkir_vm_guest.wasm` zkVM on Nightstream!
//!
//! First build the `no_std` guest once:
//!   (cd experiments/zkir-nightstream/guest && cargo build --release)
//! Then run:
//!   cargo run --release --manifest-path experiments/zkir-nightstream/Cargo.toml --example prove_zkir_vm
//!   cargo run --release --features metal --manifest-path experiments/zkir-nightstream/Cargo.toml --example prove_zkir_vm

use compact_circuit::lower_to_circuits;
use compact_codegen_zkir::generate_zkir;
use compact_parser::parse;
use compact_sema::check;
use compact_span::{FileId, SourceFile};
use zkir_nightstream::{
    NightstreamEngine, ZkirVm, check_trace_sat, encode_zkir_to_bytecode, prove_and_verify,
};

fn main() {
    let src = r#"
        export circuit add_one(x: Uint<32>): Uint<32> {
            return (x + 1) as Uint<32>;
        }
    "#;

    println!("1. Loading the ONE fixed universal ZKIR zkVM guest binary...");
    let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");
    println!(
        "   Loaded zkir_vm_guest.wasm ({} bytes)",
        vm.wasm_bytes.len()
    );

    println!("2. Compiling Compact -> ZKIR -> canonical zkVM bytecode...");
    let file = SourceFile::new(FileId(0), "add_one.compact", None, src);
    let parsed = parse(&file);
    assert!(!parsed.diagnostics.has_errors(), "{:?}", parsed.diagnostics);
    let checked = check(&file, &parsed.ast);
    assert!(
        !checked.diagnostics.has_errors(),
        "{:?}",
        checked.diagnostics
    );
    let lowered = lower_to_circuits(&checked.program);
    let circuit = lowered
        .circuits
        .iter()
        .chain(&lowered.pure_circuits)
        .find(|c| c.name == "add_one")
        .expect("add_one circuit");
    let zkir = generate_zkir(circuit).expect("ZKIR generation");
    let bytecode = encode_zkir_to_bytecode(&zkir.ir).expect("encode ZKIR bytecode");
    println!(
        "   Encoded {} ZKIR instructions into {} u32 words",
        bytecode.num_instrs,
        bytecode.words.len()
    );

    println!("3. Validating & executing add_one(41) inside zkir_vm_guest.wasm...");
    let traced = vm
        .execute_and_trace(&bytecode, &[41], &[])
        .expect("execute in zkir_vm_guest.wasm");
    println!(
        "   Outputs: {:?} | Trace rows: {} | Public commitment H(bytecode, in, out): {:?}",
        traced.outputs,
        traced.trace.len(),
        traced.last.comm_chain
    );

    println!("4. Running fast neo-wasm memory & relation SAT check...");
    let size = check_trace_sat(&traced).expect("neo-wasm SAT check");
    println!("   SAT check PASSED! Fits Nightstream profile: {size:?}");

    #[cfg(feature = "metal")]
    let engine = NightstreamEngine::Metal;
    #[cfg(not(feature = "metal"))]
    let engine = NightstreamEngine::Optimized;

    println!("5. Proving & verifying through Nightstream Nebula ({engine:?})...");
    let summary = prove_and_verify(&traced, engine).expect("Nightstream prove & verify");
    println!("   VERIFIED! (tampered output commitment also rejected)");
    println!("   Setup:  {:?}", summary.compile_and_setup);
    println!("   Prove:  {:?}", summary.prove_time);
    println!("   Verify: {:?}", summary.verify_time);
    println!(
        "   Proof:  {} bytes ({} Nebula step(s))",
        summary.proof_bytes, summary.steps
    );
}
