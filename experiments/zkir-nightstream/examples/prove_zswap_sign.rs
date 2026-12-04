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

//! Prove Midnight L1 `zswap/sign.zkir` (ZKIR v3.1) through the ONE fixed `zkir_vm_guest.wasm`
//! zkVM on Nightstream Nebula!
//!
//! First build the `no_std` guest once:
//!   (cd experiments/zkir-nightstream/guest && cargo build --release)
//! Then run:
//!   cargo run --release --manifest-path experiments/zkir-nightstream/Cargo.toml --example prove_zswap_sign
//!   cargo run --release --features metal --manifest-path experiments/zkir-nightstream/Cargo.toml --example prove_zswap_sign

use std::io::Cursor;

use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::repr::FieldRepr;
use midnight_zkir::IrSource;
use zkir_nightstream::{
    FLAG_INPUTS_PRIVATE, FLAG_WIDE_IO, NightstreamEngine, ZkirVm, check_trace_sat,
    encode_zkir_to_bytecode_with_flags, frs_to_wide_limbs, prove_and_verify,
};

fn main() {
    println!("1. Loading the ONE fixed universal ZKIR zkVM guest binary...");
    let vm = ZkirVm::load_default().expect("load zkir_vm_guest.wasm");
    println!(
        "   Loaded zkir_vm_guest.wasm ({} bytes)",
        vm.wasm_bytes.len()
    );

    println!("2. Loading Midnight L1 zswap/sign.zkir (ZKIR v3.1) -> canonical zkVM bytecode...");
    let json = include_bytes!("../circuits/zswap/sign.zkir");
    let ir = IrSource::load(Cursor::new(json.as_slice())).expect("load zswap/sign.zkir");
    let bytecode = encode_zkir_to_bytecode_with_flags(&ir, FLAG_INPUTS_PRIVATE | FLAG_WIDE_IO)
        .expect("encode zswap/sign.zkir");
    println!(
        "   Encoded {} ZKIR instructions into {} u32 words (private inputs + 256-bit wide I/O)",
        bytecode.num_instrs,
        bytecode.words.len()
    );

    // Private ZswapCoinSecretKey = [1, 2, ..., 32]; stays prover-only via non-absorbing ZK advice!
    let sk: [u8; 32] = core::array::from_fn(|i| (i + 1) as u8);
    let mut sk_frs: Vec<Fr> = Vec::new();
    sk.field_repr(&mut sk_frs);
    let sk_limbs = frs_to_wide_limbs(&sk_frs);

    println!("3. Validating & executing zswap/sign inside zkir_vm_guest.wasm (in-VM SHA-256)...");
    let traced = vm
        .execute_and_trace(&bytecode, &[], &sk_limbs)
        .expect("execute zswap/sign in zkir_vm_guest.wasm");
    println!(
        "   Impact transcript: {} field elements ({} u64 limbs) | Trace rows: {}",
        traced.impacts.len() / 4,
        traced.impacts.len(),
        traced.trace.len()
    );
    println!(
        "   Public commitment H(bytecode, impact_transcript): {:?}",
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
    println!("   VERIFIED! (tampered public transcript commitment also rejected)");
    println!("   Setup:  {:?}", summary.compile_and_setup);
    println!("   Prove:  {:?}", summary.prove_time);
    println!("   Verify: {:?}", summary.verify_time);
    println!(
        "   Proof:  {} bytes ({} Nebula step(s))",
        summary.proof_bytes, summary.steps
    );
}
