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

//! Host runtime, `neo-wasm` SAT checking, and `nightstream::nebula` proving & verification
//! for the universal `zkir-vm-guest` WebAssembly zkVM.
//!
//! Runs the ONE fixed `zkir_vm_guest.wasm` binary in Wasmtime with single-step tracing,
//! binds its 4 host imports (`read_program_word`, `read_public_input`, `read_private_input`,
//! `write_output`) via `HostEventBindingsBuilder`, verifies the public commitment chain
//! `H(bytecode, public_inputs, public_outputs)`, and feeds traces into Nightstream Nebula.

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use neo_math::F;
use neo_wasm::comm_chain::{CommChainState, fold_event_blocks};
use neo_wasm::host_event_bindings::{
    EventSequenceBuilder, HostEventBindings, HostEventBindingsBuilder,
};
use neo_wasm::memory_semantics::{
    WasmMemoryPreload, preload_from_program_artifacts, preload_host_event_tables,
    sanity_check_memory_rows,
};
use neo_wasm::nebula::WasmSize;
use neo_wasm::relation_layout::build_wasm_relation_layout;
use neo_wasm::witness_builder::build_witness_vector;
use neo_wasm::{
    WasmProgramArtifacts, WasmStepState, WasmTraceSink, WasmVmStep, WasmtimeTraceHandler,
    WasmtimeTraceRegistry, host_event_top_level_initial_state,
};
use nightstream::nebula::{Circuit, VerifyError};
use p3_field::PrimeCharacteristicRing;
use thiserror::Error;
use wasmparser::{ExternalKind, Parser, Payload, TypeRef};
use wasmtime::{Caller, Config, Engine, Linker, Module, Store};

use crate::bytecode::ZkirBytecode;

/// Security target matching Starstream's Nightstream Wasm profiles.
pub const SECURITY_BITS: u32 = 109;

/// Absorbing event discriminant for each `u32` ZKIR bytecode word streamed into `zkir_vm_guest.wasm`.
pub const TAG_PROGRAM_WORD: u32 = 1;
/// Absorbing event discriminant for each `u64` public input streamed into `zkir_vm_guest.wasm`.
pub const TAG_PUBLIC_INPUT: u32 = 2;
/// Absorbing event discriminant for each `u64` public output emitted by `zkir_vm_guest.wasm`.
pub const TAG_OUTPUT: u32 = 3;

/// Default path to the compiled `no_std` ZKIR zkVM guest `.wasm` binary.
pub const DEFAULT_GUEST_WASM_PATH: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/guest/target/wasm32-unknown-unknown/release/zkir_vm_guest.wasm"
);

type ImportFrefMap = BTreeMap<(String, String), u32>;

#[derive(Debug, Error)]
pub enum RuntimeError {
    #[error("wasmtime execution error: {0}")]
    Wasmtime(String),

    #[error("neo-wasm trace/artifact error: {0}")]
    NeoWasm(String),

    #[error("nightstream proving/verification error: {0}")]
    Nightstream(String),

    #[error("execution trapped or did not terminate cleanly")]
    DidNotTerminate,

    #[error("public I/O commitment chain mismatch (expected {expected:?}, got {actual:?})")]
    CommitmentMismatch {
        expected: [u64; 4],
        actual: [u64; 4],
    },
}

/// Loaded universal ZKIR zkVM binary + validated Nightstream `HostEventBindings`.
#[derive(Clone)]
pub struct ZkirVm {
    pub wasm_bytes: Vec<u8>,
    pub artifacts: WasmProgramArtifacts,
    pub bindings: HostEventBindings,
    pub export_fref: u32,
}

/// Complete traced execution of a ZKIR bytecode program inside `zkir_vm_guest.wasm`,
/// ready for `neo-wasm` SAT checking or Nightstream Nebula proving.
pub struct TracedVmRun {
    pub public_inputs: Vec<u64>,
    pub outputs: Vec<u64>,
    pub artifacts: WasmProgramArtifacts,
    pub preload: WasmMemoryPreload,
    pub initial: WasmStepState,
    pub last: WasmStepState,
    pub trace: Vec<WasmVmStep>,
}

/// Summary & timings returned by a full cryptographic Nightstream proof + verification run.
#[derive(Debug, Clone)]
pub struct ProofSummary {
    pub size: WasmSize,
    pub trace_rows: usize,
    pub steps: u64,
    pub proof_bytes: usize,
    pub compile_and_setup: Duration,
    pub prove_time: Duration,
    pub verify_time: Duration,
    pub outputs: Vec<u64>,
    pub comm_chain: [u64; 4],
}

struct VmHostState {
    registry: WasmtimeTraceRegistry,
    bytecode: Vec<u32>,
    bytecode_pos: usize,
    public_inputs: Vec<u64>,
    public_pos: usize,
    private_inputs: Vec<u64>,
    private_pos: usize,
    outputs: Vec<u64>,
}

impl WasmTraceSink for VmHostState {
    fn wasm_trace_registry(&self) -> &WasmtimeTraceRegistry {
        &self.registry
    }
    fn wasm_trace_registry_mut(&mut self) -> &mut WasmtimeTraceRegistry {
        &mut self.registry
    }
}

/// Inspect the `.wasm` ImportSection and ExportSection to map `(module, name) -> neo-wasm fref`
/// (`func_idx + 1`) and find the exact `fref` of the exported `"run"` entry function.
fn parse_module_frefs(wasm_bytes: &[u8]) -> Result<(ImportFrefMap, u32), RuntimeError> {
    let mut imports = BTreeMap::new();
    let mut func_import_idx: u32 = 0;
    let mut run_export_fref: Option<u32> = None;
    for payload in Parser::new(0).parse_all(wasm_bytes) {
        let payload = payload.map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
        match payload {
            Payload::ImportSection(reader) => {
                for import in reader {
                    let import = import.map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
                    if matches!(import.ty, TypeRef::Func(_)) {
                        let fref = func_import_idx + 1;
                        imports.insert((import.module.to_string(), import.name.to_string()), fref);
                        func_import_idx += 1;
                    }
                }
            }
            Payload::ExportSection(reader) => {
                for export in reader {
                    let export = export.map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
                    if export.name == "run" && matches!(export.kind, ExternalKind::Func) {
                        run_export_fref = Some(export.index + 1);
                    }
                }
            }
            _ => {}
        }
    }
    let export_fref = run_export_fref
        .ok_or_else(|| RuntimeError::NeoWasm("zkir_vm_guest.wasm missing `run` export".into()))?;
    Ok((imports, export_fref))
}

impl ZkirVm {
    /// Load and validate the fixed `zkir_vm_guest.wasm` binary from bytes.
    pub fn from_wasm_bytes(wasm_bytes: Vec<u8>) -> Result<Self, RuntimeError> {
        let mut artifacts = neo_wasm::extract_wasm_program_artifacts(&wasm_bytes)
            .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        let (import_frefs, export_fref) = parse_module_frefs(&wasm_bytes)?;

        let mut builder = HostEventBindingsBuilder::new(&artifacts.tables);

        for ((module, name), fref) in &import_frefs {
            if module != "zkir" {
                return Err(RuntimeError::NeoWasm(format!(
                    "unexpected import `{module}::{name}` in zkir_vm_guest.wasm"
                )));
            }
            let events = match name.as_str() {
                "read_program_word" => EventSequenceBuilder::op(TAG_PROGRAM_WORD)
                    .result()
                    .and_then(|b| b.finish())
                    .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?,
                "read_public_input" => EventSequenceBuilder::op(TAG_PUBLIC_INPUT)
                    .result()
                    .and_then(|b| b.finish())
                    .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?,
                // Non-absorbing advice: pushes witness onto WASM stack without leaking it into CommChainState!
                "read_private_input" => EventSequenceBuilder::advice()
                    .result()
                    .and_then(|b| b.finish())
                    .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?,
                "write_output" => EventSequenceBuilder::op(TAG_OUTPUT)
                    .arg_i64(0)
                    .and_then(|b| b.finish())
                    .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?,
                other => {
                    return Err(RuntimeError::NeoWasm(format!(
                        "unknown zkir host import `{other}`"
                    )));
                }
            };
            builder
                .import(*fref, events)
                .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
        }

        // Export `run()` has no direct params/results; all I/O is committed via the host imports.
        builder
            .export(export_fref, vec![], vec![])
            .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        let bindings = builder
            .finish()
            .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        artifacts.host_event_bindings = bindings.clone();

        Ok(Self {
            wasm_bytes,
            artifacts,
            bindings,
            export_fref,
        })
    }

    /// Load the compiled `zkir_vm_guest.wasm` from the default guest build directory.
    pub fn load_default() -> Result<Self, RuntimeError> {
        let bytes = std::fs::read(DEFAULT_GUEST_WASM_PATH).map_err(|e| {
            RuntimeError::NeoWasm(format!(
                "failed to read {DEFAULT_GUEST_WASM_PATH} (build guest first with `cd experiments/zkir-nightstream/guest && cargo build --release`): {e}"
            ))
        })?;
        Self::from_wasm_bytes(bytes)
    }

    /// Execute `bytecode` inside the universal `zkir_vm_guest.wasm` with Wasmtime single-step
    /// tracing, returning the captured outputs + Nightstream-ready trace.
    ///
    /// Also checks that `last.comm_chain` matches the verifier's independent commitment over
    /// `(bytecode, public_inputs, outputs)` (proving `private_inputs` are never absorbed!).
    pub fn execute_and_trace(
        &self,
        bytecode: &ZkirBytecode,
        public_inputs: &[u64],
        private_inputs: &[u64],
    ) -> Result<TracedVmRun, RuntimeError> {
        self.execute_raw_words(&bytecode.words, public_inputs, private_inputs)
    }

    /// Execute raw `u32` bytecode words (useful for negative tests with malformed ZKIR bytecode).
    pub fn execute_raw_words(
        &self,
        bytecode_words: &[u32],
        public_inputs: &[u64],
        private_inputs: &[u64],
    ) -> Result<TracedVmRun, RuntimeError> {
        let mut config = Config::new();
        config.guest_debug(true);
        config.wasm_reference_types(true);
        config.wasm_function_references(true);
        config.wasm_tail_call(true);

        let engine = Engine::new(&config).map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;
        let mut host_state = VmHostState {
            registry: WasmtimeTraceRegistry::default(),
            bytecode: bytecode_words.to_vec(),
            bytecode_pos: 0,
            public_inputs: public_inputs.to_vec(),
            public_pos: 0,
            private_inputs: private_inputs.to_vec(),
            private_pos: 0,
            outputs: Vec::new(),
        };
        host_state
            .registry
            .register_module(&self.wasm_bytes, self.bindings.clone())
            .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        let mut store = Store::new(&engine, host_state);
        store.set_debug_handler(WasmtimeTraceHandler::<VmHostState>::new());
        store
            .edit_breakpoints()
            .ok_or_else(|| RuntimeError::Wasmtime("guest_debug is not enabled".into()))?
            .single_step(true)
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        let mut linker = Linker::<VmHostState>::new(&engine);
        linker
            .func_wrap(
                "zkir",
                "read_program_word",
                |mut caller: Caller<'_, VmHostState>| -> wasmtime::Result<u32> {
                    let s = caller.data_mut();
                    let w = *s.bytecode.get(s.bytecode_pos).ok_or_else(|| {
                        wasmtime::format_err!("unexpected EOF reading ZKIR bytecode")
                    })?;
                    s.bytecode_pos += 1;
                    Ok(w)
                },
            )
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        linker
            .func_wrap(
                "zkir",
                "read_public_input",
                |mut caller: Caller<'_, VmHostState>| -> wasmtime::Result<i64> {
                    let s = caller.data_mut();
                    let v = *s
                        .public_inputs
                        .get(s.public_pos)
                        .ok_or_else(|| wasmtime::format_err!("missing public input"))?;
                    s.public_pos += 1;
                    Ok(v as i64)
                },
            )
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        linker
            .func_wrap(
                "zkir",
                "read_private_input",
                |mut caller: Caller<'_, VmHostState>| -> wasmtime::Result<i64> {
                    let s = caller.data_mut();
                    let v = *s
                        .private_inputs
                        .get(s.private_pos)
                        .ok_or_else(|| wasmtime::format_err!("missing private input witness"))?;
                    s.private_pos += 1;
                    Ok(v as i64)
                },
            )
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        linker
            .func_wrap(
                "zkir",
                "write_output",
                |mut caller: Caller<'_, VmHostState>, val: i64| {
                    caller.data_mut().outputs.push(val as u64);
                },
            )
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        let module = Module::new(&engine, &self.wasm_bytes)
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;
        let instance = futures::executor::block_on(linker.instantiate_async(&mut store, &module))
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        let func = instance
            .get_typed_func::<(), ()>(&mut store, "run")
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;
        futures::executor::block_on(func.call_async(&mut store, ()))
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        // Verify the entire bytecode stream was consumed (no trailing garbage).
        if store.data().bytecode_pos != bytecode_words.len() {
            return Err(RuntimeError::NeoWasm(format!(
                "trailing unconsumed ZKIR bytecode words: consumed {} of {}",
                store.data().bytecode_pos,
                bytecode_words.len()
            )));
        }

        let outputs = store.data().outputs.clone();
        let captured = store
            .data()
            .registry
            .instance(instance.debug_index_in_store())
            .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        let trace = neo_wasm::traces_from_wasmtime_steps_with_host_events(
            captured.steps(),
            &self.artifacts,
            CommChainState::default(),
        )
        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        let last = trace
            .last()
            .ok_or(RuntimeError::DidNotTerminate)?
            .state_after;
        if !last.is_terminal() || last.trapped {
            return Err(RuntimeError::DidNotTerminate);
        }

        let entry_fref = captured
            .steps()
            .first()
            .and_then(|row| row.current_function_ref)
            .ok_or_else(|| RuntimeError::NeoWasm("missing entry function ref".into()))?;
        let entry_pc = self
            .artifacts
            .tables
            .function_entries
            .iter()
            .find(|&&(fref, _)| fref == u64::from(entry_fref))
            .map(|&(_, pc)| pc)
            .ok_or_else(|| RuntimeError::NeoWasm("unknown entry pc".into()))?;

        let initial = host_event_top_level_initial_state(
            &self.artifacts.tables,
            entry_pc,
            &self.artifacts.host_event_bindings,
            entry_fref,
            CommChainState::default(),
        )
        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        if trace[0].state_before != initial {
            return Err(RuntimeError::NeoWasm(
                "trace initial state does not match expected entry state".into(),
            ));
        }

        // Verify the absorbed commitment chain matches the verifier's derivation from
        // `(bytecode_words, public_inputs, outputs)` — completely independent of `private_inputs`!
        let expected_chain = expected_vm_comm_chain(bytecode_words, public_inputs, &outputs);
        if last.comm_chain != expected_chain {
            return Err(RuntimeError::CommitmentMismatch {
                expected: expected_chain,
                actual: last.comm_chain,
            });
        }

        let mut preload = preload_from_program_artifacts(&self.artifacts);
        preload_host_event_tables(
            &mut preload,
            &self.artifacts.host_event_bindings,
            &self.artifacts,
        );

        Ok(TracedVmRun {
            public_inputs: public_inputs.to_vec(),
            outputs,
            artifacts: self.artifacts.clone(),
            preload,
            initial,
            last,
            trace,
        })
    }
}

/// Independently compute the verifier's expected final Nightstream `CommChainState` digest
/// from ONLY the public statement `(bytecode_words, public_inputs, outputs)` — without even
/// parsing opcodes, and completely independent of `private_inputs` (real ZK advice).
pub fn expected_vm_comm_chain(
    bytecode_words: &[u32],
    public_inputs: &[u64],
    outputs: &[u64],
) -> [u64; 4] {
    let mut blocks: Vec<[F; 8]> =
        Vec::with_capacity(bytecode_words.len() + public_inputs.len() + outputs.len());
    let push_block = |blocks: &mut Vec<[F; 8]>, tag: u32, lo: u32, hi: u32| {
        blocks.push([
            F::from_u64(u64::from(tag)),
            F::from_u64(u64::from(lo)),
            F::from_u64(u64::from(hi)),
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
            F::ZERO,
        ]);
    };

    // 1. 5-word header absorbed first.
    let header_end = bytecode_words.len().min(5);
    for &w in &bytecode_words[..header_end] {
        push_block(&mut blocks, TAG_PROGRAM_WORD, w, 0);
    }
    // 2. Public inputs absorbed next.
    for &inp in public_inputs {
        push_block(
            &mut blocks,
            TAG_PUBLIC_INPUT,
            inp as u32,
            (inp >> 32) as u32,
        );
    }
    // 3. Remaining ZKIR bytecode words absorbed verbatim.
    for &w in &bytecode_words[header_end..] {
        push_block(&mut blocks, TAG_PROGRAM_WORD, w, 0);
    }
    // 4. Public outputs absorbed at the end.
    for &out in outputs {
        push_block(&mut blocks, TAG_OUTPUT, out as u32, (out >> 32) as u32);
    }

    fold_event_blocks(CommChainState::default(), &blocks).canonical_u64()
}

/// Fast (<1s) satisfiability check: validates every witness row, memory read/write consistency,
/// `WasmSize` fit, and Nebula segment construction without running full cryptographic proving.
pub fn check_trace_sat(run: &TracedVmRun) -> Result<WasmSize, RuntimeError> {
    let layout = build_wasm_relation_layout();
    let witness_rows: Vec<Vec<F>> = run
        .trace
        .iter()
        .map(|row| build_witness_vector(row).map_err(|e| RuntimeError::NeoWasm(e.to_string())))
        .collect::<Result<_, _>>()?;

    sanity_check_memory_rows(layout, &witness_rows, &run.preload)
        .map_err(|e| RuntimeError::NeoWasm(format!("memory sanity check failed: {e}")))?;

    let size = WasmSize::for_run(&run.preload, &run.trace)
        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

    // Build all Nebula segments and confirm every step satisfies the relation.
    for seg in size
        .segments(&run.trace)
        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?
    {
        let _steps = seg.map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
    }

    Ok(size)
}

/// Generate a full cryptographic **Nightstream Nebula** proof for `run`, verify it against
/// `(initial, last)` (including the public `(bytecode, public_inputs, outputs)` `CommChainState`),
/// and assert that tampering with the claimed output commitment fails verification.
pub fn prove_and_verify(
    run: &TracedVmRun,
    engine: nightstream::Engine,
) -> Result<ProofSummary, RuntimeError> {
    let setup_start = Instant::now();
    let size = WasmSize::for_run(&run.preload, &run.trace)
        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
    let app = size
        .application()
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let program = app
        .program(&run.preload)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let circuit = Circuit::compile(size.geometry(), app)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let prover = circuit
        .prover(engine, SECURITY_BITS)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let verifier = circuit
        .verifier(engine, SECURITY_BITS)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let compile_and_setup = setup_start.elapsed();

    let prove_start = Instant::now();
    let mut nebula_run = prover
        .start(&program, run.initial)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    for seg in size
        .segments(&run.trace)
        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?
    {
        let seg = seg.map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
        nebula_run
            .segment(&seg)
            .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    }
    let last = *nebula_run.state();
    if last != run.last {
        return Err(RuntimeError::Nightstream(
            "Nebula terminal state diverged from traced terminal state".into(),
        ));
    }
    let proof = nebula_run
        .finish()
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let prove_time = prove_start.elapsed();

    let encoded = prover
        .encode_proof(&proof)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let verify_start = Instant::now();
    let decoded = verifier
        .decode_proof(&encoded)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let verified = verifier
        .verify(&program, &run.initial, &last, &decoded)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let verify_time = verify_start.elapsed();

    // Negative test: claiming a different public I/O commitment must be rejected!
    let mut tampered = last;
    tampered.comm_chain[0] = tampered.comm_chain[0].wrapping_add(1);
    match verifier.verify(&program, &run.initial, &tampered, &decoded) {
        Err(VerifyError::Proof(_)) => {}
        other => {
            return Err(RuntimeError::Nightstream(format!(
                "tampered public I/O commitment unexpectedly passed verification: {other:?}"
            )));
        }
    }

    Ok(ProofSummary {
        size,
        trace_rows: run.trace.len(),
        steps: verified.steps,
        proof_bytes: encoded.len(),
        compile_and_setup,
        prove_time,
        verify_time,
        outputs: run.outputs.clone(),
        comm_chain: last.comm_chain,
    })
}
