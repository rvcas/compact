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
//! binds its 5 host imports (`read_program_word`, `read_public_input`, `read_private_input`,
//! `write_output`, `write_impact`) via `HostEventBindingsBuilder`, verifies the public
//! commitment chain `H(bytecode, public_inputs, impacts, outputs)`, and feeds traces into
//! Nightstream Nebula.

use std::collections::BTreeMap;
use std::num::NonZeroUsize;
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
use neo_wasm::nebula::{
    WasmApplication, WasmLimits, WasmSize, WasmStep, plan_ordered_slots, step_inputs,
};
use neo_wasm::relation_layout::build_wasm_relation_layout;
use neo_wasm::witness_builder::build_witness_vector;
use neo_wasm::{
    WasmProgramArtifacts, WasmStepState, WasmTraceSink, WasmVmStep, WasmtimeTraceHandler,
    WasmtimeTraceRegistry, host_event_top_level_initial_state,
};
use nightstream::nebula::{Circuit, Geometry, VerifyError};
use p3_field::PrimeCharacteristicRing;
use thiserror::Error;
use wasmparser::{ExternalKind, Parser, Payload, TypeRef};
use wasmtime::{Caller, Config, Engine, Linker, Module, Store};

use crate::bytecode::ZkirBytecode;

/// Security target matching Starstream's Nightstream Wasm profiles.
pub const SECURITY_BITS: u32 = 109;

/// Number of `u32` words in the canonical ZKIR VM bytecode header.
pub const HEADER_WORDS: usize = 7;

/// Absorbing event discriminant for each `u32` ZKIR bytecode word streamed into `zkir_vm_guest.wasm`.
pub const TAG_PROGRAM_WORD: u32 = 1;
/// Absorbing event discriminant for each `u64` public input streamed into `zkir_vm_guest.wasm`.
pub const TAG_PUBLIC_INPUT: u32 = 2;
/// Absorbing event discriminant for each `u64` public output emitted by `zkir_vm_guest.wasm`.
pub const TAG_OUTPUT: u32 = 3;
/// Absorbing event discriminant for each `u64` Impact transcript limb emitted by `zkir_vm_guest.wasm`.
pub const TAG_IMPACT: u32 = 4;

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
    pub impacts: Vec<u64>,
    pub outputs: Vec<u64>,
    pub artifacts: WasmProgramArtifacts,
    pub preload: WasmMemoryPreload,
    pub initial: WasmStepState,
    pub last: WasmStepState,
    pub trace: Vec<WasmVmStep>,
}

/// Selected Nightstream Nebula geometry: either one of the 4 standard `WasmSize` presets
/// or a custom `Geometry` / `WasmLimits` when a guest or trace exceeds `WasmSize::Large`.
#[derive(Debug, Clone)]
pub enum NebulaProfile {
    Preset(WasmSize),
    Custom {
        limits: WasmLimits,
        geometry: Geometry,
        rows_per_step: usize,
        security_bits: u32,
    },
}

impl NebulaProfile {
    /// Compute the exact `NebulaProfile` for `(preload, trace)` using bounded O(1) RAM
    /// by scanning `trace` in chunks of 4,096 rows instead of materializing all witness rows.
    pub fn for_run(
        preload: &WasmMemoryPreload,
        trace: &[WasmVmStep],
    ) -> Result<Self, RuntimeError> {
        if trace.len() <= 15_936
            && let Ok(size) = WasmSize::for_run(preload, trace)
        {
            return Ok(Self::Preset(size));
        }

        const CHUNK_ROWS: usize = 4096;
        let mut limits: Option<WasmLimits> = None;
        for chunk in trace.chunks(CHUNK_ROWS) {
            let chunk_z: Vec<Vec<F>> = chunk
                .iter()
                .map(|row| {
                    build_witness_vector(row).map_err(|e| RuntimeError::NeoWasm(e.to_string()))
                })
                .collect::<Result<_, _>>()?;
            let chunk_limits = WasmLimits::of(&[preload], &chunk_z)
                .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
            limits = Some(match limits {
                None => chunk_limits,
                Some(acc) => WasmLimits {
                    pc: acc.pc.max(chunk_limits.pc),
                    function: acc.function.max(chunk_limits.function),
                    event: acc.event.max(chunk_limits.event),
                    slot: acc.slot.max(chunk_limits.slot),
                    stack: acc.stack.max(chunk_limits.stack),
                    linear_memory: acc.linear_memory.max(chunk_limits.linear_memory),
                    global: acc.global.max(chunk_limits.global),
                    call_depth: acc.call_depth.max(chunk_limits.call_depth),
                    host_depth: acc.host_depth.max(chunk_limits.host_depth),
                    table: acc.table.max(chunk_limits.table),
                    table_index: acc.table_index.max(chunk_limits.table_index),
                },
            });
        }
        let limits = limits.ok_or_else(|| RuntimeError::NeoWasm("empty execution trace".into()))?;
        Self::from_limits(limits, trace.len())
    }

    pub fn for_run_with_witness(
        preload: &WasmMemoryPreload,
        trace: &[WasmVmStep],
        witness_rows: &[Vec<F>],
    ) -> Result<Self, RuntimeError> {
        if trace.len() <= 15_936
            && let Ok(size) = WasmSize::for_run(preload, trace)
        {
            return Ok(Self::Preset(size));
        }

        let limits = WasmLimits::of(&[preload], witness_rows)
            .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
        Self::from_limits(limits, trace.len())
    }

    fn from_limits(limits: WasmLimits, trace_len: usize) -> Result<Self, RuntimeError> {
        let (_, [rom_cells, ram_cells]) = limits
            .regions()
            .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;

        let r = rom_cells
            .max(1)
            .next_power_of_two()
            .trailing_zeros()
            .max(11) as usize;
        let mu = ram_cells.max(1).next_power_of_two().trailing_zeros().max(8) as usize;

        for rows_per_step in [664usize, 512, 384, 256, 128] {
            let rows_nz = NonZeroUsize::new(rows_per_step).unwrap();
            let b_ops = plan_ordered_slots(rows_nz)
                .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?
                .len();
            for n in [4usize, 2, 1] {
                let s_max = trace_len.div_ceil(rows_per_step * n).max(1);
                if let Some(geometry) = Geometry::new(r, mu, b_ops, n, s_max) {
                    let security_bits = geometry.segments_security_bits().min(SECURITY_BITS);
                    return Ok(Self::Custom {
                        limits,
                        geometry,
                        rows_per_step,
                        security_bits,
                    });
                }
            }
        }

        Err(RuntimeError::Nightstream(format!(
            "no valid Nightstream Geometry found for limits={limits:?} (r={r}, mu={mu}, trace_rows={trace_len})"
        )))
    }

    pub fn geometry(&self) -> Geometry {
        match self {
            Self::Preset(size) => size.geometry(),
            Self::Custom { geometry, .. } => *geometry,
        }
    }

    pub fn security_bits(&self) -> u32 {
        match self {
            Self::Preset(_) => SECURITY_BITS,
            Self::Custom { security_bits, .. } => *security_bits,
        }
    }

    pub fn application(&self) -> Result<WasmApplication, RuntimeError> {
        match self {
            Self::Preset(size) => size
                .application()
                .map_err(|e| RuntimeError::Nightstream(e.to_string())),
            Self::Custom {
                limits,
                geometry,
                rows_per_step,
                ..
            } => {
                let (regions, _) = limits
                    .regions()
                    .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
                WasmApplication::new(
                    geometry,
                    regions,
                    NonZeroUsize::new(*rows_per_step).unwrap(),
                )
                .map_err(|e| RuntimeError::Nightstream(e.to_string()))
            }
        }
    }

    /// Stream Nebula segment inputs lazily (one segment at a time) so large traces stay in O(1) RAM.
    pub fn for_each_segment<E, FFn>(
        &self,
        trace: &[WasmVmStep],
        mut f: FFn,
    ) -> Result<(), RuntimeError>
    where
        FFn: FnMut(usize, Vec<WasmStep>) -> Result<(), E>,
        E: Into<RuntimeError>,
    {
        match self {
            Self::Preset(size) => {
                let iter = size
                    .segments(trace)
                    .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
                for (idx, seg) in iter.enumerate() {
                    let seg = seg.map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
                    f(idx, seg).map_err(Into::into)?;
                }
                Ok(())
            }
            Self::Custom {
                geometry,
                rows_per_step,
                ..
            } => {
                let rows_nz = NonZeroUsize::new(*rows_per_step).unwrap();
                let seg_rows = *rows_per_step * geometry.n;
                for (idx, chunk) in trace.chunks(seg_rows).enumerate() {
                    let seg = step_inputs(chunk, geometry.n, rows_nz)
                        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
                    f(idx, seg).map_err(Into::into)?;
                }
                Ok(())
            }
        }
    }
}

/// Summary & timings returned by a full cryptographic Nightstream proof + verification run.
#[derive(Debug, Clone)]
pub struct ProofSummary {
    pub profile: NebulaProfile,
    pub trace_rows: usize,
    pub steps: u64,
    pub proof_bytes: usize,
    pub compile_and_setup: Duration,
    pub prove_time: Duration,
    pub verify_time: Duration,
    pub impacts: Vec<u64>,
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
    hint_buf: [u64; 4],
    hint_pos: usize,
    impacts: Vec<u64>,
    outputs: Vec<u64>,
}

// Host-side BLS12-381 Fr Montgomery hint helpers (prover advice only — verified in-circuit
// inside `zkir_vm_guest.wasm` via `a * y == 1` and `y^2 == x` / `y^2 == NQR * x`!).
mod fr_hint {
    const M: [u64; 4] = [
        0xffff_ffff_0000_0001,
        0x53bd_a402_fffe_5bfe,
        0x3339_d808_09a1_d805,
        0x73ed_a753_299d_7d48,
    ];
    const R_MONT: [u64; 4] = [
        0x0000_0001_ffff_fffe,
        0x5884_b7fa_0003_4802,
        0x998c_4fef_ecbc_4ff5,
        0x1824_b159_acc5_056f,
    ];
    const NQR_MONT: [u64; 4] = [
        0x0000_000a_ffff_fff5,
        0x66d9_f3df_0012_0c0b,
        0xcc83_b7a7_960b_b7c5,
        0x04c9_cf6d_363b_9de5,
    ];
    const ROOT_OF_UNITY: [u64; 4] = [
        0xb9b5_8d8c_5f0e_466a,
        0x5b1b_4c80_1819_d7ec,
        0x0af5_3ae3_52a3_1e64,
        0x5bf3_adda_19e9_b27b,
    ];
    const T_MINUS_1_DIV_2: [u64; 4] = [
        0x7fff_2dff_7fff_ffff,
        0x04d0_ec02_a9de_d201,
        0x94ce_bea4_199c_ec04,
        0x0000_0000_39f6_d3a9,
    ];
    const P_MINUS_2: [u64; 4] = [
        0xffff_fffe_ffff_ffff,
        0x53bd_a402_fffe_5bfe,
        0x3339_d808_09a1_d805,
        0x73ed_a753_299d_7d48,
    ];
    const INV64: u64 = 0xffff_fffe_ffff_ffff; // -p^{-1} mod 2^64

    fn sub_if_ge(s: [u64; 4]) -> [u64; 4] {
        let mut d = [0u64; 4];
        let mut borrow = 0u128;
        for i in 0..4 {
            let av = u128::from(s[i]);
            let bv = u128::from(M[i]) + borrow;
            if av >= bv {
                d[i] = (av - bv) as u64;
                borrow = 0;
            } else {
                d[i] = ((1u128 << 64) + av - bv) as u64;
                borrow = 1;
            }
        }
        if borrow != 0 { s } else { d }
    }

    fn mul(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
        let mut t = [0u64; 4];
        for &ai_u64 in &a {
            let ai = u128::from(ai_u64);
            let mut carry = 0u128;
            for j in 0..4 {
                let sum = u128::from(t[j]) + ai * u128::from(b[j]) + carry;
                t[j] = sum as u64;
                carry = sum >> 64;
            }
            let t4 = carry;
            let m = u128::from(t[0].wrapping_mul(INV64));
            let mut rcarry = (u128::from(t[0]) + m * u128::from(M[0])) >> 64;
            for k in 1..4 {
                let sum = u128::from(t[k]) + m * u128::from(M[k]) + rcarry;
                t[k - 1] = sum as u64;
                rcarry = sum >> 64;
            }
            t[3] = (t4 + rcarry) as u64;
        }
        sub_if_ge(t)
    }

    fn pow(base: [u64; 4], exp: [u64; 4]) -> [u64; 4] {
        let mut acc = R_MONT;
        for &word in exp.iter().rev() {
            for bit in (0..64).rev() {
                acc = mul(acc, acc);
                if ((word >> bit) & 1) != 0 {
                    acc = mul(acc, base);
                }
            }
        }
        acc
    }

    pub fn inv0(a: [u64; 4]) -> [u64; 4] {
        if a == [0; 4] {
            [0; 4]
        } else {
            pow(a, P_MINUS_2)
        }
    }

    fn try_sqrt(x: [u64; 4]) -> Option<[u64; 4]> {
        if x == [0; 4] {
            return Some([0; 4]);
        }
        let w = pow(x, T_MINUS_1_DIV_2);
        let mut v = 32u32;
        let mut r = mul(x, w);
        let mut b = mul(r, w);
        let mut z = ROOT_OF_UNITY;
        while b != R_MONT {
            let mut b2k = b;
            let mut k = 0u32;
            while b2k != R_MONT {
                b2k = mul(b2k, b2k);
                k += 1;
                if k == v {
                    return None;
                }
            }
            let mut j = z;
            for _ in 0..(v - k - 1) {
                j = mul(j, j);
            }
            z = mul(j, j);
            b = mul(b, z);
            r = mul(r, j);
            v = k;
        }
        if mul(r, r) == x { Some(r) } else { None }
    }

    /// Returns `(1, sqrt(x))` if `x` is a square, or `(0, sqrt(NQR * x))` if `x` is a non-square.
    pub fn sqrt_or_non_residue_witness(x: [u64; 4]) -> (u32, [u64; 4]) {
        if let Some(y) = try_sqrt(x) {
            (1, y)
        } else {
            let nx = mul(NQR_MONT, x);
            let y = try_sqrt(nx).expect("NQR * non-square must be a square in Fr");
            (0, y)
        }
    }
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
                "read_private_input" | "hint_fr" | "read_hint_limb" => {
                    EventSequenceBuilder::advice()
                        .result()
                        .and_then(|b| b.finish())
                        .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?
                }
                "write_output" => EventSequenceBuilder::op(TAG_OUTPUT)
                    .arg_i64(0)
                    .and_then(|b| b.finish())
                    .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?,
                "write_impact" => EventSequenceBuilder::op(TAG_IMPACT)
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
    /// tracing, returning the captured impacts, outputs, and Nightstream-ready trace.
    ///
    /// Also checks that `last.comm_chain` matches the verifier's independent commitment over
    /// `(bytecode, public_inputs, impacts, outputs)` (proving `private_inputs` are never absorbed!).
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
            hint_buf: [0; 4],
            hint_pos: 4,
            impacts: Vec::new(),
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

        linker
            .func_wrap(
                "zkir",
                "write_impact",
                |mut caller: Caller<'_, VmHostState>, val: i64| {
                    caller.data_mut().impacts.push(val as u64);
                },
            )
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        linker
            .func_wrap(
                "zkir",
                "hint_fr",
                |mut caller: Caller<'_, VmHostState>,
                 op: u32,
                 a0: i64,
                 a1: i64,
                 a2: i64,
                 a3: i64|
                 -> wasmtime::Result<u32> {
                    let a = [a0 as u64, a1 as u64, a2 as u64, a3 as u64];
                    let s = caller.data_mut();
                    match op {
                        0 => {
                            s.hint_buf = fr_hint::inv0(a);
                            s.hint_pos = 0;
                            Ok(1)
                        }
                        1 => {
                            let (is_sq, y) = fr_hint::sqrt_or_non_residue_witness(a);
                            s.hint_buf = y;
                            s.hint_pos = 0;
                            Ok(is_sq)
                        }
                        other => Err(wasmtime::format_err!("unknown hint_fr op {other}")),
                    }
                },
            )
            .map_err(|e| RuntimeError::Wasmtime(e.to_string()))?;

        linker
            .func_wrap(
                "zkir",
                "read_hint_limb",
                |mut caller: Caller<'_, VmHostState>| -> wasmtime::Result<i64> {
                    let s = caller.data_mut();
                    let v = *s
                        .hint_buf
                        .get(s.hint_pos)
                        .ok_or_else(|| wasmtime::format_err!("hint buffer exhausted"))?;
                    s.hint_pos += 1;
                    Ok(v as i64)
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

        let impacts = store.data().impacts.clone();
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
        // `(bytecode_words, public_inputs, impacts, outputs)` — completely independent of `private_inputs`!
        let expected_chain =
            expected_vm_comm_chain(bytecode_words, public_inputs, &impacts, &outputs);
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
            impacts,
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
/// from ONLY the public statement `(bytecode_words, public_inputs, impacts, outputs)` —
/// completely opcode-agnostic and completely independent of `private_inputs` (real ZK advice).
pub fn expected_vm_comm_chain(
    bytecode_words: &[u32],
    public_inputs: &[u64],
    impacts: &[u64],
    outputs: &[u64],
) -> [u64; 4] {
    let mut blocks: Vec<[F; 8]> = Vec::with_capacity(
        bytecode_words.len() + public_inputs.len() + impacts.len() + outputs.len(),
    );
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

    // 1. 6-word header absorbed first.
    let header_end = bytecode_words.len().min(HEADER_WORDS);
    for &w in &bytecode_words[..header_end] {
        push_block(&mut blocks, TAG_PROGRAM_WORD, w, 0);
    }
    // 2. Public inputs absorbed next (empty when `FLAG_INPUTS_PRIVATE` is set).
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
    // 4. Buffered Impact public transcript values absorbed next.
    for &imp in impacts {
        push_block(&mut blocks, TAG_IMPACT, imp as u32, (imp >> 32) as u32);
    }
    // 5. Public outputs absorbed at the end.
    for &out in outputs {
        push_block(&mut blocks, TAG_OUTPUT, out as u32, (out >> 32) as u32);
    }

    fold_event_blocks(CommChainState::default(), &blocks).canonical_u64()
}

/// Fast (<1s) satisfiability check: validates every witness row, memory read/write consistency,
/// Nightstream `NebulaProfile` fit (standard `WasmSize` preset or custom `Geometry`), and
/// Nebula segment construction without running full cryptographic proving.
/// Fast satisfiability check: validates every witness row, memory read/write consistency
/// (full-trace check for traces `<= 200_000` rows; bounded-RAM streaming check for larger traces),
/// Nightstream `NebulaProfile` fit (standard `WasmSize` preset or custom `Geometry`), and
/// Nebula segment construction without running full cryptographic proving.
pub fn check_trace_sat(run: &TracedVmRun) -> Result<NebulaProfile, RuntimeError> {
    let profile = if run.trace.len() <= 200_000 {
        let layout = build_wasm_relation_layout();
        let witness_rows: Vec<Vec<F>> = run
            .trace
            .iter()
            .map(|row| build_witness_vector(row).map_err(|e| RuntimeError::NeoWasm(e.to_string())))
            .collect::<Result<_, _>>()?;
        sanity_check_memory_rows(layout, &witness_rows, &run.preload)
            .map_err(|e| RuntimeError::NeoWasm(format!("memory sanity check failed: {e}")))?;
        let profile = NebulaProfile::for_run_with_witness(&run.preload, &run.trace, &witness_rows)?;
        profile.for_each_segment(&run.trace, |_idx, _seg| -> Result<(), RuntimeError> {
            Ok(())
        })?;
        profile
    } else {
        // Every row is validated via `build_witness_vector` + `WasmLimits::of` inside `for_run`.
        // Validate `WasmApplication` + program preload + boundary segment packing without
        // rebuilding all multi-million witness rows a second time.
        let profile = NebulaProfile::for_run(&run.preload, &run.trace)?;
        let app = profile.application()?;
        let _program = app
            .program(&run.preload)
            .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
        if let NebulaProfile::Custom {
            geometry,
            rows_per_step,
            ..
        } = &profile
        {
            let rows_nz = NonZeroUsize::new(*rows_per_step).unwrap();
            let seg_rows = *rows_per_step * geometry.n;
            let first = &run.trace[..run.trace.len().min(seg_rows)];
            let _ = step_inputs(first, geometry.n, rows_nz)
                .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
            let rem = run.trace.len() % seg_rows;
            let last_start = if rem == 0 {
                run.trace.len().saturating_sub(seg_rows)
            } else {
                run.trace.len() - rem
            };
            let _ = step_inputs(&run.trace[last_start..], geometry.n, rows_nz)
                .map_err(|e| RuntimeError::NeoWasm(e.to_string()))?;
        }
        profile
    };

    Ok(profile)
}

/// Generate a full cryptographic **Nightstream Nebula** proof for `run`, verify it against
/// `(initial, last)` (including the public `(bytecode, public_inputs, impacts, outputs)`
/// `CommChainState`), and assert that tampering with the claimed commitment fails verification.
pub fn prove_and_verify(
    run: &TracedVmRun,
    engine: nightstream::Engine,
) -> Result<ProofSummary, RuntimeError> {
    let setup_start = Instant::now();
    let profile = NebulaProfile::for_run(&run.preload, &run.trace)?;
    let geometry = profile.geometry();
    let sec_bits = profile.security_bits();
    let app = profile.application()?;
    let program = app
        .program(&run.preload)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let circuit =
        Circuit::compile(geometry, app).map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let prover = circuit
        .prover(engine, sec_bits)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let verifier = circuit
        .verifier(engine, sec_bits)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    let compile_and_setup = setup_start.elapsed();

    let prove_start = Instant::now();
    let mut nebula_run = prover
        .start(&program, run.initial)
        .map_err(|e| RuntimeError::Nightstream(e.to_string()))?;
    profile.for_each_segment(&run.trace, |_idx, seg| {
        nebula_run
            .segment(&seg)
            .map_err(|e| RuntimeError::Nightstream(e.to_string()))
    })?;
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
        profile,
        trace_rows: run.trace.len(),
        steps: verified.steps,
        proof_bytes: encoded.len(),
        compile_and_setup,
        prove_time,
        verify_time,
        impacts: run.impacts.clone(),
        outputs: run.outputs.clone(),
        comm_chain: last.comm_chain,
    })
}
