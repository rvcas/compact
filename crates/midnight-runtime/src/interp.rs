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

//! Pure-Rust SSA MIR interpreter for Compact off-chain circuit rehearsal.

use compact_ir::{
    AlignmentAtom, CircuitDef, CircuitKind, ContractBundle, CurveFieldKind, FIELD_BYTES,
    ImpactVmOp, Instr, TypeDef, Val, VarId, WireConstraint, WitnessOut, WitnessTarget,
};
use midnight_base_crypto::fab::{AlignedValue, Alignment};
use midnight_core::crypto;
use midnight_core::prover::{ContractProofData, build_contract_proof_preimage};
use midnight_core::tx::ContractCallInput;
use midnight_core::vm::{
    GasSummary, MemLogItem, MemStateValue, VerifyOp, query_gather_with_block, serialize_state_value,
};
use midnight_transient_crypto::curve::Fr;
use midnight_transient_crypto::proofs::ProofPreimage;
use num_bigint::BigUint;
use sha2::{Digest as _, Sha512};
use sha3::Keccak256;

use crate::RuntimeError;
use crate::field::{curve_field_modulus, fr_to_fixed_le_bytes};
use crate::ledger::{decode_popeq_reads, materialize_gather_ops};
use crate::value::{
    CompactValue, OpaqueValue, args_to_aligned, repack_wires_to_value, unpack_value_to_wires,
    value_to_aligned,
};
use crate::wire::{WireVal, eval_val, pack_alignment_atoms};
use crate::witness::{
    CalleeWitnessGuard, ContractResolver, CrossContractSession, NoWitnesses, WitnessHost,
    eval_native_witness,
};

/// Options configuring an impure circuit rehearsal.
#[derive(Default)]
pub struct RehearsalOptions<'a> {
    pub contract_address: [u8; 32],
    pub coin_public_key: [u8; 32],
    pub caller: Option<[u8; 32]>,
    pub block_time_secs: Option<u64>,
    pub resolver: Option<&'a dyn ContractResolver>,
}

/// Recorded cross-contract callee execution (ordered in call-tree pre-order).
#[derive(Debug, Clone)]
pub struct ContractCallRecord {
    pub address: [u8; 32],
    pub entry_point: String,
    pub caller: [u8; 32],
    pub initial_state: MemStateValue,
    pub final_state: MemStateValue,
    pub input: AlignedValue,
    pub output: AlignedValue,
    pub verified_ops: Vec<VerifyOp>,
    pub private_transcript_outputs: Vec<AlignedValue>,
    pub events: Vec<MemLogItem>,
    pub comm_comm_rand: Fr,
    pub gas: GasSummary,
}

impl ContractCallRecord {
    /// Convert this callee record into a `midnight-core` [`ContractCallInput`] ready for `build_calls_tx`.
    pub fn to_contract_call_input(
        &self,
        verifier_key_bytes: Vec<u8>,
        key_location: impl Into<String>,
    ) -> Result<ContractCallInput, RuntimeError> {
        Ok(ContractCallInput {
            contract_address: self.address,
            entry_point: self.entry_point.clone(),
            contract_state_bytes: serialize_state_value(&self.initial_state)?,
            verifier_key_bytes,
            verified_ops: self.verified_ops.clone(),
            input: self.input.clone(),
            output: self.output.clone(),
            private_transcript_outputs: self.private_transcript_outputs.clone(),
            comm_comm_rand: self.comm_comm_rand,
            key_location: key_location.into(),
        })
    }
}

/// Complete output of rehearsing an impure Compact circuit off-chain.
#[derive(Debug, Clone)]
pub struct RehearsalResult {
    /// High-level Compact return value.
    pub output: CompactValue,
    /// On-chain contract state before the circuit ran.
    pub initial_state: MemStateValue,
    /// Updated on-chain contract state after the circuit ran.
    pub final_state: MemStateValue,
    /// Canonical FAB-encoded circuit input tuple.
    pub input: AlignedValue,
    /// Canonical FAB-encoded circuit output value.
    pub output_aligned: AlignedValue,
    /// Verify-mode Impact VM operations gathered during execution.
    pub verified_ops: Vec<VerifyOp>,
    /// Private transcript outputs (witness results & callee outputs/rands).
    pub private_transcript_outputs: Vec<AlignedValue>,
    /// Emitted contract event logs gathered from Impact VM `Log` ops.
    pub events: Vec<MemLogItem>,
    /// Cross-contract callee executions in call-tree pre-order (claim order).
    pub contract_calls: Vec<ContractCallRecord>,
    /// Cumulative Impact VM gas summary across all ledger queries in this circuit.
    pub gas: GasSummary,
}

impl RehearsalResult {
    /// Build a canonical [`ProofPreimage`] for offline `check_preimage` or direct proving.
    pub fn to_proof_preimage(
        &self,
        key_location: impl Into<String>,
        binding_input: Fr,
        comm_comm_rand: Fr,
    ) -> ProofPreimage {
        build_contract_proof_preimage(&ContractProofData {
            input: self.input.clone(),
            output: self.output_aligned.clone(),
            private_transcript_outputs: self.private_transcript_outputs.clone(),
            public_transcript_ops: self.verified_ops.clone(),
            binding_input,
            comm_comm_rand,
            key_location: key_location.into(),
        })
    }

    /// Convert this root call into a `midnight-core` [`ContractCallInput`] ready for `build_calls_tx`.
    pub fn to_contract_call_input(
        &self,
        contract_address: [u8; 32],
        entry_point: impl Into<String>,
        verifier_key_bytes: Vec<u8>,
        comm_comm_rand: Fr,
        key_location: impl Into<String>,
    ) -> Result<ContractCallInput, RuntimeError> {
        Ok(ContractCallInput {
            contract_address,
            entry_point: entry_point.into(),
            contract_state_bytes: serialize_state_value(&self.initial_state)?,
            verifier_key_bytes,
            verified_ops: self.verified_ops.clone(),
            input: self.input.clone(),
            output: self.output_aligned.clone(),
            private_transcript_outputs: self.private_transcript_outputs.clone(),
            comm_comm_rand,
            key_location: key_location.into(),
        })
    }
}

/// Execute a pure circuit without ledger state or witnesses.
pub fn execute_pure(
    circuit: &CircuitDef,
    args: &[CompactValue],
) -> Result<CompactValue, RuntimeError> {
    if circuit.kind != CircuitKind::Pure {
        return Err(RuntimeError::WrongCircuitKind {
            name: circuit.name.clone(),
            found: kind_label(circuit.kind),
            expected: "pure",
        });
    }
    let mut no_witnesses = NoWitnesses;
    let res = execute_circuit_inner(
        circuit,
        args,
        MemStateValue::Null,
        [0u8; 32],
        [0u8; 32],
        None,
        None,
        &mut no_witnesses,
        None,
    )?;
    Ok(res.output)
}

/// Execute a contract constructor against the initial ADT state.
pub fn execute_constructor(
    ctor: &CircuitDef,
    args: &[CompactValue],
    initial_state: MemStateValue,
    contract_address: [u8; 32],
    coin_public_key: [u8; 32],
    witnesses: &mut dyn WitnessHost,
) -> Result<MemStateValue, RuntimeError> {
    let res = execute_circuit_inner(
        ctor,
        args,
        initial_state,
        contract_address,
        coin_public_key,
        None,
        None,
        witnesses,
        None,
    )?;
    Ok(res.final_state)
}

/// Rehearse an impure (`proof` or `impure`) circuit against `state`.
pub fn rehearse_impure(
    circuit: &CircuitDef,
    args: &[CompactValue],
    state: MemStateValue,
    witnesses: &mut dyn WitnessHost,
    opts: &RehearsalOptions<'_>,
) -> Result<RehearsalResult, RuntimeError> {
    if !matches!(circuit.kind, CircuitKind::Proof | CircuitKind::Impure) {
        return Err(RuntimeError::WrongCircuitKind {
            name: circuit.name.clone(),
            found: kind_label(circuit.kind),
            expected: "proof or impure",
        });
    }
    let mut session = opts
        .resolver
        .map(|r| CrossContractSession::new(opts.contract_address, r));
    execute_circuit_inner(
        circuit,
        args,
        state,
        opts.contract_address,
        opts.coin_public_key,
        opts.caller,
        opts.block_time_secs,
        witnesses,
        session.as_mut(),
    )
}

fn kind_label(kind: CircuitKind) -> &'static str {
    match kind {
        CircuitKind::Proof => "proof",
        CircuitKind::Impure => "impure",
        CircuitKind::Pure => "pure",
        CircuitKind::Constructor => "constructor",
    }
}

/// Compute the maximum wire and host register IDs touched by `circuit` so registers can live
/// in flat dense `Vec`s.
fn register_capacities(circuit: &CircuitDef) -> (usize, usize) {
    let mut max_w: u32 = 0;
    let mut max_h: u32 = 0;
    let mut bump_w = |v: VarId| max_w = max_w.max(v.0 + 1);

    for (v, _) in &circuit.inputs {
        bump_w(*v);
    }
    for p in &circuit.params {
        for &v in &p.wires {
            bump_w(v);
        }
        for &h in &p.host_vars {
            max_h = max_h.max(h.0 + 1);
        }
    }
    for &h in &circuit.ret_host_vars {
        max_h = max_h.max(h.0 + 1);
    }
    for instr in &circuit.instructions {
        match instr {
            Instr::Witness {
                outs, host_outs, ..
            } => {
                for o in outs {
                    bump_w(o.var);
                }
                for &h in host_outs {
                    max_h = max_h.max(h.0 + 1);
                }
            }
            Instr::Ledger { reads, .. } => {
                for r in reads {
                    bump_w(r.var);
                    for &ev in &r.encoded_vars {
                        bump_w(ev);
                    }
                }
            }
            Instr::LessThan { output, .. }
            | Instr::Copy { output, .. }
            | Instr::PersistentHash { output, .. }
            | Instr::Keccak256 { output, .. }
            | Instr::Sha512 { output, .. }
            | Instr::TransientHash { output, .. }
            | Instr::BytesFromNatives { output, .. }
            | Instr::ToBytes { output, .. }
            | Instr::FromBytes { output, .. }
            | Instr::Slice { output, .. }
            | Instr::JubjubScalarFromNative { output, .. }
            | Instr::TestEq { output, .. }
            | Instr::Not { output, .. }
            | Instr::Add { output, .. }
            | Instr::Mul { output, .. }
            | Instr::Neg { output, .. }
            | Instr::Inv { output, .. }
            | Instr::EcMul { output, .. }
            | Instr::EcMulGenerator { output, .. }
            | Instr::HashToCurve { output, .. }
            | Instr::FromCoordinates { output, .. }
            | Instr::CondSelect { output, .. } => bump_w(*output),
            Instr::Encode { outputs, .. } | Instr::BytesIntoNatives { outputs, .. } => {
                for &o in outputs {
                    bump_w(o);
                }
            }
            Instr::DivModPowerOfTwo {
                quotient,
                remainder,
                ..
            } => {
                bump_w(*quotient);
                bump_w(*remainder);
            }
            Instr::IntoCoordinates { x, y, .. } => {
                bump_w(*x);
                bump_w(*y);
            }
            Instr::ConstrainToBoolean { .. }
            | Instr::ConstrainBits { .. }
            | Instr::ConstrainEq { .. }
            | Instr::Assert { .. }
            | Instr::Output { .. } => {}
        }
    }
    (max_w as usize, max_h as usize)
}

#[allow(clippy::too_many_arguments)]
fn execute_circuit_inner(
    circuit: &CircuitDef,
    args: &[CompactValue],
    initial_state: MemStateValue,
    contract_address: [u8; 32],
    coin_public_key: [u8; 32],
    caller: Option<[u8; 32]>,
    block_time_secs: Option<u64>,
    witnesses: &mut dyn WitnessHost,
    mut session: Option<&mut CrossContractSession<'_>>,
) -> Result<RehearsalResult, RuntimeError> {
    if args.len() != circuit.params.len() {
        return Err(RuntimeError::ArityMismatch {
            circuit: circuit.name.clone(),
            expected: circuit.params.len(),
            got: args.len(),
        });
    }

    let is_impure = matches!(circuit.kind, CircuitKind::Proof | CircuitKind::Impure);
    let param_types: Vec<TypeDef> = circuit.params.iter().map(|p| p.ty.clone()).collect();
    let input_aligned = if is_impure {
        args_to_aligned(&param_types, args)?
    } else {
        AlignedValue {
            value: Default::default(),
            alignment: Alignment(Vec::new()),
        }
    };

    let (wire_cap, host_cap) = register_capacities(circuit);
    let mut wires: Vec<Option<WireVal>> = vec![None; wire_cap];
    let mut hosts: Vec<Option<OpaqueValue>> = vec![None; host_cap];

    // 1. Unpack circuit parameters into wire and host registers.
    for (param, arg) in circuit.params.iter().zip(args.iter()) {
        let mut pw = Vec::new();
        let mut ph = Vec::new();
        unpack_value_to_wires(&param.ty, arg, &mut pw, &mut ph)?;
        for (&var_id, wval) in param.wires.iter().zip(pw) {
            wires[var_id.0 as usize] = Some(wval);
        }
        for (&hid, hval) in param.host_vars.iter().zip(ph) {
            hosts[hid.0 as usize] = Some(hval);
        }
    }

    let mut current_state = initial_state.clone();
    let mut verified_ops: Vec<VerifyOp> = Vec::new();
    let mut private_transcript_outputs: Vec<AlignedValue> = Vec::new();
    let mut events: Vec<MemLogItem> = Vec::new();
    let mut contract_calls: Vec<ContractCallRecord> = Vec::new();
    let mut total_gas = GasSummary {
        read_time_ps: 0,
        compute_time_ps: 0,
        bytes_written: 0,
        bytes_deleted: 0,
    };
    let mut output_vals: Option<Vec<WireVal>> = None;

    // 2. Interpret SSA instructions sequentially.
    for instr in &circuit.instructions {
        match instr {
            Instr::Copy { val, output } => {
                wires[output.0 as usize] = Some(eval_val(val, &wires)?);
            }
            Instr::Add { a, b, output } => {
                let va = eval_val(a, &wires)?;
                let vb = eval_val(b, &wires)?;
                wires[output.0 as usize] = Some(va.add(&vb)?);
            }
            Instr::Mul { a, b, output } => {
                let va = eval_val(a, &wires)?;
                let vb = eval_val(b, &wires)?;
                wires[output.0 as usize] = Some(va.mul(&vb)?);
            }
            Instr::Neg { a, output } => {
                let va = eval_val(a, &wires)?;
                wires[output.0 as usize] = Some(va.neg()?);
            }
            Instr::Inv { a, output } => {
                let va = eval_val(a, &wires)?;
                wires[output.0 as usize] = Some(va.inv()?);
            }
            Instr::Not { a, output } => {
                let va = eval_val(a, &wires)?.is_truthy()?;
                wires[output.0 as usize] = Some(WireVal::Native(Fr::from(u64::from(!va))));
            }
            Instr::TestEq { a, b, output } => {
                let va = eval_val(a, &wires)?;
                let vb = eval_val(b, &wires)?;
                let eq = va.eq_wire(&vb)?;
                wires[output.0 as usize] = Some(WireVal::Native(Fr::from(u64::from(eq))));
            }
            Instr::LessThan {
                a,
                b,
                bits: _,
                output,
            } => {
                let va = eval_val(a, &wires)?.as_biguint()?;
                let vb = eval_val(b, &wires)?.as_biguint()?;
                wires[output.0 as usize] = Some(WireVal::Native(Fr::from(u64::from(va < vb))));
            }
            Instr::CondSelect { bit, a, b, output } => {
                let cond = eval_val(bit, &wires)?.is_truthy()?;
                let chosen = if cond {
                    eval_val(a, &wires)?
                } else {
                    eval_val(b, &wires)?
                };
                wires[output.0 as usize] = Some(chosen);
            }
            Instr::DivModPowerOfTwo {
                val,
                bits,
                quotient,
                remainder,
            } => {
                let n = eval_val(val, &wires)?.as_biguint()?;
                let q = &n >> *bits;
                let mask = (BigUint::from(1u32) << *bits) - BigUint::from(1u32);
                let r = &n & &mask;
                wires[quotient.0 as usize] =
                    Some(WireVal::Native(crate::field::biguint_to_fr(&q)?));
                wires[remainder.0 as usize] =
                    Some(WireVal::Native(crate::field::biguint_to_fr(&r)?));
            }
            Instr::ConstrainToBoolean { val } => {
                let n = eval_val(val, &wires)?.as_biguint()?;
                if n != BigUint::ZERO && n != BigUint::from(1u32) {
                    return Err(RuntimeError::ConstraintFailed(format!(
                        "expected boolean (0 or 1), got {n}"
                    )));
                }
            }
            Instr::ConstrainBits { val, bits } => {
                check_bits_constraint(&eval_val(val, &wires)?.as_biguint()?, *bits)?;
            }
            Instr::ConstrainEq { a, b } => {
                let va = eval_val(a, &wires)?;
                let vb = eval_val(b, &wires)?;
                if !va.eq_wire(&vb)? {
                    return Err(RuntimeError::ConstraintFailed(format!(
                        "equality constraint failed: {va:?} != {vb:?}"
                    )));
                }
            }
            Instr::Assert { cond, message } => {
                if !eval_val(cond, &wires)?.is_truthy()? {
                    return Err(RuntimeError::AssertionFailed(message.clone()));
                }
            }
            Instr::Encode { input, outputs } => {
                let natives = eval_val(input, &wires)?.encode_to_natives()?;
                if natives.len() != outputs.len() {
                    return Err(RuntimeError::InvalidValue(format!(
                        "Encode produced {} natives, expected {}",
                        natives.len(),
                        outputs.len()
                    )));
                }
                for (&o, f) in outputs.iter().zip(natives) {
                    wires[o.0 as usize] = Some(WireVal::Native(f));
                }
            }
            Instr::PersistentHash {
                alignment,
                inputs,
                output,
            } => {
                let flat = flatten_alignment_bytes(alignment, inputs, &wires)?;
                let digest = crypto::persistent_hash(&flat);
                wires[output.0 as usize] = Some(WireVal::Bytes(digest.to_vec()));
            }
            Instr::Keccak256 {
                alignment,
                inputs,
                output,
            } => {
                let flat = flatten_alignment_bytes(alignment, inputs, &wires)?;
                let digest = Keccak256::digest(&flat);
                wires[output.0 as usize] = Some(WireVal::Bytes(digest.to_vec()));
            }
            Instr::Sha512 {
                alignment,
                inputs,
                output,
            } => {
                let flat = flatten_alignment_bytes(alignment, inputs, &wires)?;
                let digest = Sha512::digest(&flat);
                wires[output.0 as usize] = Some(WireVal::Bytes(digest.to_vec()));
            }
            Instr::TransientHash { inputs, output } => {
                let frs = eval_native_vec(inputs, &wires)?;
                wires[output.0 as usize] = Some(WireVal::Native(crypto::transient_hash(&frs)));
            }
            Instr::BytesIntoNatives { bytes, outputs } => {
                let raw = eval_val(&Val::Var { id: *bytes }, &wires)?;
                let slice = raw.as_bytes()?;
                let fb = FIELD_BYTES as usize;
                let mut off = 0usize;
                for (idx, &out_v) in outputs.iter().enumerate() {
                    let end = if idx + 1 == outputs.len() {
                        slice.len()
                    } else {
                        (off + fb).min(slice.len())
                    };
                    let chunk = if off < slice.len() {
                        &slice[off..end]
                    } else {
                        &[]
                    };
                    wires[out_v.0 as usize] =
                        Some(WireVal::Native(crypto::fr_from_le_bytes(chunk)?));
                    off += fb;
                }
            }
            Instr::BytesFromNatives {
                inputs,
                len,
                output,
            } => {
                let total = *len as usize;
                let fb = FIELD_BYTES as usize;
                let mut buf = vec![0u8; total];
                let mut off = 0usize;
                for inp in inputs {
                    if off >= total {
                        break;
                    }
                    let take = (total - off).min(fb);
                    let f = eval_val(inp, &wires)?.as_native()?;
                    let chunk = fr_to_fixed_le_bytes(f, take)?;
                    buf[off..off + take].copy_from_slice(&chunk);
                    off += take;
                }
                wires[output.0 as usize] = Some(WireVal::Bytes(buf));
            }
            Instr::ToBytes { input, output } => {
                let bytes = eval_val(input, &wires)?.to_le_bytes_32()?;
                wires[output.0 as usize] = Some(WireVal::Bytes(bytes));
            }
            Instr::FromBytes {
                bytes,
                wire_type,
                output,
            } => {
                let raw = eval_val(&Val::Var { id: *bytes }, &wires)?;
                let slice = raw.as_bytes()?;
                wires[output.0 as usize] = Some(WireVal::from_le_bytes(*wire_type, slice)?);
            }
            Instr::Slice {
                bytes,
                start,
                len,
                output,
            } => {
                let raw = eval_val(&Val::Var { id: *bytes }, &wires)?;
                let slice = raw.as_bytes()?;
                let s = *start as usize;
                let e = s + (*len as usize);
                if e > slice.len() {
                    return Err(RuntimeError::InvalidValue(format!(
                        "slice [{s}..{e}] out of bounds for {} bytes",
                        slice.len()
                    )));
                }
                wires[output.0 as usize] = Some(WireVal::Bytes(slice[s..e].to_vec()));
            }
            Instr::JubjubScalarFromNative { native, output } => {
                let n = eval_val(native, &wires)?.as_biguint()?;
                let m = curve_field_modulus(CurveFieldKind::JubjubScalar);
                wires[output.0 as usize] =
                    Some(WireVal::CurveField(CurveFieldKind::JubjubScalar, n % m));
            }
            Instr::EcMul { a, scalar, output } => {
                let pa = eval_val(a, &wires)?;
                let sc = eval_val(scalar, &wires)?;
                wires[output.0 as usize] = Some(pa.ec_mul(&sc)?);
            }
            Instr::EcMulGenerator { scalar, output } => {
                let sc = eval_val(scalar, &wires)?;
                wires[output.0 as usize] = Some(WireVal::ec_mul_generator(&sc)?);
            }
            Instr::HashToCurve { inputs, output } => {
                let frs = eval_native_vec(inputs, &wires)?;
                let (x, y) = crypto::hash_fields_to_curve(&frs);
                wires[output.0 as usize] = Some(WireVal::JubjubPoint(x, y));
            }
            Instr::IntoCoordinates { point, x, y } => {
                let (cx, cy) = eval_val(point, &wires)?.into_coordinates()?;
                wires[x.0 as usize] = Some(cx);
                wires[y.0 as usize] = Some(cy);
            }
            Instr::FromCoordinates { x, y, output } => {
                let vx = eval_val(x, &wires)?;
                let vy = eval_val(y, &wires)?;
                wires[output.0 as usize] = Some(WireVal::from_coordinates(&vx, &vy)?);
            }
            Instr::Ledger { guard, reads, ops } => {
                // Initialize all bound read vars to default so untaken branches leave defined registers.
                for r in reads {
                    wires[r.var.0 as usize] = Some(WireVal::default_for(r.wire_type));
                    for &ev in &r.encoded_vars {
                        wires[ev.0 as usize] = Some(WireVal::Native(Fr::from(0u64)));
                    }
                }
                if !guard.is_const_false() && eval_val(guard, &wires)?.is_truthy()? {
                    let gather_ops = materialize_gather_ops(ops, &wires)?;
                    let popeq_alignments: Vec<&[AlignmentAtom]> = ops
                        .iter()
                        .filter_map(|op| match op {
                            ImpactVmOp::Popeq { alignment, .. } => Some(alignment.as_slice()),
                            _ => None,
                        })
                        .collect();
                    let out = query_gather_with_block(
                        &current_state,
                        contract_address,
                        caller,
                        block_time_secs,
                        &gather_ops,
                    )?;
                    current_state = out.state;
                    if is_impure {
                        verified_ops.extend(out.verified_ops);
                        events.extend(out.logs);
                        total_gas.read_time_ps += out.gas.read_time_ps;
                        total_gas.compute_time_ps += out.gas.compute_time_ps;
                        total_gas.bytes_written += out.gas.bytes_written;
                        total_gas.bytes_deleted += out.gas.bytes_deleted;
                    }
                    decode_popeq_reads(reads, &popeq_alignments, &out.reads, &mut wires)?;
                }
            }
            Instr::Witness {
                guard,
                target,
                args: w_args,
                ret_type,
                outs,
                host_outs,
            } => {
                // Default-initialize outputs for untaken branches.
                for o in outs {
                    wires[o.var.0 as usize] = Some(WireVal::default_for(o.wire_type));
                }
                for &h in host_outs {
                    hosts[h.0 as usize] = Some(OpaqueValue::empty());
                }
                if !guard.is_const_false() && eval_val(guard, &wires)?.is_truthy()? {
                    let mut arg_vals = Vec::with_capacity(w_args.len());
                    for tv in w_args {
                        let wvals: Vec<WireVal> = tv
                            .wires
                            .iter()
                            .map(|v| eval_val(v, &wires))
                            .collect::<Result<_, _>>()?;
                        let hvals: Vec<OpaqueValue> = tv
                            .host_vars
                            .iter()
                            .map(|h| {
                                hosts
                                    .get(h.0 as usize)
                                    .and_then(|slot| slot.clone())
                                    .ok_or(RuntimeError::UninitializedHostVar(h.0))
                            })
                            .collect::<Result<_, _>>()?;
                        arg_vals.push(repack_wires_to_value(&tv.ty, &wvals, &hvals)?);
                    }

                    match target {
                        WitnessTarget::User { name } => {
                            let res = witnesses.call(name, &arg_vals)?;
                            if is_impure && !outs.is_empty() {
                                private_transcript_outputs.push(value_to_aligned(ret_type, &res)?);
                            }
                            bind_witness_outputs(
                                ret_type, &res, outs, host_outs, &mut wires, &mut hosts,
                            )?;
                        }
                        WitnessTarget::Native { op } => {
                            let res = eval_native_witness(*op, coin_public_key, &arg_vals)?;
                            if is_impure && !outs.is_empty() {
                                private_transcript_outputs.push(value_to_aligned(ret_type, &res)?);
                            }
                            bind_witness_outputs(
                                ret_type, &res, outs, host_outs, &mut wires, &mut hosts,
                            )?;
                        }
                        WitnessTarget::ContractCall { method, .. } => {
                            let Some((receiver, call_args)) = arg_vals.split_first() else {
                                return Err(RuntimeError::InvalidValue(format!(
                                    "cross-contract call `{method}` missing receiver argument"
                                )));
                            };
                            let callee_addr = receiver.as_contract()?;
                            let Some(sess) = session.as_deref_mut() else {
                                return Err(RuntimeError::ContractCall {
                                    address: hex::encode(callee_addr),
                                    method: method.clone(),
                                    reason: "no ContractResolver was supplied".into(),
                                });
                            };
                            let resolved = sess.begin_call(callee_addr, method)?;
                            let callee_bundle = resolved.bundle.clone();
                            let Some(callee_circuit) = callee_bundle.impure_circuit(method) else {
                                sess.abort_call(callee_addr);
                                return Err(RuntimeError::ContractCall {
                                    address: hex::encode(callee_addr),
                                    method: method.clone(),
                                    reason: format!("contract has no impure circuit `{method}`"),
                                });
                            };
                            let mut guard_host = CalleeWitnessGuard::new(callee_addr, method);
                            let callee_res = execute_circuit_inner(
                                callee_circuit,
                                call_args,
                                resolved.state.clone(),
                                callee_addr,
                                coin_public_key,
                                Some(contract_address),
                                block_time_secs,
                                &mut guard_host,
                                Some(sess),
                            );
                            let callee_res = match callee_res {
                                Ok(r) => {
                                    sess.finish_call(
                                        callee_addr,
                                        callee_bundle,
                                        r.final_state.clone(),
                                    );
                                    r
                                }
                                Err(e) => {
                                    sess.abort_call(callee_addr);
                                    return Err(e);
                                }
                            };

                            let comm_comm_rand =
                                crypto::sample_communication_commitment_randomness();
                            let callee_nested = callee_res.contract_calls;
                            let callee_output = callee_res.output;
                            let callee_output_aligned = callee_res.output_aligned;

                            // Push callee record followed by its own nested calls (call-tree pre-order).
                            contract_calls.push(ContractCallRecord {
                                address: callee_addr,
                                entry_point: method.clone(),
                                caller: contract_address,
                                initial_state: callee_res.initial_state,
                                final_state: callee_res.final_state,
                                input: callee_res.input,
                                output: callee_output_aligned.clone(),
                                verified_ops: callee_res.verified_ops,
                                private_transcript_outputs: callee_res.private_transcript_outputs,
                                events: callee_res.events,
                                comm_comm_rand,
                                gas: callee_res.gas,
                            });
                            contract_calls.extend(callee_nested);

                            // Caller's ZKIR reads callee's output wires, then `cc_rand`, as private inputs.
                            if is_impure {
                                private_transcript_outputs.push(callee_output_aligned);
                                private_transcript_outputs.push(value_to_aligned(
                                    &TypeDef::Field,
                                    &CompactValue::Field(comm_comm_rand),
                                )?);
                            }

                            // Bind callee result wires (all outs except the trailing `cc_rand` wire).
                            let result_outs = if outs.is_empty() {
                                outs.as_slice()
                            } else {
                                &outs[..outs.len() - 1]
                            };
                            bind_witness_outputs(
                                ret_type,
                                &callee_output,
                                result_outs,
                                host_outs,
                                &mut wires,
                                &mut hosts,
                            )?;
                            if let Some(rand_out) = outs.last() {
                                wires[rand_out.var.0 as usize] =
                                    Some(WireVal::Native(comm_comm_rand));
                            }
                        }
                    }
                }
            }
            Instr::Output { vals } => {
                if circuit.kind != CircuitKind::Constructor {
                    let evaluated: Vec<WireVal> = vals
                        .iter()
                        .map(|v| eval_val(v, &wires))
                        .collect::<Result<_, _>>()?;
                    output_vals = Some(evaluated);
                }
            }
        }
    }

    // 3. Repack return value (and record FAB output for impure circuits).
    let (output, output_aligned) = if circuit.kind == CircuitKind::Constructor {
        (
            CompactValue::unit(),
            AlignedValue {
                value: Default::default(),
                alignment: Alignment(Vec::new()),
            },
        )
    } else {
        let out_wires = output_vals.unwrap_or_default();
        let out_hosts: Vec<OpaqueValue> = circuit
            .ret_host_vars
            .iter()
            .map(|h| {
                hosts
                    .get(h.0 as usize)
                    .and_then(|slot| slot.clone())
                    .unwrap_or_else(OpaqueValue::empty)
            })
            .collect();
        let out_val = repack_wires_to_value(&circuit.ret_type, &out_wires, &out_hosts)?;
        let out_aligned = if is_impure {
            value_to_aligned(&circuit.ret_type, &out_val)?
        } else {
            AlignedValue {
                value: Default::default(),
                alignment: Alignment(Vec::new()),
            }
        };
        (out_val, out_aligned)
    };

    Ok(RehearsalResult {
        output,
        initial_state,
        final_state: current_state,
        input: input_aligned,
        output_aligned,
        verified_ops,
        private_transcript_outputs,
        events,
        contract_calls,
        gas: total_gas,
    })
}

fn bind_witness_outputs(
    ret_type: &TypeDef,
    value: &CompactValue,
    outs: &[WitnessOut],
    host_outs: &[compact_ir::HostVarId],
    wires: &mut [Option<WireVal>],
    hosts: &mut [Option<OpaqueValue>],
) -> Result<(), RuntimeError> {
    let mut unpacked_w = Vec::new();
    let mut unpacked_h = Vec::new();
    unpack_value_to_wires(ret_type, value, &mut unpacked_w, &mut unpacked_h)?;
    for (out_spec, wval) in outs.iter().zip(unpacked_w) {
        enforce_wire_constraint(&wval, out_spec.constraint)?;
        wires[out_spec.var.0 as usize] = Some(wval);
    }
    for (&hid, hval) in host_outs.iter().zip(unpacked_h) {
        hosts[hid.0 as usize] = Some(hval);
    }
    Ok(())
}

fn enforce_wire_constraint(wval: &WireVal, c: WireConstraint) -> Result<(), RuntimeError> {
    match c {
        WireConstraint::None => Ok(()),
        WireConstraint::Zero => {
            let n = wval.as_biguint()?;
            if n != BigUint::ZERO {
                return Err(RuntimeError::ConstraintFailed(format!(
                    "expected 0, got {n}"
                )));
            }
            Ok(())
        }
        WireConstraint::Boolean => {
            let n = wval.as_biguint()?;
            if n != BigUint::ZERO && n != BigUint::from(1u32) {
                return Err(RuntimeError::ConstraintFailed(format!(
                    "expected boolean (0 or 1), got {n}"
                )));
            }
            Ok(())
        }
        WireConstraint::Bits { bits } => check_bits_constraint(&wval.as_biguint()?, bits),
        WireConstraint::LessThan { upper, .. } => {
            let n = wval.as_biguint()?;
            if n >= BigUint::from(upper) {
                return Err(RuntimeError::ConstraintFailed(format!(
                    "value {n} exceeds upper bound {upper}"
                )));
            }
            Ok(())
        }
    }
}

fn check_bits_constraint(n: &BigUint, bits: u32) -> Result<(), RuntimeError> {
    if bits == 0 {
        if *n != BigUint::ZERO {
            return Err(RuntimeError::ConstraintFailed(format!(
                "expected 0 for 0-bit constraint, got {n}"
            )));
        }
        return Ok(());
    }
    let limit = BigUint::from(1u32) << bits;
    if *n >= limit {
        return Err(RuntimeError::ConstraintFailed(format!(
            "value {n} exceeds {bits}-bit range"
        )));
    }
    Ok(())
}

fn eval_native_vec(vals: &[Val], wires: &[Option<WireVal>]) -> Result<Vec<Fr>, RuntimeError> {
    vals.iter()
        .map(|v| eval_val(v, wires)?.as_native())
        .collect()
}

fn flatten_alignment_bytes(
    alignment: &[AlignmentAtom],
    inputs: &[Val],
    wires: &[Option<WireVal>],
) -> Result<Vec<u8>, RuntimeError> {
    let atoms = pack_alignment_atoms(alignment, inputs, wires)?;
    let total: usize = atoms.iter().map(Vec::len).sum();
    let mut flat = Vec::with_capacity(total);
    for atom in atoms {
        flat.extend_from_slice(&atom);
    }
    Ok(flat)
}

/// Convenience helper for converting a bundle's root + callee rehearsal results into a single
/// [`midnight_core::tx::CallsTxInput`] ready for `build_calls_tx` -> `prove_tx`.
pub fn bundle_has_circuit(bundle: &ContractBundle, name: &str) -> bool {
    bundle.circuit(name).is_some()
}
