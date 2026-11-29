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

//! Browser & Edge (`wasm-bindgen`) bindings for `midnight-core`.
//!
//! Mirrors `midnight-napi`'s exact JS API so `@rvcas/midnight` runs identically on Node.js
//! (native `napi-rs`), browsers, and edge runtimes (WASM).

use js_sys::{Array, BigInt, Object, Reflect, Uint8Array};
use midnight_base_crypto::fab::{Aligned, AlignedValue};
use midnight_core::MidnightError;
use midnight_core::crypto;
use midnight_core::prover::{
    self, ContractProofData, NativeProver, ProveOutput, build_contract_proof_preimage,
    serialize_preimage,
};
use midnight_core::tx::{self, CallsTxInput, ContractCallInput, LocalLedger, ProofVerification};
use midnight_core::vm::{
    self, VerifyOp, deserialize_state_value, empty_state_value, read_counter_at,
    serialize_state_value, state_value_array, state_value_counter,
};
use wasm_bindgen::prelude::*;

fn to_js_err(err: MidnightError) -> JsError {
    JsError::new(&err.to_string())
}

fn to_32_bytes(slice: &[u8], label: &str) -> Result<[u8; 32], JsError> {
    slice.try_into().map_err(|_| {
        JsError::new(&format!(
            "expected 32 bytes for {label}, got {}",
            slice.len()
        ))
    })
}

fn set_prop(obj: &Object, key: &str, val: &JsValue) -> Result<(), JsError> {
    Reflect::set(obj, &JsValue::from_str(key), val)
        .map(|_| ())
        .map_err(|_| JsError::new(&format!("failed to set property '{key}'")))
}

fn get_prop(obj: &JsValue, key: &str) -> Result<JsValue, JsError> {
    Reflect::get(obj, &JsValue::from_str(key))
        .map_err(|_| JsError::new(&format!("failed to read property '{key}'")))
}

fn prop_string(obj: &JsValue, key: &str) -> Result<String, JsError> {
    get_prop(obj, key)?
        .as_string()
        .ok_or_else(|| JsError::new(&format!("expected string for {key}")))
}

fn prop_opt_string(obj: &JsValue, key: &str) -> Result<Option<String>, JsError> {
    let val = get_prop(obj, key)?;
    if val.is_undefined() || val.is_null() {
        return Ok(None);
    }
    val.as_string()
        .map(Some)
        .ok_or_else(|| JsError::new(&format!("expected string for {key}")))
}

fn prop_opt_bytes(obj: &JsValue, key: &str) -> Result<Option<Vec<u8>>, JsError> {
    let val = get_prop(obj, key)?;
    if val.is_undefined() || val.is_null() {
        return Ok(None);
    }
    val.dyn_into::<Uint8Array>()
        .map(|bytes| Some(bytes.to_vec()))
        .map_err(|_| JsError::new(&format!("expected Uint8Array for {key}")))
}

fn prop_bytes(obj: &JsValue, key: &str) -> Result<Vec<u8>, JsError> {
    prop_opt_bytes(obj, key)?.ok_or_else(|| JsError::new(&format!("missing {key}")))
}

/// Parse an optional `AlignedValue` JSON argument; absent means the unit value `()`.
fn aligned_from_json(json: Option<String>, label: &str) -> Result<AlignedValue, JsError> {
    match json {
        Some(s) => {
            serde_json::from_str(&s).map_err(|e| JsError::new(&format!("invalid {label}: {e}")))
        }
        None => Ok(AlignedValue {
            value: Default::default(),
            alignment: <()>::alignment(),
        }),
    }
}

fn make_ec_point(x: [u8; 32], y: [u8; 32]) -> Result<JsValue, JsError> {
    let obj = Object::new();
    set_prop(&obj, "x", &Uint8Array::from(&x[..]).into())?;
    set_prop(&obj, "y", &Uint8Array::from(&y[..]).into())?;
    Ok(obj.into())
}

fn convert_prove_output(out: ProveOutput) -> Result<JsValue, JsError> {
    let obj = Object::new();
    set_prop(
        &obj,
        "proofBytes",
        &Uint8Array::from(&out.proof_bytes[..]).into(),
    )?;

    let pis = Array::new();
    for f in out.public_inputs {
        let bytes = crypto::fr_to_le_bytes(f);
        pis.push(&Uint8Array::from(&bytes[..]).into());
    }
    set_prop(&obj, "publicInputs", &pis.into())?;

    let skips = Array::new();
    for opt in out.pi_skips {
        match opt {
            Some(n) => skips.push(&JsValue::from(n as u32)),
            None => skips.push(&JsValue::NULL),
        };
    }
    set_prop(&obj, "piSkips", &skips.into())?;

    Ok(obj.into())
}

// ---------------------------------------------------------------------------
// Crypto primitives
// ---------------------------------------------------------------------------

#[wasm_bindgen(js_name = "transientHash")]
pub fn transient_hash(elems: Array) -> Result<Uint8Array, JsError> {
    let mut frs = Vec::with_capacity(elems.length() as usize);
    for val in elems.iter() {
        let arr: Uint8Array = val
            .dyn_into()
            .map_err(|_| JsError::new("expected Uint8Array element in transientHash"))?;
        frs.push(crypto::fr_from_le_bytes(&arr.to_vec()).map_err(to_js_err)?);
    }
    let h = crypto::transient_hash(&frs);
    Ok(Uint8Array::from(&crypto::fr_to_le_bytes(h)[..]))
}

#[wasm_bindgen(js_name = "hashToField")]
pub fn hash_to_field(data: &[u8]) -> Uint8Array {
    let h = crypto::hash_to_field(data);
    Uint8Array::from(&crypto::fr_to_le_bytes(h)[..])
}

#[wasm_bindgen(js_name = "persistentHash")]
pub fn persistent_hash(data: &[u8]) -> Uint8Array {
    Uint8Array::from(&crypto::persistent_hash(data)[..])
}

#[wasm_bindgen(js_name = "persistentCommit")]
pub fn persistent_commit(data: &[u8], opening: &[u8]) -> Result<Uint8Array, JsError> {
    let open = to_32_bytes(opening, "persistent commit opening")?;
    Ok(Uint8Array::from(&crypto::persistent_commit(data, open)[..]))
}

#[wasm_bindgen(js_name = "upgradeFromTransient")]
pub fn upgrade_from_transient(fr_bytes: &[u8]) -> Result<Uint8Array, JsError> {
    let f = crypto::fr_from_le_bytes(fr_bytes).map_err(to_js_err)?;
    Ok(Uint8Array::from(&crypto::upgrade_from_transient(f)[..]))
}

#[wasm_bindgen(js_name = "degradeToTransient")]
pub fn degrade_to_transient(bytes: &[u8]) -> Result<Uint8Array, JsError> {
    let raw = to_32_bytes(bytes, "persistent hash bytes")?;
    let f = crypto::degrade_to_transient(raw);
    Ok(Uint8Array::from(&crypto::fr_to_le_bytes(f)[..]))
}

#[wasm_bindgen(js_name = "ecNeg")]
pub fn ec_neg(px: &[u8], py: &[u8]) -> Result<JsValue, JsError> {
    let p = (
        crypto::fr_from_le_bytes(px).map_err(to_js_err)?,
        crypto::fr_from_le_bytes(py).map_err(to_js_err)?,
    );
    let (x, y) = crypto::ec_neg(p).map_err(to_js_err)?;
    make_ec_point(crypto::fr_to_le_bytes(x), crypto::fr_to_le_bytes(y))
}

#[wasm_bindgen(js_name = "hashFieldsToCurve")]
pub fn hash_fields_to_curve(elems: Array) -> Result<JsValue, JsError> {
    let mut frs = Vec::with_capacity(elems.length() as usize);
    for val in elems.iter() {
        let arr: Uint8Array = val
            .dyn_into()
            .map_err(|_| JsError::new("expected Uint8Array element in hashFieldsToCurve"))?;
        frs.push(crypto::fr_from_le_bytes(&arr.to_vec()).map_err(to_js_err)?);
    }
    let (x, y) = crypto::hash_fields_to_curve(&frs);
    make_ec_point(crypto::fr_to_le_bytes(x), crypto::fr_to_le_bytes(y))
}

#[wasm_bindgen(js_name = "ecAdd")]
pub fn ec_add(ax: &[u8], ay: &[u8], bx: &[u8], by: &[u8]) -> Result<JsValue, JsError> {
    let a = (
        crypto::fr_from_le_bytes(ax).map_err(to_js_err)?,
        crypto::fr_from_le_bytes(ay).map_err(to_js_err)?,
    );
    let b = (
        crypto::fr_from_le_bytes(bx).map_err(to_js_err)?,
        crypto::fr_from_le_bytes(by).map_err(to_js_err)?,
    );
    let (x, y) = crypto::ec_add(a, b).map_err(to_js_err)?;
    make_ec_point(crypto::fr_to_le_bytes(x), crypto::fr_to_le_bytes(y))
}

#[wasm_bindgen(js_name = "ecMul")]
pub fn ec_mul(px: &[u8], py: &[u8], scalar: &[u8]) -> Result<JsValue, JsError> {
    let p = (
        crypto::fr_from_le_bytes(px).map_err(to_js_err)?,
        crypto::fr_from_le_bytes(py).map_err(to_js_err)?,
    );
    let s = crypto::embedded_fr_from_le_bytes(scalar).map_err(to_js_err)?;
    let (x, y) = crypto::ec_mul(p, s).map_err(to_js_err)?;
    make_ec_point(crypto::fr_to_le_bytes(x), crypto::fr_to_le_bytes(y))
}

#[wasm_bindgen(js_name = "ecMulGenerator")]
pub fn ec_mul_generator(scalar: &[u8]) -> Result<JsValue, JsError> {
    let s = crypto::embedded_fr_from_le_bytes(scalar).map_err(to_js_err)?;
    let (x, y) = crypto::ec_mul_generator(s);
    make_ec_point(crypto::fr_to_le_bytes(x), crypto::fr_to_le_bytes(y))
}

#[wasm_bindgen(js_name = "sampleCommCommRand")]
pub fn sample_comm_comm_rand() -> Uint8Array {
    let r = crypto::sample_communication_commitment_randomness();
    Uint8Array::from(&crypto::fr_to_le_bytes(r)[..])
}

/// The communication commitment the ledger derives from `(input, output, rand)`.
#[wasm_bindgen(js_name = "communicationCommitment")]
pub fn communication_commitment(
    input_json: Option<String>,
    output_json: Option<String>,
    comm_comm_rand: &[u8],
) -> Result<Uint8Array, JsError> {
    let input = aligned_from_json(input_json, "inputJson")?;
    let output = aligned_from_json(output_json, "outputJson")?;
    let rand = crypto::fr_from_le_bytes(comm_comm_rand).map_err(to_js_err)?;
    let comm = crypto::communication_commitment(input, output, rand);
    Ok(Uint8Array::from(&crypto::fr_to_le_bytes(comm)[..]))
}

#[wasm_bindgen(js_name = "sampleSigningKey")]
pub fn sample_signing_key() -> Result<Uint8Array, JsError> {
    let sk = crypto::sample_signing_key().map_err(to_js_err)?;
    Ok(Uint8Array::from(&sk[..]))
}

#[wasm_bindgen(js_name = "signatureVerifyingKey")]
pub fn signature_verifying_key(signing_key: &[u8]) -> Result<Uint8Array, JsError> {
    let vk = crypto::signature_verifying_key(signing_key).map_err(to_js_err)?;
    Ok(Uint8Array::from(&vk[..]))
}

#[wasm_bindgen(js_name = "signData")]
pub fn sign_data(signing_key: &[u8], message: &[u8]) -> Result<Uint8Array, JsError> {
    let sig = crypto::sign_data(signing_key, message).map_err(to_js_err)?;
    Ok(Uint8Array::from(&sig[..]))
}

#[wasm_bindgen(js_name = "verifySignature")]
pub fn verify_signature(
    verifying_key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> Result<bool, JsError> {
    crypto::verify_signature(verifying_key, message, signature).map_err(to_js_err)
}

// ---------------------------------------------------------------------------
// Impact VM & StateValue
// ---------------------------------------------------------------------------

#[wasm_bindgen(js_name = "emptyStateValueBytes")]
pub fn empty_state_value_bytes() -> Result<Uint8Array, JsError> {
    let bytes = serialize_state_value(&empty_state_value()).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

#[wasm_bindgen(js_name = "stateValueCounterBytes")]
pub fn state_value_counter_bytes(value: u64) -> Result<Uint8Array, JsError> {
    let bytes = serialize_state_value(&state_value_counter(value)).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

#[wasm_bindgen(js_name = "stateValueArrayBytes")]
pub fn state_value_array_bytes(items: Array) -> Result<Uint8Array, JsError> {
    let mut decoded = Vec::with_capacity(items.length() as usize);
    for val in items.iter() {
        let arr: Uint8Array = val
            .dyn_into()
            .map_err(|_| JsError::new("expected Uint8Array element in stateValueArrayBytes"))?;
        decoded.push(deserialize_state_value(&arr.to_vec()).map_err(to_js_err)?);
    }
    let bytes = serialize_state_value(&state_value_array(decoded)).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

#[wasm_bindgen(js_name = "readCounterAtBytes")]
pub fn read_counter_at_bytes(state_bytes: &[u8], index: u32) -> Result<u64, JsError> {
    let state = deserialize_state_value(state_bytes).map_err(to_js_err)?;
    read_counter_at(&state, index as usize).map_err(to_js_err)
}

/// Run gather-mode ops at `address`; `caller` sets `kernel.caller` for a claimed callee.
#[wasm_bindgen(js_name = "queryGatherJson")]
pub fn query_gather_json(
    state_bytes: &[u8],
    address: &[u8],
    ops_json: &str,
    caller: Option<Vec<u8>>,
) -> Result<JsValue, JsError> {
    let addr = to_32_bytes(address, "contract address")?;
    let caller = caller.map(|c| to_32_bytes(&c, "caller")).transpose()?;
    let out = vm::query_gather_json(state_bytes, addr, caller, ops_json).map_err(to_js_err)?;
    let reads_json = serde_json::to_string(&out.reads).map_err(|e| JsError::new(&e.to_string()))?;

    let gas = Object::new();
    set_prop(
        &gas,
        "readTimePs",
        &BigInt::from(out.gas.read_time_ps).into(),
    )?;
    set_prop(
        &gas,
        "computeTimePs",
        &BigInt::from(out.gas.compute_time_ps).into(),
    )?;
    set_prop(
        &gas,
        "bytesWritten",
        &BigInt::from(out.gas.bytes_written).into(),
    )?;
    set_prop(
        &gas,
        "bytesDeleted",
        &BigInt::from(out.gas.bytes_deleted).into(),
    )?;

    let obj = Object::new();
    set_prop(
        &obj,
        "stateBytes",
        &Uint8Array::from(&out.state_bytes[..]).into(),
    )?;
    set_prop(
        &obj,
        "verifiedOpsJson",
        &JsValue::from_str(&out.verified_ops_json),
    )?;
    set_prop(&obj, "readsJson", &JsValue::from_str(&reads_json))?;
    set_prop(&obj, "gas", &gas.into())?;
    Ok(obj.into())
}

// ---------------------------------------------------------------------------
// ZKIR Prover & Verifier
// ---------------------------------------------------------------------------

#[wasm_bindgen(js_name = "irK")]
pub fn ir_k(ir_bytes: &[u8]) -> Result<u32, JsError> {
    let k = prover::ir_k(ir_bytes).map_err(to_js_err)?;
    Ok(u32::from(k))
}

#[wasm_bindgen(js_name = "jsonIrToBinary")]
pub fn json_ir_to_binary(json: &str) -> Result<Uint8Array, JsError> {
    let bytes = prover::json_ir_to_binary(json).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

#[wasm_bindgen(js_name = "buildContractProofPreimageBytes")]
pub fn build_contract_proof_preimage_bytes(
    input_json: Option<String>,
    output_json: Option<String>,
    private_transcript_outputs_json: Option<String>,
    verified_ops_json: &str,
    binding_input: Option<Vec<u8>>,
    comm_comm_rand: Option<Vec<u8>>,
    key_location: String,
) -> Result<Uint8Array, JsError> {
    let empty_aligned = || AlignedValue {
        value: Default::default(),
        alignment: <()>::alignment(),
    };
    let arg_in: AlignedValue = match input_json {
        Some(s) => serde_json::from_str(&s)
            .map_err(|e| JsError::new(&format!("invalid inputJson: {e}")))?,
        None => empty_aligned(),
    };
    let arg_out: AlignedValue = match output_json {
        Some(s) => serde_json::from_str(&s)
            .map_err(|e| JsError::new(&format!("invalid outputJson: {e}")))?,
        None => empty_aligned(),
    };
    let private_outputs: Vec<AlignedValue> = match private_transcript_outputs_json {
        Some(s) => serde_json::from_str(&s)
            .map_err(|e| JsError::new(&format!("invalid privateTranscriptOutputsJson: {e}")))?,
        None => Vec::new(),
    };
    let verified_ops: Vec<VerifyOp> = serde_json::from_str(verified_ops_json)
        .map_err(|e| JsError::new(&format!("invalid verifiedOpsJson: {e}")))?;
    let bi = match binding_input {
        Some(b) => crypto::fr_from_le_bytes(&b).map_err(to_js_err)?,
        None => Default::default(),
    };
    let rand = match comm_comm_rand {
        Some(b) => crypto::fr_from_le_bytes(&b).map_err(to_js_err)?,
        None => crypto::sample_communication_commitment_randomness(),
    };

    let preimage = build_contract_proof_preimage(&ContractProofData {
        input: arg_in,
        output: arg_out,
        private_transcript_outputs: private_outputs,
        public_transcript_ops: verified_ops,
        binding_input: bi,
        comm_comm_rand: rand,
        key_location,
    });
    let bytes = serialize_preimage(&preimage).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

#[wasm_bindgen(js_name = "checkPreimage")]
pub fn check_preimage(preimage_bytes: &[u8], ir_bytes: &[u8]) -> Result<Array, JsError> {
    let skips = prover::check_preimage(preimage_bytes, ir_bytes).map_err(to_js_err)?;
    let out = Array::new();
    for opt in skips {
        match opt {
            Some(n) => out.push(&JsValue::from(n as u32)),
            None => out.push(&JsValue::NULL),
        };
    }
    Ok(out)
}

#[wasm_bindgen(js_name = "verifyProof")]
pub fn verify_proof(
    proof_bytes: &[u8],
    vk_bytes: &[u8],
    public_inputs: Array,
) -> Result<bool, JsError> {
    let mut pis = Vec::with_capacity(public_inputs.length() as usize);
    for val in public_inputs.iter() {
        let arr: Uint8Array = val
            .dyn_into()
            .map_err(|_| JsError::new("expected Uint8Array element in publicInputs"))?;
        pis.push(crypto::fr_from_le_bytes(&arr.to_vec()).map_err(to_js_err)?);
    }
    match prover::verify_proof(proof_bytes, vk_bytes, &pis) {
        Ok(()) => Ok(true),
        Err(MidnightError::Verification(_)) => Ok(false),
        Err(other) => Err(to_js_err(other)),
    }
}

#[wasm_bindgen(js_name = "generateUnsafeTestParams")]
pub fn generate_unsafe_test_params(k: u32) -> Result<Uint8Array, JsError> {
    let k_u8 = u8::try_from(k).map_err(|_| JsError::new(&format!("k out of range: {k}")))?;
    let bytes = prover::generate_unsafe_test_params(k_u8).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

/// Test-only, insecure KZG SRS up to degree `maxK`.
#[wasm_bindgen(js_name = "generateTestSrs")]
pub fn generate_test_srs(max_k: u32) -> Result<Uint8Array, JsError> {
    let max_k =
        u8::try_from(max_k).map_err(|_| JsError::new(&format!("maxK out of range: {max_k}")))?;
    let bytes = prover::generate_test_srs(max_k).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

/// Test-only: params for degree `k` cut from a `generateTestSrs` SRS.
#[wasm_bindgen(js_name = "downsizeTestSrs")]
pub fn downsize_test_srs(srs: &[u8], k: u32) -> Result<Uint8Array, JsError> {
    let k = u8::try_from(k).map_err(|_| JsError::new(&format!("k out of range: {k}")))?;
    let bytes = prover::downsize_test_srs(srs, k).map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

#[wasm_bindgen(js_name = "verifyProofWithParams")]
pub fn verify_proof_with_params(
    proof_bytes: &[u8],
    vk_bytes: &[u8],
    public_inputs: Array,
    params_bytes: &[u8],
) -> Result<bool, JsError> {
    let mut pis = Vec::with_capacity(public_inputs.length() as usize);
    for val in public_inputs.iter() {
        let arr: Uint8Array = val
            .dyn_into()
            .map_err(|_| JsError::new("expected Uint8Array element in publicInputs"))?;
        pis.push(crypto::fr_from_le_bytes(&arr.to_vec()).map_err(to_js_err)?);
    }
    match prover::verify_proof_with_params(proof_bytes, vk_bytes, &pis, params_bytes) {
        Ok(()) => Ok(true),
        Err(MidnightError::Verification(_)) => Ok(false),
        Err(other) => Err(to_js_err(other)),
    }
}

/// Browser/Edge WASM Halo2 prover handle with in-memory KZG SRS cache.
#[wasm_bindgen]
#[derive(Default)]
pub struct WasmProverHandle {
    inner: NativeProver,
}

#[wasm_bindgen]
impl WasmProverHandle {
    #[wasm_bindgen(constructor)]
    pub fn new() -> Self {
        Self::default()
    }

    #[wasm_bindgen(js_name = "insertParams")]
    pub fn insert_params(&self, k: u32, raw_bytes: &[u8]) -> Result<(), JsError> {
        let k_u8 = u8::try_from(k).map_err(|_| JsError::new(&format!("k out of range: {k}")))?;
        self.inner.insert_params(k_u8, raw_bytes).map_err(to_js_err)
    }

    #[wasm_bindgen(js_name = "registerKey")]
    pub fn register_key(
        &self,
        key_location: String,
        prover_key: &[u8],
        verifier_key: &[u8],
        ir_source: &[u8],
    ) {
        self.inner.register_key(
            key_location,
            prover_key.to_vec(),
            verifier_key.to_vec(),
            ir_source.to_vec(),
        );
    }

    #[wasm_bindgen(js_name = "proveWithMaterial")]
    pub fn prove_with_material(
        &self,
        preimage_bytes: &[u8],
        prover_key_bytes: &[u8],
        ir_bytes: &[u8],
        overwrite_binding_input: Option<Vec<u8>>,
    ) -> Result<JsValue, JsError> {
        let bi = overwrite_binding_input
            .as_deref()
            .map(crypto::fr_from_le_bytes)
            .transpose()
            .map_err(to_js_err)?;
        let out = self
            .inner
            .prove_with_material(preimage_bytes, prover_key_bytes, ir_bytes, bi)
            .map_err(to_js_err)?;
        convert_prove_output(out)
    }

    #[wasm_bindgen(js_name = "proveRegistered")]
    pub fn prove_registered(
        &self,
        preimage_bytes: &[u8],
        key_location: &str,
        overwrite_binding_input: Option<Vec<u8>>,
    ) -> Result<JsValue, JsError> {
        let bi = overwrite_binding_input
            .as_deref()
            .map(crypto::fr_from_le_bytes)
            .transpose()
            .map_err(to_js_err)?;
        let out = self
            .inner
            .prove_registered(preimage_bytes, key_location, bi)
            .map_err(to_js_err)?;
        convert_prove_output(out)
    }

    #[wasm_bindgen(js_name = "compileKeys")]
    pub fn compile_keys(&self, ir_bytes: &[u8]) -> Result<JsValue, JsError> {
        let (pk, vk, k) = self.inner.compile_keys(ir_bytes).map_err(to_js_err)?;
        let obj = Object::new();
        set_prop(&obj, "proverKey", &Uint8Array::from(&pk[..]).into())?;
        set_prop(&obj, "verifierKey", &Uint8Array::from(&vk[..]).into())?;
        set_prop(&obj, "k", &JsValue::from(u32::from(k)))?;
        Ok(obj.into())
    }

    #[wasm_bindgen(js_name = "proveTx")]
    pub fn prove_tx(&self, unproven_tx_bytes: &[u8]) -> Result<JsValue, JsError> {
        let proven = tx::prove_tx(&self.inner, unproven_tx_bytes).map_err(to_js_err)?;
        let obj = Object::new();
        set_prop(
            &obj,
            "txBytes",
            &Uint8Array::from(&proven.tx_bytes[..]).into(),
        )?;
        set_prop(
            &obj,
            "txHash",
            &Uint8Array::from(&proven.tx_hash[..]).into(),
        )?;
        Ok(obj.into())
    }
}

// ---------------------------------------------------------------------------
// Midnight Ledger v9 Transactions & Local Ledger
// ---------------------------------------------------------------------------

#[wasm_bindgen(js_name = "buildDeployTx")]
pub fn build_deploy_tx(
    network_id: &str,
    initial_state_bytes: &[u8],
    op_names: Array,
    op_verifier_keys: Array,
    ttl_secs: u64,
) -> Result<JsValue, JsError> {
    if op_names.length() != op_verifier_keys.length() {
        return Err(JsError::new(
            "opNames and opVerifierKeys must have equal length",
        ));
    }
    let mut ops = Vec::with_capacity(op_names.length() as usize);
    for i in 0..op_names.length() {
        let name = op_names
            .get(i)
            .as_string()
            .ok_or_else(|| JsError::new("expected string in opNames"))?;
        let vk: Uint8Array = op_verifier_keys
            .get(i)
            .dyn_into()
            .map_err(|_| JsError::new("expected Uint8Array in opVerifierKeys"))?;
        ops.push((name, vk.to_vec()));
    }
    let built =
        tx::build_deploy_tx(network_id, initial_state_bytes, &ops, ttl_secs).map_err(to_js_err)?;
    let obj = Object::new();
    set_prop(
        &obj,
        "contractAddress",
        &Uint8Array::from(&built.contract_address[..]).into(),
    )?;
    set_prop(
        &obj,
        "txBytes",
        &Uint8Array::from(&built.tx_bytes[..]).into(),
    )?;
    set_prop(&obj, "txHash", &Uint8Array::from(&built.tx_hash[..]).into())?;
    Ok(obj.into())
}

fn contract_call_input(call: &JsValue) -> Result<ContractCallInput, JsError> {
    let private_transcript_outputs: Vec<AlignedValue> =
        match prop_opt_string(call, "privateTranscriptOutputsJson")? {
            Some(s) => serde_json::from_str(&s)
                .map_err(|e| JsError::new(&format!("invalid privateTranscriptOutputsJson: {e}")))?,
            None => Vec::new(),
        };
    let verified_ops: Vec<VerifyOp> = serde_json::from_str(&prop_string(call, "verifiedOpsJson")?)
        .map_err(|e| JsError::new(&format!("invalid verifiedOpsJson: {e}")))?;
    let comm_comm_rand = match prop_opt_bytes(call, "commCommRand")? {
        Some(b) => crypto::fr_from_le_bytes(&b).map_err(to_js_err)?,
        None => crypto::sample_communication_commitment_randomness(),
    };
    Ok(ContractCallInput {
        contract_address: to_32_bytes(&prop_bytes(call, "contractAddress")?, "contractAddress")?,
        entry_point: prop_string(call, "entryPoint")?,
        contract_state_bytes: prop_bytes(call, "contractStateBytes")?,
        verifier_key_bytes: prop_bytes(call, "verifierKeyBytes")?,
        verified_ops,
        input: aligned_from_json(prop_opt_string(call, "inputJson")?, "inputJson")?,
        output: aligned_from_json(prop_opt_string(call, "outputJson")?, "outputJson")?,
        private_transcript_outputs,
        comm_comm_rand,
        key_location: prop_string(call, "keyLocation")?,
    })
}

/// Build an unproven transaction; `calls[0]` is the root caller, callees follow in pre-order.
#[wasm_bindgen(js_name = "buildCallsTx")]
pub fn build_calls_tx(
    network_id: String,
    ttl_secs: u64,
    calls: Array,
) -> Result<Uint8Array, JsError> {
    let calls = calls
        .iter()
        .map(|call| contract_call_input(&call))
        .collect::<Result<Vec<_>, _>>()?;
    let bytes = tx::build_calls_tx(&CallsTxInput {
        network_id,
        ttl_secs,
        calls,
    })
    .map_err(to_js_err)?;
    Ok(Uint8Array::from(&bytes[..]))
}

#[wasm_bindgen(js_name = "txHash")]
pub fn tx_hash(sealed_tx_bytes: &[u8]) -> Result<Uint8Array, JsError> {
    let hash = tx::tx_hash(sealed_tx_bytes).map_err(to_js_err)?;
    Ok(Uint8Array::from(&hash[..]))
}

/// In-memory Midnight v9 `LedgerState` handle for zero-Docker transaction verification & execution.
#[wasm_bindgen]
pub struct LocalLedgerHandle {
    inner: LocalLedger,
}

#[wasm_bindgen]
impl LocalLedgerHandle {
    #[wasm_bindgen(constructor)]
    pub fn new(network_id: String) -> Self {
        Self {
            inner: LocalLedger::new(network_id),
        }
    }

    /// With `testSrs`, contract proofs are verified against it and `verifyProofs` is ignored.
    #[wasm_bindgen(js_name = "applyTx")]
    pub fn apply_tx(
        &self,
        sealed_tx_bytes: &[u8],
        now_secs: u64,
        verify_proofs: bool,
        enforce_balancing: bool,
        test_srs: Option<Vec<u8>>,
    ) -> Result<JsValue, JsError> {
        let proofs = match test_srs {
            Some(srs) => ProofVerification::test_srs(&srs).map_err(to_js_err)?,
            None if verify_proofs => ProofVerification::MidnightParams,
            None => ProofVerification::Skip,
        };
        let res = self
            .inner
            .apply_tx(sealed_tx_bytes, now_secs, &proofs, enforce_balancing)
            .map_err(to_js_err)?;
        let obj = Object::new();
        set_prop(&obj, "txHash", &Uint8Array::from(&res.tx_hash[..]).into())?;
        set_prop(&obj, "status", &JsValue::from_str(res.status.as_str()))?;
        if let Some(err) = res.error {
            set_prop(&obj, "error", &JsValue::from_str(&err))?;
        }
        Ok(obj.into())
    }

    #[wasm_bindgen(js_name = "contractStateBytes")]
    pub fn contract_state_bytes(
        &self,
        contract_address: &[u8],
    ) -> Result<Option<Uint8Array>, JsError> {
        let addr = to_32_bytes(contract_address, "contractAddress")?;
        let state = self.inner.contract_state_bytes(addr).map_err(to_js_err)?;
        Ok(state.map(|b| Uint8Array::from(&b[..])))
    }
}
