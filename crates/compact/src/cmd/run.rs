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

use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;

use clap::Args;
use compact_driver::status::{SilentStatusReporter, StatusReporter, TermStatusReporter};
use compact_ir::{CircuitKind, ContractBundle};
use midnight_core::crypto;
use midnight_core::prover::{
    NativeProver, check_preimage, generate_unsafe_test_params, ir_k, serialize_preimage,
    verify_proof, verify_proof_with_params,
};
use midnight_runtime::{
    MissingWitnessInfo, RehearsalOptions, RuntimeError, initial_state_for_bundle,
};
use miette::{IntoDiagnostic, miette};
use serde_json::{Map as JsonMap, Value as JsonValue, json};

use crate::cli_value::{
    build_witness_map, format_type, format_typed_value, format_witness_sig, parse_args,
    parse_hex_32, summarize_ledger, value_to_json,
};
use crate::runtime_io::{LoadedContract, load_state_file, save_state_file};

#[derive(Debug, Clone, PartialEq, Eq, Args)]
pub struct RunArgs {
    /// Path to a build directory, `contract.ir.json`, or `.compact` source file
    pub contract: PathBuf,

    /// Name of the exported circuit to rehearse
    pub circuit: String,

    /// Positional circuit arguments (primitives as plain values, structs/vectors as JSON)
    pub args: Vec<String>,

    /// Constructor arguments used when initializing fresh state (repeatable, in parameter order)
    #[arg(long = "ctor-arg")]
    pub ctor_args: Vec<String>,

    /// Supply a witness return value (`NAME=VALUE`, repeatable)
    #[arg(short = 'w', long = "witness")]
    pub witnesses: Vec<String>,

    /// JSON file mapping witness names to return values
    #[arg(long = "witness-file")]
    pub witness_file: Option<PathBuf>,

    /// Load existing serialized contract state from this file instead of running constructor
    #[arg(long)]
    pub state: Option<PathBuf>,

    /// Save updated contract state to this file after rehearsal succeeds
    #[arg(long)]
    pub save_state: Option<PathBuf>,

    /// Load state from this file if it exists (otherwise run constructor) and save updated state back
    #[arg(long, conflicts_with_all = ["state", "save_state"])]
    pub persist: Option<PathBuf>,

    /// Simulated 32-byte contract address (hex, defaults to all zeros)
    #[arg(long)]
    pub contract_address: Option<String>,

    /// Simulated 32-byte coin public key (hex, defaults to all zeros)
    #[arg(long)]
    pub coin_public_key: Option<String>,

    /// Simulated block timestamp in Unix seconds (for `blockTime*` assertions)
    #[arg(long)]
    pub block_time: Option<u64>,

    /// Check the generated `ProofPreimage` against the circuit's `.bzkir`
    #[arg(long)]
    pub check: bool,

    /// Generate and verify a Halo2 proof locally in-process
    #[arg(long)]
    pub prove: bool,

    /// Use an ephemeral offline test SRS for `--prove` (no KZG download or prebuilt `keys/` needed)
    #[arg(long)]
    pub test_srs: bool,

    /// Suppress Cargo-style progress lines on stderr
    #[arg(short = 'q', long)]
    pub quiet: bool,

    /// Emit machine-readable JSON to stdout
    #[arg(long)]
    pub json: bool,
}

impl RunArgs {
    pub fn exec(self) -> miette::Result<()> {
        let out = if self.quiet || self.json {
            let reporter = SilentStatusReporter;
            execute_run(&self, &reporter)?
        } else {
            let reporter = TermStatusReporter::new();
            execute_run(&self, &reporter)?
        };
        print!("{out}");
        Ok(())
    }
}

/// Rehearse an exported Compact circuit via `midnight-runtime` and return formatted stdout.
pub fn execute_run(args: &RunArgs, reporter: &dyn StatusReporter) -> miette::Result<String> {
    let loaded = LoadedContract::load(&args.contract)?;
    let bundle = loaded.runtime.bundle();

    let circuit = bundle.circuit(&args.circuit).ok_or_else(|| {
        let names: Vec<&str> = bundle.circuits.iter().map(|c| c.name.as_str()).collect();
        miette!(
            "unknown circuit `{}` (available circuits: {})",
            args.circuit,
            if names.is_empty() {
                "<none>".to_owned()
            } else {
                names.join(", ")
            }
        )
    })?;

    if circuit.kind == CircuitKind::Pure {
        return Err(miette!(
            "circuit `{}` is a pure circuit (use `compact pure` to run pure circuits)",
            args.circuit
        ));
    }

    let contract_address = match &args.contract_address {
        Some(hex) => parse_hex_32(hex, "contract-address")?,
        None => [0u8; 32],
    };
    let coin_public_key = match &args.coin_public_key {
        Some(hex) => parse_hex_32(hex, "coin-public-key")?,
        None => [0u8; 32],
    };

    let mut witness_map = build_witness_map(bundle, args.witness_file.as_deref(), &args.witnesses)?;

    let call_args = parse_args(&circuit.name, &circuit.params, &args.args)?;
    let opts = RehearsalOptions {
        contract_address,
        coin_public_key,
        caller: None,
        block_time_secs: args.block_time,
        resolver: None,
    };

    // Initialize or load contract state.
    let load_path = args
        .state
        .as_deref()
        .or_else(|| args.persist.as_deref().filter(|p| p.is_file()));
    let initial_state = if let Some(state_path) = load_path {
        load_state_file(state_path)?
    } else {
        let ctor_params = bundle
            .constructor
            .as_ref()
            .map(|c| c.params.as_slice())
            .unwrap_or(&[]);
        let ctor_vals = parse_args("constructor", ctor_params, &args.ctor_args)?;
        match loaded.runtime.initial_state(
            &ctor_vals,
            &mut witness_map,
            contract_address,
            coin_public_key,
        ) {
            Ok(state) => state,
            Err(RuntimeError::MissingWitness(first)) => {
                let mut missing = loaded
                    .runtime
                    .dry_run_missing_witnesses_constructor(
                        &ctor_vals,
                        &mut witness_map,
                        contract_address,
                        coin_public_key,
                    )
                    .unwrap_or_default();
                if let Ok(base) = initial_state_for_bundle(bundle)
                    && let Ok(circuit_missing) = loaded.runtime.dry_run_missing_witnesses(
                        &circuit.name,
                        &call_args,
                        base,
                        &mut witness_map,
                        &opts,
                    )
                {
                    merge_missing_witnesses(&mut missing, circuit_missing);
                }
                return Err(format_missing_witnesses(
                    bundle,
                    &circuit.name,
                    &first,
                    &missing,
                ));
            }
            Err(e) => return Err(enrich_runtime_error(&circuit.name, e)),
        }
    };

    let before_ledger = summarize_ledger(&loaded.runtime.ledger(&initial_state));

    let time_suffix = args
        .block_time
        .map(|t| format!(" (block_time={t})"))
        .unwrap_or_default();
    reporter.status("Rehearsing", &format!("{}{time_suffix}", circuit.name));

    let dry_run_state = initial_state.clone();
    let res = match loaded.runtime.rehearse(
        &circuit.name,
        &call_args,
        initial_state,
        &mut witness_map,
        &opts,
    ) {
        Ok(r) => r,
        Err(RuntimeError::MissingWitness(first)) => {
            let missing = loaded
                .runtime
                .dry_run_missing_witnesses(
                    &circuit.name,
                    &call_args,
                    dry_run_state,
                    &mut witness_map,
                    &opts,
                )
                .unwrap_or_default();
            return Err(format_missing_witnesses(
                bundle,
                &circuit.name,
                &first,
                &missing,
            ));
        }
        Err(e) => return Err(enrich_runtime_error(&circuit.name, e)),
    };

    let after_ledger = summarize_ledger(&loaded.runtime.ledger(&res.final_state));

    // Optional ZKIR preimage check & Halo2 proof generation/verification.
    let mut zkir_checked = false;
    let mut zkir_k: Option<u8> = None;
    let mut proof_bytes_len: Option<usize> = None;
    let mut proof_verified = false;

    if args.check || args.prove {
        let bzkir = loaded.bzkir_for(&circuit.name).ok_or_else(|| {
            miette!(
                "no `.bzkir` found for circuit `{}` (pass a `.compact` file or build directory with `zkir/{}.bzkir`)",
                circuit.name,
                circuit.name
            )
        })?;
        let k = ir_k(bzkir).into_diagnostic()?;
        zkir_k = Some(k);

        let comm_rand = crypto::sample_communication_commitment_randomness();
        let binding_input = crypto::fr_from_le_bytes(&[]).into_diagnostic()?;
        let preimage = res.to_proof_preimage(&circuit.name, binding_input, comm_rand);
        let preimage_bytes = serialize_preimage(&preimage).into_diagnostic()?;

        if args.check {
            reporter.status(
                "Checking",
                &format!("{} ZKIR preimage (k={k})", circuit.name),
            );
            let skips = check_preimage(&preimage_bytes, bzkir).into_diagnostic()?;
            zkir_checked = true;
            reporter.status(
                "Checked",
                &format!("{} ZKIR ok ({} skipped PIs)", circuit.name, skips.len()),
            );
        }

        if args.prove {
            let started = Instant::now();
            let prover = NativeProver::new();

            let (proof, verified_label) = if args.test_srs {
                reporter.status(
                    "Proving",
                    &format!("{} (Halo2, k={k}, test-srs)", circuit.name),
                );
                let srs = generate_unsafe_test_params(k).into_diagnostic()?;
                prover.insert_params(k, &srs).into_diagnostic()?;
                let (pk, vk, _) = prover.compile_keys(bzkir).into_diagnostic()?;
                let proof = prover
                    .prove_with_material(&preimage_bytes, &pk, bzkir, None)
                    .into_diagnostic()?;
                verify_proof_with_params(&proof.proof_bytes, &vk, &proof.public_inputs, &srs)
                    .into_diagnostic()?;
                (proof, "test-srs")
            } else {
                let pk = loaded.read_key_file(&circuit.name, "prover")?.ok_or_else(|| {
                    miette!(
                        "missing `keys/{}.prover` (run `compact build` without `--skip-zk`, or pass `--test-srs` for offline test proving)",
                        circuit.name
                    )
                })?;
                let vk = loaded.read_key_file(&circuit.name, "verifier")?.ok_or_else(|| {
                    miette!(
                        "missing `keys/{}.verifier` (run `compact build` without `--skip-zk`, or pass `--test-srs` for offline test proving)",
                        circuit.name
                    )
                })?;
                reporter.status("Proving", &format!("{} (Halo2, k={k})", circuit.name));
                let proof = prover
                    .prove_with_material(&preimage_bytes, &pk, bzkir, None)
                    .into_diagnostic()?;
                verify_proof(&proof.proof_bytes, &vk, &proof.public_inputs).into_diagnostic()?;
                (proof, "keys")
            };

            let elapsed = started.elapsed().as_secs_f64();
            proof_bytes_len = Some(proof.proof_bytes.len());
            proof_verified = true;
            reporter.status(
                "Verified",
                &format!(
                    "{} Halo2 proof ({} B, {verified_label}) in {elapsed:.2}s",
                    circuit.name,
                    proof.proof_bytes.len()
                ),
            );
        }
    }

    if let Some(save_path) = args.save_state.as_deref().or(args.persist.as_deref()) {
        save_state_file(save_path, &res.final_state)?;
    }

    // Build ledger diff rows.
    let diff_rows: Vec<(&str, &str, &str)> = before_ledger
        .iter()
        .zip(after_ledger.iter())
        .filter(|((_, before), (_, after))| before != after)
        .map(|((name, before), (_, after))| (name.as_str(), before.as_str(), after.as_str()))
        .collect();

    if args.json {
        let mut ledger_after = JsonMap::new();
        for (k, v) in &after_ledger {
            ledger_after.insert(k.clone(), JsonValue::String(v.clone()));
        }
        let ledger_diff: Vec<JsonValue> = diff_rows
            .iter()
            .map(|(name, before, after)| json!({ "field": name, "before": before, "after": after }))
            .collect();
        let events: Vec<String> = res.events.iter().map(|e| format!("{e:?}")).collect();
        let payload = json!({
            "circuit": circuit.name,
            "return_type": format_type(&circuit.ret_type),
            "output": value_to_json(&res.output),
            "impact_vm_ops": res.verified_ops.len(),
            "gas": {
                "read_time_ps": res.gas.read_time_ps,
                "compute_time_ps": res.gas.compute_time_ps,
                "bytes_written": res.gas.bytes_written,
                "bytes_deleted": res.gas.bytes_deleted,
            },
            "events": events,
            "ledger": ledger_after,
            "ledger_diff": ledger_diff,
            "zkir_checked": zkir_checked,
            "k": zkir_k,
            "proof_bytes": proof_bytes_len,
            "proof_verified": proof_verified,
        });
        let mut s = serde_json::to_string_pretty(&payload).into_diagnostic()?;
        s.push('\n');
        return Ok(s);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "Result: {}",
        format_typed_value(&circuit.ret_type, &res.output)
    );
    let _ = writeln!(
        out,
        "Gas:    read={:.2}ms  compute={:.2}ms  write={}B  del={}B  ops={}",
        res.gas.read_time_ps as f64 / 1e9,
        res.gas.compute_time_ps as f64 / 1e9,
        res.gas.bytes_written,
        res.gas.bytes_deleted,
        res.verified_ops.len()
    );

    if !res.events.is_empty() {
        let _ = writeln!(out, "\nEvents ({}):", res.events.len());
        for (i, ev) in res.events.iter().enumerate() {
            let _ = writeln!(out, "  [{i}] {ev:?}");
        }
    }

    if !diff_rows.is_empty() {
        out.push_str("\nLedger Diff:\n");
        for (name, before, after) in diff_rows {
            let _ = writeln!(out, "  {name}: {before} -> {after}");
        }
    } else if !after_ledger.is_empty() {
        out.push_str("\nLedger State (unchanged):\n");
        for (name, val) in &after_ledger {
            let _ = writeln!(out, "  {name}: {val}");
        }
    }

    Ok(out)
}

fn merge_missing_witnesses(acc: &mut Vec<MissingWitnessInfo>, extra: Vec<MissingWitnessInfo>) {
    for item in extra {
        if let Some(existing) = acc.iter_mut().find(|m| m.name == item.name) {
            if !item.conditional {
                existing.conditional = false;
            }
        } else {
            acc.push(item);
        }
    }
}

fn format_missing_witnesses(
    bundle: &ContractBundle,
    circuit: &str,
    first_name: &str,
    discovered: &[MissingWitnessInfo],
) -> miette::Report {
    let mut items: Vec<MissingWitnessInfo> = discovered.to_vec();
    if items.is_empty() {
        items.push(MissingWitnessInfo {
            name: first_name.to_owned(),
            conditional: false,
        });
    }

    let lookup_sig = |name: &str| {
        bundle
            .witnesses
            .iter()
            .find(|w| w.name == name)
            .map(format_witness_sig)
            .unwrap_or_else(|| format!("witness {name}(...)"))
    };

    let flags: Vec<String> = items
        .iter()
        .map(|m| format!("--witness {}=<value>", m.name))
        .collect();
    let help_msg = format!(
        "pass `{}` or `--witness-file witnesses.json`",
        flags.join(" ")
    );

    if items.len() == 1 {
        let m = &items[0];
        let sig = lookup_sig(&m.name);
        return miette!(
            help = help_msg,
            "missing witness implementation `{}` while running `{circuit}` ({sig})",
            m.name
        );
    }

    let mut list = String::new();
    for m in &items {
        let sig = lookup_sig(&m.name);
        let suffix = if m.conditional { "  (conditional)" } else { "" };
        let _ = writeln!(list, "  - {sig}{suffix}");
    }
    miette!(
        help = help_msg,
        "missing {} witness implementations while running `{circuit}`:\n{}",
        items.len(),
        list.trim_end()
    )
}

fn enrich_runtime_error(circuit: &str, err: RuntimeError) -> miette::Report {
    match err {
        RuntimeError::AssertionFailed(msg) => {
            miette!(
                help = "rehearsal stopped before proving or submitting",
                "contract assertion failed in `{circuit}`: {msg}"
            )
        }
        other => miette::Report::msg(other.to_string()),
    }
}
