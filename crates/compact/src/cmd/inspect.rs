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

use clap::Args;
use compact_ir::CircuitKind;
use midnight_core::prover::ir_k;
use miette::IntoDiagnostic;
use serde::Serialize;

use crate::cli_value::{format_adt, format_params, format_type, format_witness_sig};
use crate::runtime_io::LoadedContract;

#[derive(Debug, Clone, PartialEq, Eq, Args)]
pub struct InspectArgs {
    /// Path to a build directory, `contract.ir.json`, or `.compact` source file
    pub contract: PathBuf,

    /// Emit machine-readable JSON to stdout
    #[arg(long)]
    pub json: bool,
}

impl InspectArgs {
    pub fn exec(self) -> miette::Result<()> {
        let out = render_inspect(&self)?;
        print!("{out}");
        Ok(())
    }
}

#[derive(Serialize)]
struct InspectJson {
    contract: String,
    ir_version: u32,
    ledger: Vec<LedgerFieldJson>,
    constructor: Option<String>,
    circuits: Vec<CircuitJson>,
    witnesses: Vec<String>,
}

#[derive(Serialize)]
struct LedgerFieldJson {
    name: String,
    path: Vec<u32>,
    adt: String,
    exported: bool,
}

#[derive(Serialize)]
struct CircuitJson {
    name: String,
    kind: String,
    signature: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    k: Option<u8>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prover_key_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verifier_key_bytes: Option<u64>,
}

/// Inspect a Compact contract and return the rendered output (human text or JSON).
pub fn render_inspect(args: &InspectArgs) -> miette::Result<String> {
    let loaded = LoadedContract::load(&args.contract)?;
    let bundle = loaded.runtime.bundle();

    if args.json {
        let ledger = bundle
            .ledger
            .iter()
            .map(|f| LedgerFieldJson {
                name: f.name.clone(),
                path: f.path.clone(),
                adt: format_adt(&f.adt),
                exported: f.exported,
            })
            .collect();
        let constructor = bundle
            .constructor
            .as_ref()
            .map(|c| format!("constructor({})", format_params(&c.params)));
        let circuits = bundle
            .circuits
            .iter()
            .map(|c| {
                let kind = match c.kind {
                    CircuitKind::Proof => "proof",
                    CircuitKind::Impure => "impure",
                    CircuitKind::Pure => "pure",
                    CircuitKind::Constructor => "constructor",
                };
                let k = loaded.bzkir_for(&c.name).and_then(|b| ir_k(b).ok());
                CircuitJson {
                    name: c.name.clone(),
                    kind: kind.to_owned(),
                    signature: format!(
                        "{}({}) -> {}",
                        c.name,
                        format_params(&c.params),
                        format_type(&c.ret_type)
                    ),
                    k,
                    prover_key_bytes: loaded.key_file_len(&c.name, "prover"),
                    verifier_key_bytes: loaded.key_file_len(&c.name, "verifier"),
                }
            })
            .collect();
        let witnesses = bundle.witnesses.iter().map(format_witness_sig).collect();

        let payload = InspectJson {
            contract: loaded.display_name,
            ir_version: bundle.format_version,
            ledger,
            constructor,
            circuits,
            witnesses,
        };
        let mut s = serde_json::to_string_pretty(&payload).into_diagnostic()?;
        s.push('\n');
        return Ok(s);
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "Contract: {} (IR v{})",
        loaded.display_name, bundle.format_version
    );

    out.push_str("\nLedger Storage:\n");
    if bundle.ledger.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for field in &bundle.ledger {
            let path_str = field
                .path
                .iter()
                .map(u32::to_string)
                .collect::<Vec<_>>()
                .join(".");
            let vis = if field.exported {
                "exported"
            } else {
                "private"
            };
            let _ = writeln!(
                out,
                "  [{path_str}] {} : {}  ({vis})",
                field.name,
                format_adt(&field.adt)
            );
        }
    }

    out.push_str("\nConstructor:\n");
    match &bundle.constructor {
        Some(ctor) => {
            let _ = writeln!(out, "  constructor({})", format_params(&ctor.params));
        }
        None => {
            out.push_str("  (none — initializes default ADT state)\n");
        }
    }

    out.push_str("\nCircuits:\n");
    if bundle.circuits.is_empty() {
        out.push_str("  (none)\n");
    } else {
        let rows: Vec<(String, String)> = bundle
            .circuits
            .iter()
            .map(|c| {
                let sig = format!(
                    "{}({}) -> {}",
                    c.name,
                    format_params(&c.params),
                    format_type(&c.ret_type)
                );
                let mut meta = vec![
                    match c.kind {
                        CircuitKind::Proof => "proof",
                        CircuitKind::Impure => "impure",
                        CircuitKind::Pure => "pure",
                        CircuitKind::Constructor => "constructor",
                    }
                    .to_owned(),
                ];
                if let Some(k) = loaded.bzkir_for(&c.name).and_then(|b| ir_k(b).ok()) {
                    meta.push(format!("k={k}"));
                }
                if let Some(pk) = loaded.key_file_len(&c.name, "prover") {
                    meta.push(format!("pk={}", format_size(pk)));
                }
                if let Some(vk) = loaded.key_file_len(&c.name, "verifier") {
                    meta.push(format!("vk={}", format_size(vk)));
                }
                (sig, meta.join(", "))
            })
            .collect();
        let width = rows.iter().map(|(sig, _)| sig.len()).max().unwrap_or(0);
        for (sig, meta) in rows {
            let _ = writeln!(out, "  {sig:<width$}  [{meta}]");
        }
    }

    out.push_str("\nWitnesses:\n");
    if bundle.witnesses.is_empty() {
        out.push_str("  (none)\n");
    } else {
        for w in &bundle.witnesses {
            let _ = writeln!(out, "  {}", format_witness_sig(w));
        }
    }

    Ok(out)
}

fn format_size(bytes: u64) -> String {
    if bytes >= 1024 * 1024 {
        format!("{:.1} MiB", bytes as f64 / (1024.0 * 1024.0))
    } else if bytes >= 1024 {
        format!("{:.1} KiB", bytes as f64 / 1024.0)
    } else {
        format!("{bytes} B")
    }
}
