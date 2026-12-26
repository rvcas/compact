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

use std::path::PathBuf;

use clap::Args;
use compact_ir::CircuitKind;
use miette::{IntoDiagnostic, miette};
use serde_json::json;

use crate::cli_value::{format_type, format_typed_value, parse_args, value_to_json};
use crate::runtime_io::LoadedContract;

#[derive(Debug, Clone, PartialEq, Eq, Args)]
pub struct PureArgs {
    /// Path to a build directory, `contract.ir.json`, or `.compact` source file
    pub contract: PathBuf,

    /// Name of the exported `pure circuit` to execute
    pub circuit: String,

    /// Positional circuit arguments (primitives as plain values, structs/vectors as JSON)
    pub args: Vec<String>,

    /// Emit machine-readable JSON to stdout
    #[arg(long)]
    pub json: bool,
}

impl PureArgs {
    pub fn exec(self) -> miette::Result<()> {
        let out = render_pure(&self)?;
        print!("{out}");
        Ok(())
    }
}

/// Execute a pure Compact circuit and return the rendered output (human text or JSON).
pub fn render_pure(args: &PureArgs) -> miette::Result<String> {
    let loaded = LoadedContract::load(&args.contract)?;
    let bundle = loaded.runtime.bundle();

    let circuit = bundle.circuit(&args.circuit).ok_or_else(|| {
        let pure_names: Vec<&str> = bundle
            .circuits
            .iter()
            .filter(|c| c.kind == CircuitKind::Pure)
            .map(|c| c.name.as_str())
            .collect();
        if pure_names.is_empty() {
            miette!(
                "unknown circuit `{}` (contract exports no pure circuits)",
                args.circuit
            )
        } else {
            miette!(
                "unknown circuit `{}` (available pure circuits: {})",
                args.circuit,
                pure_names.join(", ")
            )
        }
    })?;

    if circuit.kind != CircuitKind::Pure {
        return Err(miette!(
            "circuit `{}` is not a pure circuit (use `compact run` to rehearse impure circuits)",
            args.circuit
        ));
    }

    let parsed_args = parse_args(&circuit.name, &circuit.params, &args.args)?;
    let result = loaded
        .runtime
        .call_pure(&circuit.name, &parsed_args)
        .into_diagnostic()?;

    if args.json {
        let payload = json!({
            "circuit": circuit.name,
            "return_type": format_type(&circuit.ret_type),
            "output": value_to_json(&result),
        });
        let mut s = serde_json::to_string_pretty(&payload).into_diagnostic()?;
        s.push('\n');
        return Ok(s);
    }

    Ok(format!(
        "{}\n",
        format_typed_value(&circuit.ret_type, &result)
    ))
}
