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

//! Contract artifact loading (`out/` directory, `contract.ir.json`, or `.compact` source)
//! and optional state-file persistence for CLI execution commands.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use compact_driver::{OptOptions, compile_ir_in_memory};
use compact_ir::ContractBundle;
use midnight_core::vm::{deserialize_state_value, serialize_state_value};
use midnight_runtime::{ContractRuntime, MemStateValue};
use miette::{Context, IntoDiagnostic, miette};

/// A loaded Compact contract ready for inspection, pure calls, rehearsal, or local proving.
#[derive(Debug, Clone)]
pub struct LoadedContract {
    pub display_name: String,
    pub runtime: ContractRuntime,
    pub bzkir: BTreeMap<String, Vec<u8>>,
    pub keys_dir: Option<PathBuf>,
}

impl LoadedContract {
    /// Load a contract from a build output directory (`out/foo`), a `contract.ir.json` file,
    /// or a `.compact` source file (compiled in memory).
    pub fn load(path: &Path) -> miette::Result<Self> {
        let display_name = path.display().to_string();

        if path.is_dir() {
            let ir_path = path.join("contract").join("contract.ir.json");
            let json = fs::read_to_string(&ir_path)
                .into_diagnostic()
                .wrap_err_with(|| {
                    format!(
                        "failed to read `{}` (build the contract first with `compact build`)",
                        ir_path.display()
                    )
                })?;
            let bundle = ContractBundle::from_json(&json)
                .into_diagnostic()
                .wrap_err_with(|| format!("invalid contract IR in `{}`", ir_path.display()))?;
            let bzkir = load_bzkir_dir(&path.join("zkir"))?;
            let keys_dir = path.join("keys");
            let keys_dir = keys_dir.is_dir().then_some(keys_dir);
            return Ok(Self {
                display_name,
                runtime: ContractRuntime::new(bundle),
                bzkir,
                keys_dir,
            });
        }

        if !path.is_file() {
            return Err(miette!(
                "contract path `{}` does not exist (expected a build directory, `contract.ir.json`, or `.compact` file)",
                path.display()
            ));
        }

        let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
        if ext == "compact" {
            let compiled = compile_ir_in_memory(path, OptOptions::default())?;
            return Ok(Self {
                display_name,
                runtime: ContractRuntime::new(compiled.bundle),
                bzkir: compiled.bzkir,
                keys_dir: None,
            });
        }

        // Treat any other file as `contract.ir.json`.
        let json = fs::read_to_string(path)
            .into_diagnostic()
            .wrap_err_with(|| format!("failed to read `{}`", path.display()))?;
        let bundle = ContractBundle::from_json(&json)
            .into_diagnostic()
            .wrap_err_with(|| format!("invalid contract IR in `{}`", path.display()))?;

        // If the JSON lives at `<build_dir>/contract/contract.ir.json`, pick up sibling `zkir/` & `keys/`.
        let build_root = path
            .parent()
            .filter(|p| p.file_name().and_then(|n| n.to_str()) == Some("contract"))
            .and_then(Path::parent);
        let bzkir = match build_root {
            Some(root) => load_bzkir_dir(&root.join("zkir"))?,
            None => BTreeMap::new(),
        };
        let keys_dir = build_root
            .map(|root| root.join("keys"))
            .filter(|p| p.is_dir());

        Ok(Self {
            display_name,
            runtime: ContractRuntime::new(bundle),
            bzkir,
            keys_dir,
        })
    }

    /// Return the `.bzkir` bytes for `circuit` if available.
    pub fn bzkir_for(&self, circuit: &str) -> Option<&[u8]> {
        self.bzkir.get(circuit).map(Vec::as_slice)
    }

    /// Return the on-disk size (in bytes) of `<keys>/<circuit>.<ext>` if present.
    pub fn key_file_len(&self, circuit: &str, ext: &str) -> Option<u64> {
        let dir = self.keys_dir.as_ref()?;
        fs::metadata(dir.join(format!("{circuit}.{ext}")))
            .ok()
            .map(|m| m.len())
    }

    /// Read `<keys>/<circuit>.<ext>` bytes if present.
    pub fn read_key_file(&self, circuit: &str, ext: &str) -> miette::Result<Option<Vec<u8>>> {
        let Some(dir) = &self.keys_dir else {
            return Ok(None);
        };
        let path = dir.join(format!("{circuit}.{ext}"));
        if !path.is_file() {
            return Ok(None);
        }
        let bytes = fs::read(&path)
            .into_diagnostic()
            .wrap_err_with(|| format!("failed to read `{}`", path.display()))?;
        Ok(Some(bytes))
    }
}

fn load_bzkir_dir(zkir_dir: &Path) -> miette::Result<BTreeMap<String, Vec<u8>>> {
    let mut out = BTreeMap::new();
    if !zkir_dir.is_dir() {
        return Ok(out);
    }
    for entry in fs::read_dir(zkir_dir)
        .into_diagnostic()
        .wrap_err_with(|| format!("failed to read `{}`", zkir_dir.display()))?
    {
        let entry = entry.into_diagnostic()?;
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some("bzkir")
            && let Some(stem) = path.file_stem().and_then(|s| s.to_str())
        {
            let bytes = fs::read(&path)
                .into_diagnostic()
                .wrap_err_with(|| format!("failed to read `{}`", path.display()))?;
            out.insert(stem.to_owned(), bytes);
        }
    }
    Ok(out)
}

/// Load a persisted [`MemStateValue`] binary file from disk.
pub fn load_state_file(path: &Path) -> miette::Result<MemStateValue> {
    let bytes = fs::read(path)
        .into_diagnostic()
        .wrap_err_with(|| format!("failed to read state file `{}`", path.display()))?;
    deserialize_state_value(&bytes)
        .into_diagnostic()
        .wrap_err_with(|| format!("failed to deserialize state file `{}`", path.display()))
}

/// Persist a [`MemStateValue`] binary file to disk (creating parent directories as needed).
pub fn save_state_file(path: &Path, state: &MemStateValue) -> miette::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .into_diagnostic()
            .wrap_err_with(|| format!("failed to create directory `{}`", parent.display()))?;
    }
    let bytes = serialize_state_value(state)
        .into_diagnostic()
        .wrap_err("failed to serialize contract state")?;
    fs::write(path, bytes)
        .into_diagnostic()
        .wrap_err_with(|| format!("failed to write state file `{}`", path.display()))?;
    Ok(())
}
