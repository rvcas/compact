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

use clap::Parser;
use compact::Cli;
use compact::cmd::Cmd;
use compact::cmd::inspect::{InspectArgs, render_inspect};
use compact::cmd::pure::{PureArgs, render_pure};
use compact::cmd::run::{RunArgs, execute_run};
use compact_driver::status::SilentStatusReporter;
use compact_driver::{BuildOptions, OptOptions, build_with_reporter};

fn repo_example(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("examples")
        .join(name)
}

#[test]
fn cli_parses_inspect_pure_and_run_subcommands() {
    let cli = Cli::try_parse_from(["compact", "inspect", "out/counter", "--json"]).unwrap();
    assert!(matches!(
        cli.cmd,
        Cmd::Inspect(InspectArgs { json: true, .. })
    ));

    let cli =
        Cli::try_parse_from(["compact", "pure", "out/vault", "add_fields", "19", "23"]).unwrap();
    assert!(matches!(cli.cmd, Cmd::Pure(PureArgs { ref circuit, .. }) if circuit == "add_fields"));

    let cli = Cli::try_parse_from([
        "compact",
        "run",
        "examples/counter.compact",
        "increment",
        "--check",
        "--prove",
        "--test-srs",
        "--block-time",
        "1000",
    ])
    .unwrap();
    assert!(matches!(
        cli.cmd,
        Cmd::Run(RunArgs {
            check: true,
            prove: true,
            test_srs: true,
            block_time: Some(1000),
            ..
        })
    ));
}

#[test]
fn inspect_works_on_compact_source_build_dir_and_ir_json() {
    let src = repo_example("counter.compact");
    let tmp = tempfile::tempdir().unwrap();
    let out_dir = tmp.path().join("counter");

    build_with_reporter(
        &BuildOptions {
            source: src.clone(),
            target: out_dir.clone(),
            skip_zk: true,
            jobs: None,
            runtime: None,
            opt: OptOptions::default(),
        },
        &SilentStatusReporter,
    )
    .unwrap();

    // 1. Direct `.compact` file
    let from_src = render_inspect(&InspectArgs {
        contract: src,
        json: false,
    })
    .unwrap();
    assert!(from_src.contains("round : Counter"));
    assert!(from_src.contains("increment() -> []"));
    assert!(from_src.contains("k="));

    // 2. Build directory (`out/counter`)
    let from_dir = render_inspect(&InspectArgs {
        contract: out_dir.clone(),
        json: true,
    })
    .unwrap();
    let parsed: serde_json::Value = serde_json::from_str(&from_dir).unwrap();
    assert_eq!(parsed["ir_version"], 1);
    assert_eq!(parsed["circuits"][0]["name"], "increment");

    // 3. Direct `contract/contract.ir.json`
    let ir_path = out_dir.join("contract").join("contract.ir.json");
    let from_ir = render_inspect(&InspectArgs {
        contract: ir_path,
        json: false,
    })
    .unwrap();
    assert!(from_ir.contains("increment() -> []"));
}

#[test]
fn run_counter_persists_state_checks_zkir_and_proves_with_test_srs() {
    let src = repo_example("counter.compact");
    let tmp = tempfile::tempdir().unwrap();
    let state_file = tmp.path().join("counter.state");

    // Call 1: fresh state (0 -> 1), check ZKIR + prove with test SRS + save state.
    let out1 = execute_run(
        &RunArgs {
            contract: src.clone(),
            circuit: "increment".into(),
            args: vec![],
            ctor_args: vec![],
            witnesses: vec![],
            witness_file: None,
            state: None,
            save_state: Some(state_file.clone()),
            contract_address: None,
            coin_public_key: None,
            block_time: None,
            check: true,
            prove: true,
            test_srs: true,
            quiet: true,
            json: false,
        },
        &SilentStatusReporter,
    )
    .unwrap();
    assert!(out1.contains("round: 0 -> 1"), "out1:\n{out1}");

    // Call 2: load saved state (1 -> 2), JSON output.
    let out2 = execute_run(
        &RunArgs {
            contract: src,
            circuit: "increment".into(),
            args: vec![],
            ctor_args: vec![],
            witnesses: vec![],
            witness_file: None,
            state: Some(state_file.clone()),
            save_state: Some(state_file),
            contract_address: None,
            coin_public_key: None,
            block_time: None,
            check: true,
            prove: false,
            test_srs: false,
            quiet: true,
            json: true,
        },
        &SilentStatusReporter,
    )
    .unwrap();
    let j: serde_json::Value = serde_json::from_str(&out2).unwrap();
    assert_eq!(j["ledger"]["round"], "2");
    assert_eq!(j["zkir_checked"], true);
}

#[test]
fn run_tiny_with_witness_and_fail_fast_when_missing() {
    let src = repo_example("tiny.compact");

    // Missing witness fails fast with signature + hint.
    let err = execute_run(
        &RunArgs {
            contract: src.clone(),
            circuit: "get".into(),
            args: vec![],
            ctor_args: vec!["42".into()],
            witnesses: vec![],
            witness_file: None,
            state: None,
            save_state: None,
            contract_address: None,
            coin_public_key: None,
            block_time: None,
            check: false,
            prove: false,
            test_srs: false,
            quiet: true,
            json: false,
        },
        &SilentStatusReporter,
    )
    .unwrap_err();
    let rendered = format!("{err:?}");
    assert!(
        rendered.contains("missing witness implementation"),
        "unexpected err:\n{rendered}"
    );
    assert!(
        rendered.contains("secret_key"),
        "unexpected err:\n{rendered}"
    );

    // Supplying witness via suffix shorthand (`secret_key=...`) succeeds and checks ZKIR.
    let sk = format!("0x{}", "11".repeat(32));
    let out = execute_run(
        &RunArgs {
            contract: src,
            circuit: "get".into(),
            args: vec![],
            ctor_args: vec!["42".into()],
            witnesses: vec![format!("secret_key={sk}")],
            witness_file: None,
            state: None,
            save_state: None,
            contract_address: None,
            coin_public_key: None,
            block_time: None,
            check: true,
            prove: false,
            test_srs: false,
            quiet: true,
            json: true,
        },
        &SilentStatusReporter,
    )
    .unwrap();
    let j: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(j["output"]["is_some"], true);
    assert_eq!(j["output"]["value"], "42");
    assert_eq!(j["zkir_checked"], true);
}

#[test]
fn pure_circuit_executes_from_cli_handler() {
    let tmp = tempfile::tempdir().unwrap();
    let src_path = tmp.path().join("math.compact");
    std::fs::write(
        &src_path,
        r#"
import CompactStandardLibrary;

export pure circuit add_fields(a: Field, b: Field): Field {
  return a + b;
}
"#,
    )
    .unwrap();

    let text = render_pure(&PureArgs {
        contract: src_path.clone(),
        circuit: "add_fields".into(),
        args: vec!["19".into(), "23".into()],
        json: false,
    })
    .unwrap();
    assert_eq!(text.trim(), "Field(42)");

    let json_out = render_pure(&PureArgs {
        contract: src_path,
        circuit: "add_fields".into(),
        args: vec!["19".into(), "23".into()],
        json: true,
    })
    .unwrap();
    let j: serde_json::Value = serde_json::from_str(&json_out).unwrap();
    assert_eq!(j["output"], "42");
}
