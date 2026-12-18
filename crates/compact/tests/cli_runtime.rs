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
            persist: None,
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
            persist: None,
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
            persist: None,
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
            persist: None,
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

#[test]
fn run_persist_initializes_reloads_and_renders_named_enums() {
    let src = repo_example("tiny.compact");
    let tmp = tempfile::tempdir().unwrap();
    let persist_file = tmp.path().join("tiny.state");
    let sk = format!("0x{}", "11".repeat(32));

    // 1. `--persist` conflicts with `--state` and `--save-state`.
    assert!(
        Cli::try_parse_from([
            "compact",
            "run",
            "examples/tiny.compact",
            "get",
            "--persist",
            "/tmp/a.state",
            "--state",
            "/tmp/b.state",
        ])
        .is_err()
    );
    assert!(
        Cli::try_parse_from([
            "compact",
            "run",
            "examples/tiny.compact",
            "get",
            "--persist",
            "/tmp/a.state",
            "--save-state",
            "/tmp/b.state",
        ])
        .is_err()
    );

    // 2. First call: file does not exist -> runs constructor, saves state, prints `STATE::set`.
    let out1 = execute_run(
        &RunArgs {
            contract: src.clone(),
            circuit: "get".into(),
            args: vec![],
            ctor_args: vec!["42".into()],
            witnesses: vec![format!("secret_key={sk}")],
            witness_file: None,
            state: None,
            save_state: None,
            persist: Some(persist_file.clone()),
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
    .unwrap();
    assert!(out1.contains("state: STATE::set"), "out1:\n{out1}");
    assert!(persist_file.is_file());

    // 3. Second call: loads persisted state, clears it, saves back, prints `STATE::set -> STATE::unset`.
    let out2 = execute_run(
        &RunArgs {
            contract: src.clone(),
            circuit: "clear".into(),
            args: vec![],
            ctor_args: vec![],
            witnesses: vec![format!("secret_key={sk}")],
            witness_file: None,
            state: None,
            save_state: None,
            persist: Some(persist_file.clone()),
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
    .unwrap();
    assert!(
        out2.contains("state: STATE::set -> STATE::unset"),
        "out2:\n{out2}"
    );

    // 4. Third call: `set(99)` updates persisted state (`STATE::unset -> STATE::set`).
    let out3 = execute_run(
        &RunArgs {
            contract: src.clone(),
            circuit: "set".into(),
            args: vec!["99".into()],
            ctor_args: vec![],
            witnesses: vec![format!("secret_key={sk}")],
            witness_file: None,
            state: None,
            save_state: None,
            persist: Some(persist_file.clone()),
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
    .unwrap();
    assert!(
        out3.contains("state: STATE::unset -> STATE::set"),
        "out3:\n{out3}"
    );
    assert!(
        out3.contains("value: Field(0) -> Field(99)"),
        "out3:\n{out3}"
    );

    // 5. Fourth call: `get()` reads 99 directly from persisted state without needing witnesses.
    let out4 = execute_run(
        &RunArgs {
            contract: src,
            circuit: "get".into(),
            args: vec![],
            ctor_args: vec![],
            witnesses: vec![],
            witness_file: None,
            state: None,
            save_state: None,
            persist: Some(persist_file),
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
    .unwrap();
    assert!(
        out4.contains("Result: { is_some: true, value: Field(99) }"),
        "out4:\n{out4}"
    );
}

#[test]
fn run_reports_all_missing_witnesses_in_single_dry_run_diagnostic() {
    let tmp = tempfile::tempdir().unwrap();
    let src_path = tmp.path().join("multi_witness.compact");
    std::fs::write(
        &src_path,
        r#"
import CompactStandardLibrary;

export ledger total: Field;

witness first_secret(): Field;
witness second_secret(): Field;
witness bonus_secret(): Field;

export circuit combine(): Field {
  const a = first_secret();
  assert(a != 0, "first secret must be non-zero");
  const b = second_secret();
  const c = a == 7 ? bonus_secret() : 0;
  total = disclose(a + b + c);
  return disclose(a + b + c);
}
"#,
    )
    .unwrap();

    // Missing all witnesses -> dry-run reports first_secret, second_secret, and conditional bonus_secret.
    let err = execute_run(
        &RunArgs {
            contract: src_path.clone(),
            circuit: "combine".into(),
            args: vec![],
            ctor_args: vec![],
            witnesses: vec![],
            witness_file: None,
            state: None,
            save_state: None,
            persist: None,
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
        rendered.contains("missing 3 witness implementations"),
        "err:\n{rendered}"
    );
    assert!(
        rendered.contains("witness first_secret(): Field"),
        "err:\n{rendered}"
    );
    assert!(
        rendered.contains("witness second_secret(): Field"),
        "err:\n{rendered}"
    );
    assert!(
        rendered.contains("witness bonus_secret(): Field  (conditional)"),
        "err:\n{rendered}"
    );
    assert!(
        rendered.contains("--witness first_secret=<value>")
            && rendered.contains("--witness second_secret=<value>")
            && rendered.contains("--witness bonus_secret=<value>"),
        "err:\n{rendered}"
    );

    // Supplying `first_secret=1` (so `a == 7` is definitely false) -> only `second_secret` is missing!
    let err_partial = execute_run(
        &RunArgs {
            contract: src_path,
            circuit: "combine".into(),
            args: vec![],
            ctor_args: vec![],
            witnesses: vec!["first_secret=1".into()],
            witness_file: None,
            state: None,
            save_state: None,
            persist: None,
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
    let rendered_partial = format!("{err_partial:?}");
    assert!(
        rendered_partial.contains("missing witness implementation `second_secret`"),
        "err:\n{rendered_partial}"
    );
    assert!(
        !rendered_partial.contains("bonus_secret"),
        "untaken branch should not be reported once concrete guard is false:\n{rendered_partial}"
    );
}

#[test]
fn inspect_aligns_circuit_metadata_columns_evenly() {
    let out = render_inspect(&InspectArgs {
        contract: repo_example("proof_io.compact"),
        json: false,
    })
    .unwrap();
    let mut bracket_cols = Vec::new();
    let mut in_circuits = false;
    for line in out.lines() {
        if line == "Circuits:" {
            in_circuits = true;
            continue;
        }
        if in_circuits {
            if line.trim().is_empty() {
                break;
            }
            if let Some(idx) = line.find("[proof") {
                bracket_cols.push(idx);
            }
        }
    }
    assert!(
        bracket_cols.len() >= 5,
        "expected multiple proof circuits in proof_io:\n{out}"
    );
    assert!(
        bracket_cols.iter().all(|&c| c == bracket_cols[0]),
        "circuit metadata columns misaligned: {bracket_cols:?}\n{out}"
    );
}
