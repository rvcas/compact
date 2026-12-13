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

pub mod ir;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use compact_hir::{LedgerAdt, LedgerField, Program, Type};
pub use ir::{build_contract_bundle, render_contract_ir};
use serde::Serialize;
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};

pub const COMPILER_VERSION: &str = "0.36.108-dev";
pub const COMPILER_COMMIT: &str = "";
pub const LANGUAGE_VERSION: &str = "0.28.0";
pub const RUNTIME_VERSION: &str = "0.15.0";
pub const MANIFEST_VERSION: &str = "1";

#[derive(Debug, Serialize)]
struct ContractInfo<'a> {
    #[serde(rename = "compiler-version")]
    compiler_version: &'a str,
    #[serde(rename = "compiler-commit")]
    compiler_commit: &'a str,
    #[serde(rename = "language-version")]
    language_version: &'a str,
    #[serde(rename = "runtime-version")]
    runtime_version: &'a str,
    circuits: Vec<CircuitInfo>,
    witnesses: Vec<WitnessInfo>,
    contracts: Vec<Value>,
    ledger: Vec<Value>,
}

#[derive(Debug, Serialize)]
struct CircuitInfo {
    name: String,
    pure: bool,
    proof: bool,
    arguments: Vec<ArgInfo>,
    #[serde(rename = "result-type")]
    result_type: Value,
}

#[derive(Debug, Serialize)]
struct WitnessInfo {
    name: String,
    arguments: Vec<ArgInfo>,
    #[serde(rename = "result type")]
    result_type: Value,
}

#[derive(Debug, Serialize)]
struct ArgInfo {
    name: String,
    #[serde(rename = "type")]
    ty: Value,
}

fn maxval_decimal(bits: u32) -> String {
    if bits < 128 {
        return ((1u128 << bits) - 1).to_string();
    }
    if bits == 128 {
        return u128::MAX.to_string();
    }
    let mut digits = vec![1u8];
    for _ in 0..bits {
        let mut carry = 0u8;
        for d in &mut digits {
            let v = *d * 2 + carry;
            *d = v % 10;
            carry = v / 10;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    for d in &mut digits {
        if *d > 0 {
            *d -= 1;
            break;
        }
        *d = 9;
    }
    while digits.len() > 1 && digits.last() == Some(&0) {
        digits.pop();
    }
    digits
        .into_iter()
        .rev()
        .map(|d| (b'0' + d) as char)
        .collect()
}

fn type_to_json(program: &Program, ty: &Type) -> Value {
    let mut map = Map::new();
    match ty {
        Type::Field => {
            map.insert("type-name".into(), Value::String("Field".into()));
        }
        Type::Boolean => {
            map.insert("type-name".into(), Value::String("Boolean".into()));
        }
        Type::Uint(bits) => {
            map.insert("type-name".into(), Value::String("Uint".into()));
            map.insert("maxval".into(), Value::String(maxval_decimal(*bits)));
        }
        Type::Bytes(len) => {
            map.insert("type-name".into(), Value::String("Bytes".into()));
            map.insert("length".into(), Value::Number((*len as u64).into()));
        }
        Type::CurveField(f) => {
            map.insert("type-name".into(), Value::String(f.type_name().into()));
        }
        Type::CurvePoint(c) => {
            map.insert(
                "type-name".into(),
                Value::String(c.point_type_name().into()),
            );
        }
        Type::Opaque(ts_ty) => {
            map.insert("type-name".into(), Value::String("Opaque".into()));
            map.insert("tsType".into(), Value::String(ts_ty.clone()));
        }
        Type::Vector(len, elem) => {
            map.insert("type-name".into(), Value::String("Vector".into()));
            map.insert("length".into(), Value::Number((*len as u64).into()));
            map.insert("type".into(), type_to_json(program, elem));
        }
        Type::Tuple(elems) => {
            map.insert("type-name".into(), Value::String("Tuple".into()));
            map.insert(
                "types".into(),
                Value::Array(elems.iter().map(|e| type_to_json(program, e)).collect()),
            );
        }
        Type::Enum(id) => {
            let decl = program.enum_decl(*id);
            map.insert("type-name".into(), Value::String("Enum".into()));
            map.insert("name".into(), Value::String(decl.name.clone()));
            map.insert(
                "elements".into(),
                Value::Array(decl.variants.iter().cloned().map(Value::String).collect()),
            );
        }
        Type::Struct(id) => {
            let decl = program.struct_decl(*id);
            let elements = decl
                .fields
                .iter()
                .map(|f| {
                    let mut el = Map::new();
                    el.insert("name".into(), Value::String(f.name.clone()));
                    el.insert("type".into(), type_to_json(program, &f.ty));
                    Value::Object(el)
                })
                .collect();
            map.insert("type-name".into(), Value::String("Struct".into()));
            map.insert("name".into(), Value::String(decl.name.clone()));
            map.insert("elements".into(), Value::Array(elements));
        }
        Type::NewType(id) => {
            return type_to_json(program, &program.new_type_decl(*id).inner);
        }
        Type::Contract(id) => {
            let decl = program.contract_decl(*id);
            map.insert("type-name".into(), Value::String("Contract".into()));
            map.insert("name".into(), Value::String(decl.name.clone()));
            map.insert("circuits".into(), contract_circuits_to_json(program, decl));
        }
        Type::Maybe(_)
        | Type::Either(_, _)
        | Type::MerkleTreeDigest
        | Type::MerkleTreePathEntry
        | Type::MerkleTreePath(_, _) => {
            let name = match ty {
                Type::Maybe(_) => "Maybe",
                Type::Either(_, _) => "Either",
                Type::MerkleTreeDigest => "MerkleTreeDigest",
                Type::MerkleTreePathEntry => "MerkleTreePathEntry",
                Type::MerkleTreePath(_, _) => "MerkleTreePath",
                _ => unreachable!(),
            };
            let elements = program
                .struct_fields_of(ty)
                .unwrap_or_default()
                .into_iter()
                .map(|(fname, fty)| {
                    let mut el = Map::new();
                    el.insert("name".into(), Value::String(fname));
                    el.insert("type".into(), type_to_json(program, &fty));
                    Value::Object(el)
                })
                .collect();
            map.insert("type-name".into(), Value::String("Struct".into()));
            map.insert("name".into(), Value::String(name.into()));
            map.insert("elements".into(), Value::Array(elements));
        }
    }
    Value::Object(map)
}

fn contract_circuits_to_json(program: &Program, decl: &compact_hir::ContractDecl) -> Value {
    Value::Array(
        decl.circuits
            .iter()
            .map(|c| {
                let mut m = Map::new();
                m.insert("name".into(), Value::String(c.name.clone()));
                m.insert(
                    "argument-types".into(),
                    Value::Array(
                        c.params
                            .iter()
                            .map(|p| type_to_json(program, &p.ty))
                            .collect(),
                    ),
                );
                m.insert("result-type".into(), type_to_json(program, &c.ret_type));
                Value::Object(m)
            })
            .collect(),
    )
}

fn contract_decl_to_json(program: &Program, decl: &compact_hir::ContractDecl) -> Value {
    let mut map = Map::new();
    map.insert("name".into(), Value::String(decl.name.clone()));
    map.insert("circuits".into(), contract_circuits_to_json(program, decl));
    Value::Object(map)
}

fn insert_adt_fields(
    program: &Program,
    adt: &LedgerAdt,
    tag_key: &str,
    map: &mut Map<String, Value>,
) {
    match adt {
        LedgerAdt::Counter => {
            map.insert(tag_key.into(), Value::String("Counter".into()));
        }
        LedgerAdt::Cell(ty) => {
            map.insert(tag_key.into(), Value::String("Cell".into()));
            map.insert("type".into(), type_to_json(program, ty));
        }
        LedgerAdt::Set(ty) => {
            map.insert(tag_key.into(), Value::String("Set".into()));
            map.insert("type".into(), type_to_json(program, ty));
        }
        LedgerAdt::List(ty) => {
            map.insert(tag_key.into(), Value::String("List".into()));
            map.insert("type".into(), type_to_json(program, ty));
        }
        LedgerAdt::Map { key, value } => {
            map.insert(tag_key.into(), Value::String("Map".into()));
            map.insert("key".into(), type_to_json(program, key));
            map.insert("value".into(), map_value_adt_to_json(program, value));
        }
        LedgerAdt::MerkleTree { depth, value } => {
            map.insert(tag_key.into(), Value::String("MerkleTree".into()));
            map.insert("depth".into(), Value::Number((*depth as u64).into()));
            map.insert("type".into(), type_to_json(program, value));
        }
        LedgerAdt::HistoricMerkleTree { depth, value } => {
            map.insert(tag_key.into(), Value::String("HistoricMerkleTree".into()));
            map.insert("depth".into(), Value::Number((*depth as u64).into()));
            map.insert("type".into(), type_to_json(program, value));
        }
        LedgerAdt::Kernel => {
            map.insert(tag_key.into(), Value::String("Kernel".into()));
        }
    }
}

fn map_value_adt_to_json(program: &Program, adt: &LedgerAdt) -> Value {
    match adt {
        LedgerAdt::Cell(ty) => type_to_json(program, ty),
        nested => {
            let mut map = Map::new();
            insert_adt_fields(program, nested, "type-name", &mut map);
            Value::Object(map)
        }
    }
}

fn ledger_field_to_json(program: &Program, field: &LedgerField) -> Value {
    let mut map = Map::new();
    map.insert("name".into(), Value::String(field.name.clone()));
    let index = if field.path.len() == 1 {
        Value::Number((field.path[0] as u64).into())
    } else {
        Value::Array(
            field
                .path
                .iter()
                .map(|&p| Value::Number((p as u64).into()))
                .collect(),
        )
    };
    map.insert("index".into(), index);
    map.insert("exported".into(), Value::Bool(field.exported));
    insert_adt_fields(program, &field.adt, "storage", &mut map);
    Value::Object(map)
}

/// Serialize `compiler/contract-info.json` from a checked HIR program.
pub fn render_contract_info(program: &Program) -> String {
    let circuits = program
        .circuits
        .iter()
        .filter(|c| c.exported)
        .map(|c| CircuitInfo {
            name: c.name.clone(),
            pure: c.pure,
            proof: c.proof,
            arguments: c
                .params
                .iter()
                .map(|p| ArgInfo {
                    name: p.name.clone(),
                    ty: type_to_json(program, &p.ty),
                })
                .collect(),
            result_type: type_to_json(program, &c.ret_type),
        })
        .collect();

    let witnesses = program
        .witnesses
        .iter()
        .map(|w| WitnessInfo {
            name: w.name.clone(),
            arguments: w
                .params
                .iter()
                .map(|p| ArgInfo {
                    name: p.name.clone(),
                    ty: type_to_json(program, &p.ty),
                })
                .collect(),
            result_type: type_to_json(program, &w.ret_type),
        })
        .collect();

    let ledger = program
        .ledger_fields
        .iter()
        .filter(|f| !matches!(f.adt, LedgerAdt::Kernel))
        .map(|f| ledger_field_to_json(program, f))
        .collect();

    let contracts = program
        .contracts
        .iter()
        .map(|c| contract_decl_to_json(program, c))
        .collect();

    let info = ContractInfo {
        compiler_version: COMPILER_VERSION,
        compiler_commit: COMPILER_COMMIT,
        language_version: LANGUAGE_VERSION,
        runtime_version: RUNTIME_VERSION,
        circuits,
        witnesses,
        contracts,
        ledger,
    };

    let mut json = serde_json::to_string_pretty(&info).unwrap();
    json.push('\n');
    json
}

/// Generate `compiler/contract-manifest.json` inventorying the output directories
/// with file sizes and SHA-256 hashes (matching upstream `save-manifest.ss`).
pub fn render_contract_manifest(output_dir: &Path, subdirs: &[&str]) -> std::io::Result<String> {
    let mut root = Map::new();
    root.insert(
        "manifest-version".into(),
        Value::String(MANIFEST_VERSION.into()),
    );
    root.insert(
        "compiler-version".into(),
        Value::String(COMPILER_VERSION.into()),
    );
    root.insert(
        "compiler-commit".into(),
        Value::String(COMPILER_COMMIT.into()),
    );
    root.insert(
        "language-version".into(),
        Value::String(LANGUAGE_VERSION.into()),
    );
    root.insert(
        "runtime-version".into(),
        Value::String(RUNTIME_VERSION.into()),
    );

    for &subdir in subdirs {
        let dir_path = output_dir.join(subdir);
        if dir_path.is_dir() {
            root.insert(subdir.into(), dir_entry(&dir_path)?);
        }
    }

    let mut json = serde_json::to_string_pretty(&Value::Object(root)).unwrap();
    json.push('\n');
    Ok(json)
}

fn dir_entry(dir: &Path) -> std::io::Result<Value> {
    let mut files = BTreeMap::new();
    let mut dirs = BTreeMap::new();

    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name == "contract-manifest.json" {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            dirs.insert(name, dir_entry(&path)?);
        } else {
            let bytes = fs::read(&path)?;
            let mut file_obj = Map::new();
            file_obj.insert("type".into(), Value::String("file".into()));
            file_obj.insert("size".into(), Value::Number((bytes.len() as u64).into()));
            file_obj.insert(
                "hash".into(),
                Value::String(hex::encode(Sha256::digest(&bytes))),
            );
            files.insert(name, Value::Object(file_obj));
        }
    }

    let mut map = Map::new();
    map.insert("type".into(), Value::String("directory".into()));
    for (k, v) in files {
        map.insert(k, v);
    }
    for (k, v) in dirs {
        map.insert(k, v);
    }
    Ok(Value::Object(map))
}

#[cfg(test)]
mod tests {
    use compact_parser::parse;
    use compact_sema::check;
    use compact_span::SourceMap;
    use compact_test_utils::assert_compact_snapshot;

    use super::render_contract_info;

    fn contract_info_for(src: &str) -> String {
        let mut sm = SourceMap::new();
        let id = sm.add_file("counter.compact", src);
        let file = sm.get(id);
        let parsed = parse(file);
        assert!(!parsed.diagnostics.has_errors());
        let checked = check(file, &parsed.ast);
        assert!(!checked.diagnostics.has_errors());
        render_contract_info(&checked.program)
    }

    #[test]
    fn contract_info_counter() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export ledger round: Counter;

            export circuit increment(): [] {
              round.increment(1);
            }
            "#,
            contract_info_for
        );
    }

    #[test]
    fn contract_info_tiny() {
        assert_compact_snapshot!(
            r#"
            export {Maybe}
            export {set, get, clear, public_key}

            import CompactStandardLibrary;

            enum STATE { unset, set }

            ledger authority: Bytes<32>;
            export ledger value: Field;
            ledger state: STATE;

            constructor(v: Field) {
              const sk = private$secret_key();
              authority = public_key(sk);
              value = disclose(v);
              state = STATE.set;
            }

            witness private$secret_key(): Bytes<32>;

            circuit in_state(s: STATE): Boolean {
              return state == s;
            }

            circuit set(v: Field): [] {
              assert(in_state(STATE.unset), "set: attempted to overwrite recorded value");
              const sk = private$secret_key();
              const apk = public_key(sk);
              authority = apk;
              value = disclose(v);
              state = STATE.set;
            }

            circuit get(): Maybe<Field> {
              return in_state(STATE.set) ? some<Field>(value) : none<Field>();
            }

            circuit clear(): [] {
              assert(in_state(STATE.set), "clear: no value is currently recorded");
              const sk = private$secret_key();
              const apk = public_key(sk);
              assert(apk == authority, "clear: attempted clear without proper authorization");
              authority = default<Bytes<32>>;
              value = default<Field>;
              state = STATE.unset;
            }

            circuit public_key(sk: Bytes<32>): Bytes<32> {
              return disclose(persistentHash<Vector<2, Bytes<32>>>([pad(32, "lares:tiny:pk:"), sk]));
            }
            "#,
            contract_info_for
        );
    }

    #[test]
    fn contract_info_election() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/election.compact"),
            contract_info_for
        );
    }

    #[test]
    fn contract_info_zerocash() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/zerocash.compact"),
            contract_info_for
        );
    }

    #[test]
    fn contract_info_nested_adts() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;
            export ledger c: Counter;
            ledger m: Map<Field, Boolean>;
            ledger s: Set<Bytes<32>>;
            ledger l: List<Field>;
            ledger mt: MerkleTree<10, Field>;
            ledger hmt: HistoricMerkleTree<10, Bytes<32>>;
            export ledger nested: Map<Field, Map<Field, Counter>>;
            "#,
            contract_info_for
        );
    }

    #[test]
    fn contract_info_composable_events() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/composable_events.compact"),
            contract_info_for
        );
    }
}
