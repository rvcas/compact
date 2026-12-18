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

//! Typed CLI argument/witness parsing and human/JSON rendering for `compact-ir` & `midnight-runtime`.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use compact_ir::{ContractBundle, CurveKind, LedgerAdtDef, ParamDef, TypeDef, WitnessDef};
use midnight_runtime::field::fr_to_biguint;
use midnight_runtime::{
    CompactValue, EdwardsPoint, LedgerReader, OpaqueValue, WeierstrassPoint, WitnessMap,
};
use miette::{Context, IntoDiagnostic, miette};
use num_bigint::BigUint;
use serde_json::{Map as JsonMap, Value as JsonValue, json};

/// Render a [`TypeDef`] in Compact source syntax for CLI help, inspection, and diagnostics.
pub fn format_type(ty: &TypeDef) -> String {
    match ty {
        TypeDef::Field => "Field".to_owned(),
        TypeDef::Boolean => "Boolean".to_owned(),
        TypeDef::Uint { bits } => format!("Uint<{bits}>"),
        TypeDef::Bytes { len } => format!("Bytes<{len}>"),
        TypeDef::Contract { name } => name.clone(),
        TypeDef::CurveField { field } => format!("{field:?}"),
        TypeDef::CurvePoint { curve } => format!("{curve:?}Point"),
        TypeDef::Opaque { ts_type } => format!("Opaque<{ts_type:?}>"),
        TypeDef::Enum { name, .. } => name.clone(),
        TypeDef::Vector { len, element } => format!("Vector<{len}, {}>", format_type(element)),
        TypeDef::Tuple { elements } => {
            if elements.is_empty() {
                "[]".to_owned()
            } else {
                let inner: Vec<String> = elements.iter().map(format_type).collect();
                format!("[{}]", inner.join(", "))
            }
        }
        TypeDef::Struct { name, .. } => name.clone(),
    }
}

/// Render a [`LedgerAdtDef`] in Compact ledger syntax.
pub fn format_adt(adt: &LedgerAdtDef) -> String {
    match adt {
        LedgerAdtDef::Cell { value } => format_type(value),
        LedgerAdtDef::Counter => "Counter".to_owned(),
        LedgerAdtDef::Set { element } => format!("Set<{}>", format_type(element)),
        LedgerAdtDef::Map { key, value } => {
            format!("Map<{}, {}>", format_type(key), format_adt(value))
        }
        LedgerAdtDef::List { element } => format!("List<{}>", format_type(element)),
        LedgerAdtDef::MerkleTree { depth, element } => {
            format!("MerkleTree<{depth}, {}>", format_type(element))
        }
        LedgerAdtDef::HistoricMerkleTree { depth, element } => {
            format!("HistoricMerkleTree<{depth}, {}>", format_type(element))
        }
    }
}

/// Render a function signature (`name(a: T, b: U) -> R`).
pub fn format_params(params: &[ParamDef]) -> String {
    params
        .iter()
        .map(|p| format!("{}: {}", p.name, format_type(&p.ty)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Render a declared witness signature.
pub fn format_witness_sig(w: &WitnessDef) -> String {
    let params = w
        .params
        .iter()
        .map(|p| format!("{}: {}", p.name, format_type(&p.ty)))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "witness {}({}): {}",
        w.name,
        params,
        format_type(&w.ret_type)
    )
}

/// Parse a 32-byte hex address (`0x...` or 64 raw hex chars).
pub fn parse_hex_32(raw: &str, label: &str) -> miette::Result<[u8; 32]> {
    let bytes = decode_hex(raw)
        .wrap_err_with(|| format!("invalid 32-byte hex value for `{label}`: `{raw}`"))?;
    if bytes.len() != 32 {
        return Err(miette!(
            "`{label}` must be exactly 32 bytes (64 hex chars), got {} bytes",
            bytes.len()
        ));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&bytes);
    Ok(out)
}

/// Parse positional CLI arguments against `params`.
pub fn parse_args(
    circuit_name: &str,
    params: &[ParamDef],
    raw_args: &[String],
) -> miette::Result<Vec<CompactValue>> {
    if params.len() != raw_args.len() {
        return Err(miette!(
            "circuit `{circuit_name}` expects {} argument(s) ({}), got {}",
            params.len(),
            format_params(params),
            raw_args.len()
        ));
    }
    params
        .iter()
        .zip(raw_args)
        .map(|(p, raw)| {
            parse_cli_value(&p.ty, raw).wrap_err_with(|| {
                format!(
                    "failed to parse argument `{}: {}`",
                    p.name,
                    format_type(&p.ty)
                )
            })
        })
        .collect()
}

/// Parse a single typed CLI string into a [`CompactValue`].
///
/// Accepts intuitive shorthands for primitives (`42`, `true`, `0xabcd`, enum names, strings for
/// `Opaque<"string">`) and JSON for composite types (`Vector`, `Tuple`, `Struct`, curve points).
pub fn parse_cli_value(ty: &TypeDef, raw: &str) -> miette::Result<CompactValue> {
    let s = raw.trim();
    match ty {
        TypeDef::Field => {
            let n = parse_biguint(s)?;
            let fr = midnight_runtime::field::biguint_to_fr(&n)
                .into_diagnostic()
                .wrap_err("value exceeds native Field modulus")?;
            Ok(CompactValue::Field(fr))
        }
        TypeDef::Boolean => match s {
            "true" | "1" => Ok(CompactValue::Bool(true)),
            "false" | "0" => Ok(CompactValue::Bool(false)),
            _ => Err(miette!("expected boolean (`true` or `false`), got `{s}`")),
        },
        TypeDef::Uint { bits } => {
            let n = parse_biguint(s)?;
            if *bits == 0 && n != BigUint::ZERO {
                return Err(miette!("Uint<0> must be 0, got {n}"));
            }
            if *bits > 0 && n >= (BigUint::from(1u32) << *bits) {
                return Err(miette!("value {n} out of range for Uint<{bits}>"));
            }
            Ok(CompactValue::Uint(n))
        }
        TypeDef::Bytes { len } => {
            let bytes = parse_bytes_shorthand(s)?;
            if bytes.len() != *len as usize {
                return Err(miette!(
                    "expected Bytes<{len}> ({len} bytes), got {} bytes",
                    bytes.len()
                ));
            }
            Ok(CompactValue::Bytes(bytes))
        }
        TypeDef::Contract { .. } => {
            let addr = parse_hex_32(s, "Contract")?;
            Ok(CompactValue::Contract(addr))
        }
        TypeDef::Enum { name, variants } => {
            if let Ok(tag) = s.parse::<u32>() {
                if (tag as usize) < variants.len() {
                    return Ok(CompactValue::Enum(tag));
                }
                return Err(miette!(
                    "enum `{name}` tag {tag} out of range (0..{})",
                    variants.len()
                ));
            }
            if let Some(pos) = variants.iter().position(|v| v == s) {
                return Ok(CompactValue::Enum(pos as u32));
            }
            Err(miette!(
                "unknown variant `{s}` for enum `{name}` (expected one of: {})",
                variants.join(", ")
            ))
        }
        TypeDef::Opaque { ts_type } => {
            if ts_type == "string" {
                let text = if s.starts_with('"') && s.ends_with('"') {
                    serde_json::from_str::<String>(s).unwrap_or_else(|_| s.to_owned())
                } else {
                    s.to_owned()
                };
                Ok(CompactValue::Opaque(OpaqueValue::string(text)))
            } else if let Some(hex_body) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                let bytes = hex::decode(hex_body)
                    .into_diagnostic()
                    .wrap_err("invalid hex for Opaque bytes")?;
                Ok(CompactValue::Opaque(OpaqueValue::bytes(bytes)))
            } else {
                Ok(CompactValue::Opaque(OpaqueValue::bytes(
                    s.as_bytes().to_vec(),
                )))
            }
        }
        TypeDef::CurveField { field } => {
            let n = parse_biguint(s)?;
            Ok(CompactValue::CurveField(*field, n))
        }
        TypeDef::CurvePoint { .. }
        | TypeDef::Vector { .. }
        | TypeDef::Tuple { .. }
        | TypeDef::Struct { .. } => {
            let jv: JsonValue = serde_json::from_str(s)
                .into_diagnostic()
                .wrap_err_with(|| {
                    format!(
                        "expected JSON literal for `{}` (got `{s}`)",
                        format_type(ty)
                    )
                })?;
            parse_json_value(ty, &jv)
        }
    }
}

/// Parse a JSON value into a typed [`CompactValue`] (used for composite CLI args and `--witness-file`).
pub fn parse_json_value(ty: &TypeDef, jv: &JsonValue) -> miette::Result<CompactValue> {
    match ty {
        TypeDef::Field => {
            let n = json_to_biguint(jv)?;
            let fr = midnight_runtime::field::biguint_to_fr(&n)
                .into_diagnostic()
                .wrap_err("value exceeds native Field modulus")?;
            Ok(CompactValue::Field(fr))
        }
        TypeDef::Boolean => match jv {
            JsonValue::Bool(b) => Ok(CompactValue::Bool(*b)),
            JsonValue::String(s) => parse_cli_value(ty, s),
            other => Err(miette!("expected JSON boolean, got {other}")),
        },
        TypeDef::Uint { bits } => {
            let n = json_to_biguint(jv)?;
            if *bits == 0 && n != BigUint::ZERO {
                return Err(miette!("Uint<0> must be 0, got {n}"));
            }
            if *bits > 0 && n >= (BigUint::from(1u32) << *bits) {
                return Err(miette!("value {n} out of range for Uint<{bits}>"));
            }
            Ok(CompactValue::Uint(n))
        }
        TypeDef::Bytes { len } => {
            let bytes = match jv {
                JsonValue::String(s) => parse_bytes_shorthand(s)?,
                JsonValue::Array(arr) => arr
                    .iter()
                    .map(|v| {
                        let n = v
                            .as_u64()
                            .ok_or_else(|| miette!("expected byte integer, got {v}"))?;
                        u8::try_from(n).map_err(|_| miette!("byte {n} out of 0..=255"))
                    })
                    .collect::<miette::Result<Vec<u8>>>()?,
                other => return Err(miette!("expected hex string or byte array, got {other}")),
            };
            if bytes.len() != *len as usize {
                return Err(miette!(
                    "expected Bytes<{len}> ({len} bytes), got {} bytes",
                    bytes.len()
                ));
            }
            Ok(CompactValue::Bytes(bytes))
        }
        TypeDef::Contract { .. } => {
            let s = jv
                .as_str()
                .ok_or_else(|| miette!("expected 32-byte hex string for Contract, got {jv}"))?;
            Ok(CompactValue::Contract(parse_hex_32(s, "Contract")?))
        }
        TypeDef::Enum { .. } => match jv {
            JsonValue::Number(n) => {
                let tag = n
                    .as_u64()
                    .ok_or_else(|| miette!("expected unsigned enum tag, got {n}"))?;
                parse_cli_value(ty, &tag.to_string())
            }
            JsonValue::String(s) => parse_cli_value(ty, s),
            other => Err(miette!("expected enum tag or variant name, got {other}")),
        },
        TypeDef::Opaque { ts_type } => match jv {
            JsonValue::String(s) => parse_cli_value(ty, s),
            JsonValue::Array(arr) => {
                let bytes = arr
                    .iter()
                    .map(|v| {
                        let n = v
                            .as_u64()
                            .ok_or_else(|| miette!("expected byte integer, got {v}"))?;
                        u8::try_from(n).map_err(|_| miette!("byte {n} out of 0..=255"))
                    })
                    .collect::<miette::Result<Vec<u8>>>()?;
                Ok(CompactValue::Opaque(OpaqueValue::bytes(bytes)))
            }
            other if ts_type == "string" => {
                Ok(CompactValue::Opaque(OpaqueValue::string(other.to_string())))
            }
            other => Ok(CompactValue::Opaque(OpaqueValue::bytes(
                other.to_string().into_bytes(),
            ))),
        },
        TypeDef::CurveField { field } => {
            let n = json_to_biguint(jv)?;
            Ok(CompactValue::CurveField(*field, n))
        }
        TypeDef::CurvePoint { curve } => parse_json_curve_point(*curve, jv),
        TypeDef::Vector { len, element } => {
            let arr = jv
                .as_array()
                .ok_or_else(|| miette!("expected JSON array for Vector<{len}>, got {jv}"))?;
            if arr.len() != *len as usize {
                return Err(miette!(
                    "expected Vector<{len}> ({len} items), got {}",
                    arr.len()
                ));
            }
            let items = arr
                .iter()
                .map(|v| parse_json_value(element, v))
                .collect::<miette::Result<Vec<_>>>()?;
            Ok(CompactValue::Vector(items))
        }
        TypeDef::Tuple { elements } => {
            let arr = jv
                .as_array()
                .ok_or_else(|| miette!("expected JSON array for tuple, got {jv}"))?;
            if arr.len() != elements.len() {
                return Err(miette!(
                    "expected tuple of {} element(s), got {}",
                    elements.len(),
                    arr.len()
                ));
            }
            let items = elements
                .iter()
                .zip(arr)
                .map(|(t, v)| parse_json_value(t, v))
                .collect::<miette::Result<Vec<_>>>()?;
            Ok(CompactValue::Tuple(items))
        }
        TypeDef::Struct { name, fields } => {
            let obj = jv
                .as_object()
                .ok_or_else(|| miette!("expected JSON object for struct `{name}`, got {jv}"))?;
            let mut out = Vec::with_capacity(fields.len());
            for f in fields {
                let raw = obj.get(&f.name).ok_or_else(|| {
                    miette!("missing required field `{}` on struct `{name}`", f.name)
                })?;
                let val = parse_json_value(&f.ty, raw).wrap_err_with(|| {
                    format!(
                        "failed to parse field `{name}.{}: {}`",
                        f.name,
                        format_type(&f.ty)
                    )
                })?;
                out.push((f.name.clone(), val));
            }
            Ok(CompactValue::Struct(out))
        }
    }
}

fn parse_json_curve_point(curve: CurveKind, jv: &JsonValue) -> miette::Result<CompactValue> {
    let obj = jv.as_object().ok_or_else(|| {
        miette!("expected JSON object `{{\"x\": ..., \"y\": ...}}` for {curve:?}")
    })?;
    if matches!(curve, CurveKind::Secp256k1 | CurveKind::Secp256r1)
        && obj.get("identity").and_then(JsonValue::as_bool) == Some(true)
    {
        return Ok(CompactValue::WeierstrassPoint(
            curve,
            WeierstrassPoint::identity(),
        ));
    }
    let x = json_to_biguint(obj.get("x").ok_or_else(|| miette!("missing `x`"))?)?;
    let y = json_to_biguint(obj.get("y").ok_or_else(|| miette!("missing `y`"))?)?;
    match curve {
        CurveKind::Jubjub => {
            let fx = midnight_runtime::field::biguint_to_fr(&x).into_diagnostic()?;
            let fy = midnight_runtime::field::biguint_to_fr(&y).into_diagnostic()?;
            Ok(CompactValue::JubjubPoint(fx, fy))
        }
        CurveKind::Secp256k1 | CurveKind::Secp256r1 => Ok(CompactValue::WeierstrassPoint(
            curve,
            WeierstrassPoint {
                x,
                y,
                identity: false,
            },
        )),
        CurveKind::Curve25519 => Ok(CompactValue::Curve25519Point(EdwardsPoint { x, y })),
    }
}

/// Build a [`WitnessMap`] from `--witness-file` and `--witness name=value` CLI flags.
///
/// Validates witness names against the contract's declared witnesses and parses each value
/// according to the witness's declared return type.
pub fn build_witness_map(
    bundle: &ContractBundle,
    witness_file: Option<&Path>,
    cli_witnesses: &[String],
) -> miette::Result<WitnessMap> {
    let mut parsed_values: BTreeMap<String, CompactValue> = BTreeMap::new();

    if let Some(path) = witness_file {
        let raw = fs::read_to_string(path)
            .into_diagnostic()
            .wrap_err_with(|| format!("failed to read witness file `{}`", path.display()))?;
        let root: JsonValue = serde_json::from_str(&raw)
            .into_diagnostic()
            .wrap_err_with(|| format!("invalid JSON in witness file `{}`", path.display()))?;
        let obj = root.as_object().ok_or_else(|| {
            miette!(
                "witness file `{}` must contain a JSON object mapping witness names to return values",
                path.display()
            )
        })?;
        for (name, jv) in obj {
            let def = find_witness_def(bundle, name)?;
            let val = parse_json_value(&def.ret_type, jv)
                .wrap_err_with(|| format!("invalid return value for witness `{name}`"))?;
            parsed_values.insert(def.name.clone(), val);
        }
    }

    for spec in cli_witnesses {
        let (name, raw_val) = spec.split_once('=').ok_or_else(|| {
            miette!("invalid `--witness` format `{spec}` (expected `NAME=VALUE`)")
        })?;
        let def = find_witness_def(bundle, name)?;
        let val = parse_cli_value(&def.ret_type, raw_val)
            .wrap_err_with(|| format!("invalid return value for witness `{}`", def.name))?;
        parsed_values.insert(def.name.clone(), val);
    }

    let mut map = WitnessMap::new();
    for (name, val) in parsed_values {
        map.insert(name, move |_| Ok(val.clone()));
    }
    Ok(map)
}

/// Resolve a witness by exact name or unique `$`-prefixed suffix.
fn find_witness_def<'a>(bundle: &'a ContractBundle, name: &str) -> miette::Result<&'a WitnessDef> {
    if let Some(w) = bundle.witnesses.iter().find(|w| w.name == name) {
        return Ok(w);
    }
    let suffix = format!("${name}");
    let matches: Vec<&WitnessDef> = bundle
        .witnesses
        .iter()
        .filter(|w| w.name.ends_with(&suffix))
        .collect();
    if matches.len() == 1 {
        return Ok(matches[0]);
    }
    let available: Vec<&str> = bundle.witnesses.iter().map(|w| w.name.as_str()).collect();
    if available.is_empty() {
        Err(miette!(
            "contract declares no witnesses (unexpected `--witness {name}`)"
        ))
    } else {
        Err(miette!(
            "unknown witness `{name}` (declared witnesses: {})",
            available.join(", ")
        ))
    }
}

/// Convert a [`CompactValue`] into a clean JSON value for `--json` output.
pub fn value_to_json(val: &CompactValue) -> JsonValue {
    match val {
        CompactValue::Field(fr) => json!(fr_to_biguint(*fr).to_string()),
        CompactValue::Bool(b) => json!(b),
        CompactValue::Uint(n) => {
            if let Ok(u) = u64::try_from(n) {
                json!(u)
            } else {
                json!(n.to_string())
            }
        }
        CompactValue::Bytes(b) => json!(format!("0x{}", hex::encode(b))),
        CompactValue::Contract(a) => json!(format!("0x{}", hex::encode(a))),
        CompactValue::CurveField(k, v) => {
            json!({ "field": format!("{k:?}"), "value": v.to_string() })
        }
        CompactValue::JubjubPoint(x, y) => {
            json!({ "x": fr_to_biguint(*x).to_string(), "y": fr_to_biguint(*y).to_string() })
        }
        CompactValue::WeierstrassPoint(c, p) => {
            if p.identity {
                json!({ "curve": format!("{c:?}"), "identity": true })
            } else {
                json!({ "curve": format!("{c:?}"), "x": p.x.to_string(), "y": p.y.to_string() })
            }
        }
        CompactValue::Curve25519Point(p) => {
            json!({ "x": p.x.to_string(), "y": p.y.to_string() })
        }
        CompactValue::Enum(tag) => json!(tag),
        CompactValue::Vector(items) | CompactValue::Tuple(items) => {
            JsonValue::Array(items.iter().map(value_to_json).collect())
        }
        CompactValue::Struct(fields) => {
            let mut map = JsonMap::new();
            for (k, v) in fields {
                map.insert(k.clone(), value_to_json(v));
            }
            JsonValue::Object(map)
        }
        CompactValue::Opaque(o) => {
            if let Some(s) = o.as_str() {
                json!(s)
            } else {
                json!(format!("0x{}", hex::encode(o.raw_bytes())))
            }
        }
    }
}

/// Produce a human-readable snapshot of every ledger field for diffing & printing.
pub fn summarize_ledger(reader: &LedgerReader<'_>) -> Vec<(String, String)> {
    let mut rows = Vec::with_capacity(reader.bundle().ledger.len());
    for field in &reader.bundle().ledger {
        let rendered = match &field.adt {
            LedgerAdtDef::Counter => reader
                .counter(&field.name)
                .map(|v| v.to_string())
                .unwrap_or_else(|e| format!("<err: {e}>")),
            LedgerAdtDef::Cell { value } => reader
                .cell(&field.name)
                .map(|v| format_typed_value(value, &v))
                .unwrap_or_else(|e| format!("<err: {e}>")),
            LedgerAdtDef::Set { .. } => reader
                .map_or_set_len(&field.name)
                .map(|n| format!("Set(len={n})"))
                .unwrap_or_else(|e| format!("<err: {e}>")),
            LedgerAdtDef::Map { .. } => reader
                .map_or_set_len(&field.name)
                .map(|n| format!("Map(len={n})"))
                .unwrap_or_else(|e| format!("<err: {e}>")),
            LedgerAdtDef::List { element } => reader
                .list_elements(&field.name)
                .map(|els| {
                    let items: Vec<String> =
                        els.iter().map(|v| format_typed_value(element, v)).collect();
                    format!("[{}]", items.join(", "))
                })
                .unwrap_or_else(|e| format!("<err: {e}>")),
            LedgerAdtDef::MerkleTree { .. } | LedgerAdtDef::HistoricMerkleTree { .. } => {
                let count = reader.merkle_count(&field.name).unwrap_or(0);
                let root = reader
                    .merkle_root(&field.name)
                    .map(|r| format!("Field({})", fr_to_biguint(r)))
                    .unwrap_or_else(|_| "<none>".to_owned());
                format!("count={count} root={root}")
            }
        };
        rows.push((field.name.clone(), rendered));
    }
    rows
}

/// Schema-aware human-friendly display for [`CompactValue`].
///
/// Renders enum variants using their declared Compact names (e.g. `STATE::set` instead of
/// `Enum(1)`) and readable strings for `Opaque<"string">`.
pub fn format_typed_value(ty: &TypeDef, val: &CompactValue) -> String {
    match (ty, val) {
        (TypeDef::Enum { name, variants }, CompactValue::Enum(tag)) => {
            if let Some(variant) = variants.get(*tag as usize) {
                format!("{name}::{variant}")
            } else {
                format!("{name}({tag})")
            }
        }
        (TypeDef::Vector { element, .. }, CompactValue::Vector(items)) => {
            let rendered: Vec<String> = items
                .iter()
                .map(|v| format_typed_value(element, v))
                .collect();
            format!("[{}]", rendered.join(", "))
        }
        (TypeDef::Tuple { elements }, CompactValue::Tuple(items)) => {
            let rendered: Vec<String> = elements
                .iter()
                .zip(items)
                .map(|(t, v)| format_typed_value(t, v))
                .collect();
            format!("({})", rendered.join(", "))
        }
        (TypeDef::Struct { fields, .. }, CompactValue::Struct(val_fields)) => {
            let rendered: Vec<String> = val_fields
                .iter()
                .map(|(k, v)| {
                    let formatted = fields
                        .iter()
                        .find(|f| f.name == *k)
                        .map(|f| format_typed_value(&f.ty, v))
                        .unwrap_or_else(|| format_display_value(v));
                    format!("{k}: {formatted}")
                })
                .collect();
            format!("{{ {} }}", rendered.join(", "))
        }
        (_, other) => format_display_value(other),
    }
}

/// Human-friendly display for [`CompactValue`] (shows readable strings for `Opaque<"string">`).
pub fn format_display_value(val: &CompactValue) -> String {
    match val {
        CompactValue::Opaque(o) => {
            if let Some(s) = o.as_str() {
                format!("{s:?}")
            } else {
                format!("Opaque(0x{})", hex::encode(o.raw_bytes()))
            }
        }
        other => other.to_string(),
    }
}

fn parse_biguint(s: &str) -> miette::Result<BigUint> {
    if let Some(hex_body) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        BigUint::parse_bytes(hex_body.as_bytes(), 16)
            .ok_or_else(|| miette!("invalid hex integer `{s}`"))
    } else {
        BigUint::parse_bytes(s.as_bytes(), 10)
            .ok_or_else(|| miette!("invalid decimal integer `{s}`"))
    }
}

fn json_to_biguint(jv: &JsonValue) -> miette::Result<BigUint> {
    match jv {
        JsonValue::Number(n) => {
            let s = n.to_string();
            parse_biguint(&s)
        }
        JsonValue::String(s) => parse_biguint(s),
        other => Err(miette!("expected integer or numeric string, got {other}")),
    }
}

fn decode_hex(s: &str) -> miette::Result<Vec<u8>> {
    let body = s
        .strip_prefix("0x")
        .or_else(|| s.strip_prefix("0X"))
        .unwrap_or(s);
    hex::decode(body).into_diagnostic()
}

fn parse_bytes_shorthand(s: &str) -> miette::Result<Vec<u8>> {
    if let Some(text) = s.strip_prefix("utf8:") {
        return Ok(text.as_bytes().to_vec());
    }
    if s == "0x" || s == "0X" || s.is_empty() {
        return Ok(Vec::new());
    }
    decode_hex(s).wrap_err_with(|| format!("expected hex bytes (`0x...`) or `utf8:...`, got `{s}`"))
}
