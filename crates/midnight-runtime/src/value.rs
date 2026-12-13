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

//! High-level Compact runtime value types ([`CompactValue`] and [`OpaqueValue`]).

use std::any::Any;
use std::fmt;
use std::sync::Arc;

use compact_ir::{CurveFieldKind, CurveKind, TypeDef};
use midnight_transient_crypto::curve::Fr;
use num_bigint::BigUint;

use crate::RuntimeError;
use crate::field::{EdwardsPoint, WeierstrassPoint, fr_to_biguint};

/// Off-circuit opaque host value handle for Compact `Opaque<T>`.
///
/// Carries optional canonical FAB byte payload (UTF-8 for `Opaque<"string">`, raw bytes for
/// `Opaque<"Uint8Array">`) so `ProofPreimage` compression hashes match Midnight's ledger & ZKIR.
#[derive(Clone)]
pub struct OpaqueValue {
    host: Arc<dyn Any + Send + Sync>,
    raw_bytes: Option<Vec<u8>>,
}

impl OpaqueValue {
    pub fn new<T: Any + Send + Sync>(value: T) -> Self {
        Self {
            host: Arc::new(value),
            raw_bytes: None,
        }
    }

    pub fn string(value: impl Into<String>) -> Self {
        let s = value.into();
        let bytes = s.as_bytes().to_vec();
        Self {
            host: Arc::new(s),
            raw_bytes: Some(bytes),
        }
    }

    pub fn bytes(value: impl Into<Vec<u8>>) -> Self {
        let b = value.into();
        Self {
            host: Arc::new(b.clone()),
            raw_bytes: Some(b),
        }
    }

    pub fn empty() -> Self {
        Self {
            host: Arc::new(()),
            raw_bytes: Some(Vec::new()),
        }
    }

    pub fn raw_bytes(&self) -> &[u8] {
        self.raw_bytes.as_deref().unwrap_or(&[])
    }

    pub fn as_str(&self) -> Option<&str> {
        self.host.downcast_ref::<String>().map(String::as_str)
    }

    pub fn downcast_ref<T: Any + Send + Sync>(&self) -> Option<&T> {
        self.host.downcast_ref::<T>()
    }
}

impl fmt::Debug for OpaqueValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(s) = self.as_str() {
            write!(f, "Opaque({s:?})")
        } else if let Some(b) = &self.raw_bytes {
            write!(f, "Opaque(0x{})", hex::encode(b))
        } else {
            f.write_str("Opaque(<host>)")
        }
    }
}

impl PartialEq for OpaqueValue {
    fn eq(&self, other: &Self) -> bool {
        if let (Some(a), Some(b)) = (&self.raw_bytes, &other.raw_bytes) {
            a == b
        } else {
            Arc::ptr_eq(&self.host, &other.host)
        }
    }
}

impl Eq for OpaqueValue {}

/// Typed runtime representation of any Compact value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompactValue {
    Field(Fr),
    Bool(bool),
    Uint(BigUint),
    Bytes(Vec<u8>),
    Contract([u8; 32]),
    CurveField(CurveFieldKind, BigUint),
    JubjubPoint(Fr, Fr),
    WeierstrassPoint(CurveKind, WeierstrassPoint),
    Curve25519Point(EdwardsPoint),
    Enum(u32),
    Vector(Vec<CompactValue>),
    Tuple(Vec<CompactValue>),
    Struct(Vec<(String, CompactValue)>),
    Opaque(OpaqueValue),
}

impl CompactValue {
    pub fn unit() -> Self {
        Self::Tuple(Vec::new())
    }

    pub fn field(v: u64) -> Self {
        Self::Field(Fr::from(v))
    }

    pub fn uint(v: u128) -> Self {
        Self::Uint(BigUint::from(v))
    }

    pub fn bytes(b: impl Into<Vec<u8>>) -> Self {
        Self::Bytes(b.into())
    }

    pub fn contract(addr: [u8; 32]) -> Self {
        Self::Contract(addr)
    }

    pub fn struct_fields(
        fields: impl IntoIterator<Item = (impl Into<String>, CompactValue)>,
    ) -> Self {
        Self::Struct(fields.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    pub fn opaque_string(s: impl Into<String>) -> Self {
        Self::Opaque(OpaqueValue::string(s))
    }

    pub fn opaque_bytes(b: impl Into<Vec<u8>>) -> Self {
        Self::Opaque(OpaqueValue::bytes(b))
    }

    pub fn some(value: CompactValue) -> Self {
        Self::struct_fields([("is_some", Self::Bool(true)), ("value", value)])
    }

    pub fn none(default_val: CompactValue) -> Self {
        Self::struct_fields([("is_some", Self::Bool(false)), ("value", default_val)])
    }

    pub fn as_u64(&self) -> Result<u64, RuntimeError> {
        match self {
            Self::Uint(n) => u64::try_from(n)
                .map_err(|_| RuntimeError::InvalidValue(format!("uint {n} does not fit in u64"))),
            Self::Field(f) => {
                let n = fr_to_biguint(*f);
                u64::try_from(&n).map_err(|_| {
                    RuntimeError::InvalidValue(format!("field {n} does not fit in u64"))
                })
            }
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected Uint/Field, got {other:?}"
            ))),
        }
    }

    pub fn as_bool(&self) -> Result<bool, RuntimeError> {
        match self {
            Self::Bool(b) => Ok(*b),
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected Bool, got {other:?}"
            ))),
        }
    }

    pub fn as_bytes(&self) -> Result<&[u8], RuntimeError> {
        match self {
            Self::Bytes(b) => Ok(b),
            Self::Contract(a) => Ok(a),
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected Bytes/Contract, got {other:?}"
            ))),
        }
    }

    pub fn as_contract(&self) -> Result<[u8; 32], RuntimeError> {
        match self {
            Self::Contract(addr) => Ok(*addr),
            Self::Bytes(b) if b.len() == 32 => {
                let mut out = [0u8; 32];
                out.copy_from_slice(b);
                Ok(out)
            }
            other => Err(RuntimeError::TypeMismatch(format!(
                "expected 32-byte Contract address, got {other:?}"
            ))),
        }
    }

    pub fn field_by_name(&self, name: &str) -> Option<&CompactValue> {
        match self {
            Self::Struct(fields) => fields.iter().find(|(k, _)| k == name).map(|(_, v)| v),
            _ => None,
        }
    }
}

impl fmt::Display for CompactValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Field(fr) => write!(f, "Field({})", fr_to_biguint(*fr)),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Uint(n) => write!(f, "{n}"),
            Self::Bytes(b) => write!(f, "0x{}", hex::encode(b)),
            Self::Contract(a) => write!(f, "Contract(0x{})", hex::encode(a)),
            Self::CurveField(k, v) => write!(f, "{k:?}({v})"),
            Self::JubjubPoint(x, y) => {
                write!(f, "Jubjub({}, {})", fr_to_biguint(*x), fr_to_biguint(*y))
            }
            Self::WeierstrassPoint(c, p) => {
                if p.identity {
                    write!(f, "{c:?}(identity)")
                } else {
                    write!(f, "{c:?}({}, {})", p.x, p.y)
                }
            }
            Self::Curve25519Point(p) => write!(f, "Curve25519({}, {})", p.x, p.y),
            Self::Enum(tag) => write!(f, "Enum({tag})"),
            Self::Vector(items) => {
                f.write_str("[")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str("]")
            }
            Self::Tuple(items) => {
                f.write_str("(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str(")")
            }
            Self::Struct(fields) => {
                f.write_str("{ ")?;
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                f.write_str(" }")
            }
            Self::Opaque(_) => f.write_str("Opaque(<host>)"),
        }
    }
}

/// Construct the zero/default [`CompactValue`] for `ty`.
pub fn default_value_for_type(ty: &TypeDef) -> CompactValue {
    match ty {
        TypeDef::Field => CompactValue::Field(Fr::from(0u64)),
        TypeDef::Boolean => CompactValue::Bool(false),
        TypeDef::Uint { .. } => CompactValue::Uint(BigUint::ZERO),
        TypeDef::Bytes { len } => CompactValue::Bytes(vec![0u8; *len as usize]),
        TypeDef::Contract { .. } => CompactValue::Contract([0u8; 32]),
        TypeDef::CurveField { field } => CompactValue::CurveField(*field, BigUint::ZERO),
        TypeDef::CurvePoint {
            curve: CurveKind::Jubjub,
        } => CompactValue::JubjubPoint(Fr::from(0u64), Fr::from(1u64)),
        TypeDef::CurvePoint {
            curve: curve @ (CurveKind::Secp256k1 | CurveKind::Secp256r1),
        } => CompactValue::WeierstrassPoint(*curve, WeierstrassPoint::identity()),
        TypeDef::CurvePoint {
            curve: CurveKind::Curve25519,
        } => CompactValue::Curve25519Point(EdwardsPoint::identity()),
        TypeDef::Opaque { .. } => CompactValue::Opaque(OpaqueValue::empty()),
        TypeDef::Enum { .. } => CompactValue::Enum(0),
        TypeDef::Vector { len, element } => {
            CompactValue::Vector(vec![default_value_for_type(element); *len as usize])
        }
        TypeDef::Tuple { elements } => {
            CompactValue::Tuple(elements.iter().map(default_value_for_type).collect())
        }
        TypeDef::Struct { fields, .. } => CompactValue::Struct(
            fields
                .iter()
                .map(|f| (f.name.clone(), default_value_for_type(&f.ty)))
                .collect(),
        ),
    }
}
