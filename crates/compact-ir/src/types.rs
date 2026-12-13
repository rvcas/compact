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

//! Self-contained type, wire, alignment, and ledger ADT descriptors for compiled contracts.

use serde::{Deserialize, Serialize};

/// Number of bytes packed into a single native BLS12-381 scalar wire (248 bits).
pub const FIELD_BYTES: u32 = 31;

/// Supported elliptic curves in Compact.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CurveKind {
    Jubjub,
    Secp256k1,
    Secp256r1,
    Curve25519,
}

/// Supported scalar and base fields for curves in Compact.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CurveFieldKind {
    JubjubScalar,
    Secp256k1Base,
    Secp256k1Scalar,
    Secp256r1Base,
    Secp256r1Scalar,
    Curve25519Base,
    Curve25519Scalar,
}

/// Typed SSA wire classification mirroring ZKIR v3.1 wire types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WireType {
    Native,
    JubjubPoint,
    JubjubScalar,
    Secp256k1Point,
    Secp256k1Base,
    Secp256k1Scalar,
    Secp256r1Point,
    Secp256r1Base,
    Secp256r1Scalar,
    Curve25519Point,
    Curve25519Base,
    Curve25519Scalar,
}

impl WireType {
    pub const fn from_field(field: CurveFieldKind) -> Self {
        match field {
            CurveFieldKind::JubjubScalar => Self::JubjubScalar,
            CurveFieldKind::Secp256k1Base => Self::Secp256k1Base,
            CurveFieldKind::Secp256k1Scalar => Self::Secp256k1Scalar,
            CurveFieldKind::Secp256r1Base => Self::Secp256r1Base,
            CurveFieldKind::Secp256r1Scalar => Self::Secp256r1Scalar,
            CurveFieldKind::Curve25519Base => Self::Curve25519Base,
            CurveFieldKind::Curve25519Scalar => Self::Curve25519Scalar,
        }
    }

    pub const fn from_point(curve: CurveKind) -> Self {
        match curve {
            CurveKind::Jubjub => Self::JubjubPoint,
            CurveKind::Secp256k1 => Self::Secp256k1Point,
            CurveKind::Secp256r1 => Self::Secp256r1Point,
            CurveKind::Curve25519 => Self::Curve25519Point,
        }
    }

    pub const fn is_point(self) -> bool {
        matches!(
            self,
            Self::JubjubPoint | Self::Secp256k1Point | Self::Secp256r1Point | Self::Curve25519Point
        )
    }

    pub const fn coordinate(self) -> Self {
        match self {
            Self::Secp256k1Point => Self::Secp256k1Base,
            Self::Secp256r1Point => Self::Secp256r1Base,
            Self::Curve25519Point => Self::Curve25519Base,
            _ => Self::Native,
        }
    }
}

/// Alignment atom for Impact VM FAB cells and hash preimages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AlignmentAtom {
    Bytes { len: u32 },
    Field,
    Compress,
}

/// Range or domain constraint enforced on a witness output wire.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum WireConstraint {
    None,
    Zero,
    Boolean,
    Bits {
        bits: u32,
    },
    LessThan {
        #[serde(with = "crate::serde_int::serde_u128")]
        upper: u128,
        bits: u32,
    },
}

/// Named field inside a [`TypeDef::Struct`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructFieldDef {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeDef,
}

/// Self-contained Compact value type descriptor (all compiler type IDs resolved).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TypeDef {
    Field,
    Boolean,
    Uint {
        bits: u32,
    },
    Bytes {
        len: u32,
    },
    Contract {
        name: String,
    },
    CurveField {
        field: CurveFieldKind,
    },
    CurvePoint {
        curve: CurveKind,
    },
    Opaque {
        ts_type: String,
    },
    Enum {
        name: String,
        variants: Vec<String>,
    },
    Vector {
        len: u32,
        element: Box<TypeDef>,
    },
    Tuple {
        elements: Vec<TypeDef>,
    },
    Struct {
        name: String,
        fields: Vec<StructFieldDef>,
    },
}

impl TypeDef {
    /// Flatten this type into its Midnight FAB alignment atom sequence.
    pub fn alignment(&self) -> Vec<AlignmentAtom> {
        match self {
            Self::Field => vec![AlignmentAtom::Field],
            Self::Boolean | Self::Enum { .. } => vec![AlignmentAtom::Bytes { len: 1 }],
            Self::Uint { bits } => vec![AlignmentAtom::Bytes {
                len: (*bits).div_ceil(8),
            }],
            Self::Bytes { len } => vec![AlignmentAtom::Bytes { len: *len }],
            Self::Contract { .. } => vec![AlignmentAtom::Bytes { len: 32 }],
            Self::CurveField {
                field: CurveFieldKind::JubjubScalar,
            } => vec![AlignmentAtom::Field],
            Self::CurveField {
                field: CurveFieldKind::Curve25519Scalar,
            } => vec![
                AlignmentAtom::Bytes { len: 26 },
                AlignmentAtom::Bytes { len: 7 },
            ],
            Self::CurveField { .. } => vec![
                AlignmentAtom::Bytes { len: 24 },
                AlignmentAtom::Bytes { len: 8 },
            ],
            Self::CurvePoint {
                curve: CurveKind::Jubjub,
            } => vec![AlignmentAtom::Field, AlignmentAtom::Field],
            Self::CurvePoint {
                curve: CurveKind::Secp256k1 | CurveKind::Secp256r1,
            } => vec![
                AlignmentAtom::Bytes { len: 24 },
                AlignmentAtom::Bytes { len: 8 },
                AlignmentAtom::Bytes { len: 24 },
                AlignmentAtom::Bytes { len: 8 },
                AlignmentAtom::Field,
            ],
            Self::CurvePoint {
                curve: CurveKind::Curve25519,
            } => vec![
                AlignmentAtom::Bytes { len: 24 },
                AlignmentAtom::Bytes { len: 8 },
                AlignmentAtom::Bytes { len: 24 },
                AlignmentAtom::Bytes { len: 8 },
            ],
            Self::Opaque { .. } => vec![AlignmentAtom::Compress],
            Self::Vector { len, element } => {
                let single = element.alignment();
                let mut out = Vec::with_capacity(single.len() * (*len as usize));
                for _ in 0..*len {
                    out.extend_from_slice(&single);
                }
                out
            }
            Self::Tuple { elements } => elements.iter().flat_map(Self::alignment).collect(),
            Self::Struct { fields, .. } => fields.iter().flat_map(|f| f.ty.alignment()).collect(),
        }
    }

    /// Number of SSA circuit wires occupied by a value of this type.
    pub fn wire_count(&self) -> usize {
        match self {
            Self::Field
            | Self::Boolean
            | Self::Uint { .. }
            | Self::Enum { .. }
            | Self::Opaque { .. }
            | Self::CurveField { .. }
            | Self::CurvePoint { .. } => 1,
            Self::Bytes { len: 0 } => 0,
            Self::Bytes { len } => (*len).div_ceil(FIELD_BYTES) as usize,
            Self::Contract { .. } => 2,
            Self::Vector { len, element } => (*len as usize) * element.wire_count(),
            Self::Tuple { elements } => elements.iter().map(Self::wire_count).sum(),
            Self::Struct { fields, .. } => fields.iter().map(|f| f.ty.wire_count()).sum(),
        }
    }
}

/// Self-contained ledger ADT descriptor for initial state construction and typed state decoding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LedgerAdtDef {
    Cell {
        value: TypeDef,
    },
    Counter,
    Set {
        element: TypeDef,
    },
    List {
        element: TypeDef,
    },
    Map {
        key: TypeDef,
        value: Box<LedgerAdtDef>,
    },
    MerkleTree {
        depth: u32,
        element: TypeDef,
    },
    HistoricMerkleTree {
        depth: u32,
        element: TypeDef,
    },
}

/// One top-level contract ledger field addressed by `path` in the root `StateValue` tree.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LedgerFieldDef {
    pub name: String,
    pub path: Vec<u32>,
    pub exported: bool,
    pub adt: LedgerAdtDef,
}
