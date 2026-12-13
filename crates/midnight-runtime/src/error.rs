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

//! Structured error types for pure-Rust Compact contract execution.

use thiserror::Error;

/// Errors returned while executing or rehearsing a Compact contract in [`crate`].
#[derive(Debug, Error)]
pub enum RuntimeError {
    #[error("contract assertion failed: {0}")]
    AssertionFailed(String),

    #[error("constraint violation: {0}")]
    ConstraintFailed(String),

    #[error("unknown circuit `{0}`")]
    UnknownCircuit(String),

    #[error("circuit `{name}` is `{found}`, expected `{expected}`")]
    WrongCircuitKind {
        name: String,
        found: &'static str,
        expected: &'static str,
    },

    #[error("argument count mismatch for `{circuit}`: expected {expected}, got {got}")]
    ArityMismatch {
        circuit: String,
        expected: usize,
        got: usize,
    },

    #[error("type mismatch: {0}")]
    TypeMismatch(String),

    #[error("invalid value: {0}")]
    InvalidValue(String),

    #[error("division by zero")]
    DivisionByZero,

    #[error("uninitialized wire register %{0}")]
    UninitializedWire(u32),

    #[error("uninitialized host register %h{0}")]
    UninitializedHostVar(u32),

    #[error("missing witness implementation `{0}`")]
    MissingWitness(String),

    #[error("witness `{name}` failed: {message}")]
    WitnessFailed { name: String, message: String },

    #[error("cross-contract call to `{method}` on 0x{address} failed: {reason}")]
    ContractCall {
        address: String,
        method: String,
        reason: String,
    },

    #[error("ledger field `{0}` not found")]
    UnknownLedgerField(String),

    #[error("ledger decode error: {0}")]
    LedgerDecode(String),

    #[error(transparent)]
    Midnight(#[from] midnight_core::MidnightError),

    #[error(transparent)]
    Ir(#[from] compact_ir::IrError),
}
