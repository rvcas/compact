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

//! Proof circuit optimization passes and pipelines (`Default`, `O2`, `O3`, `--ledger-opt`).

pub mod algebra;
pub mod assert_eq;
pub mod assert_split;
pub mod assert_zero;
pub mod asserts;
pub mod backward_check;
pub mod bool_fold;
pub mod bool_norm;
pub mod bounds;
pub mod bounds2;
pub mod choose;
pub mod commute;
pub mod dead_phash;
pub mod dead_phash_expr;
pub mod default;
pub mod field;
pub mod fold_hashes;
pub mod forward;
pub mod guard_imply;
pub mod guard_phash;
pub mod guard_select;
pub mod hash_bounds;
pub mod hash_ranges;
pub mod ledger;
pub mod merge_checks;
pub mod pipeline;
pub mod range_or;
pub mod share_branch_op;
pub mod share_branch_phash;
pub mod share_divmod;
pub mod share_hashes;
pub mod simplify;
pub mod ssa;
pub mod witness_if_merge;
pub mod zero_ledger;

use crate::{CircuitProgram, ProofCircuit};

/// A single optimization pass rewriting a [`ProofCircuit`] in place.
pub type Pass = fn(&mut ProofCircuit);

/// Optimization tier for [`ProofCircuit`] lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum OptLevel {
    /// Disable optimization passes.
    None,
    /// `compactc`-compatible SSA fixed-point optimization.
    #[default]
    Default,
    /// Damp Tier B passes (hash-implementation-independent).
    O2,
    /// Damp Tier B+ passes (constant hash folding, branch hash sharing, dead phash elimination, etc.).
    O3,
}

/// Optimization options controlling both circuit-level and ledger-level passes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct OptOptions {
    pub level: OptLevel,
    /// Enable Tier C ledger optimization passes (`WitnessIfMerge`, `Ledger*`).
    pub ledger_opt: bool,
}

/// Optimize every proof circuit in `program` using default (`compactc`-compatible) options.
pub fn optimize_program(program: &mut CircuitProgram) {
    optimize_program_with_options(program, OptOptions::default());
}

/// Optimize every proof circuit, pure circuit, and constructor in `program` using explicit [`OptOptions`].
pub fn optimize_program_with_options(program: &mut CircuitProgram, opts: OptOptions) {
    for circuit in &mut program.circuits {
        optimize_circuit_with_options(circuit, opts);
    }
    let non_ledger_opts = OptOptions {
        level: opts.level,
        ledger_opt: false,
    };
    for circuit in &mut program.extra_impure_circuits {
        optimize_circuit_with_options(circuit, non_ledger_opts);
    }
    for circuit in &mut program.pure_circuits {
        optimize_circuit_with_options(circuit, non_ledger_opts);
    }
    if let Some(ctor) = &mut program.constructor {
        optimize_circuit_with_options(ctor, non_ledger_opts);
    }
}

/// Run SSA optimization passes to a fixed point and compact live variables densely.
pub fn optimize_circuit(circuit: &mut ProofCircuit) {
    optimize_circuit_with_options(circuit, OptOptions::default());
}

/// Optimize a single [`ProofCircuit`] with explicit [`OptOptions`].
pub fn optimize_circuit_with_options(circuit: &mut ProofCircuit, opts: OptOptions) {
    pipeline::run_pipeline(circuit, opts);
}
