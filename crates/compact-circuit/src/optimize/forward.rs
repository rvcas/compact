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

//! Cost-guarded forward substitution across algebraic/boolean/hash chains (`Damp/Optimize/Forward.lean`).

use super::algebra::algebra;
use super::choose::choose_cheaper;
use super::simplify::simplify;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Forward-collapse simple forwarding wrappers (`Copy`) and re-run `algebra` + `simplify`,
/// committing the result only if estimated ZKIR cost decreases.
pub fn forward_opt(circuit: &mut ProofCircuit) {
    choose_cheaper(circuit, |c| {
        forward_copies(c);
        algebra(c);
        simplify(c);
    });
}

/// Aggressive forward substitution (`forwardAllOpt` in `Damp/Optimize/Pipeline.lean`).
/// In SSA, `DefMap` already exposes arbitrary def chains to `algebra`, `bool_fold`, and `asserts`;
/// this pass additionally canonicalizes single-use algebraic aliases and runs `algebra` + `simplify`
/// under cost selection.
pub fn forward_all_opt(circuit: &mut ProofCircuit) {
    choose_cheaper(circuit, |c| {
        forward_copies(c);
        algebra(c);
        simplify(c);
        algebra(c);
        simplify(c);
    });
}

/// Forward `PersistentHash` / `BytesIntoNatives` aliases where possible (in `compact-circuit` SSA,
/// `DefMap` already resolves through `Copy`, so resolving copies prepares `ShareBranchPhash` & `DeadPhash`).
pub fn forward_phash(circuit: &mut ProofCircuit) {
    forward_copies(circuit);
}

fn forward_copies(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());

    // Keep track of var-only handles so we never replace `BytesIntoNatives.bytes` etc. incorrectly.
    let mut var_only = vec![false; circuit.var_names.len()];
    for instr in &orig {
        match instr {
            CircuitInstr::BytesIntoNatives { bytes, .. }
            | CircuitInstr::FromBytes { bytes, .. }
            | CircuitInstr::Slice { bytes, .. }
                if (bytes.id as usize) < var_only.len() =>
            {
                var_only[bytes.id as usize] = true;
            }
            _ => {}
        }
    }

    for mut instr in orig {
        super::ssa::rewrite_instr_vals(&mut instr, |v| {
            let resolved = defs.resolve_val(circuit, v);
            if matches!(resolved, CircuitVal::Var(_))
                || matches!(v, CircuitVal::Var(ov) if !var_only.get(ov.id as usize).copied().unwrap_or(false))
            {
                *v = resolved;
            }
        });
        out.push(instr);
    }

    circuit.instructions = out;
}
