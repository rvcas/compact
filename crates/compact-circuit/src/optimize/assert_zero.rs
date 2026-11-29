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

//! Lower `Assert(TestEq(a, b))` into a zero-row `ConstrainEq { a, b }`
//! (`Damp/Optimize/AssertZero.lean`).

use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Rewrite `Assert { cond }` whose condition resolves to `TestEq(a, b)` into
/// `ConstrainEq { a, b }`. Dead `TestEq` instructions are reclaimed by DCE/simplify.
pub fn assert_zero(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    for idx in 0..circuit.instructions.len() {
        let repl = if let CircuitInstr::Assert { cond, .. } = &circuit.instructions[idx] {
            if let CircuitVal::Var(v) = defs.resolve_val(circuit, cond) {
                match defs.def_instr(circuit, v) {
                    Some(CircuitInstr::TestEq { a, b, .. }) => Some(CircuitInstr::ConstrainEq {
                        a: a.clone(),
                        b: b.clone(),
                    }),
                    _ => None,
                }
            } else {
                None
            }
        } else {
            None
        };
        if let Some(r) = repl {
            circuit.instructions[idx] = r;
        }
    }
}
