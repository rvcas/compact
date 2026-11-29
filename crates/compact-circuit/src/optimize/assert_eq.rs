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

//! Simplify `Assert(TestEq(e, 1))` to `Assert(e)` (`Damp/Optimize/AssertEq.lean`).

use midnight_transient_crypto::curve::Fr;

use super::field::circuit_val_to_fr;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Rewrite `Assert { cond: var, message }` where `var` is `TestEq(e, 1)` or `TestEq(1, e)`
/// to `Assert { cond: e, message }`. Note `var` may then be eliminated by DCE if unused elsewhere.
pub fn assert_eq(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let one = Fr::from(1u64);

    for idx in 0..circuit.instructions.len() {
        let new_cond = if let CircuitInstr::Assert { cond, .. } = &circuit.instructions[idx] {
            if let CircuitVal::Var(v) = defs.resolve_val(circuit, cond) {
                match defs.def_instr(circuit, v) {
                    Some(CircuitInstr::TestEq { a, b, .. }) => {
                        if circuit_val_to_fr(b) == Some(one) {
                            Some(a.clone())
                        } else if circuit_val_to_fr(a) == Some(one) {
                            Some(b.clone())
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            } else {
                None
            }
        } else {
            None
        };

        if let Some(c) = new_cond
            && let CircuitInstr::Assert { cond, .. } = &mut circuit.instructions[idx]
        {
            *cond = c;
        }
    }
}
