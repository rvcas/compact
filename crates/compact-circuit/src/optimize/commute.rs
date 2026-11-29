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

//! Commutative operand canonicalization followed by simplification (`Damp/Optimize/Commute.lean`).

use std::cmp::Ordering;

use super::choose::choose_cheaper;
use super::simplify::simplify;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

fn cmp_val(a: &CircuitVal, b: &CircuitVal) -> Ordering {
    match (a, b) {
        (CircuitVal::Imm(x), CircuitVal::Imm(y)) => x.cmp(y),
        (CircuitVal::Imm(_), _) => Ordering::Less,
        (_, CircuitVal::Imm(_)) => Ordering::Greater,
        (CircuitVal::ImmBytes(x), CircuitVal::ImmBytes(y)) => x.cmp(y),
        (CircuitVal::ImmBytes(_), CircuitVal::Var(_)) => Ordering::Less,
        (CircuitVal::Var(_), CircuitVal::ImmBytes(_)) => Ordering::Greater,
        (CircuitVal::Var(x), CircuitVal::Var(y)) => x.id.cmp(&y.id),
    }
}

fn canon_pair(a: &mut CircuitVal, b: &mut CircuitVal) {
    if cmp_val(a, b) == Ordering::Greater {
        std::mem::swap(a, b);
    }
}

/// Canonicalize commutative binary instructions (`Add`, `Mul`, `TestEq`, `ConstrainEq`)
/// and run [`simplify`], keeping the result only if cost decreases or ties cleanly.
pub fn commute_opt(circuit: &mut ProofCircuit) {
    choose_cheaper(circuit, |c| {
        for instr in &mut c.instructions {
            match instr {
                CircuitInstr::Add { a, b, .. }
                | CircuitInstr::Mul { a, b, .. }
                | CircuitInstr::TestEq { a, b, .. }
                | CircuitInstr::ConstrainEq { a, b } => canon_pair(a, b),
                _ => {}
            }
        }
        simplify(c);
    });
}
