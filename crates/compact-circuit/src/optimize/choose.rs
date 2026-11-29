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

//! Cost-guided pass selection (`Damp/Optimize/Choose.lean`).

use super::Pass;
use super::ssa::estimate_zkir_cost;
use crate::ProofCircuit;

/// Run both `f` and `g` on clones of `circuit` and commit whichever `better` prefers.
pub fn choose(
    circuit: &mut ProofCircuit,
    f: Pass,
    g: Pass,
    better: fn(&ProofCircuit, &ProofCircuit) -> bool,
) {
    let mut a = circuit.clone();
    f(&mut a);
    let mut b = circuit.clone();
    g(&mut b);
    *circuit = if better(&a, &b) { a } else { b };
}

/// Apply `f` only if it strictly reduces estimated ZKIR cost (or matches cost with fewer instructions).
pub fn choose_cheaper(circuit: &mut ProofCircuit, f: Pass) {
    let mut candidate = circuit.clone();
    f(&mut candidate);
    let cand_cost = estimate_zkir_cost(&candidate);
    let orig_cost = estimate_zkir_cost(circuit);
    if cand_cost < orig_cost
        || (cand_cost == orig_cost && candidate.instructions.len() < circuit.instructions.len())
    {
        *circuit = candidate;
    }
}
