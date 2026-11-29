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

//! Propagate byte-slot bit bounds discovered from executed `PersistentHash` instructions to
//! eliminate downstream `ConstrainBits`, `ConstrainToBoolean`, `LessThan`, and `DivModPowerOfTwo`
//! checks (`Damp/Optimize/HashBounds.lean`).

use super::bounds::{BoundsState, Interval};
use super::field::U256;
use super::hash_ranges::expr_hash_slots;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Forward scan tightening `BoundsState` from unconditionally executed `PersistentHash` byte slots
/// and folding redundant downstream range/comparison/divmod instructions (`--O3`).
pub fn hash_bounds(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut bounds = BoundsState::new(snapshot.var_names.len());
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());

    for instr in orig {
        match &instr {
            CircuitInstr::ConstrainToBoolean { val } if bounds.is_bit(val) => continue,
            CircuitInstr::ConstrainBits { val, bits }
                if *bits < 255 && bounds.fits_bits(val, *bits) =>
            {
                continue;
            }
            CircuitInstr::LessThan { a, b, bits, output }
                if *bits < 255 && bounds.fits_bits(a, *bits) && bounds.fits_bits(b, *bits) =>
            {
                let ia = bounds.get_val(a);
                let ib = bounds.get_val(b);
                if ia.hi.lt_val(ib.lo) {
                    let repl = CircuitInstr::Copy {
                        val: CircuitVal::TRUE,
                        output: *output,
                    };
                    bounds.step_with_defs(&repl, &snapshot, &defs);
                    out.push(repl);
                    continue;
                } else if ib.hi.le_val(ia.lo) {
                    let repl = CircuitInstr::Copy {
                        val: CircuitVal::FALSE,
                        output: *output,
                    };
                    bounds.step_with_defs(&repl, &snapshot, &defs);
                    out.push(repl);
                    continue;
                }
            }
            CircuitInstr::DivModPowerOfTwo {
                val,
                bits,
                quotient,
                remainder,
            } if *bits <= 254
                && bounds
                    .get_val(val)
                    .hi
                    .lt_val(U256::pow2(*bits).unwrap_or(U256::MAX)) =>
            {
                let q_copy = CircuitInstr::Copy {
                    val: CircuitVal::FALSE,
                    output: *quotient,
                };
                let r_copy = CircuitInstr::Copy {
                    val: val.clone(),
                    output: *remainder,
                };
                bounds.step_with_defs(&q_copy, &snapshot, &defs);
                bounds.step_with_defs(&r_copy, &snapshot, &defs);
                out.push(q_copy);
                out.push(r_copy);
                continue;
            }
            _ => {}
        }

        // Record any alignment byte-slot bounds enforced by this instruction.
        if !matches!(instr, CircuitInstr::Witness { .. }) {
            for (val, w) in expr_hash_slots(&instr) {
                bounds.tighten(&val, Interval::from_bits(w));
            }
        }
        bounds.step_with_defs(&instr, &snapshot, &defs);
        out.push(instr);
    }

    circuit.instructions = out;
}
