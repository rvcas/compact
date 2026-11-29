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

//! Bounds-based range-check, comparison, and `divmod` elimination (`Damp/Optimize/Bounds2.lean`).

use super::bounds::BoundsState;
use super::field::U256;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Run `Bounds2` interval propagation to eliminate redundant bit checks, fold decided
/// `LessThan` comparisons, and simplify non-overflowing `DivModPowerOfTwo`.
pub fn bounds2(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let mut bounds = BoundsState::new(circuit.var_names.len());
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());

    for instr in orig {
        match &instr {
            CircuitInstr::ConstrainToBoolean { val } if bounds.is_bit(val) => {
                // Proven in [0, 1].
            }
            CircuitInstr::ConstrainBits { val, bits }
                if *bits < 255 && bounds.fits_bits(val, *bits) =>
            {
                // Proven in [0, 2^bits - 1].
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
                    bounds.step_with_defs(&repl, circuit, &defs);
                    out.push(repl);
                    continue;
                } else if ib.hi.le_val(ia.lo) {
                    let repl = CircuitInstr::Copy {
                        val: CircuitVal::FALSE,
                        output: *output,
                    };
                    bounds.step_with_defs(&repl, circuit, &defs);
                    out.push(repl);
                    continue;
                }
                bounds.step_with_defs(&instr, circuit, &defs);
                out.push(instr);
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
                bounds.step_with_defs(&q_copy, circuit, &defs);
                bounds.step_with_defs(&r_copy, circuit, &defs);
                out.push(q_copy);
                out.push(r_copy);
            }
            _ => {
                bounds.step_with_defs(&instr, circuit, &defs);
                out.push(instr);
            }
        }
    }

    circuit.instructions = out;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CircuitVar, WireConstraint, WireType, WitnessOut, WitnessTarget};

    #[test]
    fn folds_disjoint_interval_lessthan_and_small_divmod() {
        let x = CircuitVar { id: 0 }; // uint<8>: [0, 255]
        let y = CircuitVar { id: 1 }; // witness uint<16>
        let lt = CircuitVar { id: 2 };
        let q = CircuitVar { id: 3 };
        let r = CircuitVar { id: 4 };
        let mut c = ProofCircuit {
            name: "t".into(),
            var_names: vec!["x".into(), "y".into(), "lt".into(), "q".into(), "r".into()],
            params: vec![],
            ret_type: compact_hir::Type::Boolean,
            ret_host_vars: vec![],
            inputs: vec![],
            output_types: vec![WireType::Native, WireType::Native, WireType::Native],
            opt_level: super::super::OptLevel::O2,
            ledger_optimized: false,
            instructions: vec![
                CircuitInstr::Witness {
                    guard: CircuitVal::TRUE,
                    target: WitnessTarget::Native(compact_hir::NativeWitnessKind::OwnPublicKey),
                    args: vec![],
                    ret_type: compact_hir::Type::Boolean,
                    outs: vec![
                        WitnessOut {
                            var: x,
                            val_t: WireType::Native,
                            constraint: WireConstraint::Bits(8),
                        },
                        WitnessOut {
                            var: y,
                            val_t: WireType::Native,
                            constraint: WireConstraint::Bits(16),
                        },
                    ],
                    host_outs: vec![],
                },
                // Duplicate ConstrainBits(x, 8) should be dropped
                CircuitInstr::ConstrainBits {
                    val: CircuitVal::Var(x),
                    bits: 8,
                },
                // x < 300 with 16 bits -> always true!
                CircuitInstr::LessThan {
                    a: CircuitVal::Var(x),
                    b: CircuitVal::Imm(300),
                    bits: 16,
                    output: lt,
                },
                // x / 2^10, x % 2^10 -> (0, x)
                CircuitInstr::DivModPowerOfTwo {
                    val: CircuitVal::Var(x),
                    bits: 10,
                    quotient: q,
                    remainder: r,
                },
                CircuitInstr::Output {
                    vals: vec![CircuitVal::Var(lt), CircuitVal::Var(q), CircuitVal::Var(r)],
                },
            ],
        };
        bounds2(&mut c);
        assert!(
            matches!(c.instructions[1], CircuitInstr::Copy { val: CircuitVal::Imm(1), output } if output == lt)
        );
        assert!(
            matches!(c.instructions[2], CircuitInstr::Copy { val: CircuitVal::Imm(0), output } if output == q)
        );
        assert!(
            matches!(c.instructions[3], CircuitInstr::Copy { val: CircuitVal::Var(v), output } if v == x && output == r)
        );
        assert_eq!(c.instructions.len(), 5);
    }
}
