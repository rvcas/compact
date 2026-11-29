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

//! Field algebraic normalization & cancellation over linear combinations (`Damp/Optimize/Algebra.lean`).
//!
//! Recognizes affine linear combinations `k + sum(c_i * v_i)` over the SSA def graph (`DefMap`):
//! - Cancels inverse terms (`x + (-x) -> 0`, `(a + b) - b -> a`, `(a - k) + k -> a`)
//! - Folds stacked constant shifts `(a + k1) + k2 -> a + (k1 + k2)`
//! - Simplifies `TestEq(Add(a, c1), Add(a, c2)) -> Imm(c1 == c2)` and `TestEq(a + k, b) -> TestEq(a, b - k)`
//! - Simplifies `LessThan(a, a, bits) -> 0` and `LessThan(a, 0, bits) -> 0` when operands fit `bits`

use std::collections::BTreeMap;

use midnight_transient_crypto::curve::Fr;

use super::bounds::BoundsState;
use super::field::{circuit_val_to_fr, fr_to_circuit_val};
use super::simplify::simplify;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, CircuitVar, ProofCircuit};

const MAX_LINEAR_TERMS: usize = 8;

#[derive(Debug, Clone, PartialEq, Eq)]
struct Linear {
    constant: Fr,
    /// Ordered `var_id -> non-zero coeff`.
    terms: BTreeMap<u32, Fr>,
}

impl Linear {
    fn from_val(
        val: &CircuitVal,
        defs: &DefMap,
        circuit: &ProofCircuit,
        depth: u8,
    ) -> Option<Self> {
        if let Some(c) = circuit_val_to_fr(val) {
            return Some(Self {
                constant: c,
                terms: BTreeMap::new(),
            });
        }
        let CircuitVal::Var(v) = val else {
            return None;
        };
        if depth > 0
            && let Some(instr) = defs.def_instr(circuit, *v)
        {
            match instr {
                CircuitInstr::Copy { val: inner, .. } => {
                    return Self::from_val(inner, defs, circuit, depth - 1);
                }
                CircuitInstr::Neg { a, .. } => {
                    let mut la = Self::from_val(a, defs, circuit, depth - 1)?;
                    la.negate();
                    return Some(la);
                }
                CircuitInstr::Add { a, b, .. } => {
                    let la = Self::from_val(a, defs, circuit, depth - 1)?;
                    let lb = Self::from_val(b, defs, circuit, depth - 1)?;
                    return la.add(&lb);
                }
                CircuitInstr::Mul { a, b, .. } => {
                    if let Some(k) = circuit_val_to_fr(a) {
                        let mut lb = Self::from_val(b, defs, circuit, depth - 1)?;
                        lb.scale(k);
                        return Some(lb);
                    }
                    if let Some(k) = circuit_val_to_fr(b) {
                        let mut la = Self::from_val(a, defs, circuit, depth - 1)?;
                        la.scale(k);
                        return Some(la);
                    }
                }
                _ => {}
            }
        }
        let mut terms = BTreeMap::new();
        terms.insert(v.id, Fr::from(1u64));
        Some(Self {
            constant: Fr::from(0u64),
            terms,
        })
    }

    fn negate(&mut self) {
        self.constant = -self.constant;
        for c in self.terms.values_mut() {
            *c = -*c;
        }
    }

    fn scale(&mut self, k: Fr) {
        if k == Fr::from(0u64) {
            self.constant = k;
            self.terms.clear();
            return;
        }
        self.constant = self.constant * k;
        for c in self.terms.values_mut() {
            *c = *c * k;
        }
    }

    fn add(mut self, other: &Self) -> Option<Self> {
        self.constant = self.constant + other.constant;
        for (&v, &c) in &other.terms {
            let new_c = self.terms.get(&v).copied().unwrap_or(Fr::from(0u64)) + c;
            if new_c == Fr::from(0u64) {
                self.terms.remove(&v);
            } else {
                self.terms.insert(v, new_c);
            }
        }
        if self.terms.len() <= MAX_LINEAR_TERMS {
            Some(self)
        } else {
            None
        }
    }

    fn sub(self, other: &Self) -> Option<Self> {
        let mut neg = other.clone();
        neg.negate();
        self.add(&neg)
    }
}

/// Normalize algebraic identities, cancellations, and linear comparisons.
pub fn algebra(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let bounds = BoundsState::from_circuit(circuit);
    let mut changed = false;

    for idx in 0..circuit.instructions.len() {
        let instr = &circuit.instructions[idx];
        let mut replacement: Option<CircuitInstr> = None;

        match instr {
            CircuitInstr::Add { a, b, output } | CircuitInstr::Mul { a, b, output } => {
                let is_add = matches!(instr, CircuitInstr::Add { .. });
                if is_add {
                    if let (Some(la), Some(lb)) = (
                        Linear::from_val(a, &defs, circuit, 4),
                        Linear::from_val(b, &defs, circuit, 4),
                    ) && let Some(sum) = la.add(&lb)
                    {
                        if sum.terms.is_empty() {
                            replacement = Some(CircuitInstr::Copy {
                                val: fr_to_circuit_val(sum.constant),
                                output: *output,
                            });
                        } else if sum.terms.len() == 1 {
                            let (&vid, &coeff) = sum.terms.iter().next().unwrap();
                            let v_val = CircuitVal::Var(CircuitVar { id: vid });
                            if coeff == Fr::from(1u64) {
                                if sum.constant == Fr::from(0u64) {
                                    replacement = Some(CircuitInstr::Copy {
                                        val: v_val,
                                        output: *output,
                                    });
                                } else if !a.eq(&v_val)
                                    || circuit_val_to_fr(b) != Some(sum.constant)
                                {
                                    // Collapsed nested shifts `(v + k1) + k2 -> v + (k1 + k2)`!
                                    if let CircuitVal::Var(_) = a
                                        && defs
                                            .def_instr(
                                                circuit,
                                                match a {
                                                    CircuitVal::Var(av) => *av,
                                                    _ => unreachable!(),
                                                },
                                            )
                                            .is_some_and(|i| {
                                                matches!(
                                                    i,
                                                    CircuitInstr::Add { .. }
                                                        | CircuitInstr::Neg { .. }
                                                )
                                            })
                                    {
                                        replacement = Some(CircuitInstr::Add {
                                            a: v_val,
                                            b: fr_to_circuit_val(sum.constant),
                                            output: *output,
                                        });
                                    }
                                }
                            } else if coeff == -Fr::from(1u64) && sum.constant == Fr::from(0u64) {
                                replacement = Some(CircuitInstr::Neg {
                                    a: v_val,
                                    output: *output,
                                });
                            }
                        }
                    }
                } else {
                    // Mul algebraic identities:
                    if let (Some(la), Some(lb)) = (
                        Linear::from_val(a, &defs, circuit, 3),
                        Linear::from_val(b, &defs, circuit, 3),
                    ) {
                        if la.terms.is_empty() && la.constant == Fr::from(0u64)
                            || lb.terms.is_empty() && lb.constant == Fr::from(0u64)
                        {
                            replacement = Some(CircuitInstr::Copy {
                                val: CircuitVal::FALSE,
                                output: *output,
                            });
                        } else if la.terms.is_empty() && la.constant == Fr::from(1u64) {
                            replacement = Some(CircuitInstr::Copy {
                                val: b.clone(),
                                output: *output,
                            });
                        } else if lb.terms.is_empty() && lb.constant == Fr::from(1u64) {
                            replacement = Some(CircuitInstr::Copy {
                                val: a.clone(),
                                output: *output,
                            });
                        }
                    }
                }
            }
            CircuitInstr::TestEq { a, b, output } => {
                if let (Some(la), Some(lb)) = (
                    Linear::from_val(a, &defs, circuit, 4),
                    Linear::from_val(b, &defs, circuit, 4),
                ) && let Some(diff) = la.clone().sub(&lb)
                {
                    if diff.terms.is_empty() {
                        let eq_const = diff.constant == Fr::from(0u64);
                        replacement = Some(CircuitInstr::Copy {
                            val: if eq_const {
                                CircuitVal::TRUE
                            } else {
                                CircuitVal::FALSE
                            },
                            output: *output,
                        });
                    } else if diff.terms.len() == 1 {
                        let (&vid, &coeff) = diff.terms.iter().next().unwrap();
                        if coeff != Fr::from(0u64) {
                            let target = (-diff.constant) / coeff;
                            let var_val = CircuitVal::Var(CircuitVar { id: vid });
                            let target_val = fr_to_circuit_val(target);
                            if *a != var_val || *b != target_val {
                                replacement = Some(CircuitInstr::TestEq {
                                    a: var_val,
                                    b: target_val,
                                    output: *output,
                                });
                            }
                        }
                    }
                }
            }
            CircuitInstr::LessThan { a, b, bits, output } => {
                if *bits < 255 && bounds.fits_bits(a, *bits) && bounds.fits_bits(b, *bits) {
                    let ra = defs.resolve_val(circuit, a);
                    let rb = defs.resolve_val(circuit, b);
                    if ra == rb || rb.is_const_false() {
                        replacement = Some(CircuitInstr::Copy {
                            val: CircuitVal::FALSE,
                            output: *output,
                        });
                    }
                }
            }
            CircuitInstr::ConstrainEq { a, b } => {
                if let (Some(la), Some(lb)) = (
                    Linear::from_val(a, &defs, circuit, 4),
                    Linear::from_val(b, &defs, circuit, 4),
                ) && let Some(diff) = la.sub(&lb)
                    && diff.terms.len() == 1
                {
                    let (&vid, &coeff) = diff.terms.iter().next().unwrap();
                    if coeff != Fr::from(0u64) {
                        let target = (-diff.constant) / coeff;
                        let var_val = CircuitVal::Var(CircuitVar { id: vid });
                        let target_val = fr_to_circuit_val(target);
                        if *a != var_val || *b != target_val {
                            replacement = Some(CircuitInstr::ConstrainEq {
                                a: var_val,
                                b: target_val,
                            });
                        }
                    }
                }
            }
            _ => {}
        }

        if let Some(repl) = replacement {
            circuit.instructions[idx] = repl;
            changed = true;
        }
    }

    if changed {
        simplify(circuit);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::WireType;

    #[test]
    fn cancels_stacked_addition_and_test_eq_offsets() {
        let x = CircuitVar { id: 0 };
        let add1 = CircuitVar { id: 1 };
        let add2 = CircuitVar { id: 2 };
        let eq = CircuitVar { id: 3 };
        let mut c = ProofCircuit {
            name: "t".into(),
            var_names: vec!["x".into(), "a1".into(), "a2".into(), "eq".into()],
            params: vec![],
            ret_type: compact_hir::Type::Boolean,
            ret_host_vars: vec![],
            inputs: vec![(x, WireType::Native)],
            output_types: vec![WireType::Native, WireType::Native],
            opt_level: super::super::OptLevel::O2,
            ledger_optimized: false,
            instructions: vec![
                CircuitInstr::Add {
                    a: CircuitVal::Var(x),
                    b: CircuitVal::Imm(5),
                    output: add1,
                },
                CircuitInstr::Add {
                    a: CircuitVal::Var(add1),
                    b: CircuitVal::Imm(-5),
                    output: add2,
                },
                CircuitInstr::TestEq {
                    a: CircuitVal::Var(add1),
                    b: CircuitVal::Var(add1),
                    output: eq,
                },
                CircuitInstr::Output {
                    vals: vec![CircuitVal::Var(add2), CircuitVal::Var(eq)],
                },
            ],
        };
        algebra(&mut c);
        assert_eq!(
            c.instructions,
            vec![CircuitInstr::Output {
                vals: vec![CircuitVal::Var(x), CircuitVal::TRUE],
            }]
        );
    }
}
