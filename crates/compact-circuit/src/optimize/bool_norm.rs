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

//! Boolean-negation normalization (`Damp/Optimize/BoolNorm.lean`).
//!
//! When a boolean expression `c` is proven `0` or `1`:
//! - `CondSelect(!c, 0, 1) -> c`
//! - `CondSelect(!c, a, b) -> CondSelect(c, b, a)`
//! - `TestEq(!a, !b) -> TestEq(a, b)`
//! - `TestEq(!c, 1) -> TestEq(c, 0)` and `TestEq(!c, 0) -> TestEq(c, 1)`

use super::bounds::BoundsState;
use super::field::circuit_val_to_fr;
use super::simplify::simplify;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};
use midnight_transient_crypto::curve::Fr;

fn unwrap_neg(
    val: &CircuitVal,
    circuit: &ProofCircuit,
    defs: &DefMap,
    bounds: &BoundsState,
) -> Option<CircuitVal> {
    let resolved = defs.resolve_val(circuit, val);
    let CircuitVal::Var(v) = resolved else {
        return None;
    };
    let inner = match defs.def_instr(circuit, v)? {
        CircuitInstr::Not { a, .. } => a.clone(),
        CircuitInstr::CondSelect { bit, a, b, .. } if a.is_const_false() && b.is_const_true() => {
            bit.clone()
        }
        _ => return None,
    };
    let inner = defs.resolve_val(circuit, &inner);
    if bounds.is_bit(&inner) {
        Some(inner)
    } else {
        None
    }
}

/// Normalize boolean negations inside conditionals and equality tests.
pub fn bool_norm(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let bounds = BoundsState::from_circuit(circuit);
    let mut changed = false;

    for idx in 0..circuit.instructions.len() {
        let repl: Option<CircuitInstr> = match &circuit.instructions[idx] {
            CircuitInstr::CondSelect { bit, a, b, output } => {
                if let Some(c0) = unwrap_neg(bit, circuit, &defs, &bounds) {
                    if a.is_const_false() && b.is_const_true() {
                        Some(CircuitInstr::Copy {
                            val: c0,
                            output: *output,
                        })
                    } else {
                        Some(CircuitInstr::CondSelect {
                            bit: c0,
                            a: b.clone(),
                            b: a.clone(),
                            output: *output,
                        })
                    }
                } else {
                    None
                }
            }
            CircuitInstr::TestEq { a, b, output } => {
                let na = unwrap_neg(a, circuit, &defs, &bounds);
                let nb = unwrap_neg(b, circuit, &defs, &bounds);
                match (na, nb) {
                    (Some(a0), Some(b0)) => Some(CircuitInstr::TestEq {
                        a: a0,
                        b: b0,
                        output: *output,
                    }),
                    (Some(c0), None) => match circuit_val_to_fr(b) {
                        Some(k) if k == Fr::from(1u64) => Some(CircuitInstr::TestEq {
                            a: c0,
                            b: CircuitVal::FALSE,
                            output: *output,
                        }),
                        Some(k) if k == Fr::from(0u64) => Some(CircuitInstr::TestEq {
                            a: c0,
                            b: CircuitVal::TRUE,
                            output: *output,
                        }),
                        _ => None,
                    },
                    (None, Some(c0)) => match circuit_val_to_fr(a) {
                        Some(k) if k == Fr::from(1u64) => Some(CircuitInstr::TestEq {
                            a: c0,
                            b: CircuitVal::FALSE,
                            output: *output,
                        }),
                        Some(k) if k == Fr::from(0u64) => Some(CircuitInstr::TestEq {
                            a: c0,
                            b: CircuitVal::TRUE,
                            output: *output,
                        }),
                        _ => None,
                    },
                    (None, None) => None,
                }
            }
            _ => None,
        };
        if let Some(r) = repl {
            circuit.instructions[idx] = r;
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
    use crate::{CircuitVar, WireType};

    #[test]
    fn flips_negated_cond_select_and_eq() {
        let c = CircuitVar { id: 0 };
        let nc = CircuitVar { id: 1 };
        let eq = CircuitVar { id: 2 };
        let sel = CircuitVar { id: 3 };
        let mut pc = ProofCircuit {
            name: "t".into(),
            var_names: vec!["c".into(), "nc".into(), "eq".into(), "sel".into()],
            params: vec![],
            ret_type: compact_hir::Type::Boolean,
            ret_host_vars: vec![],
            inputs: vec![(c, WireType::Native)],
            output_types: vec![WireType::Native, WireType::Native],
            opt_level: super::super::OptLevel::O2,
            ledger_optimized: false,
            instructions: vec![
                CircuitInstr::ConstrainToBoolean {
                    val: CircuitVal::Var(c),
                },
                CircuitInstr::Not {
                    a: CircuitVal::Var(c),
                    output: nc,
                },
                CircuitInstr::TestEq {
                    a: CircuitVal::Var(nc),
                    b: CircuitVal::TRUE,
                    output: eq,
                },
                CircuitInstr::CondSelect {
                    bit: CircuitVal::Var(nc),
                    a: CircuitVal::Imm(10),
                    b: CircuitVal::Imm(20),
                    output: sel,
                },
                CircuitInstr::Output {
                    vals: vec![CircuitVal::Var(eq), CircuitVal::Var(sel)],
                },
            ],
        };
        bool_norm(&mut pc);
        assert!(pc.instructions.iter().any(|i| matches!(
            i,
            CircuitInstr::Not { a: CircuitVal::Var(v), .. } if *v == c
        )));
        assert!(pc.instructions.iter().any(|i| matches!(
            i,
            CircuitInstr::CondSelect { bit: CircuitVal::Var(v), a: CircuitVal::Imm(20), b: CircuitVal::Imm(10), .. } if *v == c
        )));
    }
}
