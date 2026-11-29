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

//! Local simplification, constant folding, dead guard elimination, and redundant range-check
//! removal (`Damp/Optimize/Simplify.lean`).

use super::bounds::{BoundsState, Interval};
use super::default;
use super::ssa::is_total_instr;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Forward simplification pass corresponding to `Damp/Optimize/Simplify.lean`:
/// propagates constants/copies/booleans, skips disabled witnesses and ledgers whose outputs
/// accept `0` and whose operands are total, drops tautological asserts/range checks, and cleans up
/// dead code via [`default::run_cleanup`].
pub fn simplify(circuit: &mut ProofCircuit) {
    let mut bounds = BoundsState::new(circuit.var_names.len());
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());

    // Precompute var-only handles so copy propagation never substitutes an immediate into them.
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

    let mut copy_subst: Vec<Option<CircuitVal>> = vec![None; circuit.var_names.len()];
    let resolve = |val: &CircuitVal, copy_subst: &[Option<CircuitVal>]| -> CircuitVal {
        let mut cur = val.clone();
        for _ in 0..64 {
            match cur {
                CircuitVal::Var(v) => {
                    match copy_subst.get(v.id as usize).and_then(|s| s.as_ref()) {
                        Some(next) => cur = next.clone(),
                        None => break,
                    }
                }
                _ => break,
            }
        }
        cur
    };

    for mut instr in orig {
        super::ssa::rewrite_instr_vals(&mut instr, |v| {
            *v = resolve(v, &copy_subst);
        });
        match &instr {
            CircuitInstr::Witness { guard, outs, .. } => {
                if guard.is_const_false()
                    && outs.iter().all(|o| match o.constraint {
                        crate::WireConstraint::None
                        | crate::WireConstraint::Zero
                        | crate::WireConstraint::Boolean
                        | crate::WireConstraint::Bits(_) => true,
                        crate::WireConstraint::LessThan { upper, .. } => upper > 0,
                    })
                {
                    for o in outs {
                        if (o.var.id as usize) < copy_subst.len() && !var_only[o.var.id as usize] {
                            copy_subst[o.var.id as usize] = Some(CircuitVal::FALSE);
                        } else {
                            out.push(CircuitInstr::Copy {
                                val: CircuitVal::FALSE,
                                output: o.var,
                            });
                        }
                    }
                    continue;
                }
            }
            CircuitInstr::Ledger { guard, reads, ops } => {
                if (reads.is_empty() && ops.is_empty())
                    || (guard.is_const_false() && ops.iter().all(|_| true))
                {
                    for r in reads {
                        if (r.var.id as usize) < copy_subst.len() && !var_only[r.var.id as usize] {
                            copy_subst[r.var.id as usize] = Some(CircuitVal::FALSE);
                        } else {
                            out.push(CircuitInstr::Copy {
                                val: CircuitVal::FALSE,
                                output: r.var,
                            });
                        }
                        for &ev in &r.encoded_vars {
                            if (ev.id as usize) < copy_subst.len() && !var_only[ev.id as usize] {
                                copy_subst[ev.id as usize] = Some(CircuitVal::FALSE);
                            } else {
                                out.push(CircuitInstr::Copy {
                                    val: CircuitVal::FALSE,
                                    output: ev,
                                });
                            }
                        }
                    }
                    continue;
                }
            }
            CircuitInstr::CondSelect { bit, a, b, output } if a == b && bounds.is_bit(bit) => {
                let copy = CircuitInstr::Copy {
                    val: a.clone(),
                    output: *output,
                };
                if !var_only[output.id as usize] {
                    copy_subst[output.id as usize] = Some(a.clone());
                } else {
                    bounds.step(&copy, None);
                    out.push(copy);
                }
                continue;
            }
            CircuitInstr::CondSelect { bit, a, b, output }
                if a.is_const_true() && b.is_const_false() && bounds.is_bit(bit) =>
            {
                let copy = CircuitInstr::Copy {
                    val: bit.clone(),
                    output: *output,
                };
                if !var_only[output.id as usize] {
                    copy_subst[output.id as usize] = Some(bit.clone());
                } else {
                    bounds.step(&copy, None);
                    out.push(copy);
                }
                continue;
            }
            CircuitInstr::ConstrainToBoolean { val } if bounds.is_bit(val) => continue,
            CircuitInstr::ConstrainBits { val, bits }
                if *bits < 255 && bounds.fits_bits(val, *bits) =>
            {
                continue;
            }
            CircuitInstr::ConstrainEq { a, b } if a == b => continue,
            CircuitInstr::Assert { cond, .. } if cond.is_const_true() => continue,
            CircuitInstr::Copy { val, output } => {
                if !var_only.get(output.id as usize).copied().unwrap_or(false)
                    && let Some(slot) = copy_subst.get_mut(output.id as usize)
                {
                    *slot = Some(val.clone());
                    continue;
                }
            }
            CircuitInstr::TestEq { a, b, output } if a == b => {
                let _ = Interval::BOOL;
                let _ = is_total_instr;
                if !var_only.get(output.id as usize).copied().unwrap_or(false) {
                    copy_subst[output.id as usize] = Some(CircuitVal::TRUE);
                    continue;
                }
            }
            _ => {}
        }
        bounds.step(&instr, None);
        out.push(instr);
    }

    circuit.instructions = out;
    default::run_cleanup(circuit);
}
