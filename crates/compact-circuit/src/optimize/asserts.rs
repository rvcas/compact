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

//! Path-sensitive equality/constant propagation from `Assert` and `ConstrainEq`
//! (`Damp/Optimize/Asserts.lean`).
//!
//! Once `Assert { cond }` or `ConstrainEq { a, b }` succeeds:
//! - `cond == 1` is recorded, and decomposed recursively across:
//!   - `CondSelect(c, a, b) == k`: if `b == const != k`, then `c == 1` and `a == k`
//!     (covers conjunction `select(a, b, 0) == 1` -> `a == 1, b == 1` and negation `select(a, 0, 1) == 1` -> `a == 0`).
//!     Symmetrically if `a == const != k`, then `c == 0` and `b == k`.
//!   - `TestEq(a, b) == 1`: if one side is constant, the other equals that constant!
//! - All subsequent operands, guards, witness arguments, and assertions replace known-constant
//!   variables with those constants.

use std::collections::{HashMap, HashSet};

use midnight_transient_crypto::curve::Fr;

use super::bounds::BoundsState;
use super::field::{circuit_val_to_fr, fr_to_circuit_val};
use super::simplify::simplify;
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

struct KnownFacts<'a> {
    circuit: &'a ProofCircuit,
    defs: &'a DefMap,
    eq_const: HashMap<u32, CircuitVal>,
    evald_vars: HashSet<u32>,
}

impl<'a> KnownFacts<'a> {
    fn new(circuit: &'a ProofCircuit, defs: &'a DefMap) -> Self {
        Self {
            circuit,
            defs,
            eq_const: HashMap::new(),
            evald_vars: HashSet::new(),
        }
    }

    fn resolve_val(&self, val: &CircuitVal) -> CircuitVal {
        let mut cur = self.defs.resolve_val(self.circuit, val);
        for _ in 0..16 {
            if let CircuitVal::Var(v) = &cur
                && let Some(k) = self.eq_const.get(&v.id)
            {
                cur = k.clone();
                continue;
            }
            break;
        }
        cur
    }

    fn assume_const(&mut self, val: &CircuitVal, target: Fr, depth: u8) {
        if depth == 0 {
            return;
        }
        let target_val = fr_to_circuit_val(target);
        let resolved = self.defs.resolve_val(self.circuit, val);
        if let CircuitVal::Var(v) = resolved {
            self.evald_vars.insert(v.id);
            self.eq_const
                .entry(v.id)
                .or_insert_with(|| target_val.clone());
            if let Some(instr) = self.defs.def_instr(self.circuit, v) {
                match instr {
                    CircuitInstr::Not { a, .. } => {
                        if target == Fr::from(1u64) {
                            self.assume_const(a, Fr::from(0u64), depth - 1);
                        } else if target == Fr::from(0u64) {
                            self.assume_const(a, Fr::from(1u64), depth - 1);
                        }
                    }
                    CircuitInstr::CondSelect { bit, a, b, .. } => {
                        if let Some(fb) = circuit_val_to_fr(&self.resolve_val(b))
                            && fb != target
                        {
                            self.assume_const(bit, Fr::from(1u64), depth - 1);
                            self.assume_const(a, target, depth - 1);
                        }
                        if let Some(fa) = circuit_val_to_fr(&self.resolve_val(a))
                            && fa != target
                        {
                            self.assume_const(bit, Fr::from(0u64), depth - 1);
                            self.assume_const(b, target, depth - 1);
                        }
                    }
                    CircuitInstr::TestEq { a, b, .. } if target == Fr::from(1u64) => {
                        let ra = self.resolve_val(a);
                        let rb = self.resolve_val(b);
                        if let Some(fa) = circuit_val_to_fr(&ra) {
                            self.assume_const(b, fa, depth - 1);
                        } else if let Some(fb) = circuit_val_to_fr(&rb) {
                            self.assume_const(a, fb, depth - 1);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn is_evald(&self, val: &CircuitVal) -> bool {
        match val {
            CircuitVal::Var(v) => self.evald_vars.contains(&v.id),
            _ => circuit_val_to_fr(val).is_some(),
        }
    }
}

/// Propagate known constant facts implied by earlier assertions and equality constraints.
pub fn asserts(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);
    let mut known = KnownFacts::new(&snapshot, &defs);
    let mut changed = false;

    // Track var-only byte handles so we never substitute an immediate constant there.
    let mut var_only = vec![false; circuit.var_names.len()];
    for instr in &circuit.instructions {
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

    let mut out = Vec::with_capacity(circuit.instructions.len());
    for mut instr in std::mem::take(&mut circuit.instructions) {
        // Rewrite operands (except Ledger ops themselves, where Ledger guard ONLY is rewritten,
        // preserving check_ledger_invariants!).
        match &mut instr {
            CircuitInstr::Ledger { guard, .. } => {
                let g = known.resolve_val(guard);
                if g != *guard {
                    *guard = g;
                    changed = true;
                }
            }
            _ => {
                super::ssa::rewrite_instr_vals(&mut instr, |v| {
                    if let CircuitVal::Var(ov) = v
                        && var_only.get(ov.id as usize).copied().unwrap_or(false)
                    {
                        return;
                    }
                    let rv = known.resolve_val(v);
                    if rv != *v {
                        *v = rv;
                        changed = true;
                    }
                });
            }
        }

        // Simplify CondSelect / Mul using `is_evald` where `simplify` alone requires totality.
        let mut drop_instr = false;
        let mut push_override: Option<CircuitInstr> = None;

        match &instr {
            CircuitInstr::CondSelect { bit, a, b, output } => {
                if bit.is_const_true() && known.is_evald(b) {
                    push_override = Some(CircuitInstr::Copy {
                        val: a.clone(),
                        output: *output,
                    });
                } else if bit.is_const_false() && known.is_evald(a) {
                    push_override = Some(CircuitInstr::Copy {
                        val: b.clone(),
                        output: *output,
                    });
                } else if a == b && known.is_evald(bit) && bounds.is_bit(bit) {
                    push_override = Some(CircuitInstr::Copy {
                        val: a.clone(),
                        output: *output,
                    });
                }
            }
            CircuitInstr::TestEq { a, b, output } if a == b && known.is_evald(a) => {
                push_override = Some(CircuitInstr::Copy {
                    val: CircuitVal::TRUE,
                    output: *output,
                });
            }
            CircuitInstr::Assert { cond, .. } if cond.is_const_true() => {
                drop_instr = true;
                changed = true;
            }
            _ => {}
        }

        let final_instr = if let Some(ov) = push_override {
            changed = true;
            ov
        } else {
            instr
        };

        // Mark operand vars evaluated and learn new facts from the instruction.
        super::ssa::visit_instr_uses(&final_instr, |v| {
            if let CircuitVal::Var(uv) = v {
                known.evald_vars.insert(uv.id);
            }
        });
        match &final_instr {
            CircuitInstr::Assert { cond, .. } => {
                known.assume_const(cond, Fr::from(1u64), 16);
            }
            CircuitInstr::ConstrainEq { a, b } => {
                if let Some(fa) = circuit_val_to_fr(a) {
                    known.assume_const(b, fa, 16);
                } else if let Some(fb) = circuit_val_to_fr(b) {
                    known.assume_const(a, fb, 16);
                }
            }
            _ => {}
        }

        if !drop_instr {
            out.push(final_instr);
        }
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}
