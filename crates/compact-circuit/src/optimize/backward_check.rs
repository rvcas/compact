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

//! Backward range/check elimination and guard strengthening (`Damp/Optimize/BackwardCheck.lean`).
//!
//! Scans backward/forward within effect-free local segments (no `Witness`/`Ledger` boundary):
//! - Drops an earlier `ConstrainToBoolean` / `ConstrainBits` on `v` if a later local check implies it
//! - Relaxes an inline `WitnessOut.constraint` to `None` when `0` satisfies the constraint and a
//!   later local check before any subsequent `Witness`/`Ledger` checks the same range
//! - Strengthens `Witness.guard` / `Ledger.guard` to `Imm(1)` when a later local check guarantees `guard == 1`.

use midnight_transient_crypto::curve::Fr;

use super::field::{U256, circuit_val_to_fr};
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, CircuitVar, ProofCircuit, WireConstraint, WireType};

fn is_local(instr: &CircuitInstr) -> bool {
    !matches!(
        instr,
        CircuitInstr::Witness { .. } | CircuitInstr::Ledger { .. } | CircuitInstr::Output { .. }
    )
}

fn constraint_holds(c: WireConstraint, x: Fr) -> bool {
    let u = U256::from_fr(x);
    match c {
        WireConstraint::None => true,
        WireConstraint::Zero => u == U256::ZERO,
        WireConstraint::Boolean => u.le_val(U256::ONE),
        WireConstraint::Bits(b) => {
            if b >= 255 {
                false
            } else {
                u.le_val(U256::max_for_bits(b))
            }
        }
        WireConstraint::LessThan { upper, bits } => {
            bits < 255 && u.lt_val(U256::from_u128(upper)) && u.le_val(U256::max_for_bits(bits))
        }
    }
}

fn constraint_implies(stronger: WireConstraint, weaker: WireConstraint) -> bool {
    if stronger == weaker || matches!(weaker, WireConstraint::None) {
        return true;
    }
    match (stronger, weaker) {
        (WireConstraint::Zero, w) => constraint_holds(w, Fr::from(0u64)),
        (WireConstraint::Boolean, WireConstraint::Bits(w)) => (1..255).contains(&w),
        (WireConstraint::Bits(w1), WireConstraint::Bits(w2)) => w1 <= w2 && w2 < 255,
        (WireConstraint::LessThan { bits: w1, .. }, WireConstraint::Bits(w2)) => {
            w1 <= w2 && w2 < 255
        }
        _ => false,
    }
}

fn check_implies_var(
    v: CircuitVar,
    needed: WireConstraint,
    instr: &CircuitInstr,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> bool {
    match instr {
        CircuitInstr::ConstrainToBoolean {
            val: CircuitVal::Var(u),
        } => *u == v && constraint_implies(WireConstraint::Boolean, needed),
        CircuitInstr::ConstrainBits {
            val: CircuitVal::Var(u),
            bits,
        } => *u == v && constraint_implies(WireConstraint::Bits(*bits), needed),
        CircuitInstr::ConstrainEq { a, b } => {
            if let (CircuitVal::Var(u), Some(k)) = (a, circuit_val_to_fr(b)) {
                return *u == v && constraint_holds(needed, k);
            }
            if let (Some(k), CircuitVal::Var(u)) = (circuit_val_to_fr(a), b) {
                return *u == v && constraint_holds(needed, k);
            }
            false
        }
        CircuitInstr::Assert { cond, .. } => {
            if let CircuitVal::Var(cv) = defs.resolve_val(circuit, cond)
                && let Some(CircuitInstr::TestEq { a, b, .. }) = defs.def_instr(circuit, cv)
            {
                if let (CircuitVal::Var(u), Some(k)) = (a, circuit_val_to_fr(b)) {
                    return *u == v && constraint_holds(needed, k);
                }
                if let (Some(k), CircuitVal::Var(u)) = (circuit_val_to_fr(a), b) {
                    return *u == v && constraint_holds(needed, k);
                }
            }
            false
        }
        _ => false,
    }
}

fn later_implies_var(
    v: CircuitVar,
    needed: WireConstraint,
    rest: &[CircuitInstr],
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> bool {
    for instr in rest {
        if !is_local(instr) {
            return false;
        }
        if check_implies_var(v, needed, instr, circuit, defs) {
            return true;
        }
    }
    false
}

fn check_implies_guard_true(
    g: &CircuitVal,
    instr: &CircuitInstr,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> bool {
    let rg = defs.resolve_val(circuit, g);
    let one = Fr::from(1u64);
    match instr {
        CircuitInstr::Assert { cond, .. } => {
            let rc = defs.resolve_val(circuit, cond);
            if rc == rg {
                return true;
            }
            if let CircuitVal::Var(cv) = rc
                && let Some(CircuitInstr::TestEq { a, b, .. }) = defs.def_instr(circuit, cv)
            {
                if (defs.resolve_val(circuit, a) == rg && circuit_val_to_fr(b) == Some(one))
                    || (defs.resolve_val(circuit, b) == rg && circuit_val_to_fr(a) == Some(one))
                {
                    return true;
                }
                // Also if g itself is `TestEq(x, k)` and later `Assert(TestEq(x, k))`!
                if let CircuitVal::Var(gv) = rg
                    && let Some(CircuitInstr::TestEq { a: ga, b: gb, .. }) =
                        defs.def_instr(circuit, gv)
                    && ((a == ga && b == gb) || (a == gb && b == ga))
                {
                    return true;
                }
            }
            false
        }
        CircuitInstr::ConstrainEq { a, b } => {
            if (defs.resolve_val(circuit, a) == rg && circuit_val_to_fr(b) == Some(one))
                || (defs.resolve_val(circuit, b) == rg && circuit_val_to_fr(a) == Some(one))
            {
                return true;
            }
            if let CircuitVal::Var(gv) = rg
                && let Some(CircuitInstr::TestEq { a: ga, b: gb, .. }) = defs.def_instr(circuit, gv)
                && ((a == ga && b == gb) || (a == gb && b == ga))
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn later_implies_guard_true(
    g: &CircuitVal,
    rest: &[CircuitInstr],
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> bool {
    for instr in rest {
        if !is_local(instr) {
            return false;
        }
        if check_implies_guard_true(g, instr, circuit, defs) {
            return true;
        }
    }
    false
}

/// Eliminate range constraints made redundant by later checks and strengthen guards forced to `1`.
pub fn backward_check(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let mut out = Vec::with_capacity(snapshot.instructions.len());

    for (idx, instr) in snapshot.instructions.iter().enumerate() {
        let rest = &snapshot.instructions[idx + 1..];
        match instr {
            CircuitInstr::ConstrainToBoolean {
                val: CircuitVal::Var(v),
            } if later_implies_var(*v, WireConstraint::Boolean, rest, &snapshot, &defs) => {
                continue;
            }
            CircuitInstr::ConstrainBits {
                val: CircuitVal::Var(v),
                bits,
            } if later_implies_var(*v, WireConstraint::Bits(*bits), rest, &snapshot, &defs) => {
                continue;
            }
            CircuitInstr::Witness {
                guard,
                target,
                args,
                ret_type,
                outs,
                host_outs,
            } => {
                let mut new_w = CircuitInstr::Witness {
                    guard: guard.clone(),
                    target: target.clone(),
                    args: args.clone(),
                    ret_type: ret_type.clone(),
                    outs: outs.clone(),
                    host_outs: host_outs.clone(),
                };
                if let CircuitInstr::Witness {
                    guard: g, outs: o, ..
                } = &mut new_w
                {
                    if !g.is_const_true() && later_implies_guard_true(g, rest, &snapshot, &defs) {
                        *g = CircuitVal::TRUE;
                    }
                    for wo in o.iter_mut() {
                        if wo.val_t == WireType::Native
                            && !matches!(wo.constraint, WireConstraint::None)
                            && constraint_holds(wo.constraint, Fr::from(0u64))
                            && later_implies_var(wo.var, wo.constraint, rest, &snapshot, &defs)
                        {
                            wo.constraint = WireConstraint::None;
                        }
                    }
                }
                out.push(new_w);
            }
            CircuitInstr::Ledger { guard, reads, ops } => {
                let mut new_g = guard.clone();
                if !new_g.is_const_true()
                    && later_implies_guard_true(&new_g, rest, &snapshot, &defs)
                {
                    new_g = CircuitVal::TRUE;
                }
                out.push(CircuitInstr::Ledger {
                    guard: new_g,
                    reads: reads.clone(),
                    ops: ops.clone(),
                });
            }
            _ => out.push(instr.clone()),
        }
    }

    circuit.instructions = out;
}
