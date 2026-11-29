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

//! Collapse disjunctive equality chains (`x == lo || x == lo+1 || ... || x == hi`) into a
//! single contiguous range check (`Damp/Optimize/RangeOr.lean`).

use super::bounds::BoundsState;
use super::choose::choose_cheaper;
use super::field::{U256, circuit_val_to_fr, fr_to_circuit_val};
use super::simplify::simplify;
use super::ssa::{DefMap, alloc_var};
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

fn extract_eq_ors(
    val: &CircuitVal,
    circuit: &ProofCircuit,
    defs: &DefMap,
    fuel: usize,
) -> Option<(CircuitVal, Vec<u128>)> {
    if fuel == 0 {
        return None;
    }
    let CircuitVal::Var(v) = defs.resolve_val(circuit, val) else {
        return None;
    };
    match defs.def_instr(circuit, v)? {
        CircuitInstr::TestEq { a, b, .. } => {
            if let Some(fb) = circuit_val_to_fr(b).and_then(|f| U256::from_fr(f).to_u128()) {
                return Some((defs.resolve_val(circuit, a), vec![fb]));
            }
            if let Some(fa) = circuit_val_to_fr(a).and_then(|f| U256::from_fr(f).to_u128()) {
                return Some((defs.resolve_val(circuit, b), vec![fa]));
            }
            None
        }
        CircuitInstr::CondSelect { bit, a, b, .. } if a.is_const_true() => {
            let (x1, mut ks1) = extract_eq_ors(bit, circuit, defs, fuel - 1)?;
            let (x2, ks2) = extract_eq_ors(b, circuit, defs, fuel - 1)?;
            if x1 == x2 {
                ks1.extend(ks2);
                Some((x1, ks1))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn contiguous_range(ks: &[u128]) -> Option<(u128, u128, u32)> {
    let &first = ks.first()?;
    let lo = ks.iter().copied().fold(first, u128::min);
    let hi = ks.iter().copied().fold(first, u128::max);
    let len = hi.checked_sub(lo)?.checked_add(1)?;
    if !(4..=256).contains(&len) {
        return None;
    }
    let w = (u128::BITS - len.leading_zeros()).max(1);
    if w >= 254 {
        return None;
    }
    let pow2_w = 1u128 << w;
    if len >= pow2_w {
        return None;
    }
    for i in 0..len {
        if !ks.contains(&(lo + i)) {
            return None;
        }
    }
    Some((lo, len, w))
}

/// Replace contiguous disjunction chains `x == lo || ... || x == hi` in `Assert` with a single
/// range check `x - lo < len` when profitable (`choose_cheaper`).
pub fn range_or(circuit: &mut ProofCircuit) {
    choose_cheaper(circuit, range_or_inner);
}

fn range_or_inner(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for instr in orig {
        if let CircuitInstr::Assert { cond, message } = &instr
            && let Some((x, ks)) = extract_eq_ors(cond, &snapshot, &defs, 32)
            && bounds.is_val_total(&snapshot, &defs, &x)
            && let Some((lo, len, bits)) = contiguous_range(&ks)
        {
            let shifted = if lo == 0 {
                x
            } else {
                let s = alloc_var(circuit, "range_shift");
                let neg_lo = -super::field::fr_from_u128(lo);
                out.push(CircuitInstr::Add {
                    a: x,
                    b: fr_to_circuit_val(neg_lo),
                    output: s,
                });
                CircuitVal::Var(s)
            };
            let lt_out = alloc_var(circuit, "in_range");
            out.push(CircuitInstr::LessThan {
                a: shifted,
                b: CircuitVal::Imm(len as i128),
                bits,
                output: lt_out,
            });
            out.push(CircuitInstr::Assert {
                cond: CircuitVal::Var(lt_out),
                message: message.clone(),
            });
            changed = true;
            continue;
        }
        out.push(instr);
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}
