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

//! Sound non-modular unsigned integer interval analysis (`Damp/Optimize/Bounds.lean`).
//!
//! Tracks closed intervals `[lo, hi]` over canonical BLS12-381 `Fr` values `[0, p - 1]` for every
//! SSA variable in a [`ProofCircuit`]. Also computes conservative `is_bit` (`hi <= 1`),
//! `fits_bits` (`hi <= 2^bits - 1`), and `is_total` predicates.

use midnight_transient_crypto::curve::Fr;

use super::field::{U256, circuit_val_to_fr};
use super::ssa::DefMap;
use crate::{CircuitInstr, CircuitVal, CircuitVar, ProofCircuit, WireConstraint, WireType};

/// Closed interval `[lo, hi]` with `0 <= lo <= hi <= p - 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub lo: U256,
    pub hi: U256,
}

impl Interval {
    pub const FULL: Self = Self {
        lo: U256::ZERO,
        hi: U256::FR_MAX,
    };

    pub const BOOL: Self = Self {
        lo: U256::ZERO,
        hi: U256::ONE,
    };

    pub fn constant(v: U256) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn from_bits(bits: u32) -> Self {
        Self {
            lo: U256::ZERO,
            hi: U256::max_for_bits(bits),
        }
    }

    pub fn from_constraint(c: WireConstraint) -> Self {
        match c {
            WireConstraint::None => Self::FULL,
            WireConstraint::Zero => Self::constant(U256::ZERO),
            WireConstraint::Boolean => Self::BOOL,
            WireConstraint::Bits(b) => Self::from_bits(b),
            WireConstraint::LessThan { upper, bits } => {
                let u_max = if upper == 0 {
                    U256::ZERO
                } else {
                    U256::from_u128(upper - 1)
                };
                Self {
                    lo: U256::ZERO,
                    hi: u_max.min_val(U256::max_for_bits(bits)),
                }
            }
        }
    }

    pub fn intersect(self, other: Self) -> Self {
        let lo = self.lo.max_val(other.lo);
        let hi = self.hi.min_val(other.hi);
        if lo.le_val(hi) {
            Self { lo, hi }
        } else {
            // Unreachable state if constraints conflict; stay conservative inside `FULL`
            // without crashing downstream passes.
            Self {
                lo: other.lo,
                hi: other.hi,
            }
        }
    }

    pub fn union(self, other: Self) -> Self {
        Self {
            lo: self.lo.min_val(other.lo),
            hi: self.hi.max_val(other.hi),
        }
    }

    pub fn is_bit(self) -> bool {
        self.hi.le_val(U256::ONE)
    }

    pub fn fits_bits(self, bits: u32) -> bool {
        if bits >= 255 {
            true
        } else {
            self.hi.le_val(U256::max_for_bits(bits))
        }
    }

    pub fn is_zero(self) -> bool {
        self.lo == U256::ZERO && self.hi == U256::ZERO
    }

    pub fn add_non_wrapping(self, other: Self) -> Self {
        match self.hi.checked_add(other.hi) {
            Some(hi_sum) if hi_sum.fits_fr() => {
                let lo_sum = self.lo.checked_add(other.lo).unwrap_or(U256::ZERO);
                Self {
                    lo: lo_sum,
                    hi: hi_sum,
                }
            }
            _ => Self::FULL,
        }
    }

    pub fn mul_non_wrapping(self, other: Self) -> Self {
        match self.hi.checked_mul(other.hi) {
            Some(hi_prod) if hi_prod.fits_fr() => {
                let lo_prod = self.lo.checked_mul(other.lo).unwrap_or(U256::ZERO);
                Self {
                    lo: lo_prod,
                    hi: hi_prod,
                }
            }
            _ => Self::FULL,
        }
    }
}

/// Flow-sensitive interval bounds indexed by `CircuitVar.id`.
#[derive(Debug, Clone)]
pub struct BoundsState {
    pub intervals: Vec<Interval>,
}

impl BoundsState {
    pub fn new(num_vars: usize) -> Self {
        Self {
            intervals: vec![Interval::FULL; num_vars],
        }
    }

    pub fn from_circuit(circuit: &ProofCircuit) -> Self {
        let mut st = Self::new(circuit.var_names.len());
        for instr in &circuit.instructions {
            st.step(instr, Some(circuit));
        }
        st
    }

    pub fn ensure_var(&mut self, v: CircuitVar) {
        if (v.id as usize) >= self.intervals.len() {
            self.intervals.resize(v.id as usize + 1, Interval::FULL);
        }
    }

    pub fn get_var(&self, v: CircuitVar) -> Interval {
        self.intervals
            .get(v.id as usize)
            .copied()
            .unwrap_or(Interval::FULL)
    }

    pub fn get_val(&self, val: &CircuitVal) -> Interval {
        match val {
            CircuitVal::Var(v) => self.get_var(*v),
            _ => circuit_val_to_fr(val)
                .map(|f| Interval::constant(U256::from_fr(f)))
                .unwrap_or(Interval::FULL),
        }
    }

    pub fn is_bit(&self, val: &CircuitVal) -> bool {
        self.get_val(val).is_bit()
    }

    pub fn fits_bits(&self, val: &CircuitVal, bits: u32) -> bool {
        self.get_val(val).fits_bits(bits)
    }

    pub fn tighten(&mut self, val: &CircuitVal, interval: Interval) {
        if let CircuitVal::Var(v) = val {
            self.ensure_var(*v);
            self.intervals[v.id as usize] = self.intervals[v.id as usize].intersect(interval);
        }
    }

    pub fn set_var(&mut self, v: CircuitVar, interval: Interval) {
        self.ensure_var(v);
        self.intervals[v.id as usize] = interval;
    }

    /// Whether evaluating `val` / the instruction producing `val` cannot fail.
    pub fn is_val_total(&self, circuit: &ProofCircuit, defs: &DefMap, val: &CircuitVal) -> bool {
        match val {
            CircuitVal::Imm(_) | CircuitVal::ImmBytes(_) => circuit_val_to_fr(val).is_some(),
            CircuitVal::Var(v) => match defs.def_instr(circuit, *v) {
                None => true, // circuit input
                Some(instr) => self.is_instr_total(circuit, defs, instr),
            },
        }
    }

    pub fn is_instr_total(
        &self,
        circuit: &ProofCircuit,
        defs: &DefMap,
        instr: &CircuitInstr,
    ) -> bool {
        match instr {
            CircuitInstr::Copy { val, .. } => self.is_val_total(circuit, defs, val),
            CircuitInstr::Neg { a, .. }
            | CircuitInstr::Not { a, .. }
            | CircuitInstr::ToBytes { input: a, .. }
            | CircuitInstr::EcMulGenerator { scalar: a, .. }
            | CircuitInstr::IntoCoordinates { point: a, .. } => self.is_val_total(circuit, defs, a),
            CircuitInstr::Add { a, b, .. }
            | CircuitInstr::Mul { a, b, .. }
            | CircuitInstr::TestEq { a, b, .. }
            | CircuitInstr::EcMul { a, scalar: b, .. }
            | CircuitInstr::FromCoordinates { x: a, y: b, .. } => {
                self.is_val_total(circuit, defs, a) && self.is_val_total(circuit, defs, b)
            }
            CircuitInstr::LessThan { a, b, bits, .. } => {
                *bits < 255
                    && self.fits_bits(a, *bits)
                    && self.fits_bits(b, *bits)
                    && self.is_val_total(circuit, defs, a)
                    && self.is_val_total(circuit, defs, b)
            }
            CircuitInstr::CondSelect { bit, a, b, .. } => {
                self.is_bit(bit)
                    && self.is_val_total(circuit, defs, bit)
                    && self.is_val_total(circuit, defs, a)
                    && self.is_val_total(circuit, defs, b)
            }
            CircuitInstr::TransientHash { inputs, .. }
            | CircuitInstr::HashToCurve { inputs, .. } => {
                inputs.iter().all(|v| self.is_val_total(circuit, defs, v))
            }
            CircuitInstr::DivModPowerOfTwo { val, bits, .. } => {
                *bits <= 254 && self.is_val_total(circuit, defs, val)
            }
            _ => false,
        }
    }

    /// Advance interval state across one instruction. If `circuit` is `Some`, also refines
    /// `Assert(LessThan)` and `Assert(TestEq)` using `DefMap`-free direct instruction lookback
    /// by checking `DefMap::build` externally or passing `step_with_defs`.
    pub fn step(&mut self, instr: &CircuitInstr, circuit: Option<&ProofCircuit>) {
        match instr {
            CircuitInstr::Witness { outs, .. } => {
                for out in outs {
                    if out.val_t == WireType::Native {
                        self.set_var(out.var, Interval::from_constraint(out.constraint));
                    } else {
                        self.set_var(out.var, Interval::FULL);
                    }
                }
            }
            CircuitInstr::Ledger { reads, .. } => {
                for r in reads {
                    self.set_var(r.var, Interval::FULL);
                    for &ev in &r.encoded_vars {
                        self.set_var(ev, Interval::FULL);
                    }
                }
            }
            CircuitInstr::ConstrainToBoolean { val } => self.tighten(val, Interval::BOOL),
            CircuitInstr::ConstrainBits { val, bits } => {
                self.tighten(val, Interval::from_bits(*bits));
            }
            CircuitInstr::ConstrainEq { a, b } => {
                let ia = self.get_val(a);
                let ib = self.get_val(b);
                let both = ia.intersect(ib);
                self.tighten(a, both);
                self.tighten(b, both);
            }
            CircuitInstr::LessThan { a, b, bits, output } => {
                self.tighten(a, Interval::from_bits(*bits));
                self.tighten(b, Interval::from_bits(*bits));
                self.set_var(*output, Interval::BOOL);
            }
            CircuitInstr::Copy { val, output } => {
                let iv = self.get_val(val);
                self.set_var(*output, iv);
            }
            CircuitInstr::TestEq { output, .. } | CircuitInstr::Not { output, .. } => {
                self.set_var(*output, Interval::BOOL);
            }
            CircuitInstr::Add { a, b, output } => {
                let ia = self.get_val(a);
                let ib = self.get_val(b);
                self.set_var(*output, ia.add_non_wrapping(ib));
            }
            CircuitInstr::Mul { a, b, output } => {
                let ia = self.get_val(a);
                let ib = self.get_val(b);
                self.set_var(*output, ia.mul_non_wrapping(ib));
            }
            CircuitInstr::DivModPowerOfTwo {
                val,
                bits,
                quotient,
                remainder,
            } => {
                let iv = self.get_val(val);
                let q_lo = iv.lo.div_pow2(*bits);
                let q_hi = iv.hi.div_pow2(*bits);
                let r_max = U256::max_for_bits(*bits).min_val(iv.hi);
                let r_lo = if q_lo == q_hi {
                    iv.lo.rem_pow2(*bits)
                } else {
                    U256::ZERO
                };
                self.set_var(*quotient, Interval { lo: q_lo, hi: q_hi });
                self.set_var(
                    *remainder,
                    Interval {
                        lo: r_lo,
                        hi: r_max.max_val(r_lo),
                    },
                );
            }
            CircuitInstr::CondSelect { bit, a, b, output } => {
                self.tighten(bit, Interval::BOOL);
                let ia = self.get_val(a);
                let ib = self.get_val(b);
                self.set_var(*output, ia.union(ib));
            }
            CircuitInstr::Neg { a, output } => {
                if self.get_val(a).is_zero() {
                    self.set_var(*output, Interval::constant(U256::ZERO));
                } else {
                    self.set_var(*output, Interval::FULL);
                }
            }
            CircuitInstr::Assert { cond, .. } => {
                self.tighten(cond, Interval::constant(U256::ONE));
                if let (Some(c), CircuitVal::Var(cv)) = (circuit, cond) {
                    // Check immediate prior instruction patterns safely without rebuilding DefMap per step.
                    if let Some(CircuitInstr::LessThan { a, b, bits, .. }) = c
                        .instructions
                        .iter()
                        .find(|i| matches!(i, CircuitInstr::LessThan { output, .. } if *output == *cv))
                    {
                        self.tighten(a, Interval::from_bits(*bits));
                        self.tighten(b, Interval::from_bits(*bits));
                        let ib = self.get_val(b);
                        if let Some(upper) = ib.hi.checked_sub(U256::ONE) {
                            self.tighten(a, Interval { lo: U256::ZERO, hi: upper });
                        }
                    } else if let Some(CircuitInstr::TestEq { a, b, .. }) = c
                        .instructions
                        .iter()
                        .find(|i| matches!(i, CircuitInstr::TestEq { output, .. } if *output == *cv))
                    {
                        let both = self.get_val(a).intersect(self.get_val(b));
                        self.tighten(a, both);
                        self.tighten(b, both);
                    }
                }
            }
            CircuitInstr::Output { .. } => {}
            _ => {
                for v in super::ssa::defined_vars(instr) {
                    self.set_var(v, Interval::FULL);
                }
            }
        }
    }

    pub fn step_with_defs(&mut self, instr: &CircuitInstr, circuit: &ProofCircuit, defs: &DefMap) {
        self.step(instr, None);
        if let CircuitInstr::Assert {
            cond: CircuitVal::Var(cv),
            ..
        } = instr
        {
            match defs.def_instr(circuit, *cv) {
                Some(CircuitInstr::LessThan { a, b, bits, .. }) => {
                    self.tighten(a, Interval::from_bits(*bits));
                    self.tighten(b, Interval::from_bits(*bits));
                    let ib = self.get_val(b);
                    if let Some(upper) = ib.hi.checked_sub(U256::ONE) {
                        self.tighten(
                            a,
                            Interval {
                                lo: U256::ZERO,
                                hi: upper,
                            },
                        );
                    }
                }
                Some(CircuitInstr::TestEq { a, b, .. }) => {
                    let both = self.get_val(a).intersect(self.get_val(b));
                    self.tighten(a, both);
                    self.tighten(b, both);
                }
                _ => {}
            }
        }
    }
}

/// Convert `Fr` to constant `CircuitVal` convenience re-export.
#[allow(dead_code)]
pub fn fr_to_interval(f: Fr) -> Interval {
    Interval::constant(U256::from_fr(f))
}
