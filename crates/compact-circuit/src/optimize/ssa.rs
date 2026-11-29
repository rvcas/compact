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

//! Shared SSA utilities, operand traversals, alignment helpers, and ZKIR cost estimation
//! used across all optimization passes.

use crate::{
    AlignmentAtom, CircuitInstr, CircuitVal, CircuitVar, ImpactStateValue, ImpactVmOp, PathSegment,
    ProofCircuit,
};

/// Maps each `CircuitVar.id` to the index of its defining instruction in `circuit.instructions`.
/// Circuit parameters (`circuit.inputs`) have `None`.
#[derive(Debug, Clone)]
pub struct DefMap {
    defs: Vec<Option<usize>>,
}

impl DefMap {
    pub fn build(circuit: &ProofCircuit) -> Self {
        let mut max_id = circuit.var_names.len();
        for (idx, instr) in circuit.instructions.iter().enumerate() {
            let _ = idx;
            for v in defined_vars(instr) {
                if (v.id as usize) >= max_id {
                    max_id = v.id as usize + 1;
                }
            }
        }
        let mut defs = vec![None; max_id];
        for (idx, instr) in circuit.instructions.iter().enumerate() {
            for v in defined_vars(instr) {
                if (v.id as usize) < defs.len() {
                    defs[v.id as usize] = Some(idx);
                }
            }
        }
        Self { defs }
    }

    pub fn def_idx(&self, var: CircuitVar) -> Option<usize> {
        self.defs.get(var.id as usize).copied().flatten()
    }

    pub fn def_instr<'a>(
        &self,
        circuit: &'a ProofCircuit,
        var: CircuitVar,
    ) -> Option<&'a CircuitInstr> {
        self.def_idx(var).and_then(|i| circuit.instructions.get(i))
    }

    /// Follow `Copy` chains to an underlying constant or non-`Copy` variable.
    pub fn resolve_val(&self, circuit: &ProofCircuit, val: &CircuitVal) -> CircuitVal {
        let mut cur = val.clone();
        for _ in 0..64 {
            match cur {
                CircuitVal::Var(v) => match self.def_instr(circuit, v) {
                    Some(CircuitInstr::Copy { val: inner, .. }) => cur = inner.clone(),
                    _ => break,
                },
                _ => break,
            }
        }
        cur
    }

    /// Check whether `neg` is the boolean negation of `base` (`Not(base)` or `CondSelect(base, 0, 1)`).
    pub fn is_negation_of(
        &self,
        circuit: &ProofCircuit,
        neg: &CircuitVal,
        base: &CircuitVal,
    ) -> bool {
        let neg = self.resolve_val(circuit, neg);
        let base = self.resolve_val(circuit, base);
        let check = |cand: &CircuitVal, target: &CircuitVal| -> bool {
            let CircuitVal::Var(v) = cand else {
                return false;
            };
            match self.def_instr(circuit, *v) {
                Some(CircuitInstr::Not { a, .. }) => self.resolve_val(circuit, a) == *target,
                Some(CircuitInstr::CondSelect { bit, a, b, .. }) => {
                    a.is_const_false()
                        && b.is_const_true()
                        && self.resolve_val(circuit, bit) == *target
                }
                _ => false,
            }
        };
        check(&neg, &base) || check(&base, &neg)
    }
}

/// Return all SSA variables defined by `instr`.
pub fn defined_vars(instr: &CircuitInstr) -> Vec<CircuitVar> {
    match instr {
        CircuitInstr::Witness { outs, .. } => outs.iter().map(|o| o.var).collect(),
        CircuitInstr::Ledger { reads, .. } => {
            let mut out = Vec::with_capacity(reads.len() * 2);
            for r in reads {
                out.push(r.var);
                out.extend_from_slice(&r.encoded_vars);
            }
            out
        }
        CircuitInstr::ConstrainToBoolean { .. }
        | CircuitInstr::ConstrainBits { .. }
        | CircuitInstr::ConstrainEq { .. }
        | CircuitInstr::Assert { .. }
        | CircuitInstr::Output { .. } => Vec::new(),
        CircuitInstr::LessThan { output, .. }
        | CircuitInstr::Copy { output, .. }
        | CircuitInstr::PersistentHash { output, .. }
        | CircuitInstr::Keccak256 { output, .. }
        | CircuitInstr::Sha512 { output, .. }
        | CircuitInstr::TransientHash { output, .. }
        | CircuitInstr::BytesFromNatives { output, .. }
        | CircuitInstr::ToBytes { output, .. }
        | CircuitInstr::FromBytes { output, .. }
        | CircuitInstr::Slice { output, .. }
        | CircuitInstr::JubjubScalarFromNative { output, .. }
        | CircuitInstr::TestEq { output, .. }
        | CircuitInstr::Not { output, .. }
        | CircuitInstr::Add { output, .. }
        | CircuitInstr::Mul { output, .. }
        | CircuitInstr::Neg { output, .. }
        | CircuitInstr::Inv { output, .. }
        | CircuitInstr::EcMul { output, .. }
        | CircuitInstr::EcMulGenerator { output, .. }
        | CircuitInstr::HashToCurve { output, .. }
        | CircuitInstr::FromCoordinates { output, .. }
        | CircuitInstr::CondSelect { output, .. } => vec![*output],
        CircuitInstr::Encode { outputs, .. } | CircuitInstr::BytesIntoNatives { outputs, .. } => {
            outputs.clone()
        }
        CircuitInstr::DivModPowerOfTwo {
            quotient,
            remainder,
            ..
        } => vec![*quotient, *remainder],
        CircuitInstr::IntoCoordinates { x, y, .. } => vec![*x, *y],
    }
}

/// Apply `f` to every operand [`CircuitVal`] read by an `ImpactStateValue`.
pub fn visit_state_value_vals(sv: &ImpactStateValue, f: &mut impl FnMut(&CircuitVal)) {
    match sv {
        ImpactStateValue::Null
        | ImpactStateValue::MerkleTree { .. }
        | ImpactStateValue::EmptyMap => {}
        ImpactStateValue::Cell { values, .. } => {
            for v in values {
                f(v);
            }
        }
        ImpactStateValue::Array(elems) => {
            for elem in elems {
                visit_state_value_vals(elem, f);
            }
        }
    }
}

/// Rewrite every operand [`CircuitVal`] in an `ImpactStateValue`.
pub fn rewrite_state_value_vals(sv: &mut ImpactStateValue, f: &mut impl FnMut(&mut CircuitVal)) {
    match sv {
        ImpactStateValue::Null
        | ImpactStateValue::MerkleTree { .. }
        | ImpactStateValue::EmptyMap => {}
        ImpactStateValue::Cell { values, .. } => {
            for v in values {
                f(v);
            }
        }
        ImpactStateValue::Array(elems) => {
            for elem in elems {
                rewrite_state_value_vals(elem, f);
            }
        }
    }
}

/// Apply `f` to every operand [`CircuitVal`] read by `instr` (NOTE: skips `Popeq.results`,
/// which bind `Ledger.reads`!). Also visits var-only operands (`bytes`) wrapped as temporary `Var`.
pub fn visit_instr_uses(instr: &CircuitInstr, mut f: impl FnMut(&CircuitVal)) {
    match instr {
        CircuitInstr::Witness { guard, args, .. } => {
            f(guard);
            for arg in args {
                for w in &arg.wires {
                    f(w);
                }
            }
        }
        CircuitInstr::Ledger { guard, ops, .. } => {
            f(guard);
            for op in ops {
                match op {
                    ImpactVmOp::Idx { path, .. } => {
                        for seg in path {
                            if let PathSegment::Dynamic { values, .. } = seg {
                                for v in values {
                                    f(v);
                                }
                            }
                        }
                    }
                    ImpactVmOp::Push { value, .. } => visit_state_value_vals(value, &mut f),
                    ImpactVmOp::Addi { immediate } | ImpactVmOp::Subi { immediate } => f(immediate),
                    ImpactVmOp::Popeq { .. } => {}
                    _ => {}
                }
            }
        }
        CircuitInstr::ConstrainToBoolean { val } | CircuitInstr::ConstrainBits { val, .. } => {
            f(val);
        }
        CircuitInstr::ConstrainEq { a, b } => {
            f(a);
            f(b);
        }
        CircuitInstr::LessThan { a, b, .. } => {
            f(a);
            f(b);
        }
        CircuitInstr::Copy { val, .. }
        | CircuitInstr::Encode { input: val, .. }
        | CircuitInstr::ToBytes { input: val, .. }
        | CircuitInstr::JubjubScalarFromNative { native: val, .. }
        | CircuitInstr::DivModPowerOfTwo { val, .. }
        | CircuitInstr::Not { a: val, .. }
        | CircuitInstr::Neg { a: val, .. }
        | CircuitInstr::Inv { a: val, .. }
        | CircuitInstr::EcMulGenerator { scalar: val, .. }
        | CircuitInstr::IntoCoordinates { point: val, .. }
        | CircuitInstr::Assert { cond: val, .. } => f(val),
        CircuitInstr::PersistentHash { inputs, .. }
        | CircuitInstr::Keccak256 { inputs, .. }
        | CircuitInstr::Sha512 { inputs, .. }
        | CircuitInstr::TransientHash { inputs, .. }
        | CircuitInstr::BytesFromNatives { inputs, .. }
        | CircuitInstr::HashToCurve { inputs, .. }
        | CircuitInstr::Output { vals: inputs } => {
            for v in inputs {
                f(v);
            }
        }
        CircuitInstr::BytesIntoNatives { bytes, .. }
        | CircuitInstr::FromBytes { bytes, .. }
        | CircuitInstr::Slice { bytes, .. } => {
            f(&CircuitVal::Var(*bytes));
        }
        CircuitInstr::TestEq { a, b, .. }
        | CircuitInstr::Add { a, b, .. }
        | CircuitInstr::Mul { a, b, .. } => {
            f(a);
            f(b);
        }
        CircuitInstr::EcMul { a, scalar, .. } => {
            f(a);
            f(scalar);
        }
        CircuitInstr::FromCoordinates { x, y, .. } => {
            f(x);
            f(y);
        }
        CircuitInstr::CondSelect { bit, a, b, .. } => {
            f(bit);
            f(a);
            f(b);
        }
    }
}

/// Rewrite non-var-only operand [`CircuitVal`]s in `instr` (note `Popeq.results` and
/// var-only byte handles are NOT passed to `f`).
pub fn rewrite_instr_vals(instr: &mut CircuitInstr, mut f: impl FnMut(&mut CircuitVal)) {
    match instr {
        CircuitInstr::Witness { guard, args, .. } => {
            f(guard);
            for arg in args {
                for w in &mut arg.wires {
                    f(w);
                }
            }
        }
        CircuitInstr::Ledger { guard, ops, .. } => {
            f(guard);
            for op in ops {
                match op {
                    ImpactVmOp::Idx { path, .. } => {
                        for seg in path {
                            if let PathSegment::Dynamic { values, .. } = seg {
                                for v in values {
                                    f(v);
                                }
                            }
                        }
                    }
                    ImpactVmOp::Push { value, .. } => rewrite_state_value_vals(value, &mut f),
                    ImpactVmOp::Addi { immediate } | ImpactVmOp::Subi { immediate } => f(immediate),
                    _ => {}
                }
            }
        }
        CircuitInstr::ConstrainToBoolean { val } | CircuitInstr::ConstrainBits { val, .. } => {
            f(val);
        }
        CircuitInstr::ConstrainEq { a, b } => {
            f(a);
            f(b);
        }
        CircuitInstr::LessThan { a, b, .. } => {
            f(a);
            f(b);
        }
        CircuitInstr::Copy { val, .. }
        | CircuitInstr::Encode { input: val, .. }
        | CircuitInstr::ToBytes { input: val, .. }
        | CircuitInstr::JubjubScalarFromNative { native: val, .. }
        | CircuitInstr::DivModPowerOfTwo { val, .. }
        | CircuitInstr::Not { a: val, .. }
        | CircuitInstr::Neg { a: val, .. }
        | CircuitInstr::Inv { a: val, .. }
        | CircuitInstr::EcMulGenerator { scalar: val, .. }
        | CircuitInstr::IntoCoordinates { point: val, .. }
        | CircuitInstr::Assert { cond: val, .. } => f(val),
        CircuitInstr::PersistentHash { inputs, .. }
        | CircuitInstr::Keccak256 { inputs, .. }
        | CircuitInstr::Sha512 { inputs, .. }
        | CircuitInstr::TransientHash { inputs, .. }
        | CircuitInstr::BytesFromNatives { inputs, .. }
        | CircuitInstr::HashToCurve { inputs, .. }
        | CircuitInstr::Output { vals: inputs } => {
            for v in inputs {
                f(v);
            }
        }
        CircuitInstr::BytesIntoNatives { .. }
        | CircuitInstr::FromBytes { .. }
        | CircuitInstr::Slice { .. } => {}
        CircuitInstr::TestEq { a, b, .. }
        | CircuitInstr::Add { a, b, .. }
        | CircuitInstr::Mul { a, b, .. } => {
            f(a);
            f(b);
        }
        CircuitInstr::EcMul { a, scalar, .. } => {
            f(a);
            f(scalar);
        }
        CircuitInstr::FromCoordinates { x, y, .. } => {
            f(x);
            f(y);
        }
        CircuitInstr::CondSelect { bit, a, b, .. } => {
            f(bit);
            f(a);
            f(b);
        }
    }
}

/// Allocate a fresh [`CircuitVar`] on `circuit`.
pub fn alloc_var(circuit: &mut ProofCircuit, hint: &str) -> CircuitVar {
    let id = circuit.var_names.len() as u32;
    circuit.var_names.push(hint.to_owned());
    CircuitVar { id }
}

/// Per-input-slot maximum bit width implied by `alignment`, matching `Damp/Optimize/HashBounds.lean`.
/// Returns `None` if `alignment` contains `AlignmentAtom::Compress`.
pub fn align_slot_bits(alignment: &[AlignmentAtom]) -> Option<Vec<Option<u32>>> {
    let mut slots = Vec::new();
    for atom in alignment {
        match atom {
            AlignmentAtom::Compress => return None,
            AlignmentAtom::Field => slots.push(None),
            AlignmentAtom::Bytes(n) => {
                let stray = n % 31;
                let chunks = n / 31;
                if stray > 0 {
                    slots.push(Some(stray * 8));
                }
                for _ in 0..chunks {
                    slots.push(Some(248));
                }
            }
        }
    }
    Some(slots)
}

/// Whether `instr` is pure and total (always succeeds on any in-domain inputs and has no ledger/oracle effects).
/// Matches `Bounds.totalB` in Damp.
pub fn is_total_instr(instr: &CircuitInstr) -> bool {
    matches!(
        instr,
        CircuitInstr::Copy { .. }
            | CircuitInstr::Add { .. }
            | CircuitInstr::Mul { .. }
            | CircuitInstr::Neg { .. }
            | CircuitInstr::Not { .. }
            | CircuitInstr::TestEq { .. }
            | CircuitInstr::CondSelect { .. }
            | CircuitInstr::TransientHash { .. }
            | CircuitInstr::HashToCurve { .. }
            | CircuitInstr::IntoCoordinates { .. }
            | CircuitInstr::EcMul { .. }
            | CircuitInstr::EcMulGenerator { .. }
            | CircuitInstr::ToBytes { .. }
    )
}

/// Estimated Halo2 / ZKIR cost used by `choose` to prevent profitable-looking rewrites from
/// increasing circuit size. Weights mirror `damp/bench/costs.py` row deltas.
pub fn estimate_zkir_cost(circuit: &ProofCircuit) -> usize {
    let mut cost = 0usize;
    for instr in &circuit.instructions {
        cost += match instr {
            CircuitInstr::PersistentHash { inputs, .. } => 1200 + inputs.len() * 40,
            CircuitInstr::Keccak256 { inputs, .. } => 2000 + inputs.len() * 40,
            CircuitInstr::Sha512 { inputs, .. } => 2400 + inputs.len() * 40,
            CircuitInstr::TransientHash { inputs, .. } => 250 + inputs.len() * 35,
            CircuitInstr::HashToCurve { inputs, .. } => 400 + inputs.len() * 35,
            CircuitInstr::EcMul { .. } | CircuitInstr::EcMulGenerator { .. } => 250,
            CircuitInstr::DivModPowerOfTwo { .. } => 45,
            CircuitInstr::LessThan { bits, .. } => 25 + (*bits as usize) / 2,
            CircuitInstr::ConstrainBits { bits, .. } => 10 + (*bits as usize) / 4,
            CircuitInstr::BytesIntoNatives { outputs, .. } => 20 + outputs.len() * 10,
            CircuitInstr::BytesFromNatives { inputs, .. } => 20 + inputs.len() * 10,
            CircuitInstr::ToBytes { .. } | CircuitInstr::FromBytes { .. } => 35,
            CircuitInstr::Slice { .. } => 15,
            CircuitInstr::TestEq { .. } => 6,
            CircuitInstr::CondSelect { .. } => 4,
            CircuitInstr::Not { .. } => 2,
            CircuitInstr::Add { .. } | CircuitInstr::Mul { .. } | CircuitInstr::Neg { .. } => 1,
            CircuitInstr::Inv { .. } => 3,
            CircuitInstr::ConstrainToBoolean { .. }
            | CircuitInstr::ConstrainEq { .. }
            | CircuitInstr::Assert { .. } => 2,
            CircuitInstr::Copy { .. } => 1,
            CircuitInstr::Encode { outputs, .. } => 5 + outputs.len(),
            CircuitInstr::JubjubScalarFromNative { .. }
            | CircuitInstr::IntoCoordinates { .. }
            | CircuitInstr::FromCoordinates { .. } => 10,
            CircuitInstr::Witness { outs, .. } => 5 + outs.len() * 5,
            CircuitInstr::Ledger { reads, ops, .. } => 5 + reads.len() * 4 + ops.len() * 2,
            CircuitInstr::Output { .. } => 1,
        };
    }
    cost
}
