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

//! Lossless lowering from structured [`ProofCircuit`] MIR to flat ZKIR-ready [`FlatProofCircuit`].

use crate::{
    AlignmentAtom, CircuitInstr, CircuitVal, CircuitVar, ImpactStateValue, ImpactVmOp, PathSegment,
    ProofCircuit, WireConstraint, WireType,
};

/// Flat ZKIR-ready representation of an exported proof circuit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatProofCircuit {
    pub name: String,
    pub var_names: Vec<String>,
    pub inputs: Vec<(CircuitVar, WireType)>,
    pub output_types: Vec<WireType>,
    pub instructions: Vec<FlatInstr>,
}

/// Flat ZKIR-ready SSA instruction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FlatInstr {
    PublicInput {
        guard: Option<CircuitVal>,
        val_t: WireType,
        output: CircuitVar,
    },
    PrivateInput {
        guard: Option<CircuitVal>,
        val_t: WireType,
        output: CircuitVar,
    },
    ConstrainToBoolean {
        val: CircuitVal,
    },
    ConstrainBits {
        val: CircuitVal,
        bits: u32,
    },
    ConstrainEq {
        a: CircuitVal,
        b: CircuitVal,
    },
    LessThan {
        a: CircuitVal,
        b: CircuitVal,
        bits: u32,
        output: CircuitVar,
    },
    Copy {
        val: CircuitVal,
        output: CircuitVar,
    },
    Encode {
        input: CircuitVal,
        outputs: Vec<CircuitVar>,
    },
    Impact {
        guard: CircuitVal,
        op: ImpactVmOp,
    },
    PersistentHash {
        alignment: Vec<AlignmentAtom>,
        inputs: Vec<CircuitVal>,
        output: CircuitVar,
    },
    Keccak256 {
        alignment: Vec<AlignmentAtom>,
        inputs: Vec<CircuitVal>,
        output: CircuitVar,
    },
    Sha512 {
        alignment: Vec<AlignmentAtom>,
        inputs: Vec<CircuitVal>,
        output: CircuitVar,
    },
    TransientHash {
        inputs: Vec<CircuitVal>,
        output: CircuitVar,
    },
    BytesIntoNatives {
        bytes: CircuitVar,
        outputs: Vec<CircuitVar>,
    },
    BytesFromNatives {
        inputs: Vec<CircuitVal>,
        len: u32,
        output: CircuitVar,
    },
    ToBytes {
        input: CircuitVal,
        output: CircuitVar,
    },
    FromBytes {
        bytes: CircuitVar,
        val_t: WireType,
        output: CircuitVar,
    },
    Slice {
        bytes: CircuitVar,
        start: u32,
        len: u32,
        output: CircuitVar,
    },
    JubjubScalarFromNative {
        native: CircuitVal,
        output: CircuitVar,
    },
    DivModPowerOfTwo {
        val: CircuitVal,
        bits: u32,
        quotient: CircuitVar,
        remainder: CircuitVar,
    },
    TestEq {
        a: CircuitVal,
        b: CircuitVal,
        output: CircuitVar,
    },
    Not {
        a: CircuitVal,
        output: CircuitVar,
    },
    Add {
        a: CircuitVal,
        b: CircuitVal,
        output: CircuitVar,
    },
    Mul {
        a: CircuitVal,
        b: CircuitVal,
        output: CircuitVar,
    },
    Neg {
        a: CircuitVal,
        output: CircuitVar,
    },
    Inv {
        a: CircuitVal,
        output: CircuitVar,
    },
    EcMul {
        a: CircuitVal,
        scalar: CircuitVal,
        output: CircuitVar,
    },
    EcMulGenerator {
        scalar: CircuitVal,
        output: CircuitVar,
    },
    HashToCurve {
        inputs: Vec<CircuitVal>,
        output: CircuitVar,
    },
    IntoCoordinates {
        point: CircuitVal,
        x: CircuitVar,
        y: CircuitVar,
    },
    FromCoordinates {
        x: CircuitVal,
        y: CircuitVal,
        output: CircuitVar,
    },
    CondSelect {
        bit: CircuitVal,
        a: CircuitVal,
        b: CircuitVal,
        output: CircuitVar,
    },
    Assert {
        cond: CircuitVal,
    },
    Output {
        vals: Vec<CircuitVal>,
    },
}

fn opt_guard(guard: &CircuitVal) -> Option<CircuitVal> {
    if guard.is_const_true() {
        None
    } else {
        Some(guard.clone())
    }
}

impl ProofCircuit {
    /// Expand structured `Witness` and `Ledger` MIR nodes into flat ZKIR instructions.
    pub fn flatten_for_zkir(&self) -> FlatProofCircuit {
        let mut var_names = self.var_names.clone();
        let mut instructions = Vec::with_capacity(self.instructions.len());
        let mut allocated_new = false;

        let mut fresh_var = |hint: &str| -> CircuitVar {
            allocated_new = true;
            let id = var_names.len() as u32;
            var_names.push(hint.to_owned());
            CircuitVar { id }
        };

        for instr in &self.instructions {
            match instr {
                CircuitInstr::Witness { guard, outs, .. } => {
                    let g = opt_guard(guard);
                    for out in outs {
                        instructions.push(FlatInstr::PrivateInput {
                            guard: g.clone(),
                            val_t: out.val_t,
                            output: out.var,
                        });
                        let val = CircuitVal::Var(out.var);
                        match out.constraint {
                            WireConstraint::None => {}
                            WireConstraint::Zero => {
                                instructions.push(FlatInstr::ConstrainEq {
                                    a: val,
                                    b: CircuitVal::Imm(0),
                                });
                            }
                            WireConstraint::Boolean => {
                                instructions.push(FlatInstr::ConstrainToBoolean { val });
                            }
                            WireConstraint::Bits(bits) => {
                                instructions.push(FlatInstr::ConstrainBits { val, bits });
                            }
                            WireConstraint::LessThan { upper, bits } => {
                                let tmp = fresh_var("tmp");
                                instructions.push(FlatInstr::LessThan {
                                    a: val,
                                    b: CircuitVal::Imm(upper as i128),
                                    bits,
                                    output: tmp,
                                });
                                instructions.push(FlatInstr::Assert {
                                    cond: CircuitVal::Var(tmp),
                                });
                            }
                        }
                    }
                }
                CircuitInstr::Ledger { guard, reads, ops } => {
                    let g = opt_guard(guard);
                    for r in reads {
                        instructions.push(FlatInstr::PublicInput {
                            guard: g.clone(),
                            val_t: r.val_t,
                            output: r.var,
                        });
                    }
                    for r in reads {
                        if !r.encoded_vars.is_empty() {
                            instructions.push(FlatInstr::Encode {
                                input: CircuitVal::Var(r.var),
                                outputs: r.encoded_vars.clone(),
                            });
                        }
                    }
                    for op in ops {
                        instructions.push(FlatInstr::Impact {
                            guard: guard.clone(),
                            op: op.clone(),
                        });
                    }
                }
                CircuitInstr::ConstrainToBoolean { val } => {
                    instructions.push(FlatInstr::ConstrainToBoolean { val: val.clone() });
                }
                CircuitInstr::ConstrainBits { val, bits } => {
                    instructions.push(FlatInstr::ConstrainBits {
                        val: val.clone(),
                        bits: *bits,
                    });
                }
                CircuitInstr::ConstrainEq { a, b } => {
                    instructions.push(FlatInstr::ConstrainEq {
                        a: a.clone(),
                        b: b.clone(),
                    });
                }
                CircuitInstr::LessThan { a, b, bits, output } => {
                    instructions.push(FlatInstr::LessThan {
                        a: a.clone(),
                        b: b.clone(),
                        bits: *bits,
                        output: *output,
                    });
                }
                CircuitInstr::Copy { val, output } => {
                    instructions.push(FlatInstr::Copy {
                        val: val.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Encode { input, outputs } => {
                    instructions.push(FlatInstr::Encode {
                        input: input.clone(),
                        outputs: outputs.clone(),
                    });
                }
                CircuitInstr::PersistentHash {
                    alignment,
                    inputs,
                    output,
                } => {
                    instructions.push(FlatInstr::PersistentHash {
                        alignment: alignment.clone(),
                        inputs: inputs.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Keccak256 {
                    alignment,
                    inputs,
                    output,
                } => {
                    instructions.push(FlatInstr::Keccak256 {
                        alignment: alignment.clone(),
                        inputs: inputs.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Sha512 {
                    alignment,
                    inputs,
                    output,
                } => {
                    instructions.push(FlatInstr::Sha512 {
                        alignment: alignment.clone(),
                        inputs: inputs.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::TransientHash { inputs, output } => {
                    instructions.push(FlatInstr::TransientHash {
                        inputs: inputs.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::BytesIntoNatives { bytes, outputs } => {
                    instructions.push(FlatInstr::BytesIntoNatives {
                        bytes: *bytes,
                        outputs: outputs.clone(),
                    });
                }
                CircuitInstr::BytesFromNatives {
                    inputs,
                    len,
                    output,
                } => {
                    instructions.push(FlatInstr::BytesFromNatives {
                        inputs: inputs.clone(),
                        len: *len,
                        output: *output,
                    });
                }
                CircuitInstr::ToBytes { input, output } => {
                    instructions.push(FlatInstr::ToBytes {
                        input: input.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::FromBytes {
                    bytes,
                    val_t,
                    output,
                } => {
                    instructions.push(FlatInstr::FromBytes {
                        bytes: *bytes,
                        val_t: *val_t,
                        output: *output,
                    });
                }
                CircuitInstr::Slice {
                    bytes,
                    start,
                    len,
                    output,
                } => {
                    instructions.push(FlatInstr::Slice {
                        bytes: *bytes,
                        start: *start,
                        len: *len,
                        output: *output,
                    });
                }
                CircuitInstr::JubjubScalarFromNative { native, output } => {
                    instructions.push(FlatInstr::JubjubScalarFromNative {
                        native: native.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::DivModPowerOfTwo {
                    val,
                    bits,
                    quotient,
                    remainder,
                } => {
                    instructions.push(FlatInstr::DivModPowerOfTwo {
                        val: val.clone(),
                        bits: *bits,
                        quotient: *quotient,
                        remainder: *remainder,
                    });
                }
                CircuitInstr::TestEq { a, b, output } => {
                    instructions.push(FlatInstr::TestEq {
                        a: a.clone(),
                        b: b.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Not { a, output } => {
                    instructions.push(FlatInstr::Not {
                        a: a.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Add { a, b, output } => {
                    instructions.push(FlatInstr::Add {
                        a: a.clone(),
                        b: b.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Mul { a, b, output } => {
                    instructions.push(FlatInstr::Mul {
                        a: a.clone(),
                        b: b.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Neg { a, output } => {
                    instructions.push(FlatInstr::Neg {
                        a: a.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Inv { a, output } => {
                    instructions.push(FlatInstr::Inv {
                        a: a.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::EcMul { a, scalar, output } => {
                    instructions.push(FlatInstr::EcMul {
                        a: a.clone(),
                        scalar: scalar.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::EcMulGenerator { scalar, output } => {
                    instructions.push(FlatInstr::EcMulGenerator {
                        scalar: scalar.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::HashToCurve { inputs, output } => {
                    instructions.push(FlatInstr::HashToCurve {
                        inputs: inputs.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::IntoCoordinates { point, x, y } => {
                    instructions.push(FlatInstr::IntoCoordinates {
                        point: point.clone(),
                        x: *x,
                        y: *y,
                    });
                }
                CircuitInstr::FromCoordinates { x, y, output } => {
                    instructions.push(FlatInstr::FromCoordinates {
                        x: x.clone(),
                        y: y.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::CondSelect { bit, a, b, output } => {
                    instructions.push(FlatInstr::CondSelect {
                        bit: bit.clone(),
                        a: a.clone(),
                        b: b.clone(),
                        output: *output,
                    });
                }
                CircuitInstr::Assert { cond, .. } => {
                    instructions.push(FlatInstr::Assert { cond: cond.clone() });
                }
                CircuitInstr::Output { vals } => {
                    instructions.push(FlatInstr::Output { vals: vals.clone() });
                }
            }
        }

        let mut flat = FlatProofCircuit {
            name: self.name.clone(),
            var_names,
            inputs: self.inputs.clone(),
            output_types: self.output_types.clone(),
            instructions,
        };
        if self.opt_level != crate::OptLevel::None {
            flat.prune_dead_pure();
        }
        if allocated_new {
            flat.compact_vars();
        }
        flat
    }
}

impl FlatProofCircuit {
    /// Drop pure dead instructions whose outputs are unused in ZKIR (for example,
    /// computations that only fed `Witness.args`, which do not enter ZKIR).
    pub fn prune_dead_pure(&mut self) {
        let n = self.var_names.len();
        let mut live = vec![false; n];

        // Forward scan to determine which variables are known boolean (`<= 1`) so
        // `CondSelect` totality is accurately tracked.
        let mut known_bool = vec![false; n];
        for instr in &self.instructions {
            match instr {
                FlatInstr::ConstrainToBoolean {
                    val: CircuitVal::Var(v),
                } => {
                    if let Some(slot) = known_bool.get_mut(v.id as usize) {
                        *slot = true;
                    }
                }
                FlatInstr::ConstrainBits {
                    val: CircuitVal::Var(v),
                    bits,
                } if *bits <= 1 => {
                    if let Some(slot) = known_bool.get_mut(v.id as usize) {
                        *slot = true;
                    }
                }
                FlatInstr::Not { output, .. } | FlatInstr::TestEq { output, .. } => {
                    if let Some(slot) = known_bool.get_mut(output.id as usize) {
                        *slot = true;
                    }
                }
                FlatInstr::LessThan { output, .. } => {
                    if let Some(slot) = known_bool.get_mut(output.id as usize) {
                        *slot = true;
                    }
                }
                FlatInstr::CondSelect { a, b, output, .. } => {
                    let is_bool = |v: &CircuitVal| match v {
                        CircuitVal::Imm(0 | 1) => true,
                        CircuitVal::Var(u) => {
                            known_bool.get(u.id as usize).copied().unwrap_or(false)
                        }
                        _ => false,
                    };
                    if is_bool(a)
                        && is_bool(b)
                        && let Some(slot) = known_bool.get_mut(output.id as usize)
                    {
                        *slot = true;
                    }
                }
                _ => {}
            }
        }

        let is_bool_val = |v: &CircuitVal| -> bool {
            match v {
                CircuitVal::Imm(0 | 1) => true,
                CircuitVal::Var(u) => known_bool.get(u.id as usize).copied().unwrap_or(false),
                _ => false,
            }
        };

        let old = std::mem::take(&mut self.instructions);
        let old_len = old.len();
        let mut kept_rev = Vec::with_capacity(old_len);

        for instr in old.into_iter().rev() {
            let is_live = match &instr {
                FlatInstr::Output { .. }
                | FlatInstr::Assert { .. }
                | FlatInstr::ConstrainToBoolean { .. }
                | FlatInstr::ConstrainBits { .. }
                | FlatInstr::ConstrainEq { .. }
                | FlatInstr::Impact { .. }
                | FlatInstr::PublicInput { .. }
                | FlatInstr::PrivateInput { .. }
                | FlatInstr::Inv { .. }
                | FlatInstr::FromBytes { .. }
                | FlatInstr::FromCoordinates { .. }
                | FlatInstr::JubjubScalarFromNative { .. }
                | FlatInstr::PersistentHash { .. }
                | FlatInstr::Keccak256 { .. }
                | FlatInstr::Sha512 { .. }
                | FlatInstr::BytesFromNatives { .. }
                | FlatInstr::Slice { .. }
                | FlatInstr::LessThan { .. } => true,

                FlatInstr::CondSelect { bit, output, .. } => {
                    live.get(output.id as usize).copied().unwrap_or(false) || !is_bool_val(bit)
                }
                FlatInstr::DivModPowerOfTwo {
                    bits,
                    quotient,
                    remainder,
                    ..
                } => {
                    *bits > 248
                        || live.get(quotient.id as usize).copied().unwrap_or(false)
                        || live.get(remainder.id as usize).copied().unwrap_or(false)
                }
                FlatInstr::Copy { output, .. }
                | FlatInstr::TransientHash { output, .. }
                | FlatInstr::ToBytes { output, .. }
                | FlatInstr::TestEq { output, .. }
                | FlatInstr::Not { output, .. }
                | FlatInstr::Add { output, .. }
                | FlatInstr::Mul { output, .. }
                | FlatInstr::Neg { output, .. }
                | FlatInstr::EcMul { output, .. }
                | FlatInstr::EcMulGenerator { output, .. }
                | FlatInstr::HashToCurve { output, .. } => {
                    live.get(output.id as usize).copied().unwrap_or(false)
                }
                FlatInstr::Encode { outputs, .. } | FlatInstr::BytesIntoNatives { outputs, .. } => {
                    outputs
                        .iter()
                        .any(|v| live.get(v.id as usize).copied().unwrap_or(false))
                }
                FlatInstr::IntoCoordinates { x, y, .. } => {
                    live.get(x.id as usize).copied().unwrap_or(false)
                        || live.get(y.id as usize).copied().unwrap_or(false)
                }
            };
            if !is_live {
                continue;
            }
            mark_flat_instr_uses(&instr, &mut live);
            kept_rev.push(instr);
        }

        kept_rev.reverse();
        let changed = kept_rev.len() != old_len;
        self.instructions = kept_rev;
        if changed {
            self.compact_vars();
        }
    }

    /// Renumber all `CircuitVar` IDs densely (`0..N`) in definition order.
    pub fn compact_vars(&mut self) {
        let old_names = std::mem::take(&mut self.var_names);
        let mut remap: Vec<Option<CircuitVar>> = vec![None; old_names.len()];
        let mut new_names: Vec<String> = Vec::with_capacity(old_names.len());

        let alloc = |old: CircuitVar,
                     remap: &mut [Option<CircuitVar>],
                     new_names: &mut Vec<String>,
                     old_names: &[String]|
         -> CircuitVar {
            if let Some(existing) = remap[old.id as usize] {
                return existing;
            }
            let id = new_names.len() as u32;
            let hint = old_names
                .get(old.id as usize)
                .cloned()
                .unwrap_or_else(|| "v".to_owned());
            new_names.push(hint);
            let nv = CircuitVar { id };
            remap[old.id as usize] = Some(nv);
            nv
        };

        let map_var = |old: CircuitVar, remap: &[Option<CircuitVar>]| -> CircuitVar {
            remap[old.id as usize].expect("referenced CircuitVar must be defined before use")
        };

        let map_val = |val: &mut CircuitVal, remap: &[Option<CircuitVar>]| {
            if let CircuitVal::Var(v) = val {
                *v = map_var(*v, remap);
            }
        };

        fn map_impact_state(sv: &mut ImpactStateValue, remap: &[Option<CircuitVar>]) {
            match sv {
                ImpactStateValue::Cell { values, .. } => {
                    for v in values {
                        if let CircuitVal::Var(var) = v {
                            *var = remap[var.id as usize].expect(
                                "referenced CircuitVar in ImpactStateValue must be defined",
                            );
                        }
                    }
                }
                ImpactStateValue::Array(elems) => {
                    for e in elems {
                        map_impact_state(e, remap);
                    }
                }
                ImpactStateValue::Null
                | ImpactStateValue::EmptyMap
                | ImpactStateValue::MerkleTree { .. } => {}
            }
        }

        for (var, _) in &mut self.inputs {
            *var = alloc(*var, &mut remap, &mut new_names, &old_names);
        }

        for instr in &mut self.instructions {
            match instr {
                FlatInstr::PublicInput { guard, output, .. }
                | FlatInstr::PrivateInput { guard, output, .. } => {
                    if let Some(g) = guard {
                        map_val(g, &remap);
                    }
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::ConstrainToBoolean { val } | FlatInstr::ConstrainBits { val, .. } => {
                    map_val(val, &remap);
                }
                FlatInstr::ConstrainEq { a, b } => {
                    map_val(a, &remap);
                    map_val(b, &remap);
                }
                FlatInstr::LessThan { a, b, output, .. }
                | FlatInstr::TestEq { a, b, output }
                | FlatInstr::Add { a, b, output }
                | FlatInstr::Mul { a, b, output } => {
                    map_val(a, &remap);
                    map_val(b, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::Copy { val, output } => {
                    map_val(val, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::Not { a, output }
                | FlatInstr::Neg { a, output }
                | FlatInstr::Inv { a, output } => {
                    map_val(a, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::Encode { input, outputs } => {
                    map_val(input, &remap);
                    for o in outputs {
                        *o = alloc(*o, &mut remap, &mut new_names, &old_names);
                    }
                }
                FlatInstr::Impact { guard, op } => {
                    map_val(guard, &remap);
                    match op {
                        ImpactVmOp::Idx { path, .. } => {
                            for seg in path {
                                if let PathSegment::Dynamic { values, .. } = seg {
                                    for v in values {
                                        map_val(v, &remap);
                                    }
                                }
                            }
                        }
                        ImpactVmOp::Popeq { results, .. } => {
                            for v in results {
                                map_val(v, &remap);
                            }
                        }
                        ImpactVmOp::Push { value, .. } => map_impact_state(value, &remap),
                        ImpactVmOp::Addi { immediate } | ImpactVmOp::Subi { immediate } => {
                            map_val(immediate, &remap);
                        }
                        _ => {}
                    }
                }
                FlatInstr::PersistentHash { inputs, output, .. }
                | FlatInstr::Keccak256 { inputs, output, .. }
                | FlatInstr::Sha512 { inputs, output, .. }
                | FlatInstr::TransientHash { inputs, output }
                | FlatInstr::BytesFromNatives { inputs, output, .. }
                | FlatInstr::HashToCurve { inputs, output } => {
                    for v in inputs {
                        map_val(v, &remap);
                    }
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::BytesIntoNatives { bytes, outputs } => {
                    *bytes = map_var(*bytes, &remap);
                    for o in outputs {
                        *o = alloc(*o, &mut remap, &mut new_names, &old_names);
                    }
                }
                FlatInstr::ToBytes { input, output } => {
                    map_val(input, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::FromBytes { bytes, output, .. }
                | FlatInstr::Slice { bytes, output, .. } => {
                    *bytes = map_var(*bytes, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::JubjubScalarFromNative { native, output } => {
                    map_val(native, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::DivModPowerOfTwo {
                    val,
                    quotient,
                    remainder,
                    ..
                } => {
                    map_val(val, &remap);
                    *quotient = alloc(*quotient, &mut remap, &mut new_names, &old_names);
                    *remainder = alloc(*remainder, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::EcMul { a, scalar, output } => {
                    map_val(a, &remap);
                    map_val(scalar, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::EcMulGenerator { scalar, output } => {
                    map_val(scalar, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::IntoCoordinates { point, x, y } => {
                    map_val(point, &remap);
                    *x = alloc(*x, &mut remap, &mut new_names, &old_names);
                    *y = alloc(*y, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::FromCoordinates { x, y, output } => {
                    map_val(x, &remap);
                    map_val(y, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::CondSelect { bit, a, b, output } => {
                    map_val(bit, &remap);
                    map_val(a, &remap);
                    map_val(b, &remap);
                    *output = alloc(*output, &mut remap, &mut new_names, &old_names);
                }
                FlatInstr::Assert { cond } => map_val(cond, &remap),
                FlatInstr::Output { vals } => {
                    for v in vals {
                        map_val(v, &remap);
                    }
                }
            }
        }

        self.var_names = new_names;
    }
}

fn mark_val_live(val: &CircuitVal, live: &mut [bool]) {
    if let CircuitVal::Var(v) = val
        && let Some(slot) = live.get_mut(v.id as usize)
    {
        *slot = true;
    }
}

fn mark_var_live(var: CircuitVar, live: &mut [bool]) {
    if let Some(slot) = live.get_mut(var.id as usize) {
        *slot = true;
    }
}

fn mark_impact_state_live(sv: &ImpactStateValue, live: &mut [bool]) {
    match sv {
        ImpactStateValue::Cell { values, .. } => {
            for v in values {
                mark_val_live(v, live);
            }
        }
        ImpactStateValue::Array(elems) => {
            for e in elems {
                mark_impact_state_live(e, live);
            }
        }
        ImpactStateValue::Null
        | ImpactStateValue::EmptyMap
        | ImpactStateValue::MerkleTree { .. } => {}
    }
}

fn mark_flat_instr_uses(instr: &FlatInstr, live: &mut [bool]) {
    match instr {
        FlatInstr::PublicInput { guard, .. } | FlatInstr::PrivateInput { guard, .. } => {
            if let Some(g) = guard {
                mark_val_live(g, live);
            }
        }
        FlatInstr::ConstrainToBoolean { val }
        | FlatInstr::ConstrainBits { val, .. }
        | FlatInstr::Copy { val, .. }
        | FlatInstr::DivModPowerOfTwo { val, .. } => mark_val_live(val, live),
        FlatInstr::ConstrainEq { a, b }
        | FlatInstr::LessThan { a, b, .. }
        | FlatInstr::TestEq { a, b, .. }
        | FlatInstr::Add { a, b, .. }
        | FlatInstr::Mul { a, b, .. } => {
            mark_val_live(a, live);
            mark_val_live(b, live);
        }
        FlatInstr::Not { a, .. } | FlatInstr::Neg { a, .. } | FlatInstr::Inv { a, .. } => {
            mark_val_live(a, live);
        }
        FlatInstr::Encode { input, .. } | FlatInstr::ToBytes { input, .. } => {
            mark_val_live(input, live);
        }
        FlatInstr::Impact { guard, op } => {
            mark_val_live(guard, live);
            match op {
                ImpactVmOp::Idx { path, .. } => {
                    for seg in path {
                        if let PathSegment::Dynamic { values, .. } = seg {
                            for v in values {
                                mark_val_live(v, live);
                            }
                        }
                    }
                }
                ImpactVmOp::Popeq { results, .. } => {
                    for v in results {
                        mark_val_live(v, live);
                    }
                }
                ImpactVmOp::Push { value, .. } => mark_impact_state_live(value, live),
                ImpactVmOp::Addi { immediate } | ImpactVmOp::Subi { immediate } => {
                    mark_val_live(immediate, live);
                }
                _ => {}
            }
        }
        FlatInstr::PersistentHash { inputs, .. }
        | FlatInstr::Keccak256 { inputs, .. }
        | FlatInstr::Sha512 { inputs, .. }
        | FlatInstr::TransientHash { inputs, .. }
        | FlatInstr::BytesFromNatives { inputs, .. }
        | FlatInstr::HashToCurve { inputs, .. } => {
            for v in inputs {
                mark_val_live(v, live);
            }
        }
        FlatInstr::BytesIntoNatives { bytes, .. }
        | FlatInstr::FromBytes { bytes, .. }
        | FlatInstr::Slice { bytes, .. } => mark_var_live(*bytes, live),
        FlatInstr::JubjubScalarFromNative { native, .. } => mark_val_live(native, live),
        FlatInstr::EcMul { a, scalar, .. } => {
            mark_val_live(a, live);
            mark_val_live(scalar, live);
        }
        FlatInstr::EcMulGenerator { scalar, .. } => mark_val_live(scalar, live),
        FlatInstr::IntoCoordinates { point, .. } => mark_val_live(point, live),
        FlatInstr::FromCoordinates { x, y, .. } => {
            mark_val_live(x, live);
            mark_val_live(y, live);
        }
        FlatInstr::CondSelect { bit, a, b, .. } => {
            mark_val_live(bit, live);
            mark_val_live(a, live);
            mark_val_live(b, live);
        }
        FlatInstr::Assert { cond } => mark_val_live(cond, live),
        FlatInstr::Output { vals } => {
            for v in vals {
                mark_val_live(v, live);
            }
        }
    }
}
