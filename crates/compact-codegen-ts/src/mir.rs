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

//! Executable JS/TS body emission directly from structured `compact_circuit::ProofCircuit` MIR.

use std::collections::{HashMap, HashSet};

use compact_circuit::{
    AlignmentAtom, CircuitInstr, CircuitVal, CircuitVar, HostVar, ImpactStateValue, ImpactVmOp,
    PathSegment, ProofCircuit, TypedVal, WireType, WitnessTarget,
};
use compact_hir::{Param, Program as HirProgram, Type};
use compact_span::Span;
use oxc_allocator::{ArenaVec, CloneIn, GetAllocator};
use oxc_ast::ast::*;
use oxc_span::SPAN;
use oxc_syntax::number::BigintBase;
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator};

use crate::TsEmitter;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MirEmitMode {
    Impure,
    Pure,
    Constructor,
}

fn wire_name(v: CircuitVar) -> String {
    format!("__w{}", v.id)
}

fn host_name(h: HostVar) -> String {
    format!("__h{}", h.id)
}

/// Runtime codec name for typed wires that encode to several natives.
fn native_encoding_codec(wt: WireType) -> Option<&'static str> {
    match wt {
        WireType::Native | WireType::JubjubScalar => None,
        WireType::JubjubPoint => Some("CompactTypeJubjubPoint"),
        WireType::Secp256k1Point => Some("CompactTypeSecp256k1Point"),
        WireType::Secp256r1Point => Some("CompactTypeSecp256r1Point"),
        WireType::Curve25519Point => Some("CompactTypeCurve25519Point"),
        WireType::Secp256k1Base
        | WireType::Secp256k1Scalar
        | WireType::Secp256r1Base
        | WireType::Secp256r1Scalar
        | WireType::Curve25519Base
        | WireType::Curve25519Scalar => foreign_field_codec(wt),
    }
}

/// Runtime `CompactTypeForeignField` (codec plus modular arithmetic) for a foreign-field wire type.
fn foreign_field_codec(wt: WireType) -> Option<&'static str> {
    match wt {
        WireType::Secp256k1Base => Some("CompactTypeSecp256k1Base"),
        WireType::Secp256k1Scalar => Some("CompactTypeSecp256k1Scalar"),
        WireType::Secp256r1Base => Some("CompactTypeSecp256r1Base"),
        WireType::Secp256r1Scalar => Some("CompactTypeSecp256r1Scalar"),
        WireType::Curve25519Base => Some("CompactTypeCurve25519Base"),
        WireType::Curve25519Scalar => Some("CompactTypeCurve25519Scalar"),
        _ => None,
    }
}

/// Coordinate wire type of a point wire type (`IntoCoordinates` outputs).
fn coordinate_wire_type(point: WireType) -> WireType {
    match point {
        WireType::Secp256k1Point => WireType::Secp256k1Base,
        WireType::Secp256r1Point => WireType::Secp256r1Base,
        WireType::Curve25519Point => WireType::Curve25519Base,
        _ => WireType::Native,
    }
}

fn is_point_wire_type(wt: WireType) -> bool {
    matches!(
        wt,
        WireType::JubjubPoint
            | WireType::Secp256k1Point
            | WireType::Secp256r1Point
            | WireType::Curve25519Point
    )
}

fn val_wire_type(v: &CircuitVal, wire_types: &HashMap<u32, WireType>) -> WireType {
    match v {
        CircuitVal::Var(cv) => wire_types.get(&cv.id).copied().unwrap_or(WireType::Native),
        CircuitVal::Imm(_) | CircuitVal::ImmBytes(_) => WireType::Native,
    }
}

/// Result wire type of a binary op: the typed operand's type.
fn binary_wire_type(
    a: &CircuitVal,
    b: &CircuitVal,
    wire_types: &HashMap<u32, WireType>,
) -> WireType {
    match val_wire_type(a, wire_types) {
        WireType::Native => val_wire_type(b, wire_types),
        wt => wt,
    }
}

impl<'a, 'b> TsEmitter<'a, 'b> {
    /// Emit statements for the body of a circuit or constructor from `mir`.
    pub(crate) fn build_mir_circuit_body(
        &self,
        hir_params: &[Param],
        span: Span,
        mir: &ProofCircuit,
        mode: MirEmitMode,
    ) -> ArenaVec<'a, Statement<'a>> {
        let mut stmts = ArenaVec::new_in(self);
        let hir = self.input.program;

        // Helper constant: `__mod = __compactRuntime.MAX_FIELD + 1n`
        stmts.push(self.const_stmt(
            "__mod",
            self.bin_expr(
                BinaryOperator::Addition,
                self.rt_member("MAX_FIELD"),
                self.expr_bigint(1),
            ),
        ));

        // 1. Unpack HIR parameters into MIR wire & host variables.
        let mut declared_vars: HashSet<u32> = HashSet::new();
        let mut declared_hosts: HashSet<u32> = HashSet::new();
        let mut wire_types: HashMap<u32, WireType> = HashMap::new();
        for &(iv, wt) in &mir.inputs {
            wire_types.insert(iv.id, wt);
        }
        let mut tmp_seq = 0usize;

        let param_name = |p_idx: usize, p: &compact_circuit::CircuitParam| -> String {
            hir_params
                .get(p_idx)
                .map_or(p.name.as_str(), |hp| hp.name.as_str())
                .to_owned()
        };
        for (p_idx, p) in mir.params.iter().enumerate() {
            let p_name = param_name(p_idx, p);
            let mut w_cursor = 0usize;
            let mut h_cursor = 0usize;
            let base_expr = self.expr_ident(SPAN, &p_name);
            self.emit_unpack_type(
                hir,
                &p.ty,
                base_expr,
                &p.wires,
                &p.host_vars,
                &mut w_cursor,
                &mut h_cursor,
                &mut declared_vars,
                &mut declared_hosts,
                &mut tmp_seq,
                &mut stmts,
            );
            // Any leftover unused param wires still get declared cleanly if referenced.
            while w_cursor < p.wires.len() {
                let wv = p.wires[w_cursor];
                w_cursor += 1;
                if declared_vars.insert(wv.id) {
                    stmts.push(self.const_stmt(&wire_name(wv), self.expr_bigint(0)));
                }
            }
        }

        // Encode from the JS arguments, not MIR wires (curve values are single typed wires).
        if mode == MirEmitMode::Impure {
            let input_ty = Type::Tuple(mir.params.iter().map(|p| p.ty.clone()).collect());
            let mut vals = ArenaVec::with_capacity_in(mir.params.len(), self);
            for (p_idx, p) in mir.params.iter().enumerate() {
                vals.push(ArrayExpressionElement::from(
                    self.expr_ident(SPAN, &param_name(p_idx, p)),
                ));
            }
            stmts.push(self.emit_record_proof_data(
                "recordCircuitInput",
                &input_ty,
                Expression::new_array_expression(SPAN, vals, self),
            ));
        }

        // Pre-declare any circuit inputs not covered by params.
        for &(iv, _) in &mir.inputs {
            if declared_vars.insert(iv.id) {
                stmts.push(self.const_stmt(&wire_name(iv), self.expr_bigint(0)));
            }
        }

        let mut returned = false;
        let mut ledger_seq = 0usize;
        let mut witness_seq = 0usize;

        for instr in &mir.instructions {
            match instr {
                CircuitInstr::Copy { val, output } => {
                    declared_vars.insert(output.id);
                    wire_types.insert(output.id, val_wire_type(val, &wire_types));
                    stmts.push(self.const_stmt(&wire_name(*output), self.mir_val(val)));
                }
                CircuitInstr::Add { a, b, output } => {
                    declared_vars.insert(output.id);
                    let wt = binary_wire_type(a, b, &wire_types);
                    wire_types.insert(output.id, wt);
                    let expr = if is_point_wire_type(wt) {
                        let mut args = ArenaVec::with_capacity_in(2, self);
                        args.push(Argument::from(self.mir_val(a)));
                        args.push(Argument::from(self.mir_val(b)));
                        self.expr_call(SPAN, self.rt_member("ecAdd"), args)
                    } else if let Some(field) = foreign_field_codec(wt) {
                        self.foreign_field_op(field, "add", &[a, b])
                    } else {
                        let sum = self.bin_expr(
                            BinaryOperator::Addition,
                            self.mir_val(a),
                            self.mir_val(b),
                        );
                        self.bin_expr(
                            BinaryOperator::Remainder,
                            sum,
                            self.expr_ident(SPAN, "__mod"),
                        )
                    };
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::Mul { a, b, output } => {
                    declared_vars.insert(output.id);
                    let wt = binary_wire_type(a, b, &wire_types);
                    wire_types.insert(output.id, wt);
                    let expr = if let Some(field) = foreign_field_codec(wt) {
                        self.foreign_field_op(field, "mul", &[a, b])
                    } else {
                        let prod = self.bin_expr(
                            BinaryOperator::Multiplication,
                            self.mir_val(a),
                            self.mir_val(b),
                        );
                        self.bin_expr(
                            BinaryOperator::Remainder,
                            prod,
                            self.expr_ident(SPAN, "__mod"),
                        )
                    };
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::Neg { a, output } => {
                    declared_vars.insert(output.id);
                    let wt = val_wire_type(a, &wire_types);
                    wire_types.insert(output.id, wt);
                    let expr = if is_point_wire_type(wt) {
                        let mut args = ArenaVec::with_capacity_in(1, self);
                        args.push(Argument::from(self.mir_val(a)));
                        self.expr_call(SPAN, self.rt_member("ecNeg"), args)
                    } else if let Some(field) = foreign_field_codec(wt) {
                        self.foreign_field_op(field, "neg", &[a])
                    } else {
                        let av = self.mir_val(a);
                        let is_zero = self.bin_expr(
                            BinaryOperator::StrictEquality,
                            av.clone_in(self.allocator()),
                            self.expr_bigint(0),
                        );
                        let sub = self.bin_expr(
                            BinaryOperator::Subtraction,
                            self.expr_ident(SPAN, "__mod"),
                            av,
                        );
                        Expression::new_conditional_expression(
                            SPAN,
                            is_zero,
                            self.expr_bigint(0),
                            sub,
                            self,
                        )
                    };
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::Inv { a, output } => {
                    declared_vars.insert(output.id);
                    let wt = val_wire_type(a, &wire_types);
                    wire_types.insert(output.id, wt);
                    let expr = if let Some(field) = foreign_field_codec(wt) {
                        self.foreign_field_op(field, "inv", &[a])
                    } else {
                        let mut args = ArenaVec::with_capacity_in(1, self);
                        args.push(Argument::from(self.mir_val(a)));
                        self.expr_call(SPAN, self.rt_member("fieldInv"), args)
                    };
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::Not { a, output } => {
                    declared_vars.insert(output.id);
                    let eq0 = self.bin_expr(
                        BinaryOperator::StrictEquality,
                        self.mir_val(a),
                        self.expr_bigint(0),
                    );
                    let expr = Expression::new_conditional_expression(
                        SPAN,
                        eq0,
                        self.expr_bigint(1),
                        self.expr_bigint(0),
                        self,
                    );
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::TestEq { a, b, output } => {
                    declared_vars.insert(output.id);
                    let eq = self.bin_expr(
                        BinaryOperator::StrictEquality,
                        self.mir_val(a),
                        self.mir_val(b),
                    );
                    let expr = Expression::new_conditional_expression(
                        SPAN,
                        eq,
                        self.expr_bigint(1),
                        self.expr_bigint(0),
                        self,
                    );
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::LessThan { a, b, output, .. } => {
                    declared_vars.insert(output.id);
                    let lt =
                        self.bin_expr(BinaryOperator::LessThan, self.mir_val(a), self.mir_val(b));
                    let expr = Expression::new_conditional_expression(
                        SPAN,
                        lt,
                        self.expr_bigint(1),
                        self.expr_bigint(0),
                        self,
                    );
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::CondSelect { bit, a, b, output } => {
                    declared_vars.insert(output.id);
                    let wt = val_wire_type(a, &wire_types);
                    wire_types.insert(output.id, wt);
                    let nz = self.bin_expr(
                        BinaryOperator::StrictInequality,
                        self.mir_val(bit),
                        self.expr_bigint(0),
                    );
                    let expr = Expression::new_conditional_expression(
                        SPAN,
                        nz,
                        self.mir_val(a),
                        self.mir_val(b),
                        self,
                    );
                    stmts.push(self.const_stmt(&wire_name(*output), expr));
                }
                CircuitInstr::DivModPowerOfTwo {
                    val,
                    bits,
                    quotient,
                    remainder,
                } => {
                    declared_vars.insert(quotient.id);
                    declared_vars.insert(remainder.id);
                    let v = self.mir_val(val);
                    let shift = self.expr_bigint(*bits as i128);
                    let q = self.bin_expr(
                        BinaryOperator::ShiftRight,
                        v.clone_in(self.allocator()),
                        shift,
                    );
                    let mask = self.bin_expr(
                        BinaryOperator::Subtraction,
                        self.bin_expr(
                            BinaryOperator::ShiftLeft,
                            self.expr_bigint(1),
                            self.expr_bigint(*bits as i128),
                        ),
                        self.expr_bigint(1),
                    );
                    let r = self.bin_expr(BinaryOperator::BitwiseAnd, v, mask);
                    stmts.push(self.const_stmt(&wire_name(*quotient), q));
                    stmts.push(self.const_stmt(&wire_name(*remainder), r));
                }
                CircuitInstr::ConstrainToBoolean { val } => {
                    let v = self.mir_val(val);
                    let c0 = self.bin_expr(
                        BinaryOperator::StrictEquality,
                        v.clone_in(self.allocator()),
                        self.expr_bigint(0),
                    );
                    let c1 = self.bin_expr(BinaryOperator::StrictEquality, v, self.expr_bigint(1));
                    let both = Expression::new_logical_expression(
                        SPAN,
                        c0,
                        oxc_syntax::operator::LogicalOperator::Or,
                        c1,
                        self,
                    );
                    stmts.push(self.emit_rt_assert(both, "expected boolean value"));
                }
                CircuitInstr::ConstrainBits { val, bits } => {
                    if *bits < 255 {
                        let bound = self.bin_expr(
                            BinaryOperator::ShiftLeft,
                            self.expr_bigint(1),
                            self.expr_bigint(*bits as i128),
                        );
                        let cond =
                            self.bin_expr(BinaryOperator::LessThan, self.mir_val(val), bound);
                        stmts.push(self.emit_rt_assert(cond, "integer out of range"));
                    }
                }
                CircuitInstr::ConstrainEq { a, b } => {
                    let eq = self.bin_expr(
                        BinaryOperator::StrictEquality,
                        self.mir_val(a),
                        self.mir_val(b),
                    );
                    stmts.push(self.emit_rt_assert(eq, "equality constraint failed"));
                }
                CircuitInstr::Assert { cond, message } => {
                    let eq1 = self.bin_expr(
                        BinaryOperator::StrictEquality,
                        self.mir_val(cond),
                        self.expr_bigint(1),
                    );
                    stmts.push(self.emit_rt_assert(eq1, message));
                }
                CircuitInstr::Witness {
                    guard,
                    target,
                    args,
                    ret_type,
                    outs,
                    host_outs,
                } => {
                    for o in outs {
                        wire_types.insert(o.var.id, o.val_t);
                    }
                    witness_seq += 1;
                    self.emit_mir_witness(
                        hir,
                        guard,
                        target,
                        args,
                        ret_type,
                        outs,
                        host_outs,
                        mode,
                        witness_seq,
                        &mut declared_vars,
                        &mut declared_hosts,
                        &mut tmp_seq,
                        &mut stmts,
                    );
                }
                CircuitInstr::Ledger { guard, reads, ops } => {
                    for r in reads {
                        wire_types.insert(r.var.id, r.val_t);
                        for &ev in &r.encoded_vars {
                            wire_types.insert(ev.id, WireType::Native);
                        }
                    }
                    ledger_seq += 1;
                    self.emit_mir_ledger(
                        guard,
                        reads,
                        ops,
                        ledger_seq,
                        &mut declared_vars,
                        &mut stmts,
                    );
                }
                CircuitInstr::PersistentHash {
                    alignment,
                    inputs,
                    output,
                } => {
                    declared_vars.insert(output.id);
                    let arr_expr = self.emit_atom_bytes_array(alignment, inputs);
                    let mut cargs = ArenaVec::with_capacity_in(1, self);
                    cargs.push(Argument::from(arr_expr));
                    let call = self.expr_call(SPAN, self.rt_member("persistentHash"), cargs);
                    stmts.push(self.const_stmt(&wire_name(*output), call));
                }
                CircuitInstr::Keccak256 {
                    alignment,
                    inputs,
                    output,
                } => {
                    declared_vars.insert(output.id);
                    let arr_expr = self.emit_atom_bytes_array(alignment, inputs);
                    let mut cargs = ArenaVec::with_capacity_in(1, self);
                    cargs.push(Argument::from(arr_expr));
                    let call = self.expr_call(SPAN, self.rt_member("keccak256"), cargs);
                    stmts.push(self.const_stmt(&wire_name(*output), call));
                }
                CircuitInstr::Sha512 {
                    alignment,
                    inputs,
                    output,
                } => {
                    declared_vars.insert(output.id);
                    let arr_expr = self.emit_atom_bytes_array(alignment, inputs);
                    let mut cargs = ArenaVec::with_capacity_in(1, self);
                    cargs.push(Argument::from(arr_expr));
                    let call = self.expr_call(SPAN, self.rt_member("sha512"), cargs);
                    stmts.push(self.const_stmt(&wire_name(*output), call));
                }
                CircuitInstr::TransientHash { inputs, output } => {
                    declared_vars.insert(output.id);
                    let mut elems = ArenaVec::with_capacity_in(inputs.len(), self);
                    for inp in inputs {
                        elems.push(ArrayExpressionElement::from(self.mir_val(inp)));
                    }
                    let mut cargs = ArenaVec::with_capacity_in(1, self);
                    cargs.push(Argument::from(Expression::new_array_expression(
                        SPAN, elems, self,
                    )));
                    let call = self.expr_call(SPAN, self.rt_member("transientHash"), cargs);
                    stmts.push(self.const_stmt(&wire_name(*output), call));
                }
                CircuitInstr::BytesIntoNatives { bytes, outputs } => {
                    let total_var = self.expr_ident(SPAN, &wire_name(*bytes));
                    let mut off = 0usize;
                    for (idx, out_v) in outputs.iter().enumerate() {
                        declared_vars.insert(out_v.id);
                        let slice_expr = if idx + 1 == outputs.len() {
                            let mut sargs = ArenaVec::with_capacity_in(1, self);
                            sargs.push(Argument::from(self.expr_num(SPAN, off as f64)));
                            self.expr_call(
                                SPAN,
                                self.expr_member(
                                    SPAN,
                                    total_var.clone_in(self.allocator()),
                                    "subarray",
                                ),
                                sargs,
                            )
                        } else {
                            let mut sargs = ArenaVec::with_capacity_in(2, self);
                            sargs.push(Argument::from(self.expr_num(SPAN, off as f64)));
                            sargs.push(Argument::from(self.expr_num(SPAN, (off + 31) as f64)));
                            self.expr_call(
                                SPAN,
                                self.expr_member(
                                    SPAN,
                                    total_var.clone_in(self.allocator()),
                                    "subarray",
                                ),
                                sargs,
                            )
                        };
                        let mut largs = ArenaVec::with_capacity_in(1, self);
                        largs.push(Argument::from(slice_expr));
                        let le = self.expr_call(SPAN, self.rt_member("leBytesToBigInt"), largs);
                        stmts.push(self.const_stmt(&wire_name(*out_v), le));
                        off += 31;
                    }
                }
                CircuitInstr::BytesFromNatives {
                    inputs,
                    len,
                    output,
                } => {
                    declared_vars.insert(output.id);
                    // Concatenate LE byte chunks of length min(31, remaining) in order.
                    let buf_name = format!("__b_{}", output.id);
                    let mut uargs = ArenaVec::with_capacity_in(1, self);
                    uargs.push(Argument::from(self.expr_num(SPAN, *len as f64)));
                    stmts.push(self.const_stmt(
                        &buf_name,
                        Expression::new_new_expression(
                            SPAN,
                            self.expr_ident(SPAN, "Uint8Array"),
                            None,
                            uargs,
                            self,
                        ),
                    ));
                    let mut off = 0u32;
                    for inp in inputs {
                        if off >= *len {
                            break;
                        }
                        let take = (*len - off).min(31);
                        let mut bargs = ArenaVec::with_capacity_in(2, self);
                        bargs.push(Argument::from(self.mir_val(inp)));
                        bargs.push(Argument::from(self.expr_num(SPAN, take as f64)));
                        let chunk = self.expr_call(SPAN, self.rt_member("bigIntToLeBytes"), bargs);
                        let mut sargs = ArenaVec::with_capacity_in(2, self);
                        sargs.push(Argument::from(chunk));
                        sargs.push(Argument::from(self.expr_num(SPAN, off as f64)));
                        stmts.push(Statement::new_expression_statement(
                            SPAN,
                            self.expr_call(
                                SPAN,
                                self.expr_member(SPAN, self.expr_ident(SPAN, &buf_name), "set"),
                                sargs,
                            ),
                            self,
                        ));
                        off += take;
                    }
                    stmts.push(
                        self.const_stmt(&wire_name(*output), self.expr_ident(SPAN, &buf_name)),
                    );
                }
                CircuitInstr::ToBytes { input, output } => {
                    declared_vars.insert(output.id);
                    let mut bargs = ArenaVec::with_capacity_in(2, self);
                    bargs.push(Argument::from(self.mir_val(input)));
                    bargs.push(Argument::from(self.expr_num(SPAN, 32.0)));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(SPAN, self.rt_member("bigIntToLeBytes"), bargs),
                    ));
                }
                CircuitInstr::FromBytes {
                    bytes,
                    val_t,
                    output,
                } => {
                    declared_vars.insert(output.id);
                    wire_types.insert(output.id, *val_t);
                    let mut largs = ArenaVec::with_capacity_in(1, self);
                    largs.push(Argument::from(self.expr_ident(SPAN, &wire_name(*bytes))));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(SPAN, self.rt_member("leBytesToBigInt"), largs),
                    ));
                }
                CircuitInstr::Slice {
                    bytes,
                    start,
                    len,
                    output,
                } => {
                    declared_vars.insert(output.id);
                    let mut sargs = ArenaVec::with_capacity_in(2, self);
                    sargs.push(Argument::from(self.expr_num(SPAN, *start as f64)));
                    sargs.push(Argument::from(self.expr_num(SPAN, (*start + *len) as f64)));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(
                            SPAN,
                            self.expr_member(
                                SPAN,
                                self.expr_ident(SPAN, &wire_name(*bytes)),
                                "subarray",
                            ),
                            sargs,
                        ),
                    ));
                }
                CircuitInstr::JubjubScalarFromNative { native, output } => {
                    declared_vars.insert(output.id);
                    wire_types.insert(output.id, WireType::JubjubScalar);
                    let mut args = ArenaVec::with_capacity_in(1, self);
                    args.push(Argument::from(self.mir_val(native)));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(SPAN, self.rt_member("convertNumericToJubjubScalar"), args),
                    ));
                }
                CircuitInstr::EcMul { a, scalar, output } => {
                    declared_vars.insert(output.id);
                    let wt = match val_wire_type(a, &wire_types) {
                        WireType::Native => WireType::JubjubPoint,
                        wt => wt,
                    };
                    wire_types.insert(output.id, wt);
                    let mut args = ArenaVec::with_capacity_in(2, self);
                    args.push(Argument::from(self.mir_val(a)));
                    args.push(Argument::from(self.mir_val(scalar)));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(SPAN, self.rt_member("ecMul"), args),
                    ));
                }
                CircuitInstr::EcMulGenerator { scalar, output } => {
                    declared_vars.insert(output.id);
                    let wt = match val_wire_type(scalar, &wire_types) {
                        WireType::Secp256k1Scalar => WireType::Secp256k1Point,
                        WireType::Secp256r1Scalar => WireType::Secp256r1Point,
                        WireType::Curve25519Scalar => WireType::Curve25519Point,
                        _ => WireType::JubjubPoint,
                    };
                    wire_types.insert(output.id, wt);
                    let mut args = ArenaVec::with_capacity_in(1, self);
                    args.push(Argument::from(self.mir_val(scalar)));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(SPAN, self.rt_member("ecMulGenerator"), args),
                    ));
                }
                CircuitInstr::HashToCurve { inputs, output } => {
                    declared_vars.insert(output.id);
                    wire_types.insert(output.id, WireType::JubjubPoint);
                    let mut elems = ArenaVec::with_capacity_in(inputs.len(), self);
                    for inp in inputs {
                        elems.push(ArrayExpressionElement::from(self.mir_val(inp)));
                    }
                    let mut args = ArenaVec::with_capacity_in(1, self);
                    args.push(Argument::from(Expression::new_array_expression(
                        SPAN, elems, self,
                    )));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(SPAN, self.rt_member("hashToCurve"), args),
                    ));
                }
                CircuitInstr::IntoCoordinates { point, x, y } => {
                    declared_vars.insert(x.id);
                    declared_vars.insert(y.id);
                    let coord_wt = coordinate_wire_type(val_wire_type(point, &wire_types));
                    wire_types.insert(x.id, coord_wt);
                    wire_types.insert(y.id, coord_wt);
                    let mut xargs = ArenaVec::with_capacity_in(1, self);
                    xargs.push(Argument::from(self.mir_val(point)));
                    stmts.push(self.const_stmt(
                        &wire_name(*x),
                        self.expr_call(SPAN, self.rt_member("jubjubPointX"), xargs),
                    ));
                    let mut yargs = ArenaVec::with_capacity_in(1, self);
                    yargs.push(Argument::from(self.mir_val(point)));
                    stmts.push(self.const_stmt(
                        &wire_name(*y),
                        self.expr_call(SPAN, self.rt_member("jubjubPointY"), yargs),
                    ));
                }
                CircuitInstr::FromCoordinates { x, y, output } => {
                    declared_vars.insert(output.id);
                    wire_types.insert(output.id, WireType::JubjubPoint);
                    let mut args = ArenaVec::with_capacity_in(2, self);
                    args.push(Argument::from(self.mir_val(x)));
                    args.push(Argument::from(self.mir_val(y)));
                    stmts.push(self.const_stmt(
                        &wire_name(*output),
                        self.expr_call(SPAN, self.rt_member("constructJubjubPoint"), args),
                    ));
                }
                CircuitInstr::Encode { input, outputs } => {
                    match native_encoding_codec(val_wire_type(input, &wire_types)) {
                        Some(codec) => {
                            let enc_name = format!("__enc_{}", outputs[0].id);
                            let mut args = ArenaVec::with_capacity_in(1, self);
                            args.push(Argument::from(self.mir_val(input)));
                            stmts.push(self.const_stmt(
                                &enc_name,
                                self.expr_call(
                                    SPAN,
                                    self.expr_member(SPAN, self.rt_member(codec), "toNatives"),
                                    args,
                                ),
                            ));
                            for (idx, o) in outputs.iter().enumerate() {
                                declared_vars.insert(o.id);
                                let elem = Expression::ComputedMemberExpression(
                                    ComputedMemberExpression::boxed(
                                        SPAN,
                                        self.expr_ident(SPAN, &enc_name),
                                        self.expr_num(SPAN, idx as f64),
                                        false,
                                        self,
                                    ),
                                );
                                stmts.push(self.const_stmt(&wire_name(*o), elem));
                            }
                        }
                        None => {
                            // Native and Jubjub scalar wires encode as themselves.
                            debug_assert_eq!(outputs.len(), 1);
                            for o in outputs {
                                declared_vars.insert(o.id);
                                stmts.push(self.const_stmt(&wire_name(*o), self.mir_val(input)));
                            }
                        }
                    }
                }
                CircuitInstr::Output { vals } => {
                    if mode != MirEmitMode::Constructor {
                        let mut w_cursor = 0usize;
                        let mut h_cursor = 0usize;
                        let wire_exprs: Vec<Expression<'a>> =
                            vals.iter().map(|v| self.mir_val(v)).collect();
                        let ret_expr = self.emit_repack_type(
                            hir,
                            &mir.ret_type,
                            &wire_exprs,
                            &mir.ret_host_vars,
                            &mut w_cursor,
                            &mut h_cursor,
                        );
                        match mode {
                            MirEmitMode::Impure => {
                                self.push_impure_return(
                                    &mir.ret_type,
                                    ret_expr,
                                    self.oxc_span(span),
                                    &mut stmts,
                                );
                            }
                            MirEmitMode::Pure => {
                                stmts.push(Statement::new_return_statement(
                                    self.oxc_span(span),
                                    Some(ret_expr),
                                    self,
                                ));
                            }
                            MirEmitMode::Constructor => {}
                        }
                        returned = true;
                    }
                }
            }
        }

        if !returned && mode != MirEmitMode::Constructor {
            let mut w_cursor = 0usize;
            let mut h_cursor = 0usize;
            let ret_expr = self.emit_repack_type(
                hir,
                &mir.ret_type,
                &[],
                &mir.ret_host_vars,
                &mut w_cursor,
                &mut h_cursor,
            );
            match mode {
                MirEmitMode::Impure => {
                    self.push_impure_return(
                        &mir.ret_type,
                        ret_expr,
                        self.oxc_span(span),
                        &mut stmts,
                    );
                }
                MirEmitMode::Pure => {
                    stmts.push(Statement::new_return_statement(
                        self.oxc_span(span),
                        Some(ret_expr),
                        self,
                    ));
                }
                MirEmitMode::Constructor => {}
            }
        }

        stmts
    }

    /// Record the result as the proof's output, then return it.
    fn push_impure_return(
        &self,
        ret_ty: &Type,
        ret_expr: Expression<'a>,
        span: oxc_span::Span,
        stmts: &mut ArenaVec<'a, Statement<'a>>,
    ) {
        stmts.push(self.const_stmt("__result", ret_expr));
        stmts.push(self.emit_record_proof_data(
            "recordCircuitOutput",
            ret_ty,
            self.expr_ident(SPAN, "__result"),
        ));
        stmts.push(self.return_circuit_results(span, self.expr_ident(SPAN, "__result")));
    }

    /// `__compactRuntime.<helper>(context, codec, value)`.
    fn emit_record_proof_data(
        &self,
        helper: &str,
        ty: &Type,
        value: Expression<'a>,
    ) -> Statement<'a> {
        let mut args = ArenaVec::with_capacity_in(3, self);
        args.push(Argument::from(self.expr_ident(SPAN, "context")));
        args.push(Argument::from(self.emit_compact_type_codec(ty)));
        args.push(Argument::from(value));
        Statement::new_expression_statement(
            SPAN,
            self.expr_call(SPAN, self.rt_member(helper), args),
            self,
        )
    }

    /// `__compactRuntime.<field>.<op>(operands...)`: foreign-field arithmetic modulo its modulus.
    fn foreign_field_op(&self, field: &str, op: &str, operands: &[&CircuitVal]) -> Expression<'a> {
        let mut args = ArenaVec::with_capacity_in(operands.len(), self);
        for v in operands {
            args.push(Argument::from(self.mir_val(v)));
        }
        self.expr_call(
            SPAN,
            self.expr_member(SPAN, self.rt_member(field), op),
            args,
        )
    }

    fn mir_val(&self, val: &CircuitVal) -> Expression<'a> {
        match val {
            CircuitVal::Var(v) => self.expr_ident(SPAN, &wire_name(*v)),
            CircuitVal::Imm(n) => {
                if *n >= 0 && (*n as u128) <= u64::MAX as u128 {
                    self.expr_bigint(*n)
                } else {
                    let s = n.to_string();
                    let mut args = ArenaVec::with_capacity_in(1, self);
                    args.push(Argument::from(self.expr_str(SPAN, &s)));
                    let bi = self.expr_call(SPAN, self.expr_ident(SPAN, "BigInt"), args);
                    if *n < 0 {
                        let mut margs = ArenaVec::with_capacity_in(1, self);
                        margs.push(Argument::from(
                            self.expr_str(SPAN, &n.unsigned_abs().to_string()),
                        ));
                        let abs_bi = self.expr_call(SPAN, self.expr_ident(SPAN, "BigInt"), margs);
                        let pos = self.bin_expr(
                            BinaryOperator::Subtraction,
                            self.expr_ident(SPAN, "__mod"),
                            abs_bi,
                        );
                        self.bin_expr(
                            BinaryOperator::Remainder,
                            pos,
                            self.expr_ident(SPAN, "__mod"),
                        )
                    } else {
                        bi
                    }
                }
            }
            CircuitVal::ImmBytes(bytes) => {
                let mut hex_str = String::from("0x");
                for b in bytes.iter().rev() {
                    use std::fmt::Write;
                    let _ = write!(&mut hex_str, "{b:02x}");
                }
                let mut args = ArenaVec::with_capacity_in(1, self);
                args.push(Argument::from(self.expr_str(SPAN, &hex_str)));
                self.expr_call(SPAN, self.expr_ident(SPAN, "BigInt"), args)
            }
        }
    }

    fn expr_bigint(&self, v: i128) -> Expression<'a> {
        if v < 0 {
            let pos = self.bin_expr(
                BinaryOperator::Subtraction,
                self.expr_ident(SPAN, "__mod"),
                self.expr_bigint(-v),
            );
            return pos;
        }
        Expression::new_big_int_literal(
            SPAN,
            self.str_atom(&v.to_string()),
            None,
            BigintBase::Decimal,
            self,
        )
    }

    fn rt_member(&self, prop: &str) -> Expression<'a> {
        self.expr_member(SPAN, self.expr_ident(SPAN, "__compactRuntime"), prop)
    }

    fn bin_expr(
        &self,
        op: BinaryOperator,
        left: Expression<'a>,
        right: Expression<'a>,
    ) -> Expression<'a> {
        Expression::new_binary_expression(SPAN, left, op, right, self)
    }

    fn const_stmt(&self, name: &str, init: Expression<'a>) -> Statement<'a> {
        let mut decls = ArenaVec::with_capacity_in(1, self);
        decls.push(VariableDeclarator::new(
            SPAN,
            self.binding_ident(SPAN, name),
            None,
            Some(init),
            false,
            self,
        ));
        Statement::VariableDeclaration(VariableDeclaration::boxed(
            SPAN,
            VariableDeclarationKind::Const,
            decls,
            false,
            self,
        ))
    }

    fn let_stmt(&self, name: &str, init: Option<Expression<'a>>) -> Statement<'a> {
        let mut decls = ArenaVec::with_capacity_in(1, self);
        decls.push(VariableDeclarator::new(
            SPAN,
            self.binding_ident(SPAN, name),
            None,
            init,
            false,
            self,
        ));
        Statement::VariableDeclaration(VariableDeclaration::boxed(
            SPAN,
            VariableDeclarationKind::Let,
            decls,
            false,
            self,
        ))
    }

    fn assign_ident(&self, name: &str, value: Expression<'a>) -> Statement<'a> {
        let target = AssignmentTarget::AssignmentTargetIdentifier(IdentifierReference::boxed(
            SPAN,
            self.ident(name),
            self,
        ));
        Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                AssignmentOperator::Assign,
                target,
                value,
                self,
            ),
            self,
        )
    }

    fn emit_rt_assert(&self, cond: Expression<'a>, msg: &str) -> Statement<'a> {
        let mut args = ArenaVec::with_capacity_in(2, self);
        args.push(Argument::from(cond));
        args.push(Argument::from(self.expr_str(SPAN, msg)));
        Statement::new_expression_statement(
            SPAN,
            self.expr_call(SPAN, self.rt_member("assert"), args),
            self,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_unpack_type(
        &self,
        hir: &HirProgram,
        ty: &Type,
        val: Expression<'a>,
        wires: &[CircuitVar],
        hosts: &[HostVar],
        w_idx: &mut usize,
        h_idx: &mut usize,
        declared_w: &mut HashSet<u32>,
        declared_h: &mut HashSet<u32>,
        tmp_seq: &mut usize,
        stmts: &mut ArenaVec<'a, Statement<'a>>,
    ) {
        let mut next_tmp = || -> String {
            *tmp_seq += 1;
            format!("__ut_{}", *tmp_seq)
        };
        match hir.underlying_type(ty) {
            Type::Field | Type::Uint(_) | Type::CurveField(_) => {
                if let Some(&wv) = wires.get(*w_idx) {
                    *w_idx += 1;
                    if declared_w.insert(wv.id) {
                        stmts.push(self.const_stmt(&wire_name(wv), val));
                    }
                }
            }
            Type::Boolean => {
                if let Some(&wv) = wires.get(*w_idx) {
                    *w_idx += 1;
                    if declared_w.insert(wv.id) {
                        let e = Expression::new_conditional_expression(
                            SPAN,
                            val,
                            self.expr_bigint(1),
                            self.expr_bigint(0),
                            self,
                        );
                        stmts.push(self.const_stmt(&wire_name(wv), e));
                    }
                }
            }
            Type::Enum(_) => {
                if let Some(&wv) = wires.get(*w_idx) {
                    *w_idx += 1;
                    if declared_w.insert(wv.id) {
                        let mut args = ArenaVec::with_capacity_in(1, self);
                        args.push(Argument::from(val));
                        let bi = self.expr_call(SPAN, self.expr_ident(SPAN, "BigInt"), args);
                        stmts.push(self.const_stmt(&wire_name(wv), bi));
                    }
                }
            }
            Type::Opaque(_) => {
                if let Some(&hv) = hosts.get(*h_idx) {
                    *h_idx += 1;
                    if declared_h.insert(hv.id) {
                        stmts.push(self.const_stmt(&host_name(hv), val));
                    }
                }
                if let Some(&wv) = wires.get(*w_idx) {
                    *w_idx += 1;
                    if declared_w.insert(wv.id) {
                        stmts.push(self.const_stmt(&wire_name(wv), self.expr_bigint(0)));
                    }
                }
            }
            Type::Bytes(0) => {}
            Type::Bytes(len) => {
                let n = *len;
                let count = n.div_ceil(31) as usize;
                let rem = (n % 31) as f64;
                let full = (n / 31) as usize;
                let tmp = next_tmp();
                stmts.push(self.const_stmt(&tmp, val));
                let mut chunks_rev = Vec::with_capacity(count);
                if n % 31 != 0 {
                    let start = (full * 31) as f64;
                    let mut sargs = ArenaVec::with_capacity_in(2, self);
                    sargs.push(Argument::from(self.expr_num(SPAN, start)));
                    sargs.push(Argument::from(self.expr_num(SPAN, start + rem)));
                    chunks_rev.push(self.expr_call(
                        SPAN,
                        self.expr_member(SPAN, self.expr_ident(SPAN, &tmp), "subarray"),
                        sargs,
                    ));
                }
                for c in (0..full).rev() {
                    let start = (c * 31) as f64;
                    let mut sargs = ArenaVec::with_capacity_in(2, self);
                    sargs.push(Argument::from(self.expr_num(SPAN, start)));
                    sargs.push(Argument::from(self.expr_num(SPAN, start + 31.0)));
                    chunks_rev.push(self.expr_call(
                        SPAN,
                        self.expr_member(SPAN, self.expr_ident(SPAN, &tmp), "subarray"),
                        sargs,
                    ));
                }
                for sub in chunks_rev {
                    if let Some(&wv) = wires.get(*w_idx) {
                        *w_idx += 1;
                        if declared_w.insert(wv.id) {
                            let mut largs = ArenaVec::with_capacity_in(1, self);
                            largs.push(Argument::from(sub));
                            stmts.push(self.const_stmt(
                                &wire_name(wv),
                                self.expr_call(SPAN, self.rt_member("leBytesToBigInt"), largs),
                            ));
                        }
                    }
                }
            }
            Type::Contract(_) => {
                let bytes_expr = self.expr_member(SPAN, val, "bytes");
                let tmp = next_tmp();
                stmts.push(self.const_stmt(&tmp, bytes_expr));
                if let Some(&hi) = wires.get(*w_idx) {
                    *w_idx += 1;
                    if declared_w.insert(hi.id) {
                        let mut sargs = ArenaVec::with_capacity_in(2, self);
                        sargs.push(Argument::from(self.expr_num(SPAN, 31.0)));
                        sargs.push(Argument::from(self.expr_num(SPAN, 32.0)));
                        let sub = self.expr_call(
                            SPAN,
                            self.expr_member(SPAN, self.expr_ident(SPAN, &tmp), "subarray"),
                            sargs,
                        );
                        let mut largs = ArenaVec::with_capacity_in(1, self);
                        largs.push(Argument::from(sub));
                        stmts.push(self.const_stmt(
                            &wire_name(hi),
                            self.expr_call(SPAN, self.rt_member("leBytesToBigInt"), largs),
                        ));
                    }
                }
                if let Some(&lo) = wires.get(*w_idx) {
                    *w_idx += 1;
                    if declared_w.insert(lo.id) {
                        let mut sargs = ArenaVec::with_capacity_in(2, self);
                        sargs.push(Argument::from(self.expr_num(SPAN, 0.0)));
                        sargs.push(Argument::from(self.expr_num(SPAN, 31.0)));
                        let sub = self.expr_call(
                            SPAN,
                            self.expr_member(SPAN, self.expr_ident(SPAN, &tmp), "subarray"),
                            sargs,
                        );
                        let mut largs = ArenaVec::with_capacity_in(1, self);
                        largs.push(Argument::from(sub));
                        stmts.push(self.const_stmt(
                            &wire_name(lo),
                            self.expr_call(SPAN, self.rt_member("leBytesToBigInt"), largs),
                        ));
                    }
                }
            }
            Type::CurvePoint(_) => {
                if let Some(&wv) = wires.get(*w_idx) {
                    *w_idx += 1;
                    if declared_w.insert(wv.id) {
                        stmts.push(self.const_stmt(&wire_name(wv), val));
                    }
                }
            }
            Type::Vector(len, elem) => {
                let tmp = next_tmp();
                stmts.push(self.const_stmt(&tmp, val));
                for idx in 0..(*len as usize) {
                    let elem_expr =
                        Expression::ComputedMemberExpression(ComputedMemberExpression::boxed(
                            SPAN,
                            self.expr_ident(SPAN, &tmp),
                            self.expr_num(SPAN, idx as f64),
                            false,
                            self,
                        ));
                    self.emit_unpack_type(
                        hir, elem, elem_expr, wires, hosts, w_idx, h_idx, declared_w, declared_h,
                        tmp_seq, stmts,
                    );
                }
            }
            Type::Tuple(elems) => {
                let tmp = next_tmp();
                stmts.push(self.const_stmt(&tmp, val));
                for (idx, elem) in elems.iter().enumerate() {
                    let elem_expr =
                        Expression::ComputedMemberExpression(ComputedMemberExpression::boxed(
                            SPAN,
                            self.expr_ident(SPAN, &tmp),
                            self.expr_num(SPAN, idx as f64),
                            false,
                            self,
                        ));
                    self.emit_unpack_type(
                        hir, elem, elem_expr, wires, hosts, w_idx, h_idx, declared_w, declared_h,
                        tmp_seq, stmts,
                    );
                }
            }
            Type::Struct(_)
            | Type::Maybe(_)
            | Type::Either(_, _)
            | Type::MerkleTreeDigest
            | Type::MerkleTreePathEntry
            | Type::MerkleTreePath(_, _) => {
                let fields = hir.struct_fields_of(ty).unwrap_or_default();
                let tmp = next_tmp();
                stmts.push(self.const_stmt(&tmp, val));
                for (fname, fty) in fields {
                    let fexpr = self.expr_member(SPAN, self.expr_ident(SPAN, &tmp), &fname);
                    self.emit_unpack_type(
                        hir, &fty, fexpr, wires, hosts, w_idx, h_idx, declared_w, declared_h,
                        tmp_seq, stmts,
                    );
                }
            }
            Type::NewType(_) => unreachable!(),
        }
    }

    fn emit_repack_type(
        &self,
        hir: &HirProgram,
        ty: &Type,
        wires: &[Expression<'a>],
        hosts: &[HostVar],
        w_idx: &mut usize,
        h_idx: &mut usize,
    ) -> Expression<'a> {
        let take_wire = |w_idx: &mut usize| -> Expression<'a> {
            let e = wires
                .get(*w_idx)
                .map_or_else(|| self.expr_bigint(0), |e| e.clone_in(self.allocator()));
            *w_idx += 1;
            e
        };
        match hir.underlying_type(ty) {
            Type::Field | Type::Uint(_) | Type::CurveField(_) | Type::CurvePoint(_) => {
                take_wire(w_idx)
            }
            Type::Boolean => {
                let w = take_wire(w_idx);
                self.bin_expr(BinaryOperator::StrictInequality, w, self.expr_bigint(0))
            }
            Type::Enum(_) => {
                let w = take_wire(w_idx);
                let mut args = ArenaVec::with_capacity_in(1, self);
                args.push(Argument::from(w));
                self.expr_call(SPAN, self.expr_ident(SPAN, "Number"), args)
            }
            Type::Opaque(_) => {
                let _w = take_wire(w_idx);
                let hv = hosts.get(*h_idx);
                *h_idx += 1;
                hv.map_or_else(
                    || self.expr_ident(SPAN, "undefined"),
                    |h| self.expr_ident(SPAN, &host_name(*h)),
                )
            }
            Type::Bytes(0) => {
                let mut uargs = ArenaVec::with_capacity_in(1, self);
                uargs.push(Argument::from(self.expr_num(SPAN, 0.0)));
                Expression::new_new_expression(
                    SPAN,
                    self.expr_ident(SPAN, "Uint8Array"),
                    None,
                    uargs,
                    self,
                )
            }
            Type::Bytes(len) => {
                let n = *len;
                let rem = n % 31;
                let full = (n / 31) as usize;
                let mut chunks_hi_to_lo = Vec::new();
                if rem > 0 {
                    chunks_hi_to_lo.push((take_wire(w_idx), rem));
                }
                for _ in 0..full {
                    chunks_hi_to_lo.push((take_wire(w_idx), 31));
                }
                let mut uargs = ArenaVec::with_capacity_in(1, self);
                uargs.push(Argument::from(self.expr_num(SPAN, n as f64)));
                let buf = Expression::new_new_expression(
                    SPAN,
                    self.expr_ident(SPAN, "Uint8Array"),
                    None,
                    uargs,
                    self,
                );
                let mut stmts = ArenaVec::new_in(self);
                stmts.push(self.const_stmt("__out", buf));
                let mut off = 0u32;
                for (wexpr, chunk_len) in chunks_hi_to_lo.into_iter().rev() {
                    let mut bargs = ArenaVec::with_capacity_in(2, self);
                    bargs.push(Argument::from(wexpr));
                    bargs.push(Argument::from(self.expr_num(SPAN, chunk_len as f64)));
                    let le = self.expr_call(SPAN, self.rt_member("bigIntToLeBytes"), bargs);
                    let mut sargs = ArenaVec::with_capacity_in(2, self);
                    sargs.push(Argument::from(le));
                    sargs.push(Argument::from(self.expr_num(SPAN, off as f64)));
                    stmts.push(Statement::new_expression_statement(
                        SPAN,
                        self.expr_call(
                            SPAN,
                            self.expr_member(SPAN, self.expr_ident(SPAN, "__out"), "set"),
                            sargs,
                        ),
                        self,
                    ));
                    off += chunk_len;
                }
                stmts.push(Statement::new_return_statement(
                    SPAN,
                    Some(self.expr_ident(SPAN, "__out")),
                    self,
                ));
                let iife = Expression::new_arrow_function_expression(
                    SPAN,
                    false,
                    None,
                    FormalParameters::boxed(
                        SPAN,
                        FormalParameterKind::ArrowFormalParameters,
                        ArenaVec::new_in(self),
                        None,
                        self,
                    ),
                    None,
                    ArrowFunctionBody::FunctionBody(FunctionBody::boxed(
                        SPAN,
                        ArenaVec::new_in(self),
                        stmts,
                        self,
                    )),
                    self,
                );
                self.expr_call(
                    SPAN,
                    Expression::new_parenthesized_expression(SPAN, iife, self),
                    ArenaVec::new_in(self),
                )
            }
            Type::Contract(_) => {
                let hi = take_wire(w_idx);
                let lo = take_wire(w_idx);
                let mut uargs = ArenaVec::with_capacity_in(1, self);
                uargs.push(Argument::from(self.expr_num(SPAN, 32.0)));
                let mut stmts = ArenaVec::new_in(self);
                stmts.push(self.const_stmt(
                    "__c",
                    Expression::new_new_expression(
                        SPAN,
                        self.expr_ident(SPAN, "Uint8Array"),
                        None,
                        uargs,
                        self,
                    ),
                ));
                let mut b1 = ArenaVec::with_capacity_in(2, self);
                b1.push(Argument::from(lo));
                b1.push(Argument::from(self.expr_num(SPAN, 31.0)));
                let mut s1 = ArenaVec::with_capacity_in(2, self);
                s1.push(Argument::from(self.expr_call(
                    SPAN,
                    self.rt_member("bigIntToLeBytes"),
                    b1,
                )));
                s1.push(Argument::from(self.expr_num(SPAN, 0.0)));
                stmts.push(Statement::new_expression_statement(
                    SPAN,
                    self.expr_call(
                        SPAN,
                        self.expr_member(SPAN, self.expr_ident(SPAN, "__c"), "set"),
                        s1,
                    ),
                    self,
                ));
                let mut b2 = ArenaVec::with_capacity_in(2, self);
                b2.push(Argument::from(hi));
                b2.push(Argument::from(self.expr_num(SPAN, 1.0)));
                let mut s2 = ArenaVec::with_capacity_in(2, self);
                s2.push(Argument::from(self.expr_call(
                    SPAN,
                    self.rt_member("bigIntToLeBytes"),
                    b2,
                )));
                s2.push(Argument::from(self.expr_num(SPAN, 31.0)));
                stmts.push(Statement::new_expression_statement(
                    SPAN,
                    self.expr_call(
                        SPAN,
                        self.expr_member(SPAN, self.expr_ident(SPAN, "__c"), "set"),
                        s2,
                    ),
                    self,
                ));
                let mut props = ArenaVec::with_capacity_in(1, self);
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("bytes"),
                        self,
                    )),
                    self.expr_ident(SPAN, "__c"),
                    false,
                    false,
                    false,
                    self,
                ));
                stmts.push(Statement::new_return_statement(
                    SPAN,
                    Some(Expression::new_object_expression(SPAN, props, self)),
                    self,
                ));
                let iife = Expression::new_arrow_function_expression(
                    SPAN,
                    false,
                    None,
                    FormalParameters::boxed(
                        SPAN,
                        FormalParameterKind::ArrowFormalParameters,
                        ArenaVec::new_in(self),
                        None,
                        self,
                    ),
                    None,
                    ArrowFunctionBody::FunctionBody(FunctionBody::boxed(
                        SPAN,
                        ArenaVec::new_in(self),
                        stmts,
                        self,
                    )),
                    self,
                );
                self.expr_call(
                    SPAN,
                    Expression::new_parenthesized_expression(SPAN, iife, self),
                    ArenaVec::new_in(self),
                )
            }
            Type::Vector(len, elem) => {
                let mut elems = ArenaVec::with_capacity_in(*len as usize, self);
                for _ in 0..(*len as usize) {
                    elems.push(ArrayExpressionElement::from(
                        self.emit_repack_type(hir, elem, wires, hosts, w_idx, h_idx),
                    ));
                }
                Expression::new_array_expression(SPAN, elems, self)
            }
            Type::Tuple(elems) => {
                let mut ts_elems = ArenaVec::with_capacity_in(elems.len(), self);
                for elem in elems {
                    ts_elems.push(ArrayExpressionElement::from(
                        self.emit_repack_type(hir, elem, wires, hosts, w_idx, h_idx),
                    ));
                }
                Expression::new_array_expression(SPAN, ts_elems, self)
            }
            Type::Struct(_)
            | Type::Maybe(_)
            | Type::Either(_, _)
            | Type::MerkleTreeDigest
            | Type::MerkleTreePathEntry
            | Type::MerkleTreePath(_, _) => {
                let fields = hir.struct_fields_of(ty).unwrap_or_default();
                let mut props = ArenaVec::with_capacity_in(fields.len(), self);
                for (fname, fty) in fields {
                    let fval = self.emit_repack_type(hir, &fty, wires, hosts, w_idx, h_idx);
                    props.push(ObjectPropertyKind::new_object_property(
                        SPAN,
                        PropertyKind::Init,
                        PropertyKey::StaticIdentifier(IdentifierName::boxed(
                            SPAN,
                            self.ident(&fname),
                            self,
                        )),
                        fval,
                        false,
                        false,
                        false,
                        self,
                    ));
                }
                Expression::new_object_expression(SPAN, props, self)
            }
            Type::NewType(_) => unreachable!(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_mir_witness(
        &self,
        hir: &HirProgram,
        guard: &CircuitVal,
        target: &WitnessTarget,
        args: &[TypedVal],
        ret_type: &Type,
        outs: &[compact_circuit::WitnessOut],
        host_outs: &[HostVar],
        mode: MirEmitMode,
        seq: usize,
        declared_w: &mut HashSet<u32>,
        declared_h: &mut HashSet<u32>,
        tmp_seq: &mut usize,
        stmts: &mut ArenaVec<'a, Statement<'a>>,
    ) {
        for o in outs {
            if declared_w.insert(o.var.id) {
                stmts.push(self.let_stmt(&wire_name(o.var), Some(self.expr_bigint(0))));
            }
        }
        for ho in host_outs {
            if declared_h.insert(ho.id) {
                stmts.push(self.let_stmt(&host_name(*ho), None));
            }
        }

        let mut js_args = Vec::with_capacity(args.len());
        for a in args {
            let wires: Vec<Expression<'a>> = a.wires.iter().map(|w| self.mir_val(w)).collect();
            let mut wi = 0usize;
            let mut hi = 0usize;
            js_args.push(self.emit_repack_type(hir, &a.ty, &wires, &a.host_vars, &mut wi, &mut hi));
        }

        let call_expr = match target {
            WitnessTarget::User(wid) => {
                let wdecl = hir.witness(*wid);
                let wfn = self.expr_member(
                    SPAN,
                    self.expr_member(
                        SPAN,
                        Expression::new_this_expression(SPAN, self),
                        "witnesses",
                    ),
                    &wdecl.name,
                );
                let mut call_args = ArenaVec::with_capacity_in(js_args.len() + 2, self);
                call_args.push(Argument::from(wfn));
                call_args.push(Argument::from(self.expr_ident(SPAN, "context")));
                for a in js_args {
                    call_args.push(Argument::from(a));
                }
                self.expr_call(SPAN, self.rt_member("callWitness"), call_args)
            }
            WitnessTarget::Native(kind) => {
                let mut call_args = ArenaVec::with_capacity_in(1 + js_args.len(), self);
                call_args.push(Argument::from(self.expr_ident(SPAN, "context")));
                for a in js_args {
                    call_args.push(Argument::from(a));
                }
                self.expr_call(SPAN, self.rt_member(kind.runtime_name()), call_args)
            }
            WitnessTarget::ContractCall { method, .. } => {
                let mut call_args = ArenaVec::with_capacity_in(2 + js_args.len(), self);
                call_args.push(Argument::from(self.expr_ident(SPAN, "context")));
                call_args.push(Argument::from(self.expr_str(SPAN, method)));
                for a in js_args {
                    call_args.push(Argument::from(a));
                }
                self.expr_call(SPAN, self.rt_member("callContract"), call_args)
            }
        };

        let mut then_stmts = ArenaVec::new_in(self);
        let res_var = format!("__wres_{seq}");
        let is_contract_call = matches!(target, WitnessTarget::ContractCall { .. });
        // `callContract` resolves to `{ result, ccRand }`.
        let call_expr = if is_contract_call {
            Expression::new_await_expression(SPAN, call_expr, self)
        } else {
            call_expr
        };
        then_stmts.push(self.const_stmt(&res_var, call_expr));
        // A guarded `private_input` reads nothing when its guard is false, so record in-branch.
        // Contract-call results are recorded by the cross-contract runtime.
        if mode == MirEmitMode::Impure && !outs.is_empty() && !is_contract_call {
            then_stmts.push(self.emit_record_proof_data(
                "recordPrivateOutput",
                ret_type,
                self.expr_ident(SPAN, &res_var),
            ));
        }
        let out_vars: Vec<CircuitVar> = outs.iter().map(|o| o.var).collect();
        // Unpack into fresh temp names then assign mutable output wires.
        let mut inner_w_set: HashSet<u32> = HashSet::new();
        let mut inner_h_set: HashSet<u32> = HashSet::new();
        let mut w_cursor = 0usize;
        let mut h_cursor = 0usize;
        let mut unpack_stmts = ArenaVec::new_in(self);
        let temp_wires: Vec<CircuitVar> = (0..out_vars.len())
            .map(|k| CircuitVar {
                id: (seq as u32) * 10_000 + 1_000_000 + k as u32,
            })
            .collect();
        let temp_hosts: Vec<HostVar> = (0..host_outs.len())
            .map(|k| HostVar {
                id: (seq as u32) * 10_000 + 1_000_000 + k as u32,
            })
            .collect();
        self.emit_unpack_type(
            hir,
            ret_type,
            if is_contract_call {
                self.expr_member(SPAN, self.expr_ident(SPAN, &res_var), "result")
            } else {
                self.expr_ident(SPAN, &res_var)
            },
            &temp_wires,
            &temp_hosts,
            &mut w_cursor,
            &mut h_cursor,
            &mut inner_w_set,
            &mut inner_h_set,
            tmp_seq,
            &mut unpack_stmts,
        );
        then_stmts.extend(unpack_stmts);
        for (&tw, &dst) in temp_wires.iter().zip(out_vars.iter()) {
            if inner_w_set.contains(&tw.id) {
                then_stmts.push(
                    self.assign_ident(&wire_name(dst), self.expr_ident(SPAN, &wire_name(tw))),
                );
            }
        }
        // The last output wire is `cc_rand`.
        if is_contract_call && let Some(rand_out) = outs.last() {
            then_stmts.push(self.assign_ident(
                &wire_name(rand_out.var),
                self.expr_member(SPAN, self.expr_ident(SPAN, &res_var), "ccRand"),
            ));
        }
        for (&th, &dst) in temp_hosts.iter().zip(host_outs.iter()) {
            if inner_h_set.contains(&th.id) {
                then_stmts.push(
                    self.assign_ident(&host_name(dst), self.expr_ident(SPAN, &host_name(th))),
                );
            }
        }

        if guard.is_const_true() {
            stmts.extend(then_stmts);
        } else if !guard.is_const_false() {
            let cond = self.bin_expr(
                BinaryOperator::StrictInequality,
                self.mir_val(guard),
                self.expr_bigint(0),
            );
            stmts.push(Statement::new_if_statement(
                SPAN,
                cond,
                Statement::new_block_statement(SPAN, then_stmts, self),
                None,
                self,
            ));
        }
    }

    fn emit_mir_ledger(
        &self,
        guard: &CircuitVal,
        reads: &[compact_circuit::LedgerRead],
        ops: &[ImpactVmOp],
        seq: usize,
        declared_w: &mut HashSet<u32>,
        stmts: &mut ArenaVec<'a, Statement<'a>>,
    ) {
        for r in reads {
            if declared_w.insert(r.var.id) {
                stmts.push(self.let_stmt(&wire_name(r.var), Some(self.expr_bigint(0))));
            }
            for &ev in &r.encoded_vars {
                if declared_w.insert(ev.id) {
                    stmts.push(self.let_stmt(&wire_name(ev), Some(self.expr_bigint(0))));
                }
            }
        }
        if guard.is_const_false() {
            return;
        }

        let mut js_ops = ArenaVec::with_capacity_in(ops.len(), self);
        let mut popeq_alignments: Vec<&[AlignmentAtom]> = Vec::new();
        for op in ops {
            if let ImpactVmOp::Popeq { alignment, .. } = op {
                popeq_alignments.push(alignment.as_slice());
            }
            js_ops.push(ArrayExpressionElement::from(self.emit_vm_op_json(op)));
        }

        let mut call_args = ArenaVec::with_capacity_in(2, self);
        call_args.push(Argument::from(self.expr_ident(SPAN, "context")));
        call_args.push(Argument::from(Expression::new_array_expression(
            SPAN, js_ops, self,
        )));
        let call = self.expr_call(SPAN, self.rt_member("queryLedger"), call_args);

        let mut then_stmts = ArenaVec::new_in(self);
        let reads_var = format!("__lreads_{seq}");
        then_stmts.push(self.const_stmt(&reads_var, call));

        // Decode each gathered `AlignedValue` read from `reads_var` into `reads` variables.
        let mut r_cursor = 0usize;
        for (p_idx, al) in popeq_alignments.iter().enumerate() {
            let av_expr = Expression::ComputedMemberExpression(ComputedMemberExpression::boxed(
                SPAN,
                self.expr_ident(SPAN, &reads_var),
                self.expr_num(SPAN, p_idx as f64),
                false,
                self,
            ));
            let vals_expr = self.expr_member(SPAN, av_expr, "value");
            let mut atom_idx = 0usize;
            // Decode each atom in `al` into native field element(s), assigning to `reads` vars left-to-right.
            let mut native_exprs: Vec<Expression<'a>> = Vec::new();
            for atom in *al {
                let raw_atom =
                    Expression::ComputedMemberExpression(ComputedMemberExpression::boxed(
                        SPAN,
                        vals_expr.clone_in(self.allocator()),
                        self.expr_num(SPAN, atom_idx as f64),
                        false,
                        self,
                    ));
                atom_idx += 1;
                let mut u8_args = ArenaVec::with_capacity_in(1, self);
                u8_args.push(Argument::from(raw_atom));
                let atom_u8 = Expression::new_new_expression(
                    SPAN,
                    self.expr_ident(SPAN, "Uint8Array"),
                    None,
                    u8_args,
                    self,
                );
                match atom {
                    AlignmentAtom::Field => {
                        let mut largs = ArenaVec::with_capacity_in(1, self);
                        largs.push(Argument::from(atom_u8));
                        native_exprs.push(self.expr_call(
                            SPAN,
                            self.rt_member("leBytesToBigInt"),
                            largs,
                        ));
                    }
                    AlignmentAtom::Bytes(0) => {}
                    AlignmentAtom::Bytes(n) => {
                        let n = *n as usize;
                        let rem = n % 31;
                        let full = n / 31;
                        let bvar = format!("__la_{seq}_{p_idx}_{atom_idx}");
                        then_stmts.push(self.const_stmt(&bvar, atom_u8));
                        if rem > 0 {
                            let mut sargs = ArenaVec::with_capacity_in(2, self);
                            sargs.push(Argument::from(self.expr_num(SPAN, (full * 31) as f64)));
                            sargs.push(Argument::from(
                                self.expr_num(SPAN, (full * 31 + rem) as f64),
                            ));
                            let sub = self.expr_call(
                                SPAN,
                                self.expr_member(SPAN, self.expr_ident(SPAN, &bvar), "subarray"),
                                sargs,
                            );
                            let mut largs = ArenaVec::with_capacity_in(1, self);
                            largs.push(Argument::from(sub));
                            native_exprs.push(self.expr_call(
                                SPAN,
                                self.rt_member("leBytesToBigInt"),
                                largs,
                            ));
                        }
                        for c in (0..full).rev() {
                            let mut sargs = ArenaVec::with_capacity_in(2, self);
                            sargs.push(Argument::from(self.expr_num(SPAN, (c * 31) as f64)));
                            sargs.push(Argument::from(self.expr_num(SPAN, ((c + 1) * 31) as f64)));
                            let sub = self.expr_call(
                                SPAN,
                                self.expr_member(SPAN, self.expr_ident(SPAN, &bvar), "subarray"),
                                sargs,
                            );
                            let mut largs = ArenaVec::with_capacity_in(1, self);
                            largs.push(Argument::from(sub));
                            native_exprs.push(self.expr_call(
                                SPAN,
                                self.rt_member("leBytesToBigInt"),
                                largs,
                            ));
                        }
                    }
                    AlignmentAtom::Compress => {}
                }
            }

            let mut n_cursor = 0usize;
            while r_cursor < reads.len() && n_cursor < native_exprs.len() {
                let r = &reads[r_cursor];
                r_cursor += 1;
                if r.encoded_vars.is_empty() {
                    let e = native_exprs[n_cursor].clone_in(self.allocator());
                    n_cursor += 1;
                    then_stmts.push(self.assign_ident(&wire_name(r.var), e));
                } else {
                    for &ev in &r.encoded_vars {
                        if let Some(e) = native_exprs.get(n_cursor) {
                            then_stmts.push(
                                self.assign_ident(&wire_name(ev), e.clone_in(self.allocator())),
                            );
                        }
                        n_cursor += 1;
                    }
                    if let Some(codec) = native_encoding_codec(r.val_t) {
                        let mut natives = ArenaVec::with_capacity_in(r.encoded_vars.len(), self);
                        for &ev in &r.encoded_vars {
                            natives.push(ArrayExpressionElement::from(
                                self.expr_ident(SPAN, &wire_name(ev)),
                            ));
                        }
                        let mut args = ArenaVec::with_capacity_in(1, self);
                        args.push(Argument::from(Expression::new_array_expression(
                            SPAN, natives, self,
                        )));
                        then_stmts.push(self.assign_ident(
                            &wire_name(r.var),
                            self.expr_call(
                                SPAN,
                                self.expr_member(SPAN, self.rt_member(codec), "fromNatives"),
                                args,
                            ),
                        ));
                    } else if let Some(first_ev) = r.encoded_vars.first() {
                        then_stmts.push(self.assign_ident(
                            &wire_name(r.var),
                            self.expr_ident(SPAN, &wire_name(*first_ev)),
                        ));
                    }
                }
            }
        }

        if guard.is_const_true() {
            stmts.extend(then_stmts);
        } else {
            let cond = self.bin_expr(
                BinaryOperator::StrictInequality,
                self.mir_val(guard),
                self.expr_bigint(0),
            );
            stmts.push(Statement::new_if_statement(
                SPAN,
                cond,
                Statement::new_block_statement(SPAN, then_stmts, self),
                None,
                self,
            ));
        }
    }

    fn emit_vm_op_json(&self, op: &ImpactVmOp) -> Expression<'a> {
        match op {
            ImpactVmOp::Lt => self.expr_str(SPAN, "lt"),
            ImpactVmOp::Eq => self.expr_str(SPAN, "eq"),
            ImpactVmOp::Type => self.expr_str(SPAN, "type"),
            ImpactVmOp::Size => self.expr_str(SPAN, "size"),
            ImpactVmOp::Neg => self.expr_str(SPAN, "neg"),
            ImpactVmOp::Log => self.expr_str(SPAN, "log"),
            ImpactVmOp::Root => self.expr_str(SPAN, "root"),
            ImpactVmOp::Pop => self.expr_str(SPAN, "pop"),
            ImpactVmOp::Add => self.expr_str(SPAN, "add"),
            ImpactVmOp::Member => self.expr_str(SPAN, "member"),
            ImpactVmOp::Ckpt => self.expr_str(SPAN, "ckpt"),
            ImpactVmOp::Dup { n } => {
                self.make_vm_op("dup", vec![("n", self.expr_num(SPAN, *n as f64))])
            }
            ImpactVmOp::Swap { n } => {
                self.make_vm_op("swap", vec![("n", self.expr_num(SPAN, *n as f64))])
            }
            ImpactVmOp::Rem { cached } => {
                self.make_vm_op("rem", vec![("cached", self.expr_bool(SPAN, *cached))])
            }
            ImpactVmOp::Concat { cached, n } => self.make_vm_op(
                "concat",
                vec![
                    ("cached", self.expr_bool(SPAN, *cached)),
                    ("n", self.expr_num(SPAN, *n as f64)),
                ],
            ),
            ImpactVmOp::Branch { skip } => {
                self.make_vm_op("branch", vec![("skip", self.expr_num(SPAN, *skip as f64))])
            }
            ImpactVmOp::Jmp { skip } => {
                self.make_vm_op("jmp", vec![("skip", self.expr_num(SPAN, *skip as f64))])
            }
            ImpactVmOp::Addi { immediate } => self.make_vm_op(
                "addi",
                vec![("immediate", self.mir_val_as_number(immediate))],
            ),
            ImpactVmOp::Subi { immediate } => self.make_vm_op(
                "subi",
                vec![("immediate", self.mir_val_as_number(immediate))],
            ),
            ImpactVmOp::Popeq { cached, .. } => {
                let null_expr = Expression::new_null_literal(SPAN, self);
                self.make_vm_op(
                    "popeq",
                    vec![
                        ("cached", self.expr_bool(SPAN, *cached)),
                        ("result", null_expr),
                    ],
                )
            }
            ImpactVmOp::Idx {
                cached,
                push_path,
                path,
            } => {
                let mut segs = ArenaVec::with_capacity_in(path.len(), self);
                for seg in path {
                    let s_expr = match seg {
                        PathSegment::Static(n) => self.expr_num(SPAN, *n as f64),
                        PathSegment::Stack => {
                            let mut props = ArenaVec::with_capacity_in(1, self);
                            props.push(ObjectPropertyKind::new_object_property(
                                SPAN,
                                PropertyKind::Init,
                                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                    SPAN,
                                    self.ident("tag"),
                                    self,
                                )),
                                self.expr_str(SPAN, "stack"),
                                false,
                                false,
                                false,
                                self,
                            ));
                            Expression::new_object_expression(SPAN, props, self)
                        }
                        PathSegment::Dynamic { alignment, values } => {
                            let av = self.emit_aligned_value_json_from_mir(alignment, values);
                            let mut props = ArenaVec::with_capacity_in(2, self);
                            props.push(ObjectPropertyKind::new_object_property(
                                SPAN,
                                PropertyKind::Init,
                                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                    SPAN,
                                    self.ident("tag"),
                                    self,
                                )),
                                self.expr_str(SPAN, "value"),
                                false,
                                false,
                                false,
                                self,
                            ));
                            props.push(ObjectPropertyKind::new_object_property(
                                SPAN,
                                PropertyKind::Init,
                                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                    SPAN,
                                    self.ident("value"),
                                    self,
                                )),
                                av,
                                false,
                                false,
                                false,
                                self,
                            ));
                            Expression::new_object_expression(SPAN, props, self)
                        }
                    };
                    segs.push(ArrayExpressionElement::from(s_expr));
                }
                self.make_vm_op(
                    "idx",
                    vec![
                        ("cached", self.expr_bool(SPAN, *cached)),
                        ("pushPath", self.expr_bool(SPAN, *push_path)),
                        ("path", Expression::new_array_expression(SPAN, segs, self)),
                    ],
                )
            }
            ImpactVmOp::Push { storage, value } => {
                let sv_expr = self.emit_state_value_json(value);
                self.make_vm_op(
                    "push",
                    vec![
                        ("storage", self.expr_bool(SPAN, *storage)),
                        ("value", sv_expr),
                    ],
                )
            }
            ImpactVmOp::Ins { cached, n } => self.make_vm_op(
                "ins",
                vec![
                    ("cached", self.expr_bool(SPAN, *cached)),
                    ("n", self.expr_num(SPAN, *n as f64)),
                ],
            ),
        }
    }

    fn mir_val_as_number(&self, val: &CircuitVal) -> Expression<'a> {
        let mut args = ArenaVec::with_capacity_in(1, self);
        args.push(Argument::from(self.mir_val(val)));
        self.expr_call(SPAN, self.expr_ident(SPAN, "Number"), args)
    }

    pub(crate) fn emit_state_value_json(&self, sv: &ImpactStateValue) -> Expression<'a> {
        match sv {
            ImpactStateValue::Null => {
                let mut props = ArenaVec::with_capacity_in(1, self);
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "null"),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, props, self)
            }
            ImpactStateValue::Cell { alignment, values } => {
                let mut props = ArenaVec::with_capacity_in(2, self);
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "cell"),
                    false,
                    false,
                    false,
                    self,
                ));
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("content"),
                        self,
                    )),
                    self.emit_aligned_value_json_from_mir(alignment, values),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, props, self)
            }
            ImpactStateValue::EmptyMap => {
                let mut props = ArenaVec::with_capacity_in(2, self);
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "map"),
                    false,
                    false,
                    false,
                    self,
                ));
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("content"),
                        self,
                    )),
                    Expression::new_object_expression(SPAN, ArenaVec::new_in(self), self),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, props, self)
            }
            ImpactStateValue::Array(elems) => {
                let mut arr = ArenaVec::with_capacity_in(elems.len(), self);
                for el in elems {
                    arr.push(ArrayExpressionElement::from(self.emit_state_value_json(el)));
                }
                let mut props = ArenaVec::with_capacity_in(2, self);
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "array"),
                    false,
                    false,
                    false,
                    self,
                ));
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("content"),
                        self,
                    )),
                    Expression::new_array_expression(SPAN, arr, self),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, props, self)
            }
            ImpactStateValue::MerkleTree { depth } => {
                let mut content = ArenaVec::with_capacity_in(2, self);
                content.push(ArrayExpressionElement::from(
                    self.expr_num(SPAN, *depth as f64),
                ));
                content.push(ArrayExpressionElement::from(
                    Expression::new_object_expression(SPAN, ArenaVec::new_in(self), self),
                ));
                let mut props = ArenaVec::with_capacity_in(2, self);
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "boundedMerkleTree"),
                    false,
                    false,
                    false,
                    self,
                ));
                props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("content"),
                        self,
                    )),
                    Expression::new_array_expression(SPAN, content, self),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, props, self)
            }
        }
    }

    /// Encode raw `Uint8Array` atoms for `__compactRuntime.persistentHash` / `keccak256` / `sha512`.
    fn emit_atom_bytes_array(
        &self,
        alignment: &[AlignmentAtom],
        values: &[CircuitVal],
    ) -> Expression<'a> {
        let mut cursor = 0usize;
        let mut elems = ArenaVec::with_capacity_in(alignment.len(), self);
        for atom in alignment {
            let atom_u8 = self.emit_atom_bytes(atom, values, &mut cursor);
            elems.push(ArrayExpressionElement::from(atom_u8));
        }
        Expression::new_array_expression(SPAN, elems, self)
    }

    /// Encode `AlignedValue` with normalized `number[]` JSON arrays for `queryGatherJson` JSON serialization.
    fn emit_aligned_value_json_from_mir(
        &self,
        alignment: &[AlignmentAtom],
        values: &[CircuitVal],
    ) -> Expression<'a> {
        let mut cursor = 0usize;
        let mut val_elems = ArenaVec::with_capacity_in(alignment.len(), self);
        let mut align_elems = ArenaVec::with_capacity_in(alignment.len(), self);
        for atom in alignment {
            align_elems.push(ArrayExpressionElement::from(
                self.emit_alignment_segment(atom),
            ));
            let atom_u8 = self.emit_atom_bytes(atom, values, &mut cursor);
            let mut norm_args = ArenaVec::with_capacity_in(1, self);
            norm_args.push(Argument::from(atom_u8));
            let num_arr = self.expr_call(SPAN, self.rt_member("alignedAtom"), norm_args);
            val_elems.push(ArrayExpressionElement::from(num_arr));
        }
        let mut props = ArenaVec::with_capacity_in(2, self);
        props.push(ObjectPropertyKind::new_object_property(
            SPAN,
            PropertyKind::Init,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("value"), self)),
            Expression::new_array_expression(SPAN, val_elems, self),
            false,
            false,
            false,
            self,
        ));
        props.push(ObjectPropertyKind::new_object_property(
            SPAN,
            PropertyKind::Init,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                SPAN,
                self.ident("alignment"),
                self,
            )),
            Expression::new_array_expression(SPAN, align_elems, self),
            false,
            false,
            false,
            self,
        ));
        Expression::new_object_expression(SPAN, props, self)
    }

    fn emit_alignment_segment(&self, atom: &AlignmentAtom) -> Expression<'a> {
        let atom_obj = match atom {
            AlignmentAtom::Field => {
                let mut p = ArenaVec::with_capacity_in(1, self);
                p.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "field"),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, p, self)
            }
            AlignmentAtom::Compress => {
                let mut p = ArenaVec::with_capacity_in(1, self);
                p.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "compress"),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, p, self)
            }
            AlignmentAtom::Bytes(len) => {
                let mut p = ArenaVec::with_capacity_in(2, self);
                p.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("tag"),
                        self,
                    )),
                    self.expr_str(SPAN, "bytes"),
                    false,
                    false,
                    false,
                    self,
                ));
                p.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("length"),
                        self,
                    )),
                    self.expr_num(SPAN, *len as f64),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(SPAN, p, self)
            }
        };
        let mut outer = ArenaVec::with_capacity_in(2, self);
        outer.push(ObjectPropertyKind::new_object_property(
            SPAN,
            PropertyKind::Init,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("tag"), self)),
            self.expr_str(SPAN, "atom"),
            false,
            false,
            false,
            self,
        ));
        outer.push(ObjectPropertyKind::new_object_property(
            SPAN,
            PropertyKind::Init,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("value"), self)),
            atom_obj,
            false,
            false,
            false,
            self,
        ));
        Expression::new_object_expression(SPAN, outer, self)
    }

    fn emit_atom_bytes(
        &self,
        atom: &AlignmentAtom,
        values: &[CircuitVal],
        cursor: &mut usize,
    ) -> Expression<'a> {
        match atom {
            AlignmentAtom::Field | AlignmentAtom::Compress => {
                let v = values
                    .get(*cursor)
                    .map_or_else(|| self.expr_bigint(0), |cv| self.mir_val(cv));
                *cursor += 1;
                let mut bargs = ArenaVec::with_capacity_in(2, self);
                bargs.push(Argument::from(v));
                bargs.push(Argument::from(self.expr_num(SPAN, 32.0)));
                self.expr_call(SPAN, self.rt_member("bigIntToLeBytes"), bargs)
            }
            AlignmentAtom::Bytes(0) => {
                let mut uargs = ArenaVec::with_capacity_in(1, self);
                uargs.push(Argument::from(self.expr_num(SPAN, 0.0)));
                Expression::new_new_expression(
                    SPAN,
                    self.expr_ident(SPAN, "Uint8Array"),
                    None,
                    uargs,
                    self,
                )
            }
            AlignmentAtom::Bytes(n) => {
                let n = *n;
                let rem = n % 31;
                let full = (n / 31) as usize;
                let stray_expr = if rem > 0 {
                    let v = values
                        .get(*cursor)
                        .map_or_else(|| self.expr_bigint(0), |cv| self.mir_val(cv));
                    *cursor += 1;
                    Some((v, rem))
                } else {
                    None
                };
                let mut full_exprs = Vec::with_capacity(full);
                for _ in 0..full {
                    let v = values
                        .get(*cursor)
                        .map_or_else(|| self.expr_bigint(0), |cv| self.mir_val(cv));
                    *cursor += 1;
                    full_exprs.push(v);
                }
                let mut uargs = ArenaVec::with_capacity_in(1, self);
                uargs.push(Argument::from(self.expr_num(SPAN, n as f64)));
                let mut stmts = ArenaVec::new_in(self);
                stmts.push(self.const_stmt(
                    "__ab",
                    Expression::new_new_expression(
                        SPAN,
                        self.expr_ident(SPAN, "Uint8Array"),
                        None,
                        uargs,
                        self,
                    ),
                ));
                let mut off = 0u32;
                for fv in full_exprs.into_iter().rev() {
                    let mut bargs = ArenaVec::with_capacity_in(2, self);
                    bargs.push(Argument::from(fv));
                    bargs.push(Argument::from(self.expr_num(SPAN, 31.0)));
                    let mut sargs = ArenaVec::with_capacity_in(2, self);
                    sargs.push(Argument::from(self.expr_call(
                        SPAN,
                        self.rt_member("bigIntToLeBytes"),
                        bargs,
                    )));
                    sargs.push(Argument::from(self.expr_num(SPAN, off as f64)));
                    stmts.push(Statement::new_expression_statement(
                        SPAN,
                        self.expr_call(
                            SPAN,
                            self.expr_member(SPAN, self.expr_ident(SPAN, "__ab"), "set"),
                            sargs,
                        ),
                        self,
                    ));
                    off += 31;
                }
                if let Some((sv, slen)) = stray_expr {
                    let mut bargs = ArenaVec::with_capacity_in(2, self);
                    bargs.push(Argument::from(sv));
                    bargs.push(Argument::from(self.expr_num(SPAN, slen as f64)));
                    let mut sargs = ArenaVec::with_capacity_in(2, self);
                    sargs.push(Argument::from(self.expr_call(
                        SPAN,
                        self.rt_member("bigIntToLeBytes"),
                        bargs,
                    )));
                    sargs.push(Argument::from(self.expr_num(SPAN, off as f64)));
                    stmts.push(Statement::new_expression_statement(
                        SPAN,
                        self.expr_call(
                            SPAN,
                            self.expr_member(SPAN, self.expr_ident(SPAN, "__ab"), "set"),
                            sargs,
                        ),
                        self,
                    ));
                }
                stmts.push(Statement::new_return_statement(
                    SPAN,
                    Some(self.expr_ident(SPAN, "__ab")),
                    self,
                ));
                let iife = Expression::new_arrow_function_expression(
                    SPAN,
                    false,
                    None,
                    FormalParameters::boxed(
                        SPAN,
                        FormalParameterKind::ArrowFormalParameters,
                        ArenaVec::new_in(self),
                        None,
                        self,
                    ),
                    None,
                    ArrowFunctionBody::FunctionBody(FunctionBody::boxed(
                        SPAN,
                        ArenaVec::new_in(self),
                        stmts,
                        self,
                    )),
                    self,
                );
                self.expr_call(
                    SPAN,
                    Expression::new_parenthesized_expression(SPAN, iife, self),
                    ArenaVec::new_in(self),
                )
            }
        }
    }
}
