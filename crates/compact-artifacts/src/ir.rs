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

//! Lowering from checked HIR + `compact-circuit` MIR into a self-contained [`ContractBundle`].

use compact_circuit::{
    AlignmentAtom as MirAlignmentAtom, CircuitInstr, CircuitParam, CircuitProgram, CircuitVal,
    CircuitVar, HostVar, ImpactStateValue as MirImpactStateValue, ImpactVmOp as MirImpactVmOp,
    LedgerRead as MirLedgerRead, PathSegment as MirPathSegment, ProofCircuit,
    TypedVal as MirTypedVal, WireConstraint as MirWireConstraint, WireType as MirWireType,
    WitnessOut as MirWitnessOut, WitnessTarget as MirWitnessTarget,
};
use compact_hir::{
    CurveFieldKind as HirCurveFieldKind, CurveKind as HirCurveKind, LedgerAdt, NativeWitnessKind,
    Program, Type,
};
use compact_ir::{
    AlignmentAtom, CircuitDef, CircuitKind, ContractBundle, CurveFieldKind, CurveKind, HostVarId,
    IR_FORMAT_VERSION, ImpactStateValue, ImpactVmOp, Instr, LedgerAdtDef, LedgerFieldDef,
    LedgerRead, NativeWitness, ParamDef, PathSegment, StructFieldDef, TypeDef, TypedVal, Val,
    VarId, WireConstraint, WireType, WitnessDef, WitnessOut, WitnessParamDef, WitnessTarget,
};

/// Build a self-contained [`ContractBundle`] from the checked HIR program and lowered MIR.
pub fn build_contract_bundle(program: &Program, circuits: &CircuitProgram) -> ContractBundle {
    let ledger = program
        .ledger_fields
        .iter()
        .filter(|f| !matches!(f.adt, LedgerAdt::Kernel) && !f.path.is_empty())
        .map(|f| LedgerFieldDef {
            name: f.name.clone(),
            path: f.path.clone(),
            exported: f.exported,
            adt: lower_ledger_adt(program, &f.adt),
        })
        .collect();

    let witnesses = program
        .witnesses
        .iter()
        .map(|w| WitnessDef {
            name: w.name.clone(),
            params: w
                .params
                .iter()
                .map(|p| WitnessParamDef {
                    name: p.name.clone(),
                    ty: lower_type(program, &p.ty),
                })
                .collect(),
            ret_type: lower_type(program, &w.ret_type),
        })
        .collect();

    let constructor = circuits
        .constructor
        .as_ref()
        .map(|ctor| lower_circuit(program, ctor, CircuitKind::Constructor));

    let mut lowered_circuits = Vec::with_capacity(
        circuits.circuits.len()
            + circuits.extra_impure_circuits.len()
            + circuits.pure_circuits.len(),
    );
    for c in &circuits.circuits {
        lowered_circuits.push(lower_circuit(program, c, CircuitKind::Proof));
    }
    for c in &circuits.extra_impure_circuits {
        lowered_circuits.push(lower_circuit(program, c, CircuitKind::Impure));
    }
    for c in &circuits.pure_circuits {
        lowered_circuits.push(lower_circuit(program, c, CircuitKind::Pure));
    }

    ContractBundle {
        format_version: IR_FORMAT_VERSION,
        ledger,
        witnesses,
        constructor,
        circuits: lowered_circuits,
    }
}

/// Render `contract/contract.ir.json` as deterministic pretty-printed JSON.
pub fn render_contract_ir(program: &Program, circuits: &CircuitProgram) -> String {
    build_contract_bundle(program, circuits)
        .to_json_pretty()
        .expect("ContractBundle serialization is infallible")
}

fn lower_curve(c: HirCurveKind) -> CurveKind {
    match c {
        HirCurveKind::Jubjub => CurveKind::Jubjub,
        HirCurveKind::Secp256k1 => CurveKind::Secp256k1,
        HirCurveKind::Secp256r1 => CurveKind::Secp256r1,
        HirCurveKind::Curve25519 => CurveKind::Curve25519,
    }
}

fn lower_curve_field(f: HirCurveFieldKind) -> CurveFieldKind {
    match f {
        HirCurveFieldKind::JubjubScalar => CurveFieldKind::JubjubScalar,
        HirCurveFieldKind::Secp256k1Base => CurveFieldKind::Secp256k1Base,
        HirCurveFieldKind::Secp256k1Scalar => CurveFieldKind::Secp256k1Scalar,
        HirCurveFieldKind::Secp256r1Base => CurveFieldKind::Secp256r1Base,
        HirCurveFieldKind::Secp256r1Scalar => CurveFieldKind::Secp256r1Scalar,
        HirCurveFieldKind::Curve25519Base => CurveFieldKind::Curve25519Base,
        HirCurveFieldKind::Curve25519Scalar => CurveFieldKind::Curve25519Scalar,
    }
}

fn lower_wire_type(wt: MirWireType) -> WireType {
    match wt {
        MirWireType::Native => WireType::Native,
        MirWireType::JubjubPoint => WireType::JubjubPoint,
        MirWireType::JubjubScalar => WireType::JubjubScalar,
        MirWireType::Secp256k1Point => WireType::Secp256k1Point,
        MirWireType::Secp256k1Base => WireType::Secp256k1Base,
        MirWireType::Secp256k1Scalar => WireType::Secp256k1Scalar,
        MirWireType::Secp256r1Point => WireType::Secp256r1Point,
        MirWireType::Secp256r1Base => WireType::Secp256r1Base,
        MirWireType::Secp256r1Scalar => WireType::Secp256r1Scalar,
        MirWireType::Curve25519Point => WireType::Curve25519Point,
        MirWireType::Curve25519Base => WireType::Curve25519Base,
        MirWireType::Curve25519Scalar => WireType::Curve25519Scalar,
    }
}

fn lower_alignment_atom(atom: MirAlignmentAtom) -> AlignmentAtom {
    match atom {
        MirAlignmentAtom::Bytes(len) => AlignmentAtom::Bytes { len },
        MirAlignmentAtom::Field => AlignmentAtom::Field,
        MirAlignmentAtom::Compress => AlignmentAtom::Compress,
    }
}

fn lower_wire_constraint(c: MirWireConstraint) -> WireConstraint {
    match c {
        MirWireConstraint::None => WireConstraint::None,
        MirWireConstraint::Zero => WireConstraint::Zero,
        MirWireConstraint::Boolean => WireConstraint::Boolean,
        MirWireConstraint::Bits(bits) => WireConstraint::Bits { bits },
        MirWireConstraint::LessThan { upper, bits } => WireConstraint::LessThan { upper, bits },
    }
}

fn lower_type(program: &Program, ty: &Type) -> TypeDef {
    match program.underlying_type(ty) {
        Type::Field => TypeDef::Field,
        Type::Boolean => TypeDef::Boolean,
        Type::Uint(bits) => TypeDef::Uint { bits: *bits },
        Type::Bytes(len) => TypeDef::Bytes { len: *len },
        Type::Contract(id) => TypeDef::Contract {
            name: program.contracts[id.0 as usize].name.clone(),
        },
        Type::CurveField(f) => TypeDef::CurveField {
            field: lower_curve_field(*f),
        },
        Type::CurvePoint(c) => TypeDef::CurvePoint {
            curve: lower_curve(*c),
        },
        Type::Opaque(ts_type) => TypeDef::Opaque {
            ts_type: ts_type.clone(),
        },
        Type::Enum(id) => {
            let decl = program.enum_decl(*id);
            TypeDef::Enum {
                name: decl.name.clone(),
                variants: decl.variants.clone(),
            }
        }
        Type::Vector(len, elem) => TypeDef::Vector {
            len: *len,
            element: Box::new(lower_type(program, elem)),
        },
        Type::Tuple(elems) => TypeDef::Tuple {
            elements: elems.iter().map(|e| lower_type(program, e)).collect(),
        },
        Type::Struct(id) => {
            let decl = program.struct_decl(*id);
            TypeDef::Struct {
                name: decl.name.clone(),
                fields: decl
                    .fields
                    .iter()
                    .map(|f| StructFieldDef {
                        name: f.name.clone(),
                        ty: lower_type(program, &f.ty),
                    })
                    .collect(),
            }
        }
        ty @ (Type::Maybe(_)
        | Type::Either(_, _)
        | Type::MerkleTreeDigest
        | Type::MerkleTreePathEntry
        | Type::MerkleTreePath(_, _)) => {
            let name = match ty {
                Type::Maybe(_) => "Maybe",
                Type::Either(_, _) => "Either",
                Type::MerkleTreeDigest => "MerkleTreeDigest",
                Type::MerkleTreePathEntry => "MerkleTreePathEntry",
                Type::MerkleTreePath(_, _) => "MerkleTreePath",
                _ => unreachable!(),
            };
            let fields = program
                .struct_fields_of(ty)
                .unwrap_or_default()
                .into_iter()
                .map(|(fname, fty)| StructFieldDef {
                    name: fname,
                    ty: lower_type(program, &fty),
                })
                .collect();
            TypeDef::Struct {
                name: name.to_owned(),
                fields,
            }
        }
        Type::NewType(_) => unreachable!("underlying_type peeled all NewType layers"),
    }
}

fn lower_ledger_adt(program: &Program, adt: &LedgerAdt) -> LedgerAdtDef {
    match adt {
        LedgerAdt::Cell(ty) => LedgerAdtDef::Cell {
            value: lower_type(program, ty),
        },
        LedgerAdt::Counter => LedgerAdtDef::Counter,
        LedgerAdt::Set(ty) => LedgerAdtDef::Set {
            element: lower_type(program, ty),
        },
        LedgerAdt::List(ty) => LedgerAdtDef::List {
            element: lower_type(program, ty),
        },
        LedgerAdt::Map { key, value } => LedgerAdtDef::Map {
            key: lower_type(program, key),
            value: Box::new(lower_ledger_adt(program, value)),
        },
        LedgerAdt::MerkleTree { depth, value } => LedgerAdtDef::MerkleTree {
            depth: *depth,
            element: lower_type(program, value),
        },
        LedgerAdt::HistoricMerkleTree { depth, value } => LedgerAdtDef::HistoricMerkleTree {
            depth: *depth,
            element: lower_type(program, value),
        },
        LedgerAdt::Kernel => unreachable!("Kernel fields are excluded from contract storage"),
    }
}

fn lower_var(v: CircuitVar) -> VarId {
    VarId(v.id)
}

fn lower_host(h: HostVar) -> HostVarId {
    HostVarId(h.id)
}

fn lower_val(v: &CircuitVal) -> Val {
    match v {
        CircuitVal::Var(cv) => Val::Var { id: lower_var(*cv) },
        CircuitVal::Imm(n) => Val::Imm { value: *n },
        CircuitVal::ImmBytes(bytes) => Val::ImmBytes {
            bytes: bytes.clone(),
        },
    }
}

fn lower_param(program: &Program, p: &CircuitParam) -> ParamDef {
    ParamDef {
        name: p.name.clone(),
        ty: lower_type(program, &p.ty),
        wires: p.wires.iter().copied().map(lower_var).collect(),
        host_vars: p.host_vars.iter().copied().map(lower_host).collect(),
    }
}

fn lower_witness_target(program: &Program, target: &MirWitnessTarget) -> WitnessTarget {
    match target {
        MirWitnessTarget::User(id) => WitnessTarget::User {
            name: program.witnesses[id.0 as usize].name.clone(),
        },
        MirWitnessTarget::Native(kind) => WitnessTarget::Native {
            op: match kind {
                NativeWitnessKind::OwnPublicKey => NativeWitness::OwnPublicKey,
                NativeWitnessKind::CreateZswapInput => NativeWitness::CreateZswapInput,
                NativeWitnessKind::CreateZswapOutput => NativeWitness::CreateZswapOutput,
            },
        },
        MirWitnessTarget::ContractCall { contract, method } => WitnessTarget::ContractCall {
            contract: program.contracts[contract.0 as usize].name.clone(),
            method: method.clone(),
        },
    }
}

fn lower_witness_out(o: &MirWitnessOut) -> WitnessOut {
    WitnessOut {
        var: lower_var(o.var),
        wire_type: lower_wire_type(o.val_t),
        constraint: lower_wire_constraint(o.constraint),
    }
}

fn lower_typed_val(program: &Program, tv: &MirTypedVal) -> TypedVal {
    TypedVal {
        ty: lower_type(program, &tv.ty),
        wires: tv.wires.iter().map(lower_val).collect(),
        host_vars: tv.host_vars.iter().copied().map(lower_host).collect(),
    }
}

fn lower_ledger_read(r: &MirLedgerRead) -> LedgerRead {
    LedgerRead {
        var: lower_var(r.var),
        wire_type: lower_wire_type(r.val_t),
        encoded_vars: r.encoded_vars.iter().copied().map(lower_var).collect(),
    }
}

fn lower_path_segment(seg: &MirPathSegment) -> PathSegment {
    match seg {
        MirPathSegment::Static(index) => PathSegment::Static { index: *index },
        MirPathSegment::Dynamic { alignment, values } => PathSegment::Dynamic {
            alignment: alignment
                .iter()
                .copied()
                .map(lower_alignment_atom)
                .collect(),
            values: values.iter().map(lower_val).collect(),
        },
        MirPathSegment::Stack => PathSegment::Stack,
    }
}

fn lower_state_value(sv: &MirImpactStateValue) -> ImpactStateValue {
    match sv {
        MirImpactStateValue::Null => ImpactStateValue::Null,
        MirImpactStateValue::Cell { alignment, values } => ImpactStateValue::Cell {
            alignment: alignment
                .iter()
                .copied()
                .map(lower_alignment_atom)
                .collect(),
            values: values.iter().map(lower_val).collect(),
        },
        MirImpactStateValue::EmptyMap => ImpactStateValue::EmptyMap,
        MirImpactStateValue::MerkleTree { depth } => ImpactStateValue::MerkleTree { depth: *depth },
        MirImpactStateValue::Array(items) => ImpactStateValue::Array {
            items: items.iter().map(lower_state_value).collect(),
        },
    }
}

fn lower_vm_op(op: &MirImpactVmOp) -> ImpactVmOp {
    match op {
        MirImpactVmOp::Dup { n } => ImpactVmOp::Dup { n: *n },
        MirImpactVmOp::Swap { n } => ImpactVmOp::Swap { n: *n },
        MirImpactVmOp::Idx {
            cached,
            push_path,
            path,
        } => ImpactVmOp::Idx {
            cached: *cached,
            push_path: *push_path,
            path: path.iter().map(lower_path_segment).collect(),
        },
        MirImpactVmOp::Popeq {
            cached,
            alignment,
            results,
        } => ImpactVmOp::Popeq {
            cached: *cached,
            alignment: alignment
                .iter()
                .copied()
                .map(lower_alignment_atom)
                .collect(),
            results: results.iter().map(lower_val).collect(),
        },
        MirImpactVmOp::Push { storage, value } => ImpactVmOp::Push {
            storage: *storage,
            value: lower_state_value(value),
        },
        MirImpactVmOp::Lt => ImpactVmOp::Lt,
        MirImpactVmOp::Eq => ImpactVmOp::Eq,
        MirImpactVmOp::Type => ImpactVmOp::Type,
        MirImpactVmOp::Size => ImpactVmOp::Size,
        MirImpactVmOp::Neg => ImpactVmOp::Neg,
        MirImpactVmOp::Log => ImpactVmOp::Log,
        MirImpactVmOp::Root => ImpactVmOp::Root,
        MirImpactVmOp::Pop => ImpactVmOp::Pop,
        MirImpactVmOp::Branch { skip } => ImpactVmOp::Branch { skip: *skip },
        MirImpactVmOp::Jmp { skip } => ImpactVmOp::Jmp { skip: *skip },
        MirImpactVmOp::Add => ImpactVmOp::Add,
        MirImpactVmOp::Concat { cached, n } => ImpactVmOp::Concat {
            cached: *cached,
            n: *n,
        },
        MirImpactVmOp::Member => ImpactVmOp::Member,
        MirImpactVmOp::Rem { cached } => ImpactVmOp::Rem { cached: *cached },
        MirImpactVmOp::Addi { immediate } => ImpactVmOp::Addi {
            immediate: lower_val(immediate),
        },
        MirImpactVmOp::Subi { immediate } => ImpactVmOp::Subi {
            immediate: lower_val(immediate),
        },
        MirImpactVmOp::Ins { cached, n } => ImpactVmOp::Ins {
            cached: *cached,
            n: *n,
        },
        MirImpactVmOp::Ckpt => ImpactVmOp::Ckpt,
    }
}

fn lower_instr(program: &Program, instr: &CircuitInstr) -> Instr {
    match instr {
        CircuitInstr::Witness {
            guard,
            target,
            args,
            ret_type,
            outs,
            host_outs,
        } => Instr::Witness {
            guard: lower_val(guard),
            target: lower_witness_target(program, target),
            args: args.iter().map(|a| lower_typed_val(program, a)).collect(),
            ret_type: lower_type(program, ret_type),
            outs: outs.iter().map(lower_witness_out).collect(),
            host_outs: host_outs.iter().copied().map(lower_host).collect(),
        },
        CircuitInstr::Ledger { guard, reads, ops } => Instr::Ledger {
            guard: lower_val(guard),
            reads: reads.iter().map(lower_ledger_read).collect(),
            ops: ops.iter().map(lower_vm_op).collect(),
        },
        CircuitInstr::ConstrainToBoolean { val } => Instr::ConstrainToBoolean {
            val: lower_val(val),
        },
        CircuitInstr::ConstrainBits { val, bits } => Instr::ConstrainBits {
            val: lower_val(val),
            bits: *bits,
        },
        CircuitInstr::ConstrainEq { a, b } => Instr::ConstrainEq {
            a: lower_val(a),
            b: lower_val(b),
        },
        CircuitInstr::LessThan { a, b, bits, output } => Instr::LessThan {
            a: lower_val(a),
            b: lower_val(b),
            bits: *bits,
            output: lower_var(*output),
        },
        CircuitInstr::Copy { val, output } => Instr::Copy {
            val: lower_val(val),
            output: lower_var(*output),
        },
        CircuitInstr::Encode { input, outputs } => Instr::Encode {
            input: lower_val(input),
            outputs: outputs.iter().copied().map(lower_var).collect(),
        },
        CircuitInstr::PersistentHash {
            alignment,
            inputs,
            output,
        } => Instr::PersistentHash {
            alignment: alignment
                .iter()
                .copied()
                .map(lower_alignment_atom)
                .collect(),
            inputs: inputs.iter().map(lower_val).collect(),
            output: lower_var(*output),
        },
        CircuitInstr::Keccak256 {
            alignment,
            inputs,
            output,
        } => Instr::Keccak256 {
            alignment: alignment
                .iter()
                .copied()
                .map(lower_alignment_atom)
                .collect(),
            inputs: inputs.iter().map(lower_val).collect(),
            output: lower_var(*output),
        },
        CircuitInstr::Sha512 {
            alignment,
            inputs,
            output,
        } => Instr::Sha512 {
            alignment: alignment
                .iter()
                .copied()
                .map(lower_alignment_atom)
                .collect(),
            inputs: inputs.iter().map(lower_val).collect(),
            output: lower_var(*output),
        },
        CircuitInstr::TransientHash { inputs, output } => Instr::TransientHash {
            inputs: inputs.iter().map(lower_val).collect(),
            output: lower_var(*output),
        },
        CircuitInstr::BytesIntoNatives { bytes, outputs } => Instr::BytesIntoNatives {
            bytes: lower_var(*bytes),
            outputs: outputs.iter().copied().map(lower_var).collect(),
        },
        CircuitInstr::BytesFromNatives {
            inputs,
            len,
            output,
        } => Instr::BytesFromNatives {
            inputs: inputs.iter().map(lower_val).collect(),
            len: *len,
            output: lower_var(*output),
        },
        CircuitInstr::ToBytes { input, output } => Instr::ToBytes {
            input: lower_val(input),
            output: lower_var(*output),
        },
        CircuitInstr::FromBytes {
            bytes,
            val_t,
            output,
        } => Instr::FromBytes {
            bytes: lower_var(*bytes),
            wire_type: lower_wire_type(*val_t),
            output: lower_var(*output),
        },
        CircuitInstr::Slice {
            bytes,
            start,
            len,
            output,
        } => Instr::Slice {
            bytes: lower_var(*bytes),
            start: *start,
            len: *len,
            output: lower_var(*output),
        },
        CircuitInstr::JubjubScalarFromNative { native, output } => Instr::JubjubScalarFromNative {
            native: lower_val(native),
            output: lower_var(*output),
        },
        CircuitInstr::DivModPowerOfTwo {
            val,
            bits,
            quotient,
            remainder,
        } => Instr::DivModPowerOfTwo {
            val: lower_val(val),
            bits: *bits,
            quotient: lower_var(*quotient),
            remainder: lower_var(*remainder),
        },
        CircuitInstr::TestEq { a, b, output } => Instr::TestEq {
            a: lower_val(a),
            b: lower_val(b),
            output: lower_var(*output),
        },
        CircuitInstr::Not { a, output } => Instr::Not {
            a: lower_val(a),
            output: lower_var(*output),
        },
        CircuitInstr::Add { a, b, output } => Instr::Add {
            a: lower_val(a),
            b: lower_val(b),
            output: lower_var(*output),
        },
        CircuitInstr::Mul { a, b, output } => Instr::Mul {
            a: lower_val(a),
            b: lower_val(b),
            output: lower_var(*output),
        },
        CircuitInstr::Neg { a, output } => Instr::Neg {
            a: lower_val(a),
            output: lower_var(*output),
        },
        CircuitInstr::Inv { a, output } => Instr::Inv {
            a: lower_val(a),
            output: lower_var(*output),
        },
        CircuitInstr::EcMul { a, scalar, output } => Instr::EcMul {
            a: lower_val(a),
            scalar: lower_val(scalar),
            output: lower_var(*output),
        },
        CircuitInstr::EcMulGenerator { scalar, output } => Instr::EcMulGenerator {
            scalar: lower_val(scalar),
            output: lower_var(*output),
        },
        CircuitInstr::HashToCurve { inputs, output } => Instr::HashToCurve {
            inputs: inputs.iter().map(lower_val).collect(),
            output: lower_var(*output),
        },
        CircuitInstr::IntoCoordinates { point, x, y } => Instr::IntoCoordinates {
            point: lower_val(point),
            x: lower_var(*x),
            y: lower_var(*y),
        },
        CircuitInstr::FromCoordinates { x, y, output } => Instr::FromCoordinates {
            x: lower_val(x),
            y: lower_val(y),
            output: lower_var(*output),
        },
        CircuitInstr::CondSelect { bit, a, b, output } => Instr::CondSelect {
            bit: lower_val(bit),
            a: lower_val(a),
            b: lower_val(b),
            output: lower_var(*output),
        },
        CircuitInstr::Assert { cond, message } => Instr::Assert {
            cond: lower_val(cond),
            message: message.clone(),
        },
        CircuitInstr::Output { vals } => Instr::Output {
            vals: vals.iter().map(lower_val).collect(),
        },
    }
}

fn lower_circuit(program: &Program, circuit: &ProofCircuit, kind: CircuitKind) -> CircuitDef {
    CircuitDef {
        name: circuit.name.clone(),
        kind,
        params: circuit
            .params
            .iter()
            .map(|p| lower_param(program, p))
            .collect(),
        ret_type: lower_type(program, &circuit.ret_type),
        ret_host_vars: circuit
            .ret_host_vars
            .iter()
            .copied()
            .map(lower_host)
            .collect(),
        inputs: circuit
            .inputs
            .iter()
            .map(|(v, wt)| (lower_var(*v), lower_wire_type(*wt)))
            .collect(),
        output_types: circuit
            .output_types
            .iter()
            .copied()
            .map(lower_wire_type)
            .collect(),
        instructions: circuit
            .instructions
            .iter()
            .map(|i| lower_instr(program, i))
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use compact_circuit::lower_to_circuits;
    use compact_ir::ContractBundle;
    use compact_parser::parse;
    use compact_sema::check;
    use compact_span::{FileId, SourceFile};
    use compact_test_utils::assert_compact_snapshot;

    use super::render_contract_ir;

    fn compile_to_ir_json(src: &str) -> String {
        let sf = SourceFile::new(FileId(0), "test.compact", None, src);
        let parsed = parse(&sf);
        assert!(
            !parsed.diagnostics.has_errors(),
            "parse errors: {:?}",
            parsed.diagnostics
        );
        let checked = check(&sf, &parsed.ast);
        assert!(
            !checked.diagnostics.has_errors(),
            "sema errors: {:?}",
            checked.diagnostics
        );
        let circuits = lower_to_circuits(&checked.program);
        let json = render_contract_ir(&checked.program, &circuits);
        let parsed_bundle = ContractBundle::from_json(&json).expect("valid round-trip bundle");
        assert_eq!(
            parsed_bundle.to_json_pretty().unwrap(),
            json,
            "ContractBundle JSON round-trip must be lossless"
        );
        json
    }

    #[test]
    fn contract_ir_counter() {
        assert_compact_snapshot!(
            r#"
                import CompactStandardLibrary;

                export ledger round: Counter;

                export circuit increment(): [] {
                  round.increment(1);
                }
            "#,
            compile_to_ir_json
        );
    }

    #[test]
    fn contract_ir_witness_pure_and_constructor() {
        assert_compact_snapshot!(
            r#"
                import CompactStandardLibrary;

                export ledger owner: Bytes<32>;
                export ledger count: Counter;

                witness secret_key(): Bytes<32>;

                constructor(initial_owner: Bytes<32>) {
                  owner = disclose(initial_owner);
                }

                export pure circuit double(x: Uint<64>): Uint<64> {
                  return (x + x) as Uint<64>;
                }

                export circuit bump(expected: Bytes<32>): Uint<64> {
                  const sk = secret_key();
                  assert(persistentHash<Bytes<32>>(sk) == expected, "bad key");
                  count.increment(1);
                  return count.read();
                }
            "#,
            compile_to_ir_json
        );
    }
}
