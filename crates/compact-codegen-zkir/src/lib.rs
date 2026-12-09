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

pub mod keygen;

use std::fmt::Write as _;

use compact_circuit::{
    AlignmentAtom, CircuitVal, CircuitVar, FlatInstr, FlatProofCircuit, ProofCircuit, WireType,
};
pub use keygen::{
    CachedParamsProvider, compile_keys_with_cached_params, default_keygen_jobs, prefetch_params,
    run_bounded_parallel, schedule_lpt,
};
use midnight_base_crypto::fab::{Alignment, AlignmentAtom as FabAlignmentAtom, AlignmentSegment};
use midnight_serialize::tagged_serialize;
use midnight_transient_crypto::curve::Fr;
use midnight_zkir::ir::Operand;
use midnight_zkir::ir_types::IrType;
use midnight_zkir::{Identifier, Instruction, IrSource};
use serde::Serialize;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum ZkirError {
    #[error("invalid field immediate `{value}` in circuit `{circuit}`")]
    InvalidImmediate { circuit: String, value: String },
    #[error("failed to serialize ZKIR JSON for circuit `{circuit}`: {message}")]
    SerializeJson { circuit: String, message: String },
    #[error("failed to load generated ZKIR for circuit `{circuit}`: {message}")]
    LoadIr { circuit: String, message: String },
    #[error("failed to serialize bzkir for circuit `{circuit}`: {message}")]
    SerializeBzkir { circuit: String, message: String },
    #[error("failed to initialize Midnight data provider: {0}")]
    DataProvider(String),
    #[error("failed to initialize async runtime for ZKIR keygen: {0}")]
    Runtime(#[source] std::io::Error),
    #[error("ZKIR keygen failed: {0}")]
    Keygen(String),
    #[error("failed to serialize prover key: {0}")]
    SerializeProverKey(String),
    #[error("failed to serialize verifier key: {0}")]
    SerializeVerifierKey(String),
}

#[derive(Debug, Clone)]
pub struct GeneratedZkir {
    pub name: String,
    pub ir: IrSource,
    /// Pretty-formatted `.zkir` v3.1 JSON (one instruction per line).
    pub json: String,
    /// Tagged binary `.bzkir` encoding produced by `midnight-serialize`.
    pub bzkir: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct CompiledKeys {
    pub prover_key: Vec<u8>,
    pub verifier_key: Vec<u8>,
    pub verifier_key_sha256: String,
    pub k: u8,
    pub rows: usize,
}

#[derive(Debug, Clone, Copy)]
pub struct CircuitModelSummary {
    pub k: u8,
    pub rows: usize,
}

/// Lower a flattened proof circuit into typed `midnight-zkir` instructions, serialize
/// canonical `.zkir` v3.1 JSON, hydrate [`IrSource`], and produce tagged `.bzkir` bytes.
pub fn generate_zkir(circuit: &ProofCircuit) -> Result<GeneratedZkir, ZkirError> {
    let flat = circuit.flatten_for_zkir();
    let inputs: Vec<ZkirInput> = flat
        .inputs
        .iter()
        .map(|&(v, wt)| ZkirInput {
            name: ident(&flat, v),
            val_t: to_ir_type(wt),
        })
        .collect();
    let outputs: Vec<IrType> = flat.output_types.iter().map(|&wt| to_ir_type(wt)).collect();
    let instructions = lower_instructions(&flat)?;

    let json = render_zkir_json(&inputs, &outputs, &instructions).map_err(|e| {
        ZkirError::SerializeJson {
            circuit: circuit.name.clone(),
            message: e.to_string(),
        }
    })?;
    let ir = IrSource::load(json.as_bytes()).map_err(|e| ZkirError::LoadIr {
        circuit: circuit.name.clone(),
        message: e.to_string(),
    })?;
    debug_assert_eq!(ir.outputs, outputs);
    debug_assert_eq!(ir.instructions.as_slice(), instructions.as_slice());

    let mut bzkir = Vec::new();
    tagged_serialize(&ir, &mut bzkir).map_err(|e| ZkirError::SerializeBzkir {
        circuit: circuit.name.clone(),
        message: e.to_string(),
    })?;

    Ok(GeneratedZkir {
        name: circuit.name.clone(),
        ir,
        json,
        bzkir,
    })
}

/// Run Midnight's Halo2 circuit cost model offline to verify circuit synthesis and compute `(k, rows)`.
pub fn analyze_model(ir: &IrSource) -> CircuitModelSummary {
    let model = ir.model();
    CircuitModelSummary {
        k: model.k(),
        rows: model.rows(),
    }
}

/// Compile proving and verifier keys in-process using `midnight-zkir` (no external `zkir-v3` binary).
pub fn compile_keys(ir: &IrSource) -> Result<CompiledKeys, ZkirError> {
    compile_keys_with_model(ir, analyze_model(ir))
}

/// Compile proving and verifier keys using a precomputed [`CircuitModelSummary`].
pub fn compile_keys_with_model(
    ir: &IrSource,
    model: CircuitModelSummary,
) -> Result<CompiledKeys, ZkirError> {
    let params = prefetch_params([model.k])?;
    compile_keys_with_cached_params(ir, model, &params)
}

#[derive(Serialize)]
struct ZkirVersion {
    major: u8,
    minor: u8,
}

#[derive(Serialize)]
struct ZkirInput {
    name: Identifier,
    #[serde(rename = "type")]
    val_t: IrType,
}

fn ident(circuit: &FlatProofCircuit, var: CircuitVar) -> Identifier {
    let hint = &circuit.var_names[var.id as usize];
    Identifier(format!("%{hint}.{}", var.id))
}

fn imm_to_fr(circuit: &FlatProofCircuit, val: i128) -> Result<Fr, ZkirError> {
    let bytes = val.unsigned_abs().to_le_bytes();
    let f = Fr::from_le_bytes(&bytes).ok_or_else(|| ZkirError::InvalidImmediate {
        circuit: circuit.name.clone(),
        value: val.to_string(),
    })?;
    Ok(if val < 0 { -f } else { f })
}

fn operand(circuit: &FlatProofCircuit, val: &CircuitVal) -> Result<Operand, ZkirError> {
    match val {
        CircuitVal::Var(v) => Ok(Operand::Variable(ident(circuit, *v))),
        CircuitVal::Imm(n) => Ok(Operand::Immediate(imm_to_fr(circuit, *n)?)),
        CircuitVal::ImmBytes(bytes) => {
            let f = Fr::from_le_bytes(bytes).ok_or_else(|| ZkirError::InvalidImmediate {
                circuit: circuit.name.clone(),
                value: format!("0x{}", hex::encode(bytes)),
            })?;
            Ok(Operand::Immediate(f))
        }
    }
}

fn operands(circuit: &FlatProofCircuit, vals: &[CircuitVal]) -> Result<Vec<Operand>, ZkirError> {
    vals.iter().map(|v| operand(circuit, v)).collect()
}

fn to_alignment(alignment: &[AlignmentAtom]) -> Alignment {
    Alignment(
        alignment
            .iter()
            .map(|atom| {
                AlignmentSegment::Atom(match atom {
                    AlignmentAtom::Bytes(length) => FabAlignmentAtom::Bytes { length: *length },
                    AlignmentAtom::Field => FabAlignmentAtom::Field,
                    AlignmentAtom::Compress => FabAlignmentAtom::Compress,
                })
            })
            .collect(),
    )
}

fn to_ir_type(wt: WireType) -> IrType {
    match wt {
        WireType::Native => IrType::Native,
        WireType::JubjubPoint => IrType::JubjubPoint,
        WireType::JubjubScalar => IrType::JubjubScalar,
        WireType::Secp256k1Point => IrType::Secp256k1Point,
        WireType::Secp256k1Base => IrType::Secp256k1Base,
        WireType::Secp256k1Scalar => IrType::Secp256k1Scalar,
        WireType::Secp256r1Point => IrType::Secp256r1Point,
        WireType::Secp256r1Base => IrType::Secp256r1Base,
        WireType::Secp256r1Scalar => IrType::Secp256r1Scalar,
        WireType::Curve25519Point => IrType::Curve25519Point,
        WireType::Curve25519Base => IrType::Curve25519Base,
        WireType::Curve25519Scalar => IrType::Curve25519Scalar,
    }
}

fn lower_instructions(circuit: &FlatProofCircuit) -> Result<Vec<Instruction>, ZkirError> {
    let mut out = Vec::with_capacity(circuit.instructions.len());
    for instr in &circuit.instructions {
        let zkir_instr = match instr {
            FlatInstr::PublicInput {
                guard,
                val_t,
                output,
            } => Instruction::PublicInput {
                guard: guard.as_ref().map(|g| operand(circuit, g)).transpose()?,
                val_t: to_ir_type(*val_t),
                output: ident(circuit, *output),
            },
            FlatInstr::PrivateInput {
                guard,
                val_t,
                output,
            } => Instruction::PrivateInput {
                guard: guard.as_ref().map(|g| operand(circuit, g)).transpose()?,
                val_t: to_ir_type(*val_t),
                output: ident(circuit, *output),
            },
            FlatInstr::ConstrainToBoolean { val } => Instruction::ConstrainToBoolean {
                val: operand(circuit, val)?,
            },
            FlatInstr::ConstrainBits { val, bits } => Instruction::ConstrainBits {
                val: operand(circuit, val)?,
                bits: *bits,
            },
            FlatInstr::ConstrainEq { a, b } => Instruction::ConstrainEq {
                a: operand(circuit, a)?,
                b: operand(circuit, b)?,
            },
            FlatInstr::LessThan { a, b, bits, output } => Instruction::LessThan {
                a: operand(circuit, a)?,
                b: operand(circuit, b)?,
                bits: *bits,
                output: ident(circuit, *output),
            },
            FlatInstr::Copy { val, output } => Instruction::Copy {
                val: operand(circuit, val)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Encode { input, outputs } => Instruction::Encode {
                input: operand(circuit, input)?,
                outputs: outputs.iter().map(|v| ident(circuit, *v)).collect(),
            },
            FlatInstr::Impact { guard, op } => Instruction::Impact {
                guard: operand(circuit, guard)?,
                inputs: operands(circuit, &op.assemble())?,
            },
            FlatInstr::PersistentHash {
                alignment,
                inputs,
                output,
            } => Instruction::PersistentHash {
                alignment: to_alignment(alignment),
                inputs: operands(circuit, inputs)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Keccak256 {
                alignment,
                inputs,
                output,
            } => Instruction::Keccak256 {
                alignment: to_alignment(alignment),
                inputs: operands(circuit, inputs)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Sha512 {
                alignment,
                inputs,
                output,
            } => Instruction::Sha512 {
                alignment: to_alignment(alignment),
                inputs: operands(circuit, inputs)?,
                output: ident(circuit, *output),
            },
            FlatInstr::TransientHash { inputs, output } => Instruction::TransientHash {
                inputs: operands(circuit, inputs)?,
                output: ident(circuit, *output),
            },
            FlatInstr::BytesIntoNatives { bytes, outputs } => Instruction::BytesIntoNatives {
                bytes: Operand::Variable(ident(circuit, *bytes)),
                outputs: outputs.iter().map(|v| ident(circuit, *v)).collect(),
            },
            FlatInstr::BytesFromNatives {
                inputs,
                len,
                output,
            } => Instruction::BytesFromNatives {
                inputs: operands(circuit, inputs)?,
                len: *len,
                output: ident(circuit, *output),
            },
            FlatInstr::ToBytes { input, output } => Instruction::ToBytes {
                input: operand(circuit, input)?,
                output: ident(circuit, *output),
            },
            FlatInstr::FromBytes {
                bytes,
                val_t,
                output,
            } => Instruction::FromBytes {
                bytes: Operand::Variable(ident(circuit, *bytes)),
                val_t: to_ir_type(*val_t),
                output: ident(circuit, *output),
            },
            FlatInstr::Slice {
                bytes,
                start,
                len,
                output,
            } => Instruction::Slice {
                bytes: Operand::Variable(ident(circuit, *bytes)),
                start: *start,
                len: *len,
                output: ident(circuit, *output),
            },
            FlatInstr::JubjubScalarFromNative { native, output } => {
                Instruction::JubjubScalarFromNative {
                    native: operand(circuit, native)?,
                    output: ident(circuit, *output),
                }
            }
            FlatInstr::DivModPowerOfTwo {
                val,
                bits,
                quotient,
                remainder,
            } => Instruction::DivModPowerOfTwo {
                val: operand(circuit, val)?,
                bits: *bits,
                outputs: vec![ident(circuit, *quotient), ident(circuit, *remainder)],
            },
            FlatInstr::TestEq { a, b, output } => Instruction::TestEq {
                a: operand(circuit, a)?,
                b: operand(circuit, b)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Not { a, output } => Instruction::Not {
                a: operand(circuit, a)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Add { a, b, output } => Instruction::Add {
                a: operand(circuit, a)?,
                b: operand(circuit, b)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Mul { a, b, output } => Instruction::Mul {
                a: operand(circuit, a)?,
                b: operand(circuit, b)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Neg { a, output } => Instruction::Neg {
                a: operand(circuit, a)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Inv { a, output } => Instruction::Inv {
                a: operand(circuit, a)?,
                output: ident(circuit, *output),
            },
            FlatInstr::EcMul { a, scalar, output } => Instruction::EcMul {
                a: operand(circuit, a)?,
                scalar: operand(circuit, scalar)?,
                output: ident(circuit, *output),
            },
            FlatInstr::EcMulGenerator { scalar, output } => Instruction::EcMulGenerator {
                scalar: operand(circuit, scalar)?,
                output: ident(circuit, *output),
            },
            FlatInstr::HashToCurve { inputs, output } => Instruction::HashToCurve {
                inputs: operands(circuit, inputs)?,
                output: ident(circuit, *output),
            },
            FlatInstr::IntoCoordinates { point, x, y } => Instruction::IntoCoordinates {
                point: operand(circuit, point)?,
                outputs: (ident(circuit, *x), ident(circuit, *y)),
            },
            FlatInstr::FromCoordinates { x, y, output } => Instruction::FromCoordinates {
                inputs: (operand(circuit, x)?, operand(circuit, y)?),
                output: ident(circuit, *output),
            },
            FlatInstr::CondSelect { bit, a, b, output } => Instruction::CondSelect {
                bit: operand(circuit, bit)?,
                a: operand(circuit, a)?,
                b: operand(circuit, b)?,
                output: ident(circuit, *output),
            },
            FlatInstr::Assert { cond } => Instruction::Assert {
                cond: operand(circuit, cond)?,
            },
            FlatInstr::Output { vals } => Instruction::Output {
                vals: operands(circuit, vals)?,
            },
        };
        out.push(zkir_instr);
    }
    Ok(out)
}

fn write_json_array<T: Serialize>(
    out: &mut String,
    key: &str,
    items: &[T],
    trailing_comma: bool,
) -> Result<(), serde_json::Error> {
    writeln!(out, "  \"{key}\": [").unwrap();
    for (idx, item) in items.iter().enumerate() {
        let serialized = serde_json::to_string(item)?;
        let comma = if idx + 1 < items.len() { "," } else { "" };
        writeln!(out, "    {serialized}{comma}").unwrap();
    }
    let end_comma = if trailing_comma { "," } else { "" };
    writeln!(out, "  ]{end_comma}").unwrap();
    Ok(())
}

/// Render a `.zkir` v3.1 JSON document with one compact `serde_json`-serialized entry per line.
fn render_zkir_json(
    inputs: &[ZkirInput],
    outputs: &[IrType],
    instructions: &[Instruction],
) -> Result<String, serde_json::Error> {
    let version = serde_json::to_string(&ZkirVersion { major: 3, minor: 1 })?;
    let mut out = String::new();
    writeln!(out, "{{").unwrap();
    writeln!(out, "  \"version\": {version},").unwrap();
    writeln!(out, "  \"do_communications_commitment\": true,").unwrap();
    write_json_array(&mut out, "inputs", inputs, true)?;
    write_json_array(&mut out, "outputs", outputs, true)?;
    write_json_array(&mut out, "instructions", instructions, false)?;
    writeln!(out, "}}").unwrap();
    Ok(out)
}

#[cfg(test)]
mod tests {
    use compact_circuit::lower_to_circuits;
    use compact_parser::parse;
    use compact_sema::check;
    use compact_span::SourceMap;
    use compact_test_utils::assert_compact_snapshot;

    use super::{analyze_model, generate_zkir};

    fn compile_all_zkir(src: &str) -> String {
        let mut sm = SourceMap::new();
        let id = sm.add_file("test.compact", src);
        let file = sm.get(id);
        let parsed = parse(file);
        assert!(
            !parsed.diagnostics.has_errors(),
            "unexpected parse errors: {:?}",
            parsed.diagnostics
        );
        let checked = check(file, &parsed.ast);
        assert!(
            !checked.diagnostics.has_errors(),
            "unexpected sema errors: {:?}",
            checked.diagnostics
        );
        let circuits = lower_to_circuits(&checked.program);
        let mut out = String::new();
        for (i, c) in circuits.circuits.iter().enumerate() {
            let generated = generate_zkir(c).unwrap();
            // Validate offline Halo2 circuit synthesis model via midnight-zkir!
            let model = analyze_model(&generated.ir);
            assert!(model.k > 0);
            assert!(model.rows > 0);
            if circuits.circuits.len() > 1 {
                if i > 0 {
                    out.push('\n');
                }
                out.push_str(&format!("=== {}.zkir ===\n", c.name));
            }
            out.push_str(&generated.json);
        }
        out
    }

    #[test]
    fn zkir_counter_increment() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export ledger round: Counter;

            export circuit increment(): [] {
              round.increment(1);
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_cell_enum_helper_and_ternary() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            enum STATE { unset, set }

            export ledger value: Field;
            ledger state: STATE;

            circuit in_state(s: STATE): Boolean {
              return state == s;
            }

            export circuit set(v: Field): [] {
              assert(in_state(STATE.unset), "already set");
              value = disclose(v);
              state = STATE.set;
            }

            export circuit get(): Field {
              return in_state(STATE.set) ? value : 0 as Field;
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_tiny_contract() {
        assert_compact_snapshot!(
            r#"
            export {Maybe}
            export {set, get, clear, public_key}

            import CompactStandardLibrary;

            enum STATE { unset, set }

            ledger authority: Bytes<32>;
            export ledger value: Field;
            ledger state: STATE;
            constructor(v: Field) {
              const sk = private$secret_key();
              authority = public_key(sk);
              value = disclose(v);
              state = STATE.set;
            }

            witness private$secret_key(): Bytes<32>;

            circuit in_state(s: STATE): Boolean {
              return state == s;
            }

            circuit set(v: Field): [] {
              assert(in_state(STATE.unset), "set: attempted to overwrite recorded value");
              const sk = private$secret_key();
              const apk = public_key(sk);
              authority = apk;
              value = disclose(v);
              state = STATE.set;
            }

            circuit get(): Maybe<Field> {
              return in_state(STATE.set) ? some<Field>(value) : none<Field>();
            }

            circuit clear(): [] {
              assert(in_state(STATE.set), "clear: no value is currently recorded");
              const sk = private$secret_key();
              const apk = public_key(sk);
              assert(apk == authority, "clear: attempted clear without proper authorization");
              authority = default<Bytes<32>>;
              value = default<Field>;
              state = STATE.unset;
            }

            circuit public_key(sk: Bytes<32>): Bytes<32> {
              return disclose(persistentHash<Vector<2, Bytes<32>>>([pad(32, "lares:tiny:pk:"), sk]));
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_election_contract() {
        assert_compact_snapshot!(
            r#"
            export {vote$commit, vote$reveal, advance, set_topic, add_voter}

            import CompactStandardLibrary;

            enum PublicState { setup, commit, reveal, final, }
            enum PrivateState { initial, committed, revealed, }
            enum PermissibleVotes { yes, no, }

            ledger authority: Bytes<32>;
            ledger state: PublicState;
            ledger topic: Maybe<Opaque<"string">>;
            ledger tally_yes: Counter;
            ledger tally_no: Counter;
            ledger committed_votes: MerkleTree<10, Bytes<32>>;
            ledger eligible_voters: MerkleTree<10, Bytes<32>>;
            ledger committed: Set<Bytes<32>>;
            ledger revealed: Set<Bytes<32>>;

            witness private$secret_key(): Bytes<32>;
            witness private$state(): PrivateState;
            witness private$state$advance(): [];
            witness private$vote$record(ballot: PermissibleVotes): [];
            witness private$vote(): PermissibleVotes;
            witness context$eligible_voters$path_of(pk: Bytes<32>): Maybe<MerkleTreePath<10, Bytes<32>>>;
            witness context$committed_votes$path_of(cm: Bytes<32>): Maybe<MerkleTreePath<10, Bytes<32>>>;

            circuit ballot_repr(ballot: PermissibleVotes): Bytes<32> {
              return ballot == PermissibleVotes.yes ? pad(32, "yes") : pad(32, "no");
            }

            circuit vote$commit(ballot: PermissibleVotes): [] {
              assert(state.read() == PublicState.commit && private$state() == PrivateState.initial, "In illegal state for committing");
              private$vote$record(ballot);
              const sk = private$secret_key();
              const com_nul = commitment_nullifier(sk);
              assert(!committed.member(com_nul), "Unexpected attempt to double use of nullifier");
              const pk = public_key(sk);
              const path = disclose(context$eligible_voters$path_of(pk));
              assert(path.is_some &&
                     eligible_voters.checkRoot(disclose(merkleTreePathRoot<10, Bytes<32>>(path.value))) &&
                     pk == path.value.leaf, "Attempted to vote without authorization - need to add-voter");
              const cm = commit_with_sk(ballot_repr(ballot), sk);
              committed_votes.insert(cm);
              committed.insert(com_nul);
              private$state$advance();
            }

            circuit vote$reveal(): [] {
              assert(state.read() == PublicState.reveal && private$state() == PrivateState.committed, "In illegal state for revealing");
              const sk = private$secret_key();
              const rev_nul = reveal_nullifier(sk);
              assert(!revealed.member(rev_nul), "Attempted to double vote");
              const vote = private$vote();
              const cm = commit_with_sk(ballot_repr(vote), sk);
              const path = disclose(context$committed_votes$path_of(cm));
              assert(path.is_some &&
                     committed_votes.checkRoot(disclose(merkleTreePathRoot<10, Bytes<32>>(path.value))) &&
                     cm == path.value.leaf, "Attempted to reveal incorrectly");
              if(disclose(vote) == PermissibleVotes.yes) {
                tally_yes.increment(1);
              } else {
                tally_no.increment(1);
              }
              revealed.insert(rev_nul);
              private$state$advance();
            }

            circuit advance(): [] {
              const sk = private$secret_key();
              const apk = public_key(sk);
              assert(apk == authority.read(), "Attempted to advance state without authorization");
              assert(topic.read().is_some, "Attempted to start election without a topic");
              state.write(successor(state.read()));
            }

            circuit successor(state: PublicState): PublicState {
              if(state == PublicState.setup) {
                return PublicState.commit;
              } else if(state == PublicState.commit) {
                return PublicState.reveal;
              } else {
                return PublicState.final;
              }
            }

            circuit set_topic(t: Opaque<"string">): [] {
              const sk = private$secret_key();
              const apk = public_key(sk);
              assert(apk == authority.read(), "Attempted to set topic without authorization");
              assert(state.read() == PublicState.setup, "Attempted to set topic after setup phase");
              topic.write(Maybe<Opaque<"string">>{ is_some: true, value: disclose(t) });
            }

            circuit add_voter(pk: Bytes<32>): [] {
              assert(!context$eligible_voters$path_of(pk).is_some, "Attempted to add a voter twice");
              const sk = private$secret_key();
              const apk = public_key(sk);
              assert(apk == authority.read(), "Attempted to add a voter without authorization");
              assert(state.read() == PublicState.setup, "Attempted to add a voter after setup phase");
              eligible_voters.insert(disclose(pk));
            }

            circuit commitment_nullifier(sk: Bytes<32>): Bytes<32> {
              return disclose(persistentHash<Vector<2, Bytes<32>>>([pad(32, "lares:election:cm-nul:"), sk]));
            }

            circuit reveal_nullifier(sk: Bytes<32>): Bytes<32> {
              return disclose(persistentHash<Vector<2, Bytes<32>>>([pad(32, "lares:election:rv-nul:"), sk]));
            }

            circuit public_key(sk: Bytes<32>): Bytes<32> {
              return disclose(persistentHash<Vector<2, Bytes<32>>>([pad(32, "lares:election:pk:"), sk]));
            }

            circuit commit_with_sk(ballot: Bytes<32>, sk: Bytes<32>): Bytes<32> {
              return disclose(persistentHash<Vector<2, Bytes<32>>>([ballot, sk]));
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_zerocash_contract() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/zerocash.compact"),
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_map_nested_counter() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export ledger c: Map<Boolean, Map<Field, Counter>>;

            export circuit test(): [] {
              c.insert(true, default<Map<Field, Counter>>);
              c.insert(false, default<Map<Field, Counter>>);
              c.lookup(true).insert(1 as Field, default<Counter>);
              c.lookup(false).insert(2 as Field, default<Counter>);
              c.lookup(true).insert(3 as Field, default<Counter>);
              c.lookup(false).lookup(2 as Field).increment(5);
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_list_field() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export ledger c: List<Field>;

            export circuit test(): [] {
              assert(c.isEmpty() == true, "Structure should be empty");
              assert(c.length() == 0, "Size should be 0");
              assert(c.head().is_some == false, "Head should not exist");

              c.pushFront(0 as Field);
              assert(c.length() == 1, "Size should be 1");
              assert(c.head().is_some == true, "Head should exist");
              assert(c.head().value == 0 as Field, "Head should have value 0");

              c.pushFront(1 as Field);
              assert(c.length() == 2, "Size should be 2");
              assert(c.head().value == 1 as Field, "Head should have value 1");

              c.popFront();
              assert(c.length() == 1, "Size should be 1");
              assert(c.head().value == 0 as Field, "Head should have value 0");

              c.popFront();
              assert(c.head().is_some == false, "Head should not exist");

              c.resetToDefault();
              assert(c.length() == 0, "Size should be 0");
              assert(c.isEmpty() == true, "Structure should be empty");
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_map_field_list_field() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export ledger c: Map<Field, List<Field>>;

            export circuit test(): [] {
              assert(c.isEmpty() == true, "Structure should be empty");
              assert(c.size() == 0, "Size should be 0");

              c.insert(0 as Field, default<List<Field>>);
              assert(c.size() == 1, "Size should be 1");
              assert(c.lookup(0 as Field).length() == 0, "Key 0 should have value 1");

              c.insertDefault(1 as Field);
              assert(c.size() == 2, "Size should be 2");
              assert(c.lookup(1 as Field).length() == 0, "Key 1 should have value 0");
              assert(c.member(1 as Field) == true, "Key 1 should be member");

              c.remove(0 as Field);
              assert(c.size() == 1, "Size should be 1");

              c.resetToDefault();
              assert(c.size() == 0, "Size should be 0");
              assert(c.isEmpty() == true, "Structure should be empty");
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_for_loops_and_arithmetic() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export ledger totals: Map<Field, Counter>;
            export ledger items: List<Field>;

            export circuit seed_and_check(batch: Vector<3, Field>, a: Uint<32>, b: Uint<32>, limit: Uint<64>): Boolean {
              for (const i of 0..3) {
                totals.insertDefault(i as Field);
              }
              for (const x of batch) {
                items.pushFront(disclose(x));
              }
              const prod = a * b;
              return a < b && a <= b && b > a && b >= a && prod <= limit;
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_modules_generics_and_slicing() {
        assert_compact_snapshot!(
            r#"
            pragma language_version >= 0.16.0 && <= 1.0.0;

            import CompactStandardLibrary;

            type Step = Uint<16>;
            export new type Tag<#N> = Bytes<N>;

            struct Pair<A, B> {
              first: A;
              second: B;
            }

            module Burst<#N> {
              export ledger counter: Counter;

              export circuit run(step: Step): [] {
                for (const i of 0..N) {
                  counter.increment(disclose(step));
                }
              }
            }

            import Burst<2> prefix B_;
            export { B_run }

            circuit first_of<A, B>(p: Pair<A, B>): A {
              return p.first;
            }

            export circuit inspect(v: Vector<3, Field>, raw: Bytes<8>): [Field, Vector<2, Field>, Tag<4>] {
              const idx = 2;
              const p: Pair<Field, Field> = Pair<Field, Field>{ first: v[0], second: v[idx] };
              const head = slice<2>(v, 0);
              const tag: Tag<4> = slice<4>(raw, 2) as Tag<4>;
              B_run(1);
              return [first_of<Field, Field>(p), head, tag];
            }
            "#,
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_patterns_map_fold_and_commits() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/functional_patterns.compact"),
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_kernel_block_time_and_tokens() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/token_vault.compact"),
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_crypto_curves_and_signatures() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/crypto_curves.compact"),
            compile_all_zkir
        );
    }

    #[test]
    fn zkir_composable_contracts_events_and_serialize() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/composable_events.compact"),
            compile_all_zkir
        );
    }

    #[test]
    fn optimizer_reduces_instructions_and_halo2_rows() {
        let contracts: &[(&str, &str)] = &[
            (
                "cse_and_folding",
                r#"
                import CompactStandardLibrary;
                export circuit check_hash(a: Field, b: Field, flag: Boolean): Field {
                  const h1 = transientHash<Vector<2, Field>>([a + 0, b * 1]);
                  const h2 = transientHash<Vector<2, Field>>([a, b]);
                  const dead = degradeToTransient(persistentHash<Field>(a + b));
                  const redundant_cmp = (flag == true) && !(flag == false);
                  assert(redundant_cmp || !redundant_cmp, "tautology");
                  return (h1 == h2) ? (h1 + (3 * 4)) : dead;
                }
                "#,
            ),
            (
                "functional_patterns",
                include_str!("../../../examples/functional_patterns.compact"),
            ),
            (
                "token_vault",
                include_str!("../../../examples/token_vault.compact"),
            ),
            (
                "election",
                include_str!("../../../examples/election.compact"),
            ),
            (
                "zerocash",
                include_str!("../../../examples/zerocash.compact"),
            ),
        ];

        let mut total_unopt_instrs = 0usize;
        let mut total_opt_instrs = 0usize;

        for &(label, src) in contracts {
            let mut sm = SourceMap::new();
            let id = sm.add_file(format!("{label}.compact"), src);
            let file = sm.get(id);
            let parsed = parse(file);
            assert!(!parsed.diagnostics.has_errors(), "{:?}", parsed.diagnostics);
            let checked = check(file, &parsed.ast);
            assert!(
                !checked.diagnostics.has_errors(),
                "{:?}",
                checked.diagnostics
            );

            let unopt = compact_circuit::lower_to_circuits_unoptimized(&checked.program);
            let opt = compact_circuit::lower_to_circuits(&checked.program);
            assert_eq!(unopt.circuits.len(), opt.circuits.len());

            for (uc, oc) in unopt.circuits.iter().zip(opt.circuits.iter()) {
                total_unopt_instrs += uc.instructions.len();
                total_opt_instrs += oc.instructions.len();
                assert!(
                    oc.instructions.len() <= uc.instructions.len(),
                    "{label}::{}: optimizer increased instructions ({} -> {})",
                    oc.name,
                    uc.instructions.len(),
                    oc.instructions.len()
                );

                // Verify Halo2 synthesis on the fast CSE/folding & token_vault circuits.
                if label == "cse_and_folding" || label == "token_vault" {
                    let u_zkir = generate_zkir(uc).unwrap();
                    let o_zkir = generate_zkir(oc).unwrap();
                    let u_model = analyze_model(&u_zkir.ir);
                    let o_model = analyze_model(&o_zkir.ir);
                    assert!(
                        o_model.rows <= u_model.rows && o_model.k <= u_model.k,
                        "{label}::{}: optimizer regressed Halo2 model (rows {} -> {}, k {} -> {})",
                        oc.name,
                        u_model.rows,
                        o_model.rows,
                        u_model.k,
                        o_model.k
                    );
                    if label == "cse_and_folding" {
                        assert!(
                            o_model.rows < u_model.rows,
                            "expected strict Halo2 row reduction on cse_and_folding (rows {} -> {})",
                            u_model.rows,
                            o_model.rows
                        );
                    }
                }
            }
        }

        assert!(
            total_opt_instrs < total_unopt_instrs,
            "expected strict overall instruction reduction ({total_unopt_instrs} -> {total_opt_instrs})"
        );
    }

    #[test]
    fn optimization_tiers_preserve_zkir_validity_and_invariants() {
        let synthetic = r#"
pragma language_version >= 0.21;
import CompactStandardLibrary;

export ledger c: Counter;
export ledger cell: Field;

export circuit tier_showcase(a: Uint<16>, b: Uint<16>, flag: Boolean): Bytes<32> {
  assert(a == b, "eq check");
  const k = persistentHash<Uint<8>>(1 as Uint<8>);
  c.increment(1);
  cell = 42;
  const x = cell;
  assert(x == 42, "read after write");
  if (flag) {
    assert(a < 100000, "redundant bound");
  }
  return k;
}
"#;

        let contracts = [
            ("tier_showcase", synthetic),
            ("counter", include_str!("../../../examples/counter.compact")),
            (
                "adt_showcase",
                include_str!("../../../examples/adt_showcase.compact"),
            ),
            (
                "token_vault",
                include_str!("../../../examples/token_vault.compact"),
            ),
        ];

        let tiers = [
            (
                "default",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::Default,
                    ledger_opt: false,
                },
            ),
            (
                "O2",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O2,
                    ledger_opt: false,
                },
            ),
            (
                "O3",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O3,
                    ledger_opt: false,
                },
            ),
            (
                "O2+ledger",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O2,
                    ledger_opt: true,
                },
            ),
            (
                "O3+ledger",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O3,
                    ledger_opt: true,
                },
            ),
        ];

        for &(name, src) in &contracts {
            let mut sm = SourceMap::new();
            let id = sm.add_file(format!("{name}.compact"), src);
            let file = sm.get(id);
            let parsed = parse(file);
            assert!(
                !parsed.diagnostics.has_errors(),
                "{name}: {:?}",
                parsed.diagnostics
            );
            let checked = check(file, &parsed.ast);
            assert!(
                !checked.diagnostics.has_errors(),
                "{name}: {:?}",
                checked.diagnostics
            );

            let def_prog =
                compact_circuit::lower_to_circuits_with_options(&checked.program, tiers[0].1);
            let mut def_rows = Vec::new();
            for c in &def_prog.circuits {
                c.check_ledger_invariants().unwrap();
                let z = generate_zkir(c).unwrap();
                def_rows.push(analyze_model(&z.ir).rows);
            }

            for &(t_name, opts) in &tiers[1..] {
                let prog = compact_circuit::lower_to_circuits_with_options(&checked.program, opts);
                for (ci, c) in prog.circuits.iter().enumerate() {
                    c.check_ledger_invariants().unwrap_or_else(|e| {
                        panic!("{name}::{t_name}::{}: {e}", c.name);
                    });
                    let z = generate_zkir(c).unwrap_or_else(|e| {
                        panic!("{name}::{t_name}::{}: generate_zkir failed: {e}", c.name);
                    });
                    let m = analyze_model(&z.ir);
                    if name == "tier_showcase" && t_name == "O3+ledger" {
                        assert!(
                            m.rows < def_rows[ci],
                            "expected O3+ledger to strictly reduce rows on tier_showcase ({} -> {})",
                            def_rows[ci],
                            m.rows
                        );
                    }
                }
            }
        }
    }

    #[test]
    #[ignore = "long-running benchmark across examples and damp corpus"]
    fn benchmark_optimization_tiers() {
        use std::path::Path;

        let examples_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let mut files: Vec<(String, std::path::PathBuf)> = std::fs::read_dir(&examples_dir)
            .unwrap()
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "compact"))
            .map(|p| {
                (
                    format!("examples/{}", p.file_stem().unwrap().to_string_lossy()),
                    p,
                )
            })
            .collect();
        files.sort_by(|a, b| a.0.cmp(&b.0));

        let damp_bench = Path::new("/home/sho/io/damp/bench/compact");
        if damp_bench.is_dir() {
            let mut dfiles: Vec<_> = std::fs::read_dir(damp_bench)
                .unwrap()
                .filter_map(|e| e.ok())
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "compact"))
                .map(|p| {
                    (
                        format!("damp/{}", p.file_stem().unwrap().to_string_lossy()),
                        p,
                    )
                })
                .collect();
            dfiles.sort_by(|a, b| a.0.cmp(&b.0));
            files.extend(dfiles);
        }

        let tiers = [
            (
                "Default",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::Default,
                    ledger_opt: false,
                },
            ),
            (
                "O2",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O2,
                    ledger_opt: false,
                },
            ),
            (
                "O3",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O3,
                    ledger_opt: false,
                },
            ),
            (
                "O2+Ledger",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O2,
                    ledger_opt: true,
                },
            ),
            (
                "O3+Ledger",
                compact_circuit::OptOptions {
                    level: compact_circuit::OptLevel::O3,
                    ledger_opt: true,
                },
            ),
        ];

        println!(
            "| Circuit | Default (rows / k / instr) | O2 | O3 | O2+Ledger | O3+Ledger | Row Delta |"
        );
        println!("|---|---:|---:|---:|---:|---:|---:|");

        let mut total_default_rows = 0usize;
        let mut total_o2_rows = 0usize;
        let mut total_o3_rows = 0usize;
        let mut total_o2l_rows = 0usize;
        let mut total_o3l_rows = 0usize;

        for (label, path) in files {
            let Ok(src) = std::fs::read_to_string(&path) else {
                continue;
            };
            let mut sm = SourceMap::new();
            let id = sm.add_file(path.display().to_string(), src);
            let file = sm.get(id);
            let parsed = parse(file);
            if parsed.diagnostics.has_errors() {
                continue;
            }
            let checked = check(file, &parsed.ast);
            if checked.diagnostics.has_errors() {
                continue;
            }

            let progs: Vec<_> = tiers
                .iter()
                .map(|&(_, opts)| {
                    compact_circuit::lower_to_circuits_with_options(&checked.program, opts)
                })
                .collect();

            let count = progs[0].circuits.len();
            for ci in 0..count {
                let cname = &progs[0].circuits[ci].name;
                let mut metrics = Vec::with_capacity(tiers.len());
                let mut ok = true;
                for (ti, prog) in progs.iter().enumerate() {
                    let c = &prog.circuits[ci];
                    c.check_ledger_invariants().unwrap_or_else(|e| {
                        panic!(
                            "{label}::{cname} ({}): ledger invariant error: {e}",
                            tiers[ti].0
                        );
                    });
                    match generate_zkir(c) {
                        Ok(zk) => {
                            let m = analyze_model(&zk.ir);
                            metrics.push((m.rows, m.k, zk.ir.instructions.len()));
                        }
                        Err(e) => {
                            eprintln!("SKIP {label}::{cname} ({}): {e}", tiers[ti].0);
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    continue;
                }
                total_default_rows += metrics[0].0;
                total_o2_rows += metrics[1].0;
                total_o3_rows += metrics[2].0;
                total_o2l_rows += metrics[3].0;
                total_o3l_rows += metrics[4].0;
                let delta = metrics[4].0 as isize - metrics[0].0 as isize;
                println!(
                    "| `{label}::{cname}` | {} / {} / {} | {} / {} / {} | {} / {} / {} | {} / {} / {} | {} / {} / {} | {:+} |",
                    metrics[0].0,
                    metrics[0].1,
                    metrics[0].2,
                    metrics[1].0,
                    metrics[1].1,
                    metrics[1].2,
                    metrics[2].0,
                    metrics[2].1,
                    metrics[2].2,
                    metrics[3].0,
                    metrics[3].1,
                    metrics[3].2,
                    metrics[4].0,
                    metrics[4].1,
                    metrics[4].2,
                    delta
                );
            }
        }
        println!(
            "| **TOTAL** | **{total_default_rows}** | **{total_o2_rows}** | **{total_o3_rows}** | **{total_o2l_rows}** | **{total_o3l_rows}** | **{:+}** |",
            total_o3l_rows as isize - total_default_rows as isize
        );
    }

    #[test]
    fn guarded_cast_constrain_bits_succeeds_in_untaken_branches() {
        use midnight_transient_crypto::curve::Fr;
        use midnight_transient_crypto::proofs::{KeyLocation, ProofPreimage};
        use midnight_zkir::Instruction;
        use midnight_zkir::ir::Operand;
        use std::borrow::Cow;

        let cases: &[(&str, &str)] = &[
            (
                "if_else_cast",
                r#"
                ledger sink: Field;
                export circuit test(cond: Boolean, big: Field): Uint<8> {
                  sink = 1;
                  if (cond) {
                    return disclose(big as Uint<8>);
                  } else {
                    return 0 as Uint<8>;
                  }
                }
                "#,
            ),
            (
                "ternary_cast",
                r#"
                ledger sink: Field;
                export circuit test(cond: Boolean, big: Field): Uint<8> {
                  sink = 1;
                  return cond ? disclose(big as Uint<8>) : (0 as Uint<8>);
                }
                "#,
            ),
            (
                "early_return_cast",
                r#"
                ledger sink: Field;
                export circuit test(cond: Boolean, big: Field): Uint<8> {
                  sink = 1;
                  if (!cond) {
                    return 0 as Uint<8>;
                  }
                  return disclose(big as Uint<8>);
                }
                "#,
            ),
            (
                "pure_helper_cast",
                r#"
                ledger sink: Field;
                pure circuit narrow(x: Field): Uint<8> {
                  return x as Uint<8>;
                }
                export circuit test(cond: Boolean, big: Field): Uint<8> {
                  sink = 1;
                  if (cond) {
                    return disclose(narrow(big));
                  } else {
                    return 0 as Uint<8>;
                  }
                }
                "#,
            ),
            (
                "cast_then_less_than_in_untaken_branch",
                r#"
                ledger sink: Field;
                export circuit test(cond: Boolean, big: Field): Uint<8> {
                  sink = 1;
                  if (cond) {
                    const x: Uint<8> = big as Uint<8>;
                    assert(x < 200, "too big");
                    return disclose(x);
                  } else {
                    return 0 as Uint<8>;
                  }
                }
                "#,
            ),
        ];

        let tiers = [
            compact_circuit::OptOptions {
                level: compact_circuit::OptLevel::Default,
                ledger_opt: false,
            },
            compact_circuit::OptOptions {
                level: compact_circuit::OptLevel::O2,
                ledger_opt: false,
            },
            compact_circuit::OptOptions {
                level: compact_circuit::OptLevel::O3,
                ledger_opt: false,
            },
        ];

        for &(label, src) in cases {
            let mut sm = SourceMap::new();
            let id = sm.add_file(format!("{label}.compact"), src);
            let file = sm.get(id);
            let parsed = parse(file);
            assert!(
                !parsed.diagnostics.has_errors(),
                "{label}: {:?}",
                parsed.diagnostics
            );
            let checked = check(file, &parsed.ast);
            assert!(
                !checked.diagnostics.has_errors(),
                "{label}: {:?}",
                checked.diagnostics
            );

            for opts in tiers {
                let prog = compact_circuit::lower_to_circuits_with_options(&checked.program, opts);
                assert_eq!(prog.circuits.len(), 1, "{label}");
                let z = generate_zkir(&prog.circuits[0]).unwrap();
                let mut ir = z.ir;
                ir.do_communications_commitment = false;

                // Collect the constant `sink = 1;` Impact transcript inputs emitted by `ir`.
                let public_transcript_inputs: Vec<Fr> = ir
                    .instructions
                    .iter()
                    .flat_map(|instr| match instr {
                        Instruction::Impact { inputs, .. } => inputs
                            .iter()
                            .map(|op| match op {
                                Operand::Immediate(v) => *v,
                                other => panic!("expected immediate impact operand, got {other:?}"),
                            })
                            .collect::<Vec<_>>(),
                        _ => Vec::new(),
                    })
                    .collect();

                let run = |cond: u64, big: u64| {
                    let preimage = ProofPreimage {
                        inputs: vec![Fr::from(cond), Fr::from(big)],
                        private_transcript: vec![],
                        public_transcript_inputs: public_transcript_inputs.clone(),
                        public_transcript_outputs: vec![],
                        binding_input: Fr::from(0u64),
                        communications_commitment: None,
                        key_location: KeyLocation(Cow::Borrowed("test")),
                    };
                    preimage.check(&ir)
                };

                // Untaken branch with big = 300 (> 255) must succeed.
                run(0, 300).unwrap_or_else(|e| {
                    panic!("{label} ({opts:?}): untaken branch with big=300 failed: {e}")
                });

                // Taken branch with big = 42 (fits in Uint<8>) must succeed.
                run(1, 42).unwrap_or_else(|e| {
                    panic!("{label} ({opts:?}): taken branch with big=42 failed: {e}")
                });

                // Taken branch with big = 300 (> 255) must fail constrain_bits(8).
                let err = run(1, 300).expect_err(&format!(
                    "{label} ({opts:?}): taken branch with big=300 unexpectedly succeeded"
                ));
                assert!(
                    err.to_string().contains("Bit bound failed"),
                    "{label} ({opts:?}): unexpected error for big=300 in taken branch: {err}"
                );
            }
        }

        // Also verify `Field as Bytes<1>` in an untaken branch succeeds when big = 300.
        let bytes_cast_src = r#"
            ledger sink: Field;
            export circuit test(cond: Boolean, big: Field): Bytes<1> {
              sink = 1;
              if (cond) {
                return disclose(big as Bytes<1>);
              } else {
                return default<Bytes<1>>;
              }
            }
        "#;
        let mut sm = SourceMap::new();
        let id = sm.add_file("bytes_cast.compact", bytes_cast_src);
        let file = sm.get(id);
        let parsed = parse(file);
        assert!(!parsed.diagnostics.has_errors(), "{:?}", parsed.diagnostics);
        let checked = check(file, &parsed.ast);
        assert!(
            !checked.diagnostics.has_errors(),
            "{:?}",
            checked.diagnostics
        );
        for opts in tiers {
            let prog = compact_circuit::lower_to_circuits_with_options(&checked.program, opts);
            let z = generate_zkir(&prog.circuits[0]).unwrap();
            let mut ir = z.ir;
            ir.do_communications_commitment = false;
            let public_transcript_inputs: Vec<Fr> = ir
                .instructions
                .iter()
                .flat_map(|instr| match instr {
                    Instruction::Impact { inputs, .. } => inputs
                        .iter()
                        .map(|op| match op {
                            Operand::Immediate(v) => *v,
                            other => panic!("expected immediate impact operand, got {other:?}"),
                        })
                        .collect::<Vec<_>>(),
                    _ => Vec::new(),
                })
                .collect();
            let run = |cond: u64, big: u64| {
                ProofPreimage {
                    inputs: vec![Fr::from(cond), Fr::from(big)],
                    private_transcript: vec![],
                    public_transcript_inputs: public_transcript_inputs.clone(),
                    public_transcript_outputs: vec![],
                    binding_input: Fr::from(0u64),
                    communications_commitment: None,
                    key_location: KeyLocation(Cow::Borrowed("test")),
                }
                .check(&ir)
            };
            run(0, 300).unwrap_or_else(|e| panic!("bytes_cast ({opts:?}) untaken failed: {e}"));
            run(1, 42).unwrap_or_else(|e| panic!("bytes_cast ({opts:?}) taken valid failed: {e}"));
            let err = run(1, 300).expect_err("bytes_cast taken overflow must fail");
            assert!(
                err.to_string().contains("Bit bound failed"),
                "bytes_cast unexpected error: {err}"
            );
        }
    }

    #[test]
    fn uint_sub_underflow_downcast_and_bytes0_cast_zkir_soundness() {
        use midnight_transient_crypto::curve::Fr;
        use midnight_transient_crypto::proofs::{KeyLocation, ProofPreimage};
        use midnight_zkir::Instruction;
        use midnight_zkir::ir::Operand;
        use std::borrow::Cow;

        let compile_and_check = |name: &str, src: &str, inputs: Vec<u64>| {
            let mut sm = SourceMap::new();
            let id = sm.add_file(format!("{name}.compact"), src);
            let file = sm.get(id);
            let parsed = parse(file);
            assert!(
                !parsed.diagnostics.has_errors(),
                "{name}: {:?}",
                parsed.diagnostics
            );
            let checked = check(file, &parsed.ast);
            assert!(
                !checked.diagnostics.has_errors(),
                "{name}: {:?}",
                checked.diagnostics
            );
            let prog = compact_circuit::lower_to_circuits(&checked.program);
            assert_eq!(prog.circuits.len(), 1, "{name}");
            let z = generate_zkir(&prog.circuits[0]).unwrap();
            let mut ir = z.ir;
            ir.do_communications_commitment = false;
            let public_transcript_inputs: Vec<Fr> = ir
                .instructions
                .iter()
                .flat_map(|instr| match instr {
                    Instruction::Impact { inputs, .. } => inputs
                        .iter()
                        .map(|op| match op {
                            Operand::Immediate(v) => *v,
                            other => panic!("expected immediate impact operand, got {other:?}"),
                        })
                        .collect::<Vec<_>>(),
                    _ => Vec::new(),
                })
                .collect();
            ProofPreimage {
                inputs: inputs.into_iter().map(Fr::from).collect(),
                private_transcript: vec![],
                public_transcript_inputs,
                public_transcript_outputs: vec![],
                binding_input: Fr::from(0u64),
                communications_commitment: None,
                key_location: KeyLocation(Cow::Borrowed("test")),
            }
            .check(&ir)
        };

        // 1. Uint subtraction underflow traps when a < b, succeeds when a >= b.
        let sub_src = r#"
            ledger sink: Field;
            export circuit sub_u8(a: Uint<8>, b: Uint<8>): Uint<8> {
              sink = 1;
              return disclose(a - b);
            }
        "#;
        compile_and_check("sub_ok", sub_src, vec![5, 2]).expect("5 - 2 must succeed");
        compile_and_check("sub_zero", sub_src, vec![5, 5]).expect("5 - 5 must succeed");
        let err = compile_and_check("sub_underflow", sub_src, vec![2, 5])
            .expect_err("2 - 5 on Uint<8> must fail on underflow");
        assert!(
            err.to_string().contains("negative") || err.to_string().contains("assert"),
            "unexpected underflow error: {err}"
        );

        // Guarded Uint subtraction in an untaken branch must succeed even when a < b.
        let guarded_sub_src = r#"
            ledger sink: Field;
            export circuit sub_if(cond: Boolean, a: Uint<8>, b: Uint<8>): Uint<8> {
              sink = 1;
              if (cond) {
                return disclose(a - b);
              } else {
                return 0 as Uint<8>;
              }
            }
        "#;
        compile_and_check("guarded_sub_untaken", guarded_sub_src, vec![0, 2, 5])
            .expect("untaken 2 - 5 must succeed");
        compile_and_check("guarded_sub_taken_ok", guarded_sub_src, vec![1, 5, 2])
            .expect("taken 5 - 2 must succeed");
        assert!(
            compile_and_check("guarded_sub_taken_fail", guarded_sub_src, vec![1, 2, 5]).is_err(),
            "taken 2 - 5 must fail"
        );

        // 2. Uint downcast from Uint<16> / widened (Uint<8> + Uint<8>) to Uint<8> enforces constrain_bits(8).
        let downcast_src = r#"
            ledger sink: Field;
            export circuit narrow(x: Uint<16>): Uint<8> {
              sink = 1;
              return disclose(x as Uint<8>);
            }
        "#;
        compile_and_check("downcast_ok", downcast_src, vec![200]).expect("200 as Uint<8> ok");
        let err = compile_and_check("downcast_fail", downcast_src, vec![300])
            .expect_err("300 as Uint<8> must fail");
        assert!(
            err.to_string().contains("Bit bound failed"),
            "unexpected downcast error: {err}"
        );

        let add_downcast_src = r#"
            ledger sink: Field;
            export circuit add_narrow(a: Uint<8>, b: Uint<8>): Uint<8> {
              sink = 1;
              return disclose((a + b) as Uint<8>);
            }
        "#;
        compile_and_check("add_narrow_ok", add_downcast_src, vec![100, 155])
            .expect("100 + 155 fits in Uint<8>");
        let err = compile_and_check("add_narrow_fail", add_downcast_src, vec![200, 100])
            .expect_err("200 + 100 as Uint<8> must fail");
        assert!(
            err.to_string().contains("Bit bound failed"),
            "unexpected add_narrow error: {err}"
        );

        // 4. Bytes<0> as Field and Bytes<0> as Uint<8> lower to 1 wire (0x00), never panic or produce invalid ZKIR.
        let bytes0_src = r#"
            ledger sink: Field;
            export circuit b0(b: Bytes<0>): [Field, Uint<8>] {
              sink = 1;
              const f: Field = b as Field;
              const u: Uint<8> = b as Uint<8>;
              assert(f == 0, "b0 field == 0");
              assert(u == 0, "b0 uint == 0");
              return [disclose(f), disclose(u)];
            }
        "#;
        compile_and_check("bytes0_cast", bytes0_src, vec![])
            .expect("Bytes<0> as Field / Uint<8> must pass midnight-zkir");
    }
}
