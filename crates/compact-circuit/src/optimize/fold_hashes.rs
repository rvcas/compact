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

//! Compile-time constant folding for `DivModPowerOfTwo`, `TransientHash`, and `PersistentHash`
//! (`Damp/Optimize/FoldHashes.lean`).

use std::collections::HashMap;

use super::field::{
    bytes_to_two_natives, circuit_val_to_fr, eval_persistent_hash, eval_transient_hash,
    fr_div_mod_pow2, fr_to_circuit_val,
};
use super::simplify::simplify;
use super::ssa::{DefMap, visit_instr_uses};
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Fold constant `DivModPowerOfTwo` when `bits <= 248`.
pub fn fold_divmod(circuit: &mut ProofCircuit) {
    let defs = DefMap::build(circuit);
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for instr in orig {
        if let CircuitInstr::DivModPowerOfTwo {
            val,
            bits,
            quotient,
            remainder,
        } = &instr
            && *bits <= 248
        {
            let rv = defs.resolve_val(circuit, val);
            if let Some(fv) = circuit_val_to_fr(&rv) {
                let (q, r) = fr_div_mod_pow2(fv, *bits);
                out.push(CircuitInstr::Copy {
                    val: fr_to_circuit_val(q),
                    output: *quotient,
                });
                out.push(CircuitInstr::Copy {
                    val: fr_to_circuit_val(r),
                    output: *remainder,
                });
                changed = true;
                continue;
            }
        }
        out.push(instr);
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}

/// Fold constant `DivModPowerOfTwo`, `TransientHash`, and `PersistentHash` (`--O3`).
///
/// For `PersistentHash { alignment, inputs, output: bytes_var }`, computes SHA-256 over the
/// Midnight FAB binary representation (`eval_persistent_hash`) and folds downstream
/// `BytesIntoNatives { bytes: bytes_var, outputs: [lo, hi] }` into `(lo, hi)` constants.
pub fn fold_hashes(circuit: &mut ProofCircuit) {
    fold_divmod(circuit);

    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);

    // Check which `bytes_var` outputs of constant `PersistentHash` are consumed ONLY by `BytesIntoNatives`.
    let mut non_bin_uses: HashMap<u32, bool> = HashMap::new();
    for instr in &snapshot.instructions {
        if let CircuitInstr::BytesIntoNatives { outputs, .. } = instr
            && outputs.len() == 2
        {
            continue;
        }
        visit_instr_uses(instr, |v| {
            if let CircuitVal::Var(var) = v {
                non_bin_uses.insert(var.id, true);
            }
        });
    }

    let mut folded_digests: HashMap<u32, [u8; 32]> = HashMap::new();
    for instr in &snapshot.instructions {
        if let CircuitInstr::PersistentHash {
            alignment,
            inputs,
            output,
        } = instr
            && let Some(frs) = inputs
                .iter()
                .map(|v| circuit_val_to_fr(&defs.resolve_val(&snapshot, v)))
                .collect::<Option<Vec<_>>>()
            && let Some(digest) = eval_persistent_hash(alignment, &frs)
        {
            folded_digests.insert(output.id, digest);
        }
    }

    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());
    let mut changed = false;

    for instr in orig {
        match &instr {
            CircuitInstr::TransientHash { inputs, output } => {
                if let Some(frs) = inputs
                    .iter()
                    .map(|v| circuit_val_to_fr(&defs.resolve_val(&snapshot, v)))
                    .collect::<Option<Vec<_>>>()
                {
                    let h = eval_transient_hash(&frs);
                    out.push(CircuitInstr::Copy {
                        val: fr_to_circuit_val(h),
                        output: *output,
                    });
                    changed = true;
                    continue;
                }
            }
            CircuitInstr::PersistentHash { output, .. } => {
                if folded_digests.contains_key(&output.id) && !non_bin_uses.contains_key(&output.id)
                {
                    // Safe to drop because every consumer is a 2-output `BytesIntoNatives` below.
                    changed = true;
                    continue;
                }
            }
            CircuitInstr::BytesIntoNatives { bytes, outputs } if outputs.len() == 2 => {
                if let Some(digest) = folded_digests.get(&bytes.id) {
                    let (lo, hi) = bytes_to_two_natives(digest);
                    out.push(CircuitInstr::Copy {
                        val: lo,
                        output: outputs[0],
                    });
                    out.push(CircuitInstr::Copy {
                        val: hi,
                        output: outputs[1],
                    });
                    changed = true;
                    continue;
                }
            }
            _ => {}
        }
        out.push(instr);
    }

    circuit.instructions = out;
    if changed {
        simplify(circuit);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AlignmentAtom, CircuitVar, WireType};

    #[test]
    fn folds_constant_persistent_and_transient_hashes() {
        let b = CircuitVar { id: 0 };
        let lo = CircuitVar { id: 1 };
        let hi = CircuitVar { id: 2 };
        let th = CircuitVar { id: 3 };
        let mut c = ProofCircuit {
            name: "t".into(),
            var_names: vec!["b".into(), "lo".into(), "hi".into(), "th".into()],
            params: vec![],
            ret_type: compact_hir::Type::Boolean,
            ret_host_vars: vec![],
            inputs: vec![],
            output_types: vec![WireType::Native, WireType::Native, WireType::Native],
            opt_level: super::super::OptLevel::O3,
            ledger_optimized: false,
            instructions: vec![
                CircuitInstr::PersistentHash {
                    alignment: vec![AlignmentAtom::Bytes(1)],
                    inputs: vec![CircuitVal::Imm(7)],
                    output: b,
                },
                CircuitInstr::BytesIntoNatives {
                    bytes: b,
                    outputs: vec![lo, hi],
                },
                CircuitInstr::TransientHash {
                    inputs: vec![CircuitVal::Imm(1), CircuitVal::Imm(2)],
                    output: th,
                },
                CircuitInstr::Output {
                    vals: vec![
                        CircuitVal::Var(hi),
                        CircuitVal::Var(lo),
                        CircuitVal::Var(th),
                    ],
                },
            ],
        };

        fold_hashes(&mut c);
        assert_eq!(c.instructions.len(), 1);
        assert!(matches!(c.instructions[0], CircuitInstr::Output { .. }));
    }
}
