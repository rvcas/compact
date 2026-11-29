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

//! Push `CondSelect` inside matching `DivModPowerOfTwo` (and underlying `TransientHash`)
//! (`Damp/Optimize/ShareDivmod.lean`).

use super::choose::choose_cheaper;
use super::forward::forward_opt;
use super::simplify::simplify;
use super::ssa::{DefMap, alloc_var};
use crate::{CircuitInstr, CircuitVal, ProofCircuit};

/// Push `CondSelect(c, divmod(a1).q, divmod(a2).q)` into `divmod(CondSelect(c, a1, a2))`
/// (and similarly for matching-output remainder selects or nested `TransientHash` inputs), keeping
/// the result only if estimated ZKIR cost drops.
pub fn share_divmod(circuit: &mut ProofCircuit) {
    choose_cheaper(circuit, |c| {
        share_divmod_inner(c);
        simplify(c);
        forward_opt(c);
    });
}

fn share_divmod_inner(circuit: &mut ProofCircuit) {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let orig = std::mem::take(&mut circuit.instructions);
    let mut out = Vec::with_capacity(orig.len());

    for instr in orig {
        if let CircuitInstr::CondSelect { bit, a, b, output } = &instr {
            let ra = defs.resolve_val(&snapshot, a);
            let rb = defs.resolve_val(&snapshot, b);
            if let (CircuitVal::Var(va), CircuitVal::Var(vb)) = (ra, rb)
                && let (
                    Some(CircuitInstr::DivModPowerOfTwo {
                        val: v1,
                        bits: b1,
                        quotient: q1,
                        remainder: r1,
                    }),
                    Some(CircuitInstr::DivModPowerOfTwo {
                        val: v2,
                        bits: b2,
                        quotient: q2,
                        remainder: r2,
                    }),
                ) = (defs.def_instr(&snapshot, va), defs.def_instr(&snapshot, vb))
            {
                let pick_quot = va == *q1 && vb == *q2;
                let pick_rem = va == *r1 && vb == *r2;
                if b1 == b2 && v1 != v2 && (pick_quot || pick_rem) {
                    // Also push inside `TransientHash` if both `v1` and `v2` are `TransientHash`es!
                    let merged_val = match (v1, v2) {
                        (CircuitVal::Var(hv1), CircuitVal::Var(hv2)) => {
                            if let (
                                Some(CircuitInstr::TransientHash { inputs: in1, .. }),
                                Some(CircuitInstr::TransientHash { inputs: in2, .. }),
                            ) = (
                                defs.def_instr(&snapshot, *hv1),
                                defs.def_instr(&snapshot, *hv2),
                            ) {
                                let diffs =
                                    in1.iter().zip(in2.iter()).filter(|(x, y)| x != y).count();
                                if in1.len() == in2.len() && diffs > 0 && diffs <= 8 {
                                    let mut sel_ins = Vec::with_capacity(in1.len());
                                    for (x, y) in in1.iter().zip(in2.iter()) {
                                        if x == y {
                                            sel_ins.push(x.clone());
                                        } else {
                                            let sv = alloc_var(circuit, "dm_hin");
                                            out.push(CircuitInstr::CondSelect {
                                                bit: bit.clone(),
                                                a: x.clone(),
                                                b: y.clone(),
                                                output: sv,
                                            });
                                            sel_ins.push(CircuitVal::Var(sv));
                                        }
                                    }
                                    let hv = alloc_var(circuit, "dm_h");
                                    out.push(CircuitInstr::TransientHash {
                                        inputs: sel_ins,
                                        output: hv,
                                    });
                                    CircuitVal::Var(hv)
                                } else {
                                    let sv = alloc_var(circuit, "dm_sel");
                                    out.push(CircuitInstr::CondSelect {
                                        bit: bit.clone(),
                                        a: v1.clone(),
                                        b: v2.clone(),
                                        output: sv,
                                    });
                                    CircuitVal::Var(sv)
                                }
                            } else {
                                let sv = alloc_var(circuit, "dm_sel");
                                out.push(CircuitInstr::CondSelect {
                                    bit: bit.clone(),
                                    a: v1.clone(),
                                    b: v2.clone(),
                                    output: sv,
                                });
                                CircuitVal::Var(sv)
                            }
                        }
                        _ => {
                            let sv = alloc_var(circuit, "dm_sel");
                            out.push(CircuitInstr::CondSelect {
                                bit: bit.clone(),
                                a: v1.clone(),
                                b: v2.clone(),
                                output: sv,
                            });
                            CircuitVal::Var(sv)
                        }
                    };

                    let unused = alloc_var(circuit, "dm_unused");
                    let (quotient, remainder) = if pick_quot {
                        (*output, unused)
                    } else {
                        (unused, *output)
                    };
                    out.push(CircuitInstr::DivModPowerOfTwo {
                        val: merged_val,
                        bits: *b1,
                        quotient,
                        remainder,
                    });
                    continue;
                }
            }
        }
        out.push(instr);
    }

    circuit.instructions = out;
}
