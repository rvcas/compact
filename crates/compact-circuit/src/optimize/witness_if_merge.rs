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

//! Merge complementary guarded `Witness` calls of the same target/signature into one
//! unconditional `Witness { guard: 1 }` call (`Damp/Optimize/WitnessIfMerge.lean`).

use std::collections::HashSet;

use super::bounds::BoundsState;
use super::simplify::simplify;
use super::ssa::{DefMap, alloc_var, defined_vars, visit_instr_uses};
use crate::{
    CircuitInstr, CircuitVal, ProofCircuit, TypedVal, WireConstraint, WireType, WitnessOut,
    WitnessTarget,
};

const MERGE_WINDOW: usize = 80;

fn constraint_holds_zero(c: WireConstraint) -> bool {
    match c {
        WireConstraint::None
        | WireConstraint::Zero
        | WireConstraint::Boolean
        | WireConstraint::Bits(_) => true,
        WireConstraint::LessThan { upper, .. } => upper > 0,
    }
}

fn guard_implies(wg: &CircuitVal, g1: &CircuitVal, circuit: &ProofCircuit, defs: &DefMap) -> bool {
    let rw = defs.resolve_val(circuit, wg);
    let rg = defs.resolve_val(circuit, g1);
    if rw == rg {
        return true;
    }
    if let CircuitVal::Var(v) = rw
        && let Some(instr) = defs.def_instr(circuit, v)
    {
        return match instr {
            CircuitInstr::CondSelect { bit, a, b, .. } => {
                if b.is_const_false() {
                    defs.resolve_val(circuit, bit) == rg || defs.resolve_val(circuit, a) == rg
                } else if a.is_const_false() {
                    defs.resolve_val(circuit, b) == rg
                } else {
                    false
                }
            }
            CircuitInstr::Mul { a, b, .. } => {
                defs.resolve_val(circuit, a) == rg || defs.resolve_val(circuit, b) == rg
            }
            _ => false,
        };
    }
    false
}

fn is_isolated_target(target: &WitnessTarget) -> bool {
    matches!(
        target,
        WitnessTarget::Native(
            compact_hir::NativeWitnessKind::OwnPublicKey
                | compact_hir::NativeWitnessKind::CreateZswapInput
        ) | WitnessTarget::ContractCall { .. }
    )
}

fn val_vars(v: &CircuitVal, set: &mut HashSet<u32>) {
    if let CircuitVal::Var(var) = v {
        set.insert(var.id);
    }
}

#[allow(clippy::too_many_arguments)]
fn can_commute_past(
    ledger_mode: bool,
    u: &CircuitInstr,
    g1_vars: &HashSet<u32>,
    s2_uses: &HashSet<u32>,
    s2_binds: &HashSet<u32>,
    g1: &CircuitVal,
    target2: &WitnessTarget,
    circuit: &ProofCircuit,
    defs: &DefMap,
) -> bool {
    let mut u_uses = HashSet::new();
    visit_instr_uses(u, |v| val_vars(v, &mut u_uses));
    if u_uses.iter().any(|id| s2_binds.contains(id)) {
        return false;
    }
    let u_binds: HashSet<u32> = defined_vars(u).into_iter().map(|v| v.id).collect();
    if u_binds
        .iter()
        .any(|id| g1_vars.contains(id) || s2_uses.contains(id) || s2_binds.contains(id))
    {
        return false;
    }
    match u {
        CircuitInstr::Witness { guard, .. } => guard_implies(guard, g1, circuit, defs),
        CircuitInstr::Ledger { guard, .. } => {
            guard_implies(guard, g1, circuit, defs) || (ledger_mode && is_isolated_target(target2))
        }
        CircuitInstr::Output { .. } => false,
        _ => true,
    }
}

fn run_witness_if_merge(circuit: &mut ProofCircuit, ledger_mode: bool) {
    let mut changed_any = false;
    for _ in 0..8 {
        if !merge_once(circuit, ledger_mode) {
            break;
        }
        changed_any = true;
    }
    if changed_any {
        simplify(circuit);
    }
}

fn merge_once(circuit: &mut ProofCircuit, ledger_mode: bool) -> bool {
    let snapshot = circuit.clone();
    let defs = DefMap::build(&snapshot);
    let bounds = BoundsState::from_circuit(&snapshot);

    let instrs = &snapshot.instructions;
    for i in 0..instrs.len() {
        let CircuitInstr::Witness {
            guard: g1,
            target: t1,
            args: args1,
            ret_type: rt1,
            outs: outs1,
            host_outs: ho1,
        } = &instrs[i]
        else {
            continue;
        };
        if outs1.is_empty()
            || !ho1.is_empty()
            || !bounds.is_bit(g1)
            || !bounds.is_val_total(&snapshot, &defs, g1)
            || !outs1
                .iter()
                .all(|o| o.val_t == WireType::Native && constraint_holds_zero(o.constraint))
            || !args1.iter().all(|a| {
                a.host_vars.is_empty()
                    && a.wires
                        .iter()
                        .all(|w| bounds.is_val_total(&snapshot, &defs, w))
            })
        {
            continue;
        }

        let mut g1_vars = HashSet::new();
        val_vars(g1, &mut g1_vars);

        let limit = (i + 1 + MERGE_WINDOW).min(instrs.len());
        let mut found_j: Option<usize> = None;
        for j in (i + 1)..limit {
            if let CircuitInstr::Witness {
                guard: g2,
                target: t2,
                args: args2,
                ret_type: rt2,
                outs: outs2,
                host_outs: ho2,
            } = &instrs[j]
            {
                let sig_ok = t1 == t2
                    && rt1 == rt2
                    && ho2.is_empty()
                    && outs1.len() == outs2.len()
                    && outs1.iter().zip(outs2.iter()).all(|(a, b)| {
                        a.val_t == b.val_t && a.constraint == b.constraint && a.var != b.var
                    })
                    && args1.len() == args2.len()
                    && args1.iter().zip(args2.iter()).all(|(a, b)| {
                        a.ty == b.ty && a.wires.len() == b.wires.len() && b.host_vars.is_empty()
                    });
                if sig_ok
                    && defs.is_negation_of(&snapshot, g1, g2)
                    && args2.iter().all(|a| {
                        a.wires
                            .iter()
                            .all(|w| bounds.is_val_total(&snapshot, &defs, w))
                    })
                {
                    let mux_count: usize = args1
                        .iter()
                        .zip(args2.iter())
                        .map(|(a, b)| {
                            a.wires
                                .iter()
                                .zip(b.wires.iter())
                                .filter(|(x, y)| x != y)
                                .count()
                        })
                        .sum();
                    if mux_count < outs1.len() {
                        let mut s2_uses = HashSet::new();
                        visit_instr_uses(&instrs[j], |v| val_vars(v, &mut s2_uses));
                        let s2_binds: HashSet<u32> = outs2.iter().map(|o| o.var.id).collect();
                        let mid_ok = instrs[(i + 1)..j].iter().all(|u| {
                            can_commute_past(
                                ledger_mode,
                                u,
                                &g1_vars,
                                &s2_uses,
                                &s2_binds,
                                g1,
                                t2,
                                &snapshot,
                                &defs,
                            )
                        });
                        if mid_ok {
                            found_j = Some(j);
                            break;
                        }
                    }
                }
            }
        }

        if let Some(j) = found_j {
            let CircuitInstr::Witness {
                args: args2,
                outs: outs2,
                ..
            } = &instrs[j]
            else {
                unreachable!();
            };

            let mut out = Vec::with_capacity(instrs.len() + outs1.len() * 2 + 4);
            out.extend(instrs[..i].iter().cloned());

            let mut muxed_args = Vec::with_capacity(args1.len());
            for (a1, a2) in args1.iter().zip(args2.iter()) {
                let mut wires = Vec::with_capacity(a1.wires.len());
                for (w1, w2) in a1.wires.iter().zip(a2.wires.iter()) {
                    if w1 == w2 {
                        wires.push(w1.clone());
                    } else {
                        let mv = alloc_var(circuit, "wim_arg");
                        out.push(CircuitInstr::CondSelect {
                            bit: g1.clone(),
                            a: w1.clone(),
                            b: w2.clone(),
                            output: mv,
                        });
                        wires.push(CircuitVal::Var(mv));
                    }
                }
                muxed_args.push(TypedVal {
                    ty: a1.ty.clone(),
                    wires,
                    host_vars: Vec::new(),
                });
            }

            let mut fresh_outs = Vec::with_capacity(outs1.len());
            for o in outs1 {
                let fv = alloc_var(circuit, "wim_out");
                fresh_outs.push(WitnessOut {
                    var: fv,
                    val_t: o.val_t,
                    constraint: o.constraint,
                });
            }

            out.push(CircuitInstr::Witness {
                guard: CircuitVal::TRUE,
                target: t1.clone(),
                args: muxed_args,
                ret_type: rt1.clone(),
                outs: fresh_outs.clone(),
                host_outs: Vec::new(),
            });

            for (o1, fo) in outs1.iter().zip(fresh_outs.iter()) {
                out.push(CircuitInstr::CondSelect {
                    bit: g1.clone(),
                    a: CircuitVal::Var(fo.var),
                    b: CircuitVal::FALSE,
                    output: o1.var,
                });
            }
            for (o2, fo) in outs2.iter().zip(fresh_outs.iter()) {
                out.push(CircuitInstr::CondSelect {
                    bit: g1.clone(),
                    a: CircuitVal::FALSE,
                    b: CircuitVal::Var(fo.var),
                    output: o2.var,
                });
            }

            out.extend(instrs[(i + 1)..j].iter().cloned());
            out.extend(instrs[(j + 1)..].iter().cloned());
            circuit.instructions = out;
            return true;
        }
    }
    false
}

/// Merge complementary guarded `Witness` calls (`--O3`).
pub fn witness_if_merge(circuit: &mut ProofCircuit) {
    run_witness_if_merge(circuit, false);
}

/// Merge complementary guarded `Witness` calls allowing isolated witnesses across `Ledger`s
/// (`--O3 --ledger-opt`).
pub fn witness_if_merge_ledger(circuit: &mut ProofCircuit) {
    run_witness_if_merge(circuit, true);
}
