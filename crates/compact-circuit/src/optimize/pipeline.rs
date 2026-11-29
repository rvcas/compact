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

//! Optimization pass pipelines mirroring `Damp/Optimize/Pipeline.lean` (`Default`, `O2`, `O3`,
//! `--ledger-opt`).

use super::{
    OptLevel, OptOptions, algebra, assert_eq, assert_split, assert_zero, asserts, backward_check,
    bool_fold, bool_norm, bounds2, commute, dead_phash, dead_phash_expr, default, fold_hashes,
    forward, guard_imply, guard_phash, guard_select, hash_bounds, hash_ranges, ledger,
    merge_checks, range_or, share_branch_op, share_branch_phash, share_divmod, share_hashes,
    simplify, witness_if_merge, zero_ledger,
};
use crate::ProofCircuit;

/// Run Damp's `fullPasses` (`--O2`).
pub fn run_full_passes(circuit: &mut ProofCircuit) {
    simplify::simplify(circuit);
    fold_hashes::fold_divmod(circuit);
    assert_eq::assert_eq(circuit);
    asserts::asserts(circuit);
    merge_checks::merge_checks(circuit);
    simplify::simplify(circuit);
    bounds2::bounds2(circuit);
    simplify::simplify(circuit);
    algebra::algebra(circuit);
    forward::forward_opt(circuit);
    forward::forward_all_opt(circuit);
    bool_norm::bool_norm(circuit);
    assert_split::assert_split(circuit);
    assert_eq::assert_eq(circuit);
    simplify::simplify(circuit);
    commute::commute_opt(circuit);
    assert_zero::assert_zero(circuit);
    default::run_cleanup(circuit);
}

/// Run Damp's `maxPasses` (`--O3`).
pub fn run_max_passes(circuit: &mut ProofCircuit) {
    simplify::simplify(circuit);
    fold_hashes::fold_hashes(circuit);
    run_full_passes(circuit);
    witness_if_merge::witness_if_merge(circuit);
    assert_split::assert_split_max(circuit);
    bool_fold::bool_fold(circuit);
    share_hashes::share_selects(circuit);
    share_hashes::share_guarded(circuit);
    forward::forward_phash(circuit);
    share_branch_phash::share_branch_phash(circuit);
    share_branch_op::share_branch_op(circuit);
    guard_select::guard_select(circuit);
    guard_imply::guard_imply(circuit);
    witness_if_merge::witness_if_merge(circuit);
    share_divmod::share_divmod(circuit);
    share_hashes::share_selects(circuit);
    guard_phash::guard_phash(circuit);
    zero_ledger::zero_ledger_phash(circuit);
    dead_phash::dead_phash(circuit);
    dead_phash_expr::dead_phash_expr(circuit);
    hash_bounds::hash_bounds(circuit);
    bounds2::bounds2(circuit);
    range_or::range_or(circuit);
    simplify::simplify(circuit);
    hash_ranges::hash_ranges(circuit);
    backward_check::backward_check(circuit);
    guard_select::simp_guarded_eq_no_hash(circuit);
    simplify::simplify(circuit);
    default::run_cleanup(circuit);
}

fn check_ledger(circuit: &ProofCircuit, pass_name: &str) {
    debug_assert!(
        circuit.check_ledger_invariants().is_ok(),
        "ledger invariant broken after {pass_name}: {:?}",
        circuit.check_ledger_invariants()
    );
}

/// Run Damp's `ledgerPasses` (`--ledger-opt` at `Default`/`O2`).
pub fn run_ledger_passes(circuit: &mut ProofCircuit) {
    ledger::reuse::ledger_reuse(circuit);
    check_ledger(circuit, "ledger_reuse");
    run_full_passes(circuit);
    check_ledger(circuit, "run_full_passes");
    ledger::dead_store::ledger_dead_store(circuit);
    check_ledger(circuit, "ledger_dead_store");
    ledger::hoist::ledger_hoist(circuit);
    check_ledger(circuit, "ledger_hoist");
    ledger::merge::ledger_merge(circuit);
    check_ledger(circuit, "ledger_merge");
}

/// Run Damp's `ledgerMaxPasses` (`--O3 --ledger-opt`).
pub fn run_ledger_max_passes(circuit: &mut ProofCircuit) {
    ledger::reuse::ledger_norm_push_cell(circuit);
    ledger::query_reuse::ledger_query_reuse(circuit);
    check_ledger(circuit, "ledger_query_reuse");
    ledger::reuse::ledger_reuse_max(circuit);
    check_ledger(circuit, "ledger_reuse_max");
    witness_if_merge::witness_if_merge_ledger(circuit);
    check_ledger(circuit, "witness_if_merge_ledger");
    ledger::interleave::ledger_interleave(circuit);
    check_ledger(circuit, "ledger_interleave");
    run_max_passes(circuit);
    ledger::query_reuse::ledger_query_reuse(circuit);
    zero_ledger::dead_zero_ledger(circuit);
    ledger::reuse::ledger_reuse_max(circuit);
    simplify::simplify(circuit);
    check_ledger(circuit, "ledger_reuse_max_2");

    ledger::dead_store::ledger_dead_store(circuit);
    ledger::sink::ledger_sink(circuit);
    ledger::effects_merge::ledger_effects_merge(circuit);
    ledger::hoist::ledger_hoist(circuit);
    ledger::merge::ledger_merge(circuit);
    ledger::effects_merge::ledger_effects_merge(circuit);
    check_ledger(circuit, "ledger_effects_merge");

    ledger::comp_merge::ledger_comp_merge(circuit);
    witness_if_merge::witness_if_merge_ledger(circuit);
    ledger::if_merge::ledger_if_merge(circuit);
    ledger::sink::ledger_sink(circuit);
    ledger::merge::ledger_merge(circuit);
    ledger::effects_merge::ledger_effects_merge(circuit);
    ledger::peephole::ledger_peephole(circuit);
    ledger::effects_batch::ledger_effects_batch(circuit);
    check_ledger(circuit, "ledger_effects_batch");

    ledger::intra_dead_store::ledger_intra_dead_store(circuit);
    ledger::batch_path::ledger_batch_path(circuit);
    ledger::dup_read::ledger_dup_read(circuit);
    ledger::peephole::ledger_peephole(circuit);
    ledger::idx_fuse::ledger_idx_fuse(circuit);
    witness_if_merge::witness_if_merge_ledger(circuit);
    check_ledger(circuit, "ledger_idx_fuse");

    run_max_passes(circuit);
    guard_select::simp_guarded_eq(circuit);
    simplify::simplify(circuit);
    default::run_cleanup(circuit);
    check_ledger(circuit, "ledger_max_end");
}

/// Top-level pipeline entry point called by [`super::optimize_circuit_with_options`].
pub fn run_pipeline(circuit: &mut ProofCircuit, opts: OptOptions) {
    if opts.level == OptLevel::None && !opts.ledger_opt {
        circuit.opt_level = OptLevel::None;
        return;
    }

    // Run `compactc`-compatible SSA fixed-point baseline first when optimization is enabled.
    default::run(circuit);

    match opts.level {
        OptLevel::None | OptLevel::Default => {}
        OptLevel::O2 => run_full_passes(circuit),
        OptLevel::O3 => run_max_passes(circuit),
    }

    if opts.ledger_opt {
        if opts.level >= OptLevel::O3 {
            run_ledger_max_passes(circuit);
        } else {
            run_ledger_passes(circuit);
        }
    }

    circuit.opt_level = opts.level;
    circuit.ledger_optimized = opts.ledger_opt;
    default::compact_vars(circuit);
}
