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

//! Fixtures shared by the crate's tests.

use midnight_base_crypto::fab::{Aligned, AlignedValue, Value};
use midnight_onchain_runtime::ops::{Key, Op, expect_checked};
use midnight_onchain_runtime::result_mode::ResultMode;
use midnight_storage::db::InMemoryDB;

/// `examples/counter.compact`'s `increment` circuit compiled to `.bzkir`.
pub(crate) fn counter_increment_bzkir() -> Vec<u8> {
    let src = include_str!("../../../examples/counter.compact");
    let file = compact_span::SourceFile::new(compact_span::FileId(0), "counter.compact", None, src);
    let parsed = compact_parser::parse(&file);
    assert!(!parsed.diagnostics.has_errors());
    let checked = compact_sema::check(&file, &parsed.ast);
    assert!(!checked.diagnostics.has_errors());
    let circuits = compact_circuit::lower_to_circuits(&checked.program).circuits;
    let inc = circuits
        .iter()
        .find(|c| c.name == "increment")
        .expect("increment circuit");
    compact_codegen_zkir::generate_zkir(inc).unwrap().bzkir
}

/// Impact ops for `round.increment(1)` in `examples/counter.compact`.
pub(crate) fn increment_ops<M: ResultMode<InMemoryDB>>() -> Vec<Op<M, InMemoryDB>> {
    vec![
        Op::Idx {
            cached: false,
            push_path: true,
            path: vec![Key::Value(expect_checked(0u8))].into(),
        },
        Op::Addi { immediate: 1 },
        Op::Ins { cached: true, n: 1 },
    ]
}

pub(crate) fn unit() -> AlignedValue {
    AlignedValue {
        value: Value(vec![]),
        alignment: <()>::alignment(),
    }
}
