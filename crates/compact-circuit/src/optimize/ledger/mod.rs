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

//! Tier C (`--ledger-opt`) Impact VM ledger optimization passes (`Damp/Optimize/Ledger*.lean`).

pub mod batch_path;
pub mod comp_merge;
pub mod dead_store;
pub mod dup_read;
pub mod effects_batch;
pub mod effects_merge;
pub mod frame;
pub mod hoist;
pub mod idx_fuse;
pub mod if_merge;
pub mod interleave;
pub mod intra_dead_store;
pub mod merge;
pub mod peephole;
pub mod query_reuse;
pub mod reuse;
pub mod sink;
