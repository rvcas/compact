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

/**
 * Browser & edge conditional export entry for `@rvcas/midnight`.
 *
 * Exposes `createProver`, `deployContract`, and `connectContract` backed lazily by WebAssembly
 * so importing lightweight helpers incurs zero `.wasm` download overhead.
 */

export * from "./index.js";

import {
  connectContractWithEngine,
  deployContractWithEngine,
  type ConnectContractOptions,
  type ContractModule,
  type DeployContractOptions,
  type DeployedContract,
} from "./client.js";
import type { CircuitContext, CircuitResults } from "./compact.js";
import {
  createLazyProver,
  type ProverHandle,
  type ProverOptions,
  type ProverSource,
} from "./providers.js";

/**
 * Create an embedded Halo2 prover that automatically matches your runtime and artifact source:
 * - Compiled contract module or `artifacts` manifest → exact bundler-hashed asset URLs via `fetch`
 * - HTTP(S) or relative base URL → `fetch`
 * - Custom `ZKConfigProvider` → R2/IndexedDB/memory/etc.
 */
export function createProver(source: ProverSource, options?: ProverOptions): ProverHandle {
  return createLazyProver(async () => {
    const { createWasmProver } = await import("./wasm.js");
    return createWasmProver(source, options);
  });
}

/** Deploy a compiled Compact contract to a Midnight network (local dev ledger or live node). */
export async function deployContract<
  PS,
  W,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
  InitArgs extends readonly unknown[] = readonly unknown[],
>(
  contractModule: ContractModule<PS, W, L, C, InitArgs>,
  options: DeployContractOptions<PS, W, InitArgs>,
): Promise<DeployedContract<PS, L, C>> {
  const { wasmEngine } = await import("./wasm.js");
  return deployContractWithEngine(contractModule, options, wasmEngine, createProver);
}

/** Connect to an existing deployed Compact contract with strongly-typed `call.<circuit>(...)` methods. */
export async function connectContract<
  PS,
  W,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
  InitArgs extends readonly unknown[] = readonly unknown[],
>(
  contractModule: ContractModule<PS, W, L, C, InitArgs>,
  options: ConnectContractOptions<PS, W>,
): Promise<DeployedContract<PS, L, C>> {
  const { wasmEngine } = await import("./wasm.js");
  return connectContractWithEngine(contractModule, options, wasmEngine, createProver);
}
