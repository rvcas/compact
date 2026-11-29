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
 * Node.js conditional export entry for `@rvcas/midnight/testing`.
 *
 * Automatically binds `createContractSimulator` to the native `napi-rs` engine with zero setup.
 */

import { nativeEngine } from "./node.js";
import {
  createContractSimulator as baseCreateContractSimulator,
  createLocalNetwork as baseCreateLocalNetwork,
  createSimulatedContracts,
  createTestSrs as baseCreateTestSrs,
  type CompiledContract,
  type ContractSimulator,
  type LocalNetwork,
  type LocalNetworkOptions,
  type SimulatedContracts,
  type SimulationCallResult,
  type TestSrs,
} from "./testing.js";
import type { CircuitContext, CircuitResults, StateValue } from "./compact.js";
import type { MidnightEngine } from "./engine.js";

export { createSimulatedContracts };

export type {
  CompiledContract,
  ContractSimulator,
  LocalNetwork,
  LocalNetworkOptions,
  SimulatedContracts,
  SimulationCallResult,
  TestSrs,
};

/** Create a zero-Docker in-memory Midnight v9 ledger network backed by native `napi-rs`. */
export function createLocalNetwork(options: LocalNetworkOptions = {}): LocalNetwork {
  return baseCreateLocalNetwork({ ...options, engine: options.engine ?? nativeEngine });
}

/** Generate an insecure throwaway test SRS using the native `napi-rs` engine (tests only). */
export function createTestSrs(maxK: number): TestSrs {
  return baseCreateTestSrs(maxK, nativeEngine);
}

/** Create an in-memory simulator backed by the native Node.js engine by default. */
export function createContractSimulator<
  PS,
  W,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
>(options: {
  contract: CompiledContract<PS, W, C>;
  ledger: (state: StateValue) => L;
  initialPrivateState: PS;
  constructorArgs?: readonly unknown[];
  initialState?: StateValue;
  contractAddress?: Uint8Array;
  coinPublicKey?: Uint8Array;
  engine?: MidnightEngine;
  contracts?: SimulatedContracts;
}): Promise<ContractSimulator<PS, L, C>> {
  return baseCreateContractSimulator({ ...options, engine: options.engine ?? nativeEngine });
}
