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
 * Browser & Edge conditional export entry for `@rvcas/midnight/compact`.
 *
 * Automatically binds all Compact runtime helpers to the WebAssembly engine
 * initialized via top-level `await` — zero manual setup calls and zero Node.js deps.
 */

import {
  StateValue as BaseStateValue,
  createCircuitContext as baseCreateCircuitContext,
  ecAdd as baseEcAdd,
  ecMulGenerator as baseEcMulGenerator,
  emptyContractState as baseEmptyContractState,
  transientHash as baseTransientHash,
  type CircuitContext,
  type ConstructorContext,
  type ConstructorResult,
} from "./compact.js";
import type { MidnightEngine } from "./engine.js";
import { wasmEngine } from "./wasm.js";

export {
  CompactError,
  CompactTypeBoolean,
  CompactTypeBytes,
  CompactTypeField,
  CompactTypeOpaqueString,
  CompactTypeOpaqueUint8Array,
  CompactTypeUnsignedInteger,
  CompactTypeVector,
  MAX_FIELD,
  assert,
  bigIntToLeBytes,
  buildProofPreimage,
  decodeCounter,
  equal,
  leBytesToBigInt,
  queryLedger,
  type AlignedValue,
  type Alignment,
  type AlignmentAtom,
  type AlignmentSegment,
  type CircuitContext,
  type CircuitResults,
  type CompactType,
  type ConstructorContext,
  type ConstructorResult,
  type PartialProofData,
  type Value,
} from "./compact.js";

/** Tagged-serialized Impact VM `StateValue` defaulting to the WebAssembly engine. */
export class StateValue extends BaseStateValue {
  constructor(bytes: Uint8Array, engine: MidnightEngine = wasmEngine) {
    super(bytes, engine);
  }

  static override empty(engine: MidnightEngine = wasmEngine): BaseStateValue {
    return BaseStateValue.empty(engine);
  }

  static override counter(value: bigint = 0n, engine: MidnightEngine = wasmEngine): BaseStateValue {
    return BaseStateValue.counter(value, engine);
  }

  static override array(
    items: BaseStateValue[],
    engine: MidnightEngine = wasmEngine,
  ): BaseStateValue {
    return BaseStateValue.array(items, engine);
  }
}

export function createCircuitContext<PS>(options: {
  privateState: PS;
  state: BaseStateValue;
  contractAddress?: Uint8Array;
  engine?: MidnightEngine;
}): CircuitContext<PS> {
  return baseCreateCircuitContext({
    ...options,
    engine: options.engine ?? options.state.engine ?? wasmEngine,
  });
}

export function emptyContractState<PS>(
  context: ConstructorContext<PS>,
  slotCount: number = 1,
): ConstructorResult<PS> {
  return baseEmptyContractState(
    {
      ...context,
      engine: context.engine ?? context.initialState?.engine ?? wasmEngine,
    },
    slotCount,
  );
}

export function transientHash(elems: bigint[], engine: MidnightEngine = wasmEngine): bigint {
  return baseTransientHash(elems, engine);
}

export function ecAdd(
  a: { readonly x: bigint; readonly y: bigint },
  b: { readonly x: bigint; readonly y: bigint },
  engine: MidnightEngine = wasmEngine,
): { readonly x: bigint; readonly y: bigint } {
  return baseEcAdd(a, b, engine);
}

export function ecMulGenerator(
  scalar: bigint,
  engine: MidnightEngine = wasmEngine,
): { readonly x: bigint; readonly y: bigint } {
  return baseEcMulGenerator(scalar, engine);
}
