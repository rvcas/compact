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
  degradeToTransient as baseDegradeToTransient,
  ecAdd as baseEcAdd,
  ecMul as baseEcMul,
  ecMulGenerator as baseEcMulGenerator,
  ecNeg as baseEcNeg,
  emptyContractState as baseEmptyContractState,
  hashToCurve as baseHashToCurve,
  initContractState as baseInitContractState,
  merkleTreePathRoot as baseMerkleTreePathRoot,
  persistentCommit as basePersistentCommit,
  persistentHash as basePersistentHash,
  transientCommit as baseTransientCommit,
  transientHash as baseTransientHash,
  upgradeFromTransient as baseUpgradeFromTransient,
  type CircuitContext,
  type ConstructorContext,
  type ConstructorResult,
  type ContractResolver,
  type JubjubPoint,
  type MerkleTreeDigest,
  type MerkleTreePath,
} from "./compact.js";
import type { MidnightEngine } from "./engine.js";
import { wasmEngine } from "./wasm.js";

export {
  CompactError,
  CompactTypeBoolean,
  CompactTypeBytes,
  CompactTypeContract,
  CompactTypeCurve25519Base,
  CompactTypeCurve25519Point,
  CompactTypeCurve25519Scalar,
  CompactTypeEdwardsPoint,
  CompactTypeEnum,
  CompactTypeField,
  CompactTypeForeignField,
  CompactTypeJubjubPoint,
  CompactTypeJubjubScalar,
  CompactTypeJubjubScalarField,
  CompactTypeOpaqueString,
  CompactTypeOpaqueUint8Array,
  CompactTypeSecp256k1Base,
  CompactTypeSecp256k1Point,
  CompactTypeSecp256k1Scalar,
  CompactTypeSecp256r1Base,
  CompactTypeSecp256r1Point,
  CompactTypeSecp256r1Scalar,
  CompactTypeStruct,
  CompactTypeTuple,
  CompactTypeUnsignedInteger,
  CompactTypeVector,
  CompactTypeWeierstrassPoint,
  MAX_FIELD,
  PrimeField,
  alignedAtom,
  assert,
  bigIntToLeBytes,
  buildProofPreimage,
  callContract,
  callWitness,
  ContractCallError,
  contractCallTrace,
  constructJubjubPoint,
  convertBigintToBytes,
  convertBytesToField,
  convertNumericToJubjubScalar,
  counterDecrement,
  counterIncrement,
  counterLessThan,
  decodeCell,
  decodeCounter,
  decodeHistoricMerkleTree,
  decodeList,
  decodeMap,
  decodeMerkleTree,
  decodeSet,
  defaultAdt,
  emitEvent,
  equal,
  fieldInv,
  historicMerkleTreeCheckRoot,
  historicMerkleTreeInsert,
  jubjubPointX,
  jubjubPointY,
  leBytesToBigInt,
  listHead,
  listIsEmpty,
  listLength,
  listPopFront,
  listPushFront,
  mapInsert,
  mapInsertDefault,
  mapLookup,
  mapMember,
  merkleTreeCheckRoot,
  merkleTreeInsert,
  merkleTreeIsFull,
  ownPublicKey,
  queryLedger,
  recordCircuitInput,
  recordCircuitOutput,
  recordPrivateOutput,
  readCell,
  resetToDefault,
  setInsert,
  setMember,
  writeCell,
  type AdtKind,
  type AlignedValue,
  type Alignment,
  type AlignmentAtom,
  type AlignmentSegment,
  type CircuitContext,
  type CalleeContractClass,
  type CircuitResults,
  type ContractCallFailure,
  type ContractCallNode,
  type ContractCallRecord,
  type ContractResolver,
  type CrossContractSession,
  type ResolvedCallee,
  type CompactType,
  type ConstructorContext,
  type ConstructorResult,
  type Curve25519Point,
  type JubjubPoint,
  type LedgerListView,
  type LedgerMapView,
  type LedgerMerkleTreeView,
  type LedgerPath,
  type LedgerSetView,
  type Maybe,
  type MerkleTreeDigest,
  type MerkleTreePath,
  type MerkleTreePathEntry,
  type NativeEncodedType,
  type PartialProofData,
  type Secp256k1Point,
  type Secp256r1Point,
  type StatePath,
  type Value,
  type WeierstrassPoint,
  type WitnessContext,
} from "./compact.js";

/** Tagged-serialized Impact VM `StateValue` defaulting to the WebAssembly engine. */
export class StateValue extends BaseStateValue {
  constructor(
    bytes: Uint8Array,
    engine: MidnightEngine = wasmEngine,
    slots: Map<number, unknown> = new Map(),
  ) {
    super(bytes, engine, slots);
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
  coinPublicKey?: Uint8Array;
  engine?: MidnightEngine;
  contracts?: ContractResolver;
}): CircuitContext<PS> {
  return baseCreateCircuitContext({
    ...options,
    engine: options.engine ?? options.state.engine ?? wasmEngine,
  });
}

export function initContractState<PS>(
  context: ConstructorContext<PS>,
  initialStateJson: unknown,
): void {
  const engine = context.engine ?? context.initialState?.engine ?? wasmEngine;
  const tmp = { ...context, engine };
  baseInitContractState(tmp, initialStateJson);
  context.currentState = tmp.currentState;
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

export function persistentHash(value: unknown, engine: MidnightEngine = wasmEngine): Uint8Array {
  return basePersistentHash(value, engine);
}

export function persistentCommit(
  value: unknown,
  opening: Uint8Array,
  engine: MidnightEngine = wasmEngine,
): Uint8Array {
  return basePersistentCommit(value, opening, engine);
}

export function transientHash(value: unknown, engine: MidnightEngine = wasmEngine): bigint {
  return baseTransientHash(value, engine);
}

export function transientCommit(
  value: unknown,
  opening: bigint,
  engine: MidnightEngine = wasmEngine,
): bigint {
  return baseTransientCommit(value, opening, engine);
}

export function upgradeFromTransient(
  value: bigint,
  engine: MidnightEngine = wasmEngine,
): Uint8Array {
  return baseUpgradeFromTransient(value, engine);
}

export function degradeToTransient(bytes: Uint8Array, engine: MidnightEngine = wasmEngine): bigint {
  return baseDegradeToTransient(bytes, engine);
}

export function ecAdd(
  a: JubjubPoint,
  b: JubjubPoint,
  engine: MidnightEngine = wasmEngine,
): JubjubPoint {
  return baseEcAdd(a, b, engine);
}

export function ecMul(
  point: JubjubPoint,
  scalar: bigint,
  engine: MidnightEngine = wasmEngine,
): JubjubPoint {
  return baseEcMul(point, scalar, engine);
}

export function ecMulGenerator(scalar: bigint, engine: MidnightEngine = wasmEngine): JubjubPoint {
  return baseEcMulGenerator(scalar, engine);
}

export function ecNeg(point: JubjubPoint, engine: MidnightEngine = wasmEngine): JubjubPoint {
  return baseEcNeg(point, engine);
}

export function hashToCurve(value: unknown, engine: MidnightEngine = wasmEngine): JubjubPoint {
  return baseHashToCurve(value, engine);
}

export function merkleTreePathRoot<T>(
  path: MerkleTreePath<T>,
  engine: MidnightEngine = wasmEngine,
): MerkleTreeDigest {
  return baseMerkleTreePathRoot(path, engine);
}
