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

/** Affine point on Midnight's embedded JubJub curve (32-byte little-endian coordinates). */
export interface EcPoint {
  readonly x: Uint8Array;
  readonly y: Uint8Array;
}

/** Gas summary measured by the Impact VM cost model. */
export interface GasSummary {
  readonly readTimePs: bigint;
  readonly computeTimePs: bigint;
  readonly bytesWritten: bigint;
  readonly bytesDeleted: bigint;
}

/** Result of executing gather-mode Impact VM ops against a contract state. */
export interface VmQueryResult {
  readonly stateBytes: Uint8Array;
  readonly verifiedOpsJson: string;
  readonly readsJson: string;
  readonly gas: GasSummary;
}

/** Parameters for building a canonical contract-call ProofPreimage. */
export interface BuildPreimageInput {
  readonly inputJson?: string;
  readonly outputJson?: string;
  readonly privateTranscriptOutputsJson?: string;
  readonly verifiedOpsJson: string;
  readonly bindingInput?: Uint8Array;
  readonly commCommRand?: Uint8Array;
  readonly keyLocation: string;
}

/** Result of generating a Halo2 proof. */
export interface ProveResult {
  readonly proofBytes: Uint8Array;
  readonly publicInputs: Uint8Array[];
  readonly piSkips: Array<number | null>;
}

/** Result of compiling proving and verifier keys from `.bzkir`. */
export interface CompiledKeys {
  readonly proverKey: Uint8Array;
  readonly verifierKey: Uint8Array;
  readonly k: number;
}

/** Named contract operation + tagged verifier key for `buildDeployTx`. */
export interface DeployOperation {
  readonly name: string;
  readonly verifierKey: Uint8Array;
}

/** Output of building a sealed Midnight v9 contract deployment transaction. */
export interface BuiltDeployTx {
  readonly contractAddress: Uint8Array;
  readonly txBytes: Uint8Array;
  readonly txHash: Uint8Array;
}

/** Output of proving & sealing a Midnight v9 transaction. */
export interface ProvenTx {
  readonly txBytes: Uint8Array;
  readonly txHash: Uint8Array;
}

/** One contract call of a `buildCallsTx` transaction. */
export interface ContractCallTxInput {
  readonly contractAddress: Uint8Array;
  readonly entryPoint: string;
  readonly contractStateBytes: Uint8Array;
  readonly verifierKeyBytes: Uint8Array;
  readonly verifiedOpsJson: string;
  readonly inputJson?: string;
  readonly outputJson?: string;
  readonly privateTranscriptOutputsJson?: string;
  /** Required for callees so the caller can claim them; sampled if omitted. */
  readonly commCommRand?: Uint8Array;
  readonly keyLocation: string;
}

/** Input for `buildCallsTx`. */
export interface BuildCallsTxInput {
  readonly networkId: string;
  readonly ttlSecs: bigint;
  /** `calls[0]` is the root caller; callees follow in call-tree pre-order. */
  readonly calls: readonly ContractCallTxInput[];
}

/** Result of applying a sealed transaction to an in-memory `LocalLedgerEngine`. */
export interface LocalApplyResult {
  readonly txHash: Uint8Array;
  readonly status: "succeed" | "partial" | "fail";
  readonly error?: string;
}

/** In-memory Midnight v9 `LedgerState` handle exposed by `nativeEngine` / `wasmEngine`. */
export interface LocalLedgerEngine {
  /** With `testSrs`, contract proofs are verified against it and `verifyProofs` is ignored. */
  applyTx(
    sealedTxBytes: Uint8Array,
    nowSecs: bigint,
    verifyProofs: boolean,
    enforceBalancing: boolean,
    testSrs?: Uint8Array,
  ): LocalApplyResult;
  contractStateBytes(contractAddress: Uint8Array): Uint8Array | null;
}

/**
 * Low-level protocol engine interface implemented by `@rvcas/midnight/node` (native `napi-rs`)
 * and `@rvcas/midnight/wasm` (browser WebAssembly).
 */
export interface MidnightEngine {
  transientHash(elems: Uint8Array[]): Uint8Array;
  hashToField(data: Uint8Array): Uint8Array;
  persistentHash(data: Uint8Array): Uint8Array;
  persistentCommit(data: Uint8Array, opening: Uint8Array): Uint8Array;
  upgradeFromTransient(frBytes: Uint8Array): Uint8Array;
  degradeToTransient(bytes: Uint8Array): Uint8Array;
  ecAdd(a: EcPoint, b: EcPoint): EcPoint;
  ecMul(point: EcPoint, scalar: Uint8Array): EcPoint;
  ecMulGenerator(scalar: Uint8Array): EcPoint;
  ecNeg(point: EcPoint): EcPoint;
  hashFieldsToCurve(elems: Uint8Array[]): EcPoint;
  sampleCommCommRand(): Uint8Array;
  /** The communication commitment the ledger derives from `(input, output, rand)`. */
  communicationCommitment(
    inputJson: string | undefined,
    outputJson: string | undefined,
    commCommRand: Uint8Array,
  ): Uint8Array;
  sampleSigningKey(): Uint8Array;
  signatureVerifyingKey(signingKey: Uint8Array): Uint8Array;
  signData(signingKey: Uint8Array, message: Uint8Array): Uint8Array;
  verifySignature(verifyingKey: Uint8Array, message: Uint8Array, signature: Uint8Array): boolean;

  emptyStateValueBytes(): Uint8Array;
  stateValueCounterBytes(value: bigint): Uint8Array;
  stateValueArrayBytes(items: Uint8Array[]): Uint8Array;
  readCounterAtBytes(stateBytes: Uint8Array, index: number): bigint;
  /** `caller` sets `kernel.caller` for a claimed callee; omit for a root call. */
  queryGatherJson(
    stateBytes: Uint8Array,
    address: Uint8Array,
    opsJson: string,
    caller?: Uint8Array,
  ): VmQueryResult;

  irK(irBytes: Uint8Array): number;
  jsonIrToBinary(json: string): Uint8Array;
  buildContractProofPreimageBytes(input: BuildPreimageInput): Uint8Array;
  checkPreimage(preimageBytes: Uint8Array, irBytes: Uint8Array): Array<number | null>;
  verifyProof(proofBytes: Uint8Array, vkBytes: Uint8Array, publicInputs: Uint8Array[]): boolean;
  generateUnsafeTestParams(k: number): Uint8Array;
  /** Test-only, insecure KZG SRS up to degree `maxK`. */
  generateTestSrs(maxK: number): Uint8Array;
  /** Test-only: params for degree `k` cut from a `generateTestSrs` SRS. */
  downsizeTestSrs(srs: Uint8Array, k: number): Uint8Array;
  verifyProofWithParams(
    proofBytes: Uint8Array,
    vkBytes: Uint8Array,
    publicInputs: Uint8Array[],
    paramsBytes: Uint8Array,
  ): boolean;

  buildDeployTx(
    networkId: string,
    initialStateBytes: Uint8Array,
    operations: DeployOperation[],
    ttlSecs: bigint,
  ): BuiltDeployTx;
  buildCallsTx(input: BuildCallsTxInput): Uint8Array;
  txHash(sealedTxBytes: Uint8Array): Uint8Array;
  createLocalLedger(networkId: string): LocalLedgerEngine;
}

let activeEngine: MidnightEngine | null = null;

/** Register a fallback runtime engine for engine-agnostic low-level helpers. */
export function setDefaultEngine(engine: MidnightEngine): void {
  activeEngine = engine;
}

/** Return the currently registered runtime engine, or throw a helpful setup error. */
export function getDefaultEngine(): MidnightEngine {
  if (!activeEngine) {
    throw new Error(
      "No Midnight engine is registered. Import from `@rvcas/midnight/compact` or `@rvcas/midnight/testing` (auto-selected per environment), pass `engine` explicitly (`nativeEngine` / `wasmEngine`), or call `setDefaultEngine(...)`.",
    );
  }
  return activeEngine;
}
