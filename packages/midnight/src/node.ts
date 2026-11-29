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
 * `@rvcas/midnight/node` — Node.js native `napi-rs` engine, embedded multi-core Halo2
 * prover, and filesystem artifact providers (zero Docker proof server required).
 */

import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import * as native from "@rvcas/midnight-native";

import type {
  BuildCallsTxInput,
  BuildPreimageInput,
  BuiltDeployTx,
  CompiledKeys,
  DeployOperation,
  EcPoint,
  LocalApplyResult,
  LocalLedgerEngine,
  MidnightEngine,
  ProveResult,
  ProvenTx,
  VmQueryResult,
} from "./engine.js";
import {
  createFetchZkConfigProvider,
  createManifestZkConfigProvider,
  extractArtifactManifest,
  fetchBytesFromUrl,
  isZkConfigProvider,
  resolveParamsFetcher,
  type KeyRegistration,
  type ProverHandle,
  type ProverOptions,
  type ProverSource,
  type ProvingKeyMaterial,
  type ZKConfigProvider,
} from "./providers.js";

/** Native Rust (`napi-rs`) implementation of `MidnightEngine` for Node.js. */
export const nativeEngine: MidnightEngine = {
  transientHash(elems: Uint8Array[]): Uint8Array {
    return native.transientHash(elems);
  },
  hashToField(data: Uint8Array): Uint8Array {
    return native.hashToField(data);
  },
  persistentHash(data: Uint8Array): Uint8Array {
    return native.persistentHash(data);
  },
  persistentCommit(data: Uint8Array, opening: Uint8Array): Uint8Array {
    return native.persistentCommit(data, opening);
  },
  upgradeFromTransient(frBytes: Uint8Array): Uint8Array {
    return native.upgradeFromTransient(frBytes);
  },
  degradeToTransient(bytes: Uint8Array): Uint8Array {
    return native.degradeToTransient(bytes);
  },
  ecAdd(a: EcPoint, b: EcPoint): EcPoint {
    return native.ecAdd(a.x, a.y, b.x, b.y);
  },
  ecMul(point: EcPoint, scalar: Uint8Array): EcPoint {
    return native.ecMul(point.x, point.y, scalar);
  },
  ecMulGenerator(scalar: Uint8Array): EcPoint {
    return native.ecMulGenerator(scalar);
  },
  ecNeg(point: EcPoint): EcPoint {
    return native.ecNeg(point.x, point.y);
  },
  hashFieldsToCurve(elems: Uint8Array[]): EcPoint {
    return native.hashFieldsToCurve(elems);
  },
  sampleCommCommRand(): Uint8Array {
    return native.sampleCommCommRand();
  },
  communicationCommitment(
    inputJson: string | undefined,
    outputJson: string | undefined,
    commCommRand: Uint8Array,
  ): Uint8Array {
    return native.communicationCommitment(inputJson, outputJson, commCommRand);
  },
  sampleSigningKey(): Uint8Array {
    return native.sampleSigningKey();
  },
  signatureVerifyingKey(signingKey: Uint8Array): Uint8Array {
    return native.signatureVerifyingKey(signingKey);
  },
  signData(signingKey: Uint8Array, message: Uint8Array): Uint8Array {
    return native.signData(signingKey, message);
  },
  verifySignature(verifyingKey: Uint8Array, message: Uint8Array, signature: Uint8Array): boolean {
    return native.verifySignature(verifyingKey, message, signature);
  },
  emptyStateValueBytes(): Uint8Array {
    return native.emptyStateValueBytes();
  },
  stateValueCounterBytes(value: bigint): Uint8Array {
    return native.stateValueCounterBytes(value);
  },
  stateValueArrayBytes(items: Uint8Array[]): Uint8Array {
    return native.stateValueArrayBytes(items);
  },
  readCounterAtBytes(stateBytes: Uint8Array, index: number): bigint {
    return native.readCounterAtBytes(stateBytes, index);
  },
  queryGatherJson(
    stateBytes: Uint8Array,
    address: Uint8Array,
    opsJson: string,
    caller?: Uint8Array,
  ): VmQueryResult {
    return native.queryGatherJson(stateBytes, address, opsJson, caller);
  },
  irK(irBytes: Uint8Array): number {
    return native.irK(irBytes);
  },
  jsonIrToBinary(json: string): Uint8Array {
    return native.jsonIrToBinary(json);
  },
  buildContractProofPreimageBytes(input: BuildPreimageInput): Uint8Array {
    return native.buildContractProofPreimageBytes(input);
  },
  checkPreimage(preimageBytes: Uint8Array, irBytes: Uint8Array): Array<number | null> {
    return native.checkPreimage(preimageBytes, irBytes).map((v) => v ?? null);
  },
  verifyProof(proofBytes: Uint8Array, vkBytes: Uint8Array, publicInputs: Uint8Array[]): boolean {
    return native.verifyProof(proofBytes, vkBytes, publicInputs);
  },
  generateUnsafeTestParams(k: number): Uint8Array {
    return native.generateUnsafeTestParams(k);
  },
  generateTestSrs(maxK: number): Uint8Array {
    return native.generateTestSrs(maxK);
  },
  downsizeTestSrs(srs: Uint8Array, k: number): Uint8Array {
    return native.downsizeTestSrs(srs, k);
  },
  verifyProofWithParams(
    proofBytes: Uint8Array,
    vkBytes: Uint8Array,
    publicInputs: Uint8Array[],
    paramsBytes: Uint8Array,
  ): boolean {
    return native.verifyProofWithParams(proofBytes, vkBytes, publicInputs, paramsBytes);
  },
  buildDeployTx(
    networkId: string,
    initialStateBytes: Uint8Array,
    operations: DeployOperation[],
    ttlSecs: bigint,
  ): BuiltDeployTx {
    return native.buildDeployTx(networkId, initialStateBytes, operations, ttlSecs);
  },
  buildCallsTx(input: BuildCallsTxInput): Uint8Array {
    return native.buildCallsTx({ ...input, calls: [...input.calls] });
  },
  txHash(sealedTxBytes: Uint8Array): Uint8Array {
    return native.txHash(sealedTxBytes);
  },
  createLocalLedger(networkId: string): LocalLedgerEngine {
    const ledger = new native.LocalLedgerHandle(networkId);
    return {
      applyTx(
        sealedTxBytes: Uint8Array,
        nowSecs: bigint,
        verifyProofs: boolean,
        enforceBalancing: boolean,
        testSrs?: Uint8Array,
      ): LocalApplyResult {
        const res = ledger.applyTx(sealedTxBytes, nowSecs, verifyProofs, enforceBalancing, testSrs);
        return {
          txHash: res.txHash,
          status: res.status as LocalApplyResult["status"],
          error: res.error ?? undefined,
        };
      },
      contractStateBytes(contractAddress: Uint8Array): Uint8Array | null {
        return ledger.contractStateBytes(contractAddress) ?? null;
      },
    };
  },
};

/**
 * Load `.bzkir`, `.prover`, and `.verifier` circuit artifacts directly from a `compact build`
 * output directory (`<dir>/zkir/<circuit>.bzkir`, `<dir>/keys/<circuit>.{prover,verifier}`).
 */
export function createFsZkConfigProvider(buildDir: string): ZKConfigProvider {
  const getProverKey = async (circuitId: string): Promise<Uint8Array> =>
    new Uint8Array(await readFile(join(buildDir, "keys", `${circuitId}.prover`)));

  const getVerifierKey = async (circuitId: string): Promise<Uint8Array> =>
    new Uint8Array(await readFile(join(buildDir, "keys", `${circuitId}.verifier`)));

  const getIr = async (circuitId: string): Promise<Uint8Array> =>
    new Uint8Array(await readFile(join(buildDir, "zkir", `${circuitId}.bzkir`)));

  const getZkConfig = async (circuitId: string): Promise<ProvingKeyMaterial> => {
    const [proverKey, verifierKey, ir] = await Promise.all([
      getProverKey(circuitId),
      getVerifierKey(circuitId),
      getIr(circuitId),
    ]);
    return { proverKey, verifierKey, ir };
  };

  return { getZkConfig, getProverKey, getVerifierKey, getIr };
}

/** Load a single artifact asset in Node.js (supports `file://`, local paths, and `http(s)://`). */
async function loadNodeAsset(ref: string | URL): Promise<Uint8Array> {
  if (ref instanceof URL) {
    if (ref.protocol === "file:") {
      return new Uint8Array(await readFile(fileURLToPath(ref)));
    }
    return fetchBytesFromUrl(ref);
  }
  if (ref.startsWith("http://") || ref.startsWith("https://")) {
    return fetchBytesFromUrl(ref);
  }
  if (ref.startsWith("file://")) {
    return new Uint8Array(await readFile(fileURLToPath(ref)));
  }
  return new Uint8Array(await readFile(ref));
}

/** Resolve any `ProverSource` into a `ZKConfigProvider` suitable for Node.js (disk, `file://`, HTTP, or manifest). */
export function resolveNodeZkConfigProvider(source: ProverSource): ZKConfigProvider {
  if (isZkConfigProvider(source)) return source;
  const manifest = extractArtifactManifest(source);
  if (manifest) return createManifestZkConfigProvider(manifest, loadNodeAsset);
  if (source instanceof URL) {
    return source.protocol === "file:"
      ? createFsZkConfigProvider(fileURLToPath(source))
      : createFetchZkConfigProvider(source);
  }
  if (source.startsWith("http://") || source.startsWith("https://")) {
    return createFetchZkConfigProvider(source);
  }
  if (source.startsWith("file://")) {
    return createFsZkConfigProvider(fileURLToPath(source));
  }
  return createFsZkConfigProvider(source);
}

/** Alias for `ProverOptions`. */
export type NativeProverOptions = ProverOptions;

/**
 * Embedded native multi-core Halo2 `ProofProvider` backed by `midnight-napi`.
 *
 * Accepts a local build directory, an `http(s)://` or `file://` URL, a compiled contract's
 * `artifacts` manifest (or contract module), or a custom `ZKConfigProvider`.
 * Runs Halo2 proving off the JS event loop via libuv worker threads with zero-copy SRS caching —
 * zero Docker proof server required.
 */
export function createNativeProver(
  source: ProverSource,
  options: ProverOptions = {},
): ProverHandle {
  const zkConfigProvider = resolveNodeZkConfigProvider(source);
  const paramsFetcher = resolveParamsFetcher(options.params, loadNodeAsset);
  const handle = new native.NativeProverHandle();
  const customParams = new Map<number, Uint8Array>();
  const registeredKeys = new Map<string, ProvingKeyMaterial>();

  async function ensureParams(k: number): Promise<void> {
    if (customParams.has(k)) return;
    if (paramsFetcher) {
      const raw = await paramsFetcher(k);
      handle.insertParams(k, raw);
      customParams.set(k, raw);
      return;
    }
    if (options.unsafeTestParams) {
      const raw = native.generateUnsafeTestParams(k);
      handle.insertParams(k, raw);
      customParams.set(k, raw);
    }
  }

  async function resolveMaterial(circuitId: string): Promise<ProvingKeyMaterial> {
    const cached = registeredKeys.get(circuitId);
    if (cached) {
      await ensureParams(native.irK(cached.ir));
      return cached;
    }

    if (!options.unsafeTestParams) {
      const mat = await zkConfigProvider.getZkConfig(circuitId);
      await ensureParams(native.irK(mat.ir));
      return mat;
    }

    const ir = await zkConfigProvider.getIr(circuitId);
    await ensureParams(native.irK(ir));
    const compiled = await handle.compileKeys(ir);
    const material: ProvingKeyMaterial = {
      proverKey: compiled.proverKey,
      verifierKey: compiled.verifierKey,
      ir,
    };
    registeredKeys.set(circuitId, material);
    return material;
  }

  return {
    insertParams(k: number, rawBytes: Uint8Array): void {
      handle.insertParams(k, rawBytes);
      customParams.set(k, rawBytes);
    },

    registerKeys(circuitId: string, material: ProvingKeyMaterial): void {
      registeredKeys.set(circuitId, material);
      handle.registerKey(circuitId, material.proverKey, material.verifierKey, material.ir);
    },

    async getVerifierKey(circuitId: string): Promise<Uint8Array> {
      const material = await resolveMaterial(circuitId);
      return material.verifierKey;
    },

    getKeyMaterial: resolveMaterial,

    async proveTx(
      unprovenTxBytes: Uint8Array,
      keys: readonly KeyRegistration[] = [],
    ): Promise<ProvenTx> {
      for (const { keyLocation, material } of keys) {
        await ensureParams(native.irK(material.ir));
        handle.registerKey(keyLocation, material.proverKey, material.verifierKey, material.ir);
      }
      return handle.proveTx(unprovenTxBytes);
    },

    async check(preimageBytes: Uint8Array, circuitId: string): Promise<Array<number | null>> {
      const ir = registeredKeys.get(circuitId)?.ir ?? (await zkConfigProvider.getIr(circuitId));
      return native.checkPreimage(preimageBytes, ir).map((v) => v ?? null);
    },

    async prove(
      preimageBytes: Uint8Array,
      circuitId: string,
      overwriteBindingInput?: Uint8Array,
    ): Promise<ProveResult> {
      const { proverKey, ir } = await resolveMaterial(circuitId);
      const res = await handle.proveWithMaterial(
        preimageBytes,
        proverKey,
        ir,
        overwriteBindingInput,
      );
      return {
        proofBytes: res.proofBytes,
        publicInputs: res.publicInputs,
        piSkips: res.piSkips.map((v) => v ?? null),
      };
    },

    async verify(
      proofBytes: Uint8Array,
      circuitId: string,
      publicInputs: Uint8Array[],
    ): Promise<boolean> {
      const material = registeredKeys.get(circuitId);
      const vk = material ? material.verifierKey : await zkConfigProvider.getVerifierKey(circuitId);
      if (customParams.size > 0) {
        const ir = material ? material.ir : await zkConfigProvider.getIr(circuitId);
        const params = customParams.get(native.irK(ir));
        if (params) {
          return native.verifyProofWithParams(proofBytes, vk, publicInputs, params);
        }
      }
      return native.verifyProof(proofBytes, vk, publicInputs);
    },

    async compileKeys(irBytes: Uint8Array): Promise<CompiledKeys> {
      await ensureParams(native.irK(irBytes));
      return handle.compileKeys(irBytes);
    },
  };
}
