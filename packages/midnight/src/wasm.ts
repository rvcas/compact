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
 * `@rvcas/midnight/wasm` — Browser & Edge WebAssembly engine, embedded WASM Halo2 prover,
 * and fetch-based artifact providers (zero Docker proof server required).
 */

import initWasmModule, * as wasm from "@rvcas/midnight-wasm";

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
  type ParamsFetcher,
  type KeyRegistration,
  type ProverHandle,
  type ProverOptions,
  type ProverSource,
  type ProvingKeyMaterial,
  type ZKConfigProvider,
} from "./providers.js";

export { createFetchZkConfigProvider, type ParamsFetcher };

async function loadWasmOnce(): Promise<void> {
  // In Node.js (e.g. Vitest or SSR tests importing `@rvcas/midnight/wasm` explicitly),
  // `fetch(file://...)` is unsupported, so load the sibling `.wasm` binary from disk.
  const isNode =
    typeof process !== "undefined" &&
    typeof process.versions === "object" &&
    Boolean(process.versions?.node);
  if (isNode) {
    const fsSpecifier = "node:fs/promises";
    const moduleSpecifier = "node:module";
    const [{ readFile }, { createRequire }] = (await Promise.all([
      import(/* @vite-ignore */ fsSpecifier),
      import(/* @vite-ignore */ moduleSpecifier),
    ])) as [
      { readFile(path: string): Promise<Uint8Array> },
      { createRequire(url: string): { resolve(id: string): string } },
    ];
    const req = createRequire(import.meta.url);
    const wasmPath = req.resolve("@rvcas/midnight-wasm/midnight_wasm_bg.wasm");
    const bytes = await readFile(wasmPath);
    wasm.initSync({ module: bytes });
    return;
  }

  await initWasmModule();
}

await loadWasmOnce();

/** WebAssembly (`wasm-bindgen`) implementation of `MidnightEngine` for browsers & edge runtimes. */
export const wasmEngine: MidnightEngine = {
  transientHash(elems: Uint8Array[]): Uint8Array {
    return wasm.transientHash(elems);
  },
  hashToField(data: Uint8Array): Uint8Array {
    return wasm.hashToField(data);
  },
  persistentHash(data: Uint8Array): Uint8Array {
    return wasm.persistentHash(data);
  },
  persistentCommit(data: Uint8Array, opening: Uint8Array): Uint8Array {
    return wasm.persistentCommit(data, opening);
  },
  upgradeFromTransient(frBytes: Uint8Array): Uint8Array {
    return wasm.upgradeFromTransient(frBytes);
  },
  degradeToTransient(bytes: Uint8Array): Uint8Array {
    return wasm.degradeToTransient(bytes);
  },
  ecAdd(a: EcPoint, b: EcPoint): EcPoint {
    return wasm.ecAdd(a.x, a.y, b.x, b.y) as EcPoint;
  },
  ecMul(point: EcPoint, scalar: Uint8Array): EcPoint {
    return wasm.ecMul(point.x, point.y, scalar) as EcPoint;
  },
  ecMulGenerator(scalar: Uint8Array): EcPoint {
    return wasm.ecMulGenerator(scalar) as EcPoint;
  },
  ecNeg(point: EcPoint): EcPoint {
    return wasm.ecNeg(point.x, point.y) as EcPoint;
  },
  hashFieldsToCurve(elems: Uint8Array[]): EcPoint {
    return wasm.hashFieldsToCurve(elems) as EcPoint;
  },
  sampleCommCommRand(): Uint8Array {
    return wasm.sampleCommCommRand();
  },
  communicationCommitment(
    inputJson: string | undefined,
    outputJson: string | undefined,
    commCommRand: Uint8Array,
  ): Uint8Array {
    return wasm.communicationCommitment(inputJson, outputJson, commCommRand);
  },
  sampleSigningKey(): Uint8Array {
    return wasm.sampleSigningKey();
  },
  signatureVerifyingKey(signingKey: Uint8Array): Uint8Array {
    return wasm.signatureVerifyingKey(signingKey);
  },
  signData(signingKey: Uint8Array, message: Uint8Array): Uint8Array {
    return wasm.signData(signingKey, message);
  },
  verifySignature(verifyingKey: Uint8Array, message: Uint8Array, signature: Uint8Array): boolean {
    return wasm.verifySignature(verifyingKey, message, signature);
  },
  emptyStateValueBytes(): Uint8Array {
    return wasm.emptyStateValueBytes();
  },
  stateValueCounterBytes(value: bigint): Uint8Array {
    return wasm.stateValueCounterBytes(value);
  },
  stateValueArrayBytes(items: Uint8Array[]): Uint8Array {
    return wasm.stateValueArrayBytes(items);
  },
  readCounterAtBytes(stateBytes: Uint8Array, index: number): bigint {
    return wasm.readCounterAtBytes(stateBytes, index);
  },
  queryGatherJson(
    stateBytes: Uint8Array,
    address: Uint8Array,
    opsJson: string,
    caller?: Uint8Array,
  ): VmQueryResult {
    return wasm.queryGatherJson(stateBytes, address, opsJson, caller) as VmQueryResult;
  },
  irK(irBytes: Uint8Array): number {
    return wasm.irK(irBytes);
  },
  jsonIrToBinary(json: string): Uint8Array {
    return wasm.jsonIrToBinary(json);
  },
  buildContractProofPreimageBytes(input: BuildPreimageInput): Uint8Array {
    return wasm.buildContractProofPreimageBytes(
      input.inputJson,
      input.outputJson,
      input.privateTranscriptOutputsJson,
      input.verifiedOpsJson,
      input.bindingInput,
      input.commCommRand,
      input.keyLocation,
    );
  },
  checkPreimage(preimageBytes: Uint8Array, irBytes: Uint8Array): Array<number | null> {
    return (wasm.checkPreimage(preimageBytes, irBytes) as Array<number | null>).map(
      (v) => v ?? null,
    );
  },
  verifyProof(proofBytes: Uint8Array, vkBytes: Uint8Array, publicInputs: Uint8Array[]): boolean {
    return wasm.verifyProof(proofBytes, vkBytes, publicInputs);
  },
  generateUnsafeTestParams(k: number): Uint8Array {
    return wasm.generateUnsafeTestParams(k);
  },
  generateTestSrs(maxK: number): Uint8Array {
    return wasm.generateTestSrs(maxK);
  },
  downsizeTestSrs(srs: Uint8Array, k: number): Uint8Array {
    return wasm.downsizeTestSrs(srs, k);
  },
  verifyProofWithParams(
    proofBytes: Uint8Array,
    vkBytes: Uint8Array,
    publicInputs: Uint8Array[],
    paramsBytes: Uint8Array,
  ): boolean {
    return wasm.verifyProofWithParams(proofBytes, vkBytes, publicInputs, paramsBytes);
  },
  buildDeployTx(
    networkId: string,
    initialStateBytes: Uint8Array,
    operations: DeployOperation[],
    ttlSecs: bigint,
  ): BuiltDeployTx {
    return wasm.buildDeployTx(
      networkId,
      initialStateBytes,
      operations.map((op) => op.name),
      operations.map((op) => op.verifierKey),
      ttlSecs,
    ) as BuiltDeployTx;
  },
  buildCallsTx(input: BuildCallsTxInput): Uint8Array {
    return wasm.buildCallsTx(input.networkId, input.ttlSecs, [...input.calls]);
  },
  txHash(sealedTxBytes: Uint8Array): Uint8Array {
    return wasm.txHash(sealedTxBytes);
  },
  createLocalLedger(networkId: string): LocalLedgerEngine {
    const ledger = new wasm.LocalLedgerHandle(networkId);
    return {
      applyTx(
        sealedTxBytes: Uint8Array,
        nowSecs: bigint,
        verifyProofs: boolean,
        enforceBalancing: boolean,
        testSrs?: Uint8Array,
      ): LocalApplyResult {
        return ledger.applyTx(
          sealedTxBytes,
          nowSecs,
          verifyProofs,
          enforceBalancing,
          testSrs,
        ) as LocalApplyResult;
      },
      contractStateBytes(contractAddress: Uint8Array): Uint8Array | null {
        return ledger.contractStateBytes(contractAddress) ?? null;
      },
    };
  },
};

/** Options for `createWasmProver`. */
export interface WasmProverOptions extends ProverOptions {
  /** @deprecated Prefer `params` (accepts base URL or `(k) => Promise<Uint8Array>`). */
  readonly paramsFetcher?: ParamsFetcher;
}

/** Resolve any `ProverSource` into a browser/edge `ZKConfigProvider` (fetch or manifest). */
export function resolveBrowserZkConfigProvider(source: ProverSource): ZKConfigProvider {
  if (isZkConfigProvider(source)) return source;
  const manifest = extractArtifactManifest(source);
  if (manifest) return createManifestZkConfigProvider(manifest, fetchBytesFromUrl);
  return createFetchZkConfigProvider(source);
}

/**
 * Embedded WASM Halo2 `ProofProvider` backed by `midnight-wasm`.
 *
 * Accepts a base URL string/URL, a compiled contract's `artifacts` manifest (supports
 * Vite/Next/Cloudflare hashed static assets), or a custom `ZKConfigProvider`.
 */
export function createWasmProver(
  source: ProverSource,
  optionsOrFetcher?: ParamsFetcher | WasmProverOptions,
): ProverHandle {
  const zkConfigProvider = resolveBrowserZkConfigProvider(source);
  const opts: WasmProverOptions =
    typeof optionsOrFetcher === "function"
      ? { params: optionsOrFetcher }
      : (optionsOrFetcher ?? {});
  const paramsFetcher = resolveParamsFetcher(opts.params ?? opts.paramsFetcher, fetchBytesFromUrl);

  const handle = new wasm.WasmProverHandle();
  const loadedParams = new Map<number, Uint8Array>();
  const registeredKeys = new Map<string, ProvingKeyMaterial>();

  async function ensureParams(irBytes: Uint8Array): Promise<Uint8Array | undefined> {
    const k = wasm.irK(irBytes);
    const cached = loadedParams.get(k);
    if (cached) return cached;
    if (paramsFetcher) {
      const raw = await paramsFetcher(k);
      handle.insertParams(k, raw);
      loadedParams.set(k, raw);
      return raw;
    }
    if (opts.unsafeTestParams) {
      const raw = wasm.generateUnsafeTestParams(k);
      handle.insertParams(k, raw);
      loadedParams.set(k, raw);
      return raw;
    }
    return undefined;
  }

  async function resolveMaterial(circuitId: string): Promise<ProvingKeyMaterial> {
    const cached = registeredKeys.get(circuitId);
    if (cached) {
      await ensureParams(cached.ir);
      return cached;
    }

    if (!opts.unsafeTestParams) {
      const mat = await zkConfigProvider.getZkConfig(circuitId);
      await ensureParams(mat.ir);
      return mat;
    }

    const ir = await zkConfigProvider.getIr(circuitId);
    await ensureParams(ir);
    const compiled = handle.compileKeys(ir) as CompiledKeys;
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
      loadedParams.set(k, rawBytes);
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
        await ensureParams(material.ir);
        handle.registerKey(keyLocation, material.proverKey, material.verifierKey, material.ir);
      }
      return handle.proveTx(unprovenTxBytes) as ProvenTx;
    },

    async check(preimageBytes: Uint8Array, circuitId: string): Promise<Array<number | null>> {
      const ir = registeredKeys.get(circuitId)?.ir ?? (await zkConfigProvider.getIr(circuitId));
      return wasmEngine.checkPreimage(preimageBytes, ir);
    },

    async prove(
      preimageBytes: Uint8Array,
      circuitId: string,
      overwriteBindingInput?: Uint8Array,
    ): Promise<ProveResult> {
      const { proverKey, ir } = await resolveMaterial(circuitId);
      const res = handle.proveWithMaterial(
        preimageBytes,
        proverKey,
        ir,
        overwriteBindingInput,
      ) as ProveResult;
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
      if (loadedParams.size > 0) {
        const ir = material ? material.ir : await zkConfigProvider.getIr(circuitId);
        const params = loadedParams.get(wasm.irK(ir));
        if (params) {
          return wasmEngine.verifyProofWithParams(proofBytes, vk, publicInputs, params);
        }
      }
      return wasmEngine.verifyProof(proofBytes, vk, publicInputs);
    },

    async compileKeys(irBytes: Uint8Array): Promise<CompiledKeys> {
      await ensureParams(irBytes);
      return handle.compileKeys(irBytes) as CompiledKeys;
    },
  };
}
