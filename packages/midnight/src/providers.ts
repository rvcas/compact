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

import type { ContractDirectory } from "./client.js";
import type { CompiledKeys, ProveResult, ProvenTx } from "./engine.js";

/** Target Midnight network environment. */
export type NetworkId = "undeployed" | "preview" | "preprod" | "mainnet";

/** Public circuit artifacts emitted by `compact build` (or built-in Zswap/Dust circuits). */
export interface ProvingKeyMaterial {
  readonly proverKey: Uint8Array;
  readonly verifierKey: Uint8Array;
  readonly ir: Uint8Array;
}

/** Key material registered under a call's key location (`${addressHex}/${circuitId}`). */
export interface KeyRegistration {
  readonly keyLocation: string;
  readonly material: ProvingKeyMaterial;
}

/** Per-circuit asset URLs (e.g. bundler-hashed `new URL(..., import.meta.url)` emitted by `compact build`). */
export interface CircuitArtifactUrls {
  readonly ir: string | URL;
  readonly proverKey: string | URL;
  readonly verifierKey: string | URL;
}

/** Map of circuit name to its artifact URLs (`export const artifacts` in compiled contracts). */
export type ArtifactManifest = Readonly<Record<string, CircuitArtifactUrls>>;

/** Loads `.bzkir`, `.prover`, and `.verifier` circuit artifacts by circuit ID. */
export interface ZKConfigProvider {
  getZkConfig(circuitId: string): Promise<ProvingKeyMaterial>;
  getProverKey(circuitId: string): Promise<Uint8Array>;
  getVerifierKey(circuitId: string): Promise<Uint8Array>;
  getIr(circuitId: string): Promise<Uint8Array>;
}

/**
 * Any artifact source accepted by `createProver(...)`:
 * - `string` — local build directory (Node) or HTTP/relative base URL (browser & serverless Node)
 * - `URL` — `file://` directory (Node) or `http(s)://` base URL
 * - `ArtifactManifest` or `{ artifacts: ArtifactManifest }` — per-circuit asset URLs (supports Vite/Next/Cloudflare hashed assets!)
 * - `ZKConfigProvider` — custom backend (R2, S3, IndexedDB, memory)
 */
export type ProverSource =
  | string
  | URL
  | ArtifactManifest
  | { readonly artifacts: ArtifactManifest }
  | ZKConfigProvider;

/** Fetcher for KZG SRS bytes (`bls_midnight_2p{k}`). */
export type ParamsFetcher = (k: number) => Promise<Uint8Array>;

/** KZG SRS source: base URL (`${base}/bls_midnight_2p${k}`) or custom `(k) => Promise<Uint8Array>` loader. */
export type ParamsSource = string | URL | ParamsFetcher;

/** Options for `createProver`, `createNativeProver`, and `createWasmProver`. */
export interface ProverOptions {
  /** KZG SRS base URL (`${base}/bls_midnight_2p${k}`) or custom `(k) => Promise<Uint8Array>` loader. */
  readonly params?: ParamsSource;
  /**
   * Generate insecure offline KZG SRS + circuit keys on demand when `.prover`/`.verifier`
   * artifacts are absent (e.g. contracts built with `--skip-zk` in offline tests). Never use in production.
   */
  readonly unsafeTestParams?: boolean;
}

/** Embedded or remote ZK proof provider (replaces the legacy Docker proof server). */
export interface ProofProvider {
  check(preimageBytes: Uint8Array, circuitId: string): Promise<Array<number | null>>;
  prove(
    preimageBytes: Uint8Array,
    circuitId: string,
    overwriteBindingInput?: Uint8Array,
  ): Promise<ProveResult>;
  verify(proofBytes: Uint8Array, circuitId: string, publicInputs: Uint8Array[]): Promise<boolean>;
  compileKeys?(irBytes: Uint8Array): Promise<CompiledKeys>;
}

/** Prover instance returned by `createProver`, `createNativeProver`, and `createWasmProver`. */
export interface ProverHandle extends ProofProvider {
  insertParams(k: number, rawBytes: Uint8Array): void;
  registerKeys(circuitId: string, material: ProvingKeyMaterial): void;
  getVerifierKey(circuitId: string): Promise<Uint8Array>;
  getKeyMaterial(circuitId: string): Promise<ProvingKeyMaterial>;
  /** Prove every call in an unproven transaction, registering `keys` first. */
  proveTx(unprovenTxBytes: Uint8Array, keys?: readonly KeyRegistration[]): Promise<ProvenTx>;
}

/** Local storage provider for private contract state and contract signing keys. */
export interface PrivateStateProvider<PS = unknown> {
  get(privateStateId: string): Promise<PS | null>;
  set(privateStateId: string, state: PS): Promise<void>;
  remove(privateStateId: string): Promise<void>;
  clear(): Promise<void>;
  getSigningKey(contractAddress: string): Promise<Uint8Array | null>;
  setSigningKey(contractAddress: string, signingKey: Uint8Array): Promise<void>;
  removeSigningKey(contractAddress: string): Promise<void>;
}

/** Finalized transaction metadata returned by the Midnight Indexer. */
export interface FinalizedTxData {
  readonly txHash: string;
  readonly blockHeight: bigint;
  readonly blockHash: string;
  readonly status: "succeed" | "partial" | "fail";
}

/** Read-only query & subscription provider targeting a Midnight Indexer (GraphQL). */
export interface PublicDataProvider {
  queryContractState(contractAddress: string): Promise<Uint8Array | null>;
  watchForTxData(txHash: string): Promise<FinalizedTxData>;
}

/** Wallet adapter for balancing, signing, and exposing public keys. */
export interface WalletProvider {
  readonly coinPublicKey: string;
  readonly encryptionPublicKey: string;
  balanceTx(txBytes: Uint8Array): Promise<Uint8Array>;
}

/** Network submission adapter. */
export interface MidnightProvider {
  submitTx(txBytes: Uint8Array): Promise<string>;
}

/** Combined read + submit network provider (e.g. local dev ledger or indexer + node RPC). */
export interface NetworkProvider extends PublicDataProvider, MidnightProvider {
  readonly networkId?: string;
  /** Contracts callable cross-contract (e.g. `LocalNetwork` deployments). */
  readonly contracts?: ContractDirectory;
}

/** Full bundle of providers required for live network interactions. */
export interface MidnightProviders<PS = unknown> {
  readonly publicDataProvider: PublicDataProvider;
  readonly privateStateProvider: PrivateStateProvider<PS>;
  readonly zkConfigProvider: ZKConfigProvider;
  readonly proofProvider: ProofProvider;
  readonly walletProvider: WalletProvider;
  readonly midnightProvider: MidnightProvider;
}

/** Fetch raw bytes from an HTTP(S) or relative URL using standard `fetch`. */
export async function fetchBytesFromUrl(ref: string | URL): Promise<Uint8Array> {
  const url = ref instanceof URL ? ref.href : ref;
  const res = await fetch(url);
  if (!res.ok) {
    throw new Error(`Failed to fetch ZK artifact ${url}: HTTP ${res.status}`);
  }
  return new Uint8Array(await res.arrayBuffer());
}

/** Runtime-agnostic `ZKConfigProvider` fetching `zkir/<circuit>.bzkir` and `keys/<circuit>.{prover,verifier}` over HTTP(S). */
export function createFetchZkConfigProvider(baseUrl: string | URL): ZKConfigProvider {
  const raw = baseUrl instanceof URL ? baseUrl.href : baseUrl;
  const root = raw.endsWith("/") ? raw.slice(0, -1) : raw;

  const getProverKey = (circuitId: string): Promise<Uint8Array> =>
    fetchBytesFromUrl(`${root}/keys/${circuitId}.prover`);

  const getVerifierKey = (circuitId: string): Promise<Uint8Array> =>
    fetchBytesFromUrl(`${root}/keys/${circuitId}.verifier`);

  const getIr = (circuitId: string): Promise<Uint8Array> =>
    fetchBytesFromUrl(`${root}/zkir/${circuitId}.bzkir`);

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

/**
 * `ZKConfigProvider` backed by a per-circuit `ArtifactManifest` (e.g. `export const artifacts`
 * emitted by `compact build`, including bundler-hashed Vite/Next/Cloudflare static asset URLs).
 */
export function createManifestZkConfigProvider(
  manifest: ArtifactManifest,
  loadAsset: (ref: string | URL) => Promise<Uint8Array> = fetchBytesFromUrl,
): ZKConfigProvider {
  function requireCircuit(circuitId: string): CircuitArtifactUrls {
    const entry = manifest[circuitId];
    if (!entry) {
      throw new Error(`Circuit '${circuitId}' not found in contract artifact manifest`);
    }
    return entry;
  }

  const getProverKey = (circuitId: string): Promise<Uint8Array> =>
    loadAsset(requireCircuit(circuitId).proverKey);

  const getVerifierKey = (circuitId: string): Promise<Uint8Array> =>
    loadAsset(requireCircuit(circuitId).verifierKey);

  const getIr = (circuitId: string): Promise<Uint8Array> => loadAsset(requireCircuit(circuitId).ir);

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

/** In-memory `ZKConfigProvider` from preloaded `ProvingKeyMaterial` entries. */
export function createMemoryZkConfigProvider(
  entries: Readonly<Record<string, ProvingKeyMaterial>>,
): ZKConfigProvider {
  function requireCircuit(circuitId: string): ProvingKeyMaterial {
    const mat = entries[circuitId];
    if (!mat) {
      throw new Error(`Circuit '${circuitId}' not found in memory ZKConfigProvider`);
    }
    return mat;
  }

  return {
    async getZkConfig(circuitId: string): Promise<ProvingKeyMaterial> {
      return requireCircuit(circuitId);
    },
    async getProverKey(circuitId: string): Promise<Uint8Array> {
      return requireCircuit(circuitId).proverKey;
    },
    async getVerifierKey(circuitId: string): Promise<Uint8Array> {
      return requireCircuit(circuitId).verifierKey;
    },
    async getIr(circuitId: string): Promise<Uint8Array> {
      return requireCircuit(circuitId).ir;
    },
  };
}

/** Type guard for `ZKConfigProvider`. */
export function isZkConfigProvider(source: unknown): source is ZKConfigProvider {
  return (
    typeof source === "object" &&
    source !== null &&
    typeof (source as ZKConfigProvider).getIr === "function" &&
    typeof (source as ZKConfigProvider).getZkConfig === "function"
  );
}

/** Extract an `ArtifactManifest` from either a raw manifest or a compiled contract module `{ artifacts }`. */
export function extractArtifactManifest(source: unknown): ArtifactManifest | null {
  if (typeof source !== "object" || source === null || source instanceof URL) return null;
  if (isZkConfigProvider(source)) return null;
  const candidate =
    "artifacts" in source &&
    typeof (source as { artifacts: unknown }).artifacts === "object" &&
    (source as { artifacts: unknown }).artifacts !== null
      ? (source as { artifacts: ArtifactManifest }).artifacts
      : (source as ArtifactManifest);
  return candidate;
}

/** Normalize a `ParamsSource` (base URL or custom callback) into a `ParamsFetcher`. */
export function resolveParamsFetcher(
  params?: ParamsSource,
  loadAsset: (ref: string | URL) => Promise<Uint8Array> = fetchBytesFromUrl,
): ParamsFetcher | undefined {
  if (!params) return undefined;
  if (typeof params === "function") return params;
  const raw = params instanceof URL ? params.href : params;
  const root = raw.endsWith("/") ? raw.slice(0, -1) : raw;
  return (k: number): Promise<Uint8Array> => loadAsset(`${root}/bls_midnight_2p${k}`);
}

/**
 * Wrap a lazily-loaded `ProverHandle` factory so importing `@rvcas/midnight` stays lightweight
 * and only loads the native addon or `.wasm` binary when proving/checking/verifying is called.
 */
export function createLazyProver(load: () => Promise<ProverHandle>): ProverHandle {
  let pending: Promise<ProverHandle> | undefined;
  const queuedParams: Array<[number, Uint8Array]> = [];
  const queuedKeys: Array<[string, ProvingKeyMaterial]> = [];

  function getProver(): Promise<ProverHandle> {
    if (!pending) {
      pending = load().then((prover) => {
        for (const [k, bytes] of queuedParams) prover.insertParams(k, bytes);
        for (const [id, mat] of queuedKeys) prover.registerKeys(id, mat);
        queuedParams.length = 0;
        queuedKeys.length = 0;
        return prover;
      });
    }
    return pending;
  }

  return {
    insertParams(k: number, rawBytes: Uint8Array): void {
      if (pending) {
        void pending.then((p) => p.insertParams(k, rawBytes));
      } else {
        queuedParams.push([k, rawBytes]);
      }
    },

    registerKeys(circuitId: string, material: ProvingKeyMaterial): void {
      if (pending) {
        void pending.then((p) => p.registerKeys(circuitId, material));
      } else {
        queuedKeys.push([circuitId, material]);
      }
    },

    async check(preimageBytes: Uint8Array, circuitId: string): Promise<Array<number | null>> {
      return (await getProver()).check(preimageBytes, circuitId);
    },

    async prove(
      preimageBytes: Uint8Array,
      circuitId: string,
      overwriteBindingInput?: Uint8Array,
    ): Promise<ProveResult> {
      return (await getProver()).prove(preimageBytes, circuitId, overwriteBindingInput);
    },

    async verify(
      proofBytes: Uint8Array,
      circuitId: string,
      publicInputs: Uint8Array[],
    ): Promise<boolean> {
      return (await getProver()).verify(proofBytes, circuitId, publicInputs);
    },

    async compileKeys(irBytes: Uint8Array): Promise<CompiledKeys> {
      const prover = await getProver();
      if (!prover.compileKeys) {
        throw new Error("Prover does not support compileKeys");
      }
      return prover.compileKeys(irBytes);
    },

    async getVerifierKey(circuitId: string): Promise<Uint8Array> {
      return (await getProver()).getVerifierKey(circuitId);
    },

    async getKeyMaterial(circuitId: string): Promise<ProvingKeyMaterial> {
      return (await getProver()).getKeyMaterial(circuitId);
    },

    async proveTx(
      unprovenTxBytes: Uint8Array,
      keys?: readonly KeyRegistration[],
    ): Promise<ProvenTx> {
      return (await getProver()).proveTx(unprovenTxBytes, keys);
    },
  };
}

/** Configuration for the zero-dependency Midnight Node JSON-RPC submission provider. */
export interface NodeRpcProviderConfig {
  readonly rpcUrl: string;
  readonly method?: string;
  readonly headers?: Record<string, string>;
}

/**
 * Runtime-agnostic Midnight Node JSON-RPC `MidnightProvider` using native `fetch` (zero external deps).
 */
export function createNodeRpcProvider(config: string | NodeRpcProviderConfig): MidnightProvider {
  const cfg: NodeRpcProviderConfig = typeof config === "string" ? { rpcUrl: config } : config;
  const method = cfg.method ?? "author_submitExtrinsic";
  let nextId = 1;

  return {
    async submitTx(txBytes: Uint8Array): Promise<string> {
      const res = await fetch(cfg.rpcUrl, {
        method: "POST",
        headers: {
          "content-type": "application/json",
          ...cfg.headers,
        },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: nextId++,
          method,
          params: [`0x${bytesToHex(txBytes)}`],
        }),
      });
      if (!res.ok) {
        throw new Error(`Midnight Node RPC HTTP ${res.status}: ${await res.text()}`);
      }
      const payload = (await res.json()) as {
        result?: string;
        error?: { code?: number; message?: string };
      };
      if (payload.error) {
        throw new Error(
          `Midnight Node RPC error (${payload.error.code ?? "unknown"}): ${payload.error.message ?? "submitTx failed"}`,
        );
      }
      if (typeof payload.result !== "string") {
        throw new Error("Midnight Node RPC response missing transaction hash result");
      }
      return payload.result;
    },
  };
}

/** Zero-dependency in-memory private state provider (ideal for tests and ephemeral scripts). */
export function createMemoryPrivateStateProvider<PS = unknown>(): PrivateStateProvider<PS> {
  const states = new Map<string, PS>();
  const signingKeys = new Map<string, Uint8Array>();

  return {
    async get(id: string): Promise<PS | null> {
      return states.has(id) ? (states.get(id) as PS) : null;
    },
    async set(id: string, state: PS): Promise<void> {
      states.set(id, state);
    },
    async remove(id: string): Promise<void> {
      states.delete(id);
    },
    async clear(): Promise<void> {
      states.clear();
      signingKeys.clear();
    },
    async getSigningKey(address: string): Promise<Uint8Array | null> {
      const key = signingKeys.get(address);
      return key ? new Uint8Array(key) : null;
    },
    async setSigningKey(address: string, key: Uint8Array): Promise<void> {
      signingKeys.set(address, new Uint8Array(key));
    },
    async removeSigningKey(address: string): Promise<void> {
      signingKeys.delete(address);
    },
  };
}

/** Configuration for the zero-dependency Midnight Indexer GraphQL provider. */
export interface IndexerProviderConfig {
  readonly httpUrl: string;
  readonly wsUrl?: string;
  readonly headers?: Record<string, string>;
}

/** Decode a lowercase/uppercase hex string (with optional `0x` prefix) to bytes. */
export function hexToBytes(hex: string): Uint8Array {
  const clean = hex.startsWith("0x") || hex.startsWith("0X") ? hex.slice(2) : hex;
  if (clean.length % 2 !== 0) {
    throw new Error(`Invalid hex string length: ${clean.length}`);
  }
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) {
    const byte = Number.parseInt(clean.slice(i * 2, i * 2 + 2), 16);
    if (Number.isNaN(byte)) {
      throw new Error(`Invalid hex character at offset ${i * 2}`);
    }
    out[i] = byte;
  }
  return out;
}

/** Encode bytes as lowercase hex without `0x` prefix. */
export function bytesToHex(bytes: Uint8Array): string {
  let out = "";
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i]!.toString(16).padStart(2, "0");
  }
  return out;
}

/**
 * Runtime-agnostic GraphQL HTTP `PublicDataProvider` using native `fetch` (zero external deps).
 */
export function createIndexerPublicDataProvider(config: IndexerProviderConfig): PublicDataProvider {
  async function graphql<T>(query: string, variables: Record<string, unknown>): Promise<T> {
    const res = await fetch(config.httpUrl, {
      method: "POST",
      headers: {
        "content-type": "application/json",
        ...config.headers,
      },
      body: JSON.stringify({ query, variables }),
    });
    if (!res.ok) {
      throw new Error(`Indexer GraphQL HTTP ${res.status}: ${await res.text()}`);
    }
    const payload = (await res.json()) as { data?: T; errors?: Array<{ message: string }> };
    if (payload.errors && payload.errors.length > 0) {
      throw new Error(`Indexer GraphQL error: ${payload.errors.map((e) => e.message).join("; ")}`);
    }
    if (!payload.data) {
      throw new Error("Indexer GraphQL response missing data");
    }
    return payload.data;
  }

  return {
    async queryContractState(contractAddress: string): Promise<Uint8Array | null> {
      const data = await graphql<{
        contractAction: { state: string } | null;
      }>(
        `
          query ContractState($address: HexEncoded!) {
            contractAction(address: $address) {
              state
            }
          }
        `,
        { address: contractAddress },
      );
      return data.contractAction ? hexToBytes(data.contractAction.state) : null;
    },

    async watchForTxData(txHash: string): Promise<FinalizedTxData> {
      const data = await graphql<{
        transactions: Array<{
          hash: string;
          block: { height: number; hash: string };
          applyStage: string;
        }>;
      }>(
        `
          query TransactionByHash($hash: HexEncoded!) {
            transactions(offset: { hash: $hash }) {
              hash
              applyStage
              block {
                height
                hash
              }
            }
          }
        `,
        { hash: txHash },
      );
      const tx = data.transactions[0];
      if (!tx) {
        throw new Error(`Transaction ${txHash} not found on indexer`);
      }
      const status =
        tx.applyStage === "SucceedEntirely"
          ? "succeed"
          : tx.applyStage === "SucceedPartially"
            ? "partial"
            : "fail";
      return {
        txHash: tx.hash,
        blockHeight: BigInt(tx.block.height),
        blockHash: tx.block.hash,
        status,
      };
    },
  };
}
