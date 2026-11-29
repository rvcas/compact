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
 * High-level Midnight v9 contract deployment and typed circuit-call client.
 *
 * Builds canonical `midnight-ledger-v9` deploy and call transactions, proves them in-process
 * via `ProverHandle`, optionally balances via a `WalletProvider`, and submits them to any
 * `NetworkProvider` (local dev ledger or live Midnight indexer + node RPC).
 */

import {
  StateValue,
  createCircuitContext,
  type CircuitContext,
  type CircuitResults,
  type ConstructorContext,
  type ConstructorResult,
} from "./compact.js";
import type { MidnightEngine } from "./engine.js";
import {
  bytesToHex,
  hexToBytes,
  type ArtifactManifest,
  type FinalizedTxData,
  type NetworkProvider,
  type ProverHandle,
  type ProverOptions,
  type ProverSource,
  type WalletProvider,
} from "./providers.js";

/** Structural shape of a `compact build`-generated contract module (`import * as myContract from ...`). */
export interface ContractModule<
  PS,
  W,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
  InitArgs extends readonly unknown[] = readonly unknown[],
> {
  readonly Contract: new (witnesses: W) => {
    readonly witnesses: W;
    readonly impureCircuits: C;
    initialState(
      context: ConstructorContext<PS>,
      ...args: InitArgs
    ): Promise<ConstructorResult<PS>>;
  };
  readonly ledger: (state: StateValue) => L;
  readonly artifacts?: ArtifactManifest;
}

/** Result of submitting a proven & sealed Midnight v9 contract-call transaction. */
export interface CallTxResult<PS, L, R> {
  readonly result: R;
  readonly txHash: string;
  readonly txBytes: Uint8Array;
  readonly ledger: L;
  readonly state: StateValue;
  readonly privateState: PS;
  readonly finalized?: FinalizedTxData;
}

/** Strongly-typed circuit invocation methods derived from a contract's `ImpureCircuits`. */
export type BoundCircuits<
  PS,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
> = {
  readonly [K in keyof C & string]: (
    ...args: Parameters<C[K]> extends [CircuitContext<PS>, ...infer Rest] ? Rest : never
  ) => Promise<CallTxResult<PS, L, Awaited<ReturnType<C[K]>>["result"]>>;
};

/** Connected handle to a deployed Midnight contract with typed `call.<circuit>(...)` methods. */
export interface DeployedContract<
  PS,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
> {
  /** Lowercase 64-char hex Midnight contract address. */
  readonly address: string;
  /** Raw 32-byte Midnight contract address. */
  readonly addressBytes: Uint8Array;
  /** Transaction hash of the deployment (when created via `deployContract`). */
  readonly deployTxHash?: string;
  /** Typed async methods for every impure circuit on the contract. */
  readonly call: BoundCircuits<PS, L, C>;
  /** Fetch and decode the latest on-chain ledger state for this contract. */
  ledger(): Promise<L>;
  /** Fetch the raw on-chain `StateValue` for this contract. */
  state(): Promise<StateValue>;
  /** Return the current local private state. */
  getPrivateState(): PS;
  /** Replace the current local private state. */
  setPrivateState(next: PS): void;
}

/** Options for `deployContract(...)`. */
export interface DeployContractOptions<
  PS,
  W,
  InitArgs extends readonly unknown[] = readonly unknown[],
> {
  readonly network: NetworkProvider;
  readonly prover?: ProverHandle | ProverOptions;
  readonly wallet?: WalletProvider;
  readonly witnesses?: W;
  readonly privateState?: PS;
  readonly args?: InitArgs;
  readonly networkId?: string;
  readonly ttlSecs?: bigint;
  readonly coinPublicKey?: Uint8Array;
}

/** Options for `connectContract(...)`. */
export interface ConnectContractOptions<PS, W> {
  readonly address: string | Uint8Array;
  readonly network: NetworkProvider;
  readonly prover?: ProverHandle | ProverOptions;
  readonly wallet?: WalletProvider;
  readonly witnesses?: W;
  readonly privateState?: PS;
  readonly networkId?: string;
  readonly ttlSecs?: bigint;
  readonly coinPublicKey?: Uint8Array;
}

function isProverHandle(value: unknown): value is ProverHandle {
  return (
    typeof value === "object" &&
    value !== null &&
    typeof (value as ProverHandle).prove === "function" &&
    typeof (value as ProverHandle).proveTx === "function"
  );
}

function defaultTtlSecs(): bigint {
  return BigInt(Math.floor(Date.now() / 1000) + 1800);
}

function normalizeAddress(address: string | Uint8Array): { hex: string; bytes: Uint8Array } {
  if (address instanceof Uint8Array) {
    return { hex: bytesToHex(address), bytes: new Uint8Array(address) };
  }
  const bytes = hexToBytes(address);
  return { hex: bytesToHex(bytes), bytes };
}

/** Internal engine-parameterized implementation of `connectContract`. */
export function connectContractWithEngine<
  PS,
  W,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
  InitArgs extends readonly unknown[],
>(
  contractModule: ContractModule<PS, W, L, C, InitArgs>,
  options: ConnectContractOptions<PS, W>,
  engine: MidnightEngine,
  makeProver: (source: ProverSource, opts?: ProverOptions) => ProverHandle,
  deployTxHash?: string,
  initialCachedState?: StateValue,
): DeployedContract<PS, L, C> {
  const { hex: addressHex, bytes: addressBytes } = normalizeAddress(options.address);
  const networkId = options.networkId ?? options.network.networkId ?? "undeployed";
  const contract = new contractModule.Contract((options.witnesses ?? {}) as W);
  const prover: ProverHandle | undefined = isProverHandle(options.prover)
    ? options.prover
    : contractModule.artifacts
      ? makeProver(contractModule.artifacts, options.prover)
      : undefined;

  let currentPrivateState = (options.privateState ?? {}) as PS;
  let lastState: StateValue | undefined = initialCachedState;

  async function fetchState(): Promise<StateValue> {
    const raw = await options.network.queryContractState(addressHex);
    if (!raw) {
      throw new Error(`Contract 0x${addressHex} not found on network '${networkId}'`);
    }
    const state = new StateValue(raw, engine, lastState?.slots ?? new Map());
    lastState = state;
    return state;
  }

  const circuitNames = Object.keys(contract.impureCircuits);
  const boundCalls: Record<string, (...args: unknown[]) => Promise<CallTxResult<PS, L, unknown>>> =
    {};

  for (const circuitId of circuitNames) {
    const fn = contract.impureCircuits[circuitId]!;
    boundCalls[circuitId] = async (...args: unknown[]): Promise<CallTxResult<PS, L, unknown>> => {
      if (!prover) {
        throw new Error(
          `No prover available for circuit '${circuitId}'. Pass \`prover\` or use a contract module exporting \`artifacts\`.`,
        );
      }

      const currentState = await fetchState();
      const ctx = createCircuitContext({
        privateState: currentPrivateState,
        state: currentState,
        contractAddress: addressBytes,
        coinPublicKey: options.coinPublicKey,
        engine,
      });

      const out = await fn(ctx, ...args);
      const verifiedOpsJson = out.context.proofData.verifiedOpsJson[0] ?? "[]";
      const privateTranscriptOutputsJson =
        out.context.proofData.privateTranscriptOutputsJson.length > 0
          ? `[${out.context.proofData.privateTranscriptOutputsJson.join(",")}]`
          : undefined;

      const vkBytes = await prover.getVerifierKey(circuitId);
      const unprovenTx = engine.buildCallTx({
        networkId,
        contractAddress: addressBytes,
        entryPoint: circuitId,
        contractStateBytes: currentState.bytes,
        verifierKeyBytes: vkBytes,
        verifiedOpsJson,
        inputJson: out.context.proofData.inputJson,
        outputJson: out.context.proofData.outputJson,
        privateTranscriptOutputsJson,
        keyLocation: circuitId,
        ttlSecs: options.ttlSecs ?? defaultTtlSecs(),
      });

      const proven = await prover.proveTx(unprovenTx, [circuitId]);
      const finalTxBytes = options.wallet
        ? await options.wallet.balanceTx(proven.txBytes)
        : proven.txBytes;
      const submittedHash = await options.network.submitTx(finalTxBytes);
      const finalized = await options.network.watchForTxData(submittedHash);

      currentPrivateState = out.context.currentPrivateState;
      const updatedRaw = await options.network.queryContractState(addressHex);
      const updatedState = updatedRaw
        ? new StateValue(updatedRaw, engine, out.context.currentState.slots)
        : out.context.currentState;
      lastState = updatedState;

      return {
        result: out.result,
        txHash: submittedHash,
        txBytes: finalTxBytes,
        ledger: contractModule.ledger(updatedState),
        state: updatedState,
        privateState: currentPrivateState,
        finalized,
      };
    };
  }

  return {
    address: addressHex,
    addressBytes,
    deployTxHash,
    call: boundCalls as BoundCircuits<PS, L, C>,
    async ledger(): Promise<L> {
      return contractModule.ledger(await fetchState());
    },
    async state(): Promise<StateValue> {
      return fetchState();
    },
    getPrivateState(): PS {
      return currentPrivateState;
    },
    setPrivateState(next: PS): void {
      currentPrivateState = next;
    },
  };
}

/** Internal engine-parameterized implementation of `deployContract`. */
export async function deployContractWithEngine<
  PS,
  W,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
  InitArgs extends readonly unknown[],
>(
  contractModule: ContractModule<PS, W, L, C, InitArgs>,
  options: DeployContractOptions<PS, W, InitArgs>,
  engine: MidnightEngine,
  makeProver: (source: ProverSource, opts?: ProverOptions) => ProverHandle,
): Promise<DeployedContract<PS, L, C>> {
  const networkId = options.networkId ?? options.network.networkId ?? "undeployed";
  const contract = new contractModule.Contract((options.witnesses ?? {}) as W);
  const prover: ProverHandle = isProverHandle(options.prover)
    ? options.prover
    : contractModule.artifacts
      ? makeProver(contractModule.artifacts, options.prover)
      : (() => {
          throw new Error(
            "deployContract requires `prover` or a compiled contract module exporting `artifacts`",
          );
        })();

  const init = await contract.initialState(
    {
      initialPrivateState: (options.privateState ?? {}) as PS,
      coinPublicKey: options.coinPublicKey,
      engine,
    },
    ...((options.args ?? []) as unknown as InitArgs),
  );

  const circuitNames = Object.keys(contract.impureCircuits);
  const operations = await Promise.all(
    circuitNames.map(async (name) => ({
      name,
      verifierKey: await prover.getVerifierKey(name),
    })),
  );

  const built = engine.buildDeployTx(
    networkId,
    init.currentContractState.bytes,
    operations,
    options.ttlSecs ?? defaultTtlSecs(),
  );

  const finalTxBytes = options.wallet
    ? await options.wallet.balanceTx(built.txBytes)
    : built.txBytes;
  const submittedHash = await options.network.submitTx(finalTxBytes);
  await options.network.watchForTxData(submittedHash);

  return connectContractWithEngine(
    contractModule,
    {
      address: built.contractAddress,
      network: options.network,
      prover,
      wallet: options.wallet,
      witnesses: options.witnesses,
      privateState: init.currentPrivateState,
      networkId,
      ttlSecs: options.ttlSecs,
      coinPublicKey: options.coinPublicKey,
    },
    engine,
    makeProver,
    submittedHash,
    init.currentContractState,
  );
}
