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
 * `@rvcas/midnight/testing` — Zero-network, zero-Docker in-memory Compact contract simulator.
 *
 * Executes compiled Compact circuits (including constructors, witnesses, and all ledger ADTs)
 * and can check witnesses or generate & verify real Halo2 proofs in-process.
 */

import { createContractDirectory, type ContractDirectory } from "./client.js";
import {
  StateValue,
  buildProofPreimage,
  contractCallTrace,
  createCircuitContext,
  type CalleeContractClass,
  type CircuitContext,
  type CircuitResults,
  type ConstructorContext,
  type ConstructorResult,
  type ContractCallRecord,
  type ContractResolver,
} from "./compact.js";
import { getDefaultEngine, type GasSummary, type MidnightEngine } from "./engine.js";
import {
  bytesToHex,
  hexToBytes,
  type FinalizedTxData,
  type NetworkProvider,
  type ParamsFetcher,
} from "./providers.js";

/** Minimal structural shape of a `compact build`-generated `Contract` class. */
export interface CompiledContract<PS, W, C extends Record<string, (...args: never[]) => unknown>> {
  readonly witnesses: W;
  readonly impureCircuits: C;
  initialState(context: ConstructorContext<PS>, ...args: any[]): Promise<ConstructorResult<PS>>;
}

/** Result of executing an impure circuit inside `ContractSimulator`. */
export interface SimulationCallResult<PS, L, R> {
  readonly result: R;
  readonly ledger: L;
  readonly state: StateValue;
  readonly privateState: PS;
  readonly gas: GasSummary;
  readonly preimageBytes: Uint8Array;
  /** Cross-contract calls in transaction order. */
  readonly contractCalls: readonly ContractCallRecord[];
}

/** Simulators that can call each other's circuits; pass one instance to each simulator. */
export interface SimulatedContracts extends ContractResolver {
  register(
    address: Uint8Array,
    contract: CalleeContractClass,
    state: { get(): StateValue; set(next: StateValue): void },
  ): void;
  /** Store each callee's final state after a root call. */
  commit(calls: readonly ContractCallRecord[]): void;
}

/** Create an empty `SimulatedContracts`. */
export function createSimulatedContracts(): SimulatedContracts {
  const entries = new Map<
    string,
    {
      readonly contract: CalleeContractClass;
      readonly state: { get(): StateValue; set(next: StateValue): void };
    }
  >();
  return {
    register(address, contract, state) {
      entries.set(bytesToHex(address), { contract, state });
    },
    async resolve(address) {
      const entry = entries.get(bytesToHex(address));
      return entry && { contract: entry.contract, state: entry.state.get() };
    },
    commit(calls) {
      // No re-entrancy, so the last call to a contract holds its final state.
      for (const call of calls) {
        entries.get(bytesToHex(call.address))?.state.set(call.finalState);
      }
    },
  };
}

/** In-memory Compact contract simulator. */
export interface ContractSimulator<
  PS,
  L,
  C extends Record<
    string,
    (context: CircuitContext<PS>, ...args: any[]) => Promise<CircuitResults<PS, any>>
  >,
> {
  readonly contractAddress: Uint8Array;
  getState(): StateValue;
  getPrivateState(): PS;
  setPrivateState(next: PS): void;
  getLedger(): L;
  call<K extends keyof C & string>(
    circuitId: K,
    ...args: Parameters<C[K]> extends [CircuitContext<PS>, ...infer Rest] ? Rest : never
  ): Promise<SimulationCallResult<PS, L, Awaited<ReturnType<C[K]>>["result"]>>;
  check(preimageBytes: Uint8Array, irBytes: Uint8Array): Array<number | null>;
}

/** Create an in-memory simulator for a compiled Compact contract (runs its async constructor). */
export async function createContractSimulator<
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
  /** Lets this simulator's circuits call other simulators in `contracts`. */
  contracts?: SimulatedContracts;
}): Promise<ContractSimulator<PS, L, C>> {
  const engine = options.engine ?? getDefaultEngine();
  const contractAddress = options.contractAddress ?? new Uint8Array(32);
  const coinPublicKey = options.coinPublicKey ?? new Uint8Array(32);

  const init = await options.contract.initialState(
    {
      initialPrivateState: options.initialPrivateState,
      initialState: options.initialState,
      contractAddress,
      coinPublicKey,
      engine,
    },
    ...(options.constructorArgs ?? []),
  );

  let currentState = init.currentContractState;
  let currentPrivateState = init.currentPrivateState;
  options.contracts?.register(
    contractAddress,
    // SAFETY: generated contracts are instances of the generated `Contract` class.
    options.contract.constructor as unknown as CalleeContractClass,
    {
      get: () => currentState,
      set: (next) => {
        currentState = next;
      },
    },
  );

  return {
    contractAddress,

    getState(): StateValue {
      return currentState;
    },

    getPrivateState(): PS {
      return currentPrivateState;
    },

    setPrivateState(next: PS): void {
      currentPrivateState = next;
    },

    getLedger(): L {
      return options.ledger(currentState);
    },

    async call<K extends keyof C & string>(
      circuitId: K,
      ...args: Parameters<C[K]> extends [CircuitContext<PS>, ...infer Rest] ? Rest : never
    ): Promise<SimulationCallResult<PS, L, Awaited<ReturnType<C[K]>>["result"]>> {
      const fn = options.contract.impureCircuits[circuitId];
      if (!fn) {
        throw new Error(`Unknown impure circuit '${circuitId}'`);
      }
      const ctx = createCircuitContext({
        privateState: currentPrivateState,
        state: currentState,
        contractAddress,
        coinPublicKey,
        engine,
        contracts: options.contracts,
      });
      const out = await fn(ctx, ...args);
      const contractCalls = contractCallTrace(out.context);
      options.contracts?.commit(contractCalls);
      currentState = out.context.currentState;
      currentPrivateState = out.context.currentPrivateState;
      const preimageBytes = buildProofPreimage(out.context, circuitId);
      return {
        result: out.result,
        ledger: options.ledger(currentState),
        state: currentState,
        privateState: currentPrivateState,
        gas: out.context.proofData.gas,
        preimageBytes,
        contractCalls,
      };
    },

    check(preimageBytes: Uint8Array, irBytes: Uint8Array): Array<number | null> {
      return engine.checkPreimage(preimageBytes, irBytes);
    },
  };
}

/**
 * Insecure throwaway SRS shared by a test's provers (`params`) and its LocalNetwork
 * (`verifyProofs`), so the ledger verifies proofs offline. Tests only.
 */
export interface TestSrs {
  readonly maxK: number;
  readonly bytes: Uint8Array;
  readonly params: ParamsFetcher;
}

/** Generate a fresh `TestSrs` for circuits up to `2^maxK` rows. */
export function createTestSrs(maxK: number, engine: MidnightEngine = getDefaultEngine()): TestSrs {
  const bytes = engine.generateTestSrs(maxK);
  const byK = new Map<number, Uint8Array>();
  return {
    maxK,
    bytes,
    async params(k) {
      const cached = byK.get(k) ?? engine.downsizeTestSrs(bytes, k);
      byK.set(k, cached);
      return cached;
    },
  };
}

/** Options for `createLocalNetwork(...)`. */
export interface LocalNetworkOptions {
  readonly networkId?: string;
  /** `true`: Midnight's real params; a `TestSrs`: that SRS; `false` (default): skip. */
  readonly verifyProofs?: boolean | TestSrs;
  /** Enforce Dust/Zswap fee balancing (defaults to `false` for zero-wallet local dev). */
  readonly enforceBalancing?: boolean;
  /** Initial block timestamp in UNIX seconds (defaults to `Math.floor(Date.now() / 1000)`). */
  readonly startTimeSecs?: bigint;
  readonly engine?: MidnightEngine;
}

/** In-memory Midnight v9 `LedgerState` implementing `NetworkProvider` (`PublicDataProvider & MidnightProvider`). */
export interface LocalNetwork extends NetworkProvider {
  readonly networkId: string;
  /** Advance the simulated block timestamp by `deltaSecs`. */
  advanceTime(deltaSecs: bigint): void;
  /** Return the current simulated block height. */
  blockHeight(): bigint;
  /** Read a contract's current on-chain `StateValue` directly. */
  getContractState(address: string | Uint8Array): StateValue | null;
  /** Contracts deployed or connected through this network, callable from other contracts. */
  readonly contracts: ContractDirectory;
}

/**
 * Create a zero-Docker, in-memory Midnight v9 ledger network (`LedgerState<InMemoryDB>`)
 * implementing `PublicDataProvider & MidnightProvider` so `deployContract` / `connectContract`
 * can submit and apply real deploy + proven call transactions locally.
 */
export function createLocalNetwork(options: LocalNetworkOptions = {}): LocalNetwork {
  const engine = options.engine ?? getDefaultEngine();
  const networkId = options.networkId ?? "undeployed";
  const verifyProofs = options.verifyProofs ?? false;
  const testSrs = typeof verifyProofs === "object" ? verifyProofs.bytes : undefined;
  const enforceBalancing = options.enforceBalancing ?? false;
  const ledger = engine.createLocalLedger(networkId);
  const finalizedTxs = new Map<string, FinalizedTxData>();

  let nowSecs = options.startTimeSecs ?? BigInt(Math.floor(Date.now() / 1000));
  let height = 0n;

  return {
    networkId,
    contracts: createContractDirectory(),

    advanceTime(deltaSecs: bigint): void {
      nowSecs += deltaSecs;
    },

    blockHeight(): bigint {
      return height;
    },

    getContractState(address: string | Uint8Array): StateValue | null {
      const addrBytes = address instanceof Uint8Array ? address : hexToBytes(address);
      const raw = ledger.contractStateBytes(addrBytes);
      return raw ? new StateValue(raw, engine) : null;
    },

    async submitTx(txBytes: Uint8Array): Promise<string> {
      const res = ledger.applyTx(
        txBytes,
        nowSecs,
        verifyProofs === true,
        enforceBalancing,
        testSrs,
      );
      const txHash = bytesToHex(res.txHash);
      height += 1n;
      const blockHash = height.toString(16).padStart(64, "0");
      finalizedTxs.set(txHash, {
        txHash,
        blockHeight: height,
        blockHash,
        status: res.status,
      });
      if (res.status === "fail") {
        throw new Error(`LocalLedger transaction ${txHash} failed: ${res.error ?? "unknown"}`);
      }
      return txHash;
    },

    async queryContractState(contractAddress: string): Promise<Uint8Array | null> {
      return ledger.contractStateBytes(hexToBytes(contractAddress));
    },

    async watchForTxData(txHash: string): Promise<FinalizedTxData> {
      const clean = txHash.startsWith("0x") ? txHash.slice(2) : txHash;
      const data = finalizedTxs.get(clean);
      if (!data) {
        throw new Error(`Transaction ${txHash} not found in LocalNetwork`);
      }
      return data;
    },
  };
}
