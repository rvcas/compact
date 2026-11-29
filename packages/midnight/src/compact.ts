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
 * `@rvcas/midnight/compact` — Compact smart contract runtime.
 *
 * Everything specific to the Compact language lives here so `@rvcas/midnight` stays
 * completely decoupled from Compact. Compiled `.compact` contracts import this module.
 */

import {
  canonicalKey,
  cloneSlotValue,
  computeMerkleRoot,
  decodeAdtValue,
  defaultAdt,
  isAdtBox,
  makeListView,
  makeMapView,
  makeMerkleTreeView,
  makeSetView,
  readPath,
  resolveContainer,
  writePath,
  type AdtCounterBox,
  type AdtKind,
  type AdtListBox,
  type AdtMapBox,
  type AdtMerkleTreeBox,
  type AdtSetBox,
  type LedgerListView,
  type LedgerMapView,
  type LedgerMerkleTreeView,
  type LedgerPath,
  type LedgerSetView,
  type Maybe,
  type MerkleTreeDigest,
  type MerkleTreePath,
  type MerkleTreePathEntry,
} from "./compact-adts.js";
import { getDefaultEngine, type EcPoint, type GasSummary, type MidnightEngine } from "./engine.js";

export {
  defaultAdt,
  type AdtKind,
  type LedgerListView,
  type LedgerMapView,
  type LedgerMerkleTreeView,
  type LedgerPath,
  type LedgerSetView,
  type Maybe,
  type MerkleTreeDigest,
  type MerkleTreePath,
  type MerkleTreePathEntry,
};

/** Runtime error thrown by Compact contract assertions and type guards. */
export class CompactError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "CompactError";
  }
}

/** BLS12-381 scalar field modulus `r` used by Compact `Field` values. */
export const MAX_FIELD: bigint =
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000n;

/** Affine JubJub curve point. */
export interface JubjubPoint {
  readonly x: bigint;
  readonly y: bigint;
}

/** Compact `assert(condition, message)` builtin. */
export function assert(condition: boolean, message: string): void {
  if (!condition) {
    throw new CompactError(`failed assert: ${message}`);
  }
}

/** Structural deep equality for Compact values (`bigint`, `Uint8Array`, arrays, records). */
export function equal(a: unknown, b: unknown): boolean {
  if (Object.is(a, b)) return true;
  if (a instanceof Uint8Array && b instanceof Uint8Array) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (a[i] !== b[i]) return false;
    }
    return true;
  }
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (!equal(a[i], b[i])) return false;
    }
    return true;
  }
  if (
    typeof a === "object" &&
    a !== null &&
    typeof b === "object" &&
    b !== null &&
    Object.getPrototypeOf(a) === Object.getPrototypeOf(b)
  ) {
    const ka = Object.keys(a as Record<string, unknown>);
    const kb = Object.keys(b as Record<string, unknown>);
    if (ka.length !== kb.length) return false;
    for (const k of ka) {
      if (
        !Object.prototype.hasOwnProperty.call(b, k) ||
        !equal((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k])
      ) {
        return false;
      }
    }
    return true;
  }
  return false;
}

/** Encode a non-negative `bigint` into a fixed-length little-endian `Uint8Array`. */
export function bigIntToLeBytes(value: bigint, length: number): Uint8Array {
  if (value < 0n) {
    throw new CompactError(`expected non-negative bigint, got ${value}`);
  }
  const out = new Uint8Array(length);
  let cur = value;
  for (let i = 0; i < length; i++) {
    out[i] = Number(cur & 0xffn);
    cur >>= 8n;
  }
  if (cur !== 0n) {
    throw new CompactError(`bigint ${value} does not fit in ${length} bytes`);
  }
  return out;
}

/** Decode a little-endian `Uint8Array` into a non-negative `bigint`. */
export function leBytesToBigInt(bytes: Uint8Array): bigint {
  let out = 0n;
  for (let i = bytes.length - 1; i >= 0; i--) {
    out = (out << 8n) | BigInt(bytes[i]!);
  }
  return out;
}

/** Compact `convertBigintToBytes(len, value)` helper. */
export function convertBigintToBytes(length: number, value: bigint): Uint8Array {
  return bigIntToLeBytes(value, length);
}

/** Compact `convertBytesToField(bytes)` helper. */
export function convertBytesToField(bytes: Uint8Array): bigint {
  return leBytesToBigInt(bytes) % (MAX_FIELD + 1n);
}

/** Compact `convertNumericToJubjubScalar(value)` helper. */
export function convertNumericToJubjubScalar(value: bigint): bigint {
  return value;
}

/** Canonical Midnight FAB value atom sequence (arrays of byte chunks). */
export type Value = Uint8Array[];

/** Canonical Midnight FAB alignment atom. */
export type AlignmentAtom =
  | { readonly tag: "field" }
  | { readonly tag: "bytes"; readonly length: number }
  | { readonly tag: "compress" };

/** Canonical Midnight FAB alignment segment. */
export type AlignmentSegment = { readonly tag: "atom"; readonly value: AlignmentAtom };

/** Canonical Midnight FAB alignment descriptor. */
export type Alignment = AlignmentSegment[];

/** Field-aligned binary value pairing raw atoms with their alignment. */
export interface AlignedValue {
  readonly value: Value;
  readonly alignment: Alignment;
}

/** Runtime codec descriptor for a Compact type `A`. */
export interface CompactType<A> {
  alignment(): Alignment;
  toValue(value: A): Value;
  fromValue(value: Value): A;
}

function trimTrailingZeros(bytes: Uint8Array): Uint8Array {
  let end = bytes.length;
  while (end > 0 && bytes[end - 1] === 0) {
    end--;
  }
  return bytes.slice(0, end);
}

/** Runtime codec for Compact `Field`. */
export const CompactTypeField: CompactType<bigint> = {
  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "field" } }];
  },
  toValue(value: bigint): Value {
    if (value < 0n || value > MAX_FIELD) {
      throw new CompactError(`Field value out of range: ${value}`);
    }
    return [trimTrailingZeros(bigIntToLeBytes(value, 32))];
  },
  fromValue(value: Value): bigint {
    const atom = value.shift();
    if (!atom) throw new CompactError("Expected Field atom");
    return leBytesToBigInt(atom);
  },
};

/** Runtime codec for Compact `Boolean`. */
export const CompactTypeBoolean: CompactType<boolean> = {
  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "bytes", length: 1 } }];
  },
  toValue(value: boolean): Value {
    return [value ? new Uint8Array([1]) : new Uint8Array([])];
  },
  fromValue(value: Value): boolean {
    const atom = value.shift();
    if (!atom) throw new CompactError("Expected Boolean atom");
    return atom.length > 0 && atom[0] !== 0;
  },
};

/** Runtime codec for Compact `Uint<0..max>` / `Uint<n>`. */
export class CompactTypeUnsignedInteger implements CompactType<bigint> {
  readonly maxVal: bigint;
  readonly bytesLength: number;

  constructor(maxVal: bigint, bytesLength: number) {
    this.maxVal = maxVal;
    this.bytesLength = bytesLength;
  }

  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "bytes", length: this.bytesLength } }];
  }

  toValue(value: bigint): Value {
    if (value < 0n || value > this.maxVal) {
      throw new CompactError(`Uint value ${value} out of range 0..${this.maxVal}`);
    }
    return [trimTrailingZeros(bigIntToLeBytes(value, this.bytesLength))];
  }

  fromValue(value: Value): bigint {
    const atom = value.shift();
    if (!atom) throw new CompactError("Expected Uint atom");
    const decoded = leBytesToBigInt(atom);
    if (decoded > this.maxVal) {
      throw new CompactError(`Decoded Uint ${decoded} exceeds max ${this.maxVal}`);
    }
    return decoded;
  }
}

/** Runtime codec for Compact `Bytes<n>`. */
export class CompactTypeBytes implements CompactType<Uint8Array> {
  readonly length: number;

  constructor(length: number) {
    this.length = length;
  }

  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "bytes", length: this.length } }];
  }

  toValue(value: Uint8Array): Value {
    if (value.length !== this.length) {
      throw new CompactError(`Expected Bytes<${this.length}>, got length ${value.length}`);
    }
    return [new Uint8Array(value)];
  }

  fromValue(value: Value): Uint8Array {
    const atom = value.shift();
    if (!atom) throw new CompactError(`Expected Bytes<${this.length}> atom`);
    const out = new Uint8Array(this.length);
    out.set(atom.subarray(0, this.length));
    return out;
  }
}

/** Runtime codec for Compact `Vector<n, T>`. */
export class CompactTypeVector<T> implements CompactType<T[]> {
  readonly length: number;
  readonly innerType: CompactType<T>;

  constructor(length: number, innerType: CompactType<T>) {
    this.length = length;
    this.innerType = innerType;
  }

  alignment(): Alignment {
    const out: AlignmentSegment[] = [];
    const inner = this.innerType.alignment();
    for (let i = 0; i < this.length; i++) {
      out.push(...inner);
    }
    return out;
  }

  toValue(value: T[]): Value {
    if (value.length !== this.length) {
      throw new CompactError(`Expected Vector<${this.length}>, got length ${value.length}`);
    }
    const out: Value = [];
    for (const item of value) {
      out.push(...this.innerType.toValue(item));
    }
    return out;
  }

  fromValue(value: Value): T[] {
    const out: T[] = [];
    for (let i = 0; i < this.length; i++) {
      out.push(this.innerType.fromValue(value));
    }
    return out;
  }
}

/** Runtime codec for Compact `Opaque<"string">`. */
export const CompactTypeOpaqueString: CompactType<string> = {
  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "compress" } }];
  },
  toValue(value: string): Value {
    return [new TextEncoder().encode(value)];
  },
  fromValue(value: Value): string {
    const atom = value.shift();
    if (!atom) throw new CompactError('Expected Opaque<"string"> atom');
    return new TextDecoder().decode(atom);
  },
};

/** Runtime codec for Compact `Opaque<"Uint8Array">`. */
export const CompactTypeOpaqueUint8Array: CompactType<Uint8Array> = {
  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "compress" } }];
  },
  toValue(value: Uint8Array): Value {
    return [new Uint8Array(value)];
  },
  fromValue(value: Value): Uint8Array {
    const atom = value.shift();
    if (!atom) throw new CompactError('Expected Opaque<"Uint8Array"> atom');
    return atom;
  },
};

/** Tagged-serialized Impact VM `StateValue` paired with structured ADT slots. */
export class StateValue {
  readonly bytes: Uint8Array;
  readonly engine: MidnightEngine;
  readonly slots: Map<number, unknown>;

  constructor(
    bytes: Uint8Array,
    engine: MidnightEngine = getDefaultEngine(),
    slots: Map<number, unknown> = new Map(),
  ) {
    this.bytes = bytes;
    this.engine = engine;
    this.slots = slots;
  }

  clone(): StateValue {
    const clonedSlots = new Map<number, unknown>();
    for (const [k, v] of this.slots) {
      clonedSlots.set(k, cloneSlotValue(v));
    }
    return new StateValue(new Uint8Array(this.bytes), this.engine, clonedSlots);
  }

  static empty(engine: MidnightEngine = getDefaultEngine()): StateValue {
    return new StateValue(engine.emptyStateValueBytes(), engine);
  }

  static counter(value: bigint = 0n, engine: MidnightEngine = getDefaultEngine()): StateValue {
    return new StateValue(engine.stateValueCounterBytes(value), engine);
  }

  static array(items: StateValue[], engine: MidnightEngine = getDefaultEngine()): StateValue {
    return new StateValue(engine.stateValueArrayBytes(items.map((item) => item.bytes)), engine);
  }
}

/** Accumulated proof transcript data produced while executing a Compact circuit. */
export interface PartialProofData {
  readonly inputJson?: string;
  readonly outputJson?: string;
  readonly privateTranscriptOutputsJson: string[];
  readonly verifiedOpsJson: string[];
  readonly events: unknown[];
  readonly gas: GasSummary;
}

/** Witness callback context passed into user-provided TypeScript witnesses. */
export interface WitnessContext<L = unknown, PS = unknown> {
  readonly ledger: L;
  readonly privateState: PS;
  readonly contractAddress: Uint8Array;
}

/** Execution context passed into compiled Compact impure circuits. */
export interface CircuitContext<PS = unknown> {
  currentPrivateState: PS;
  currentState: StateValue;
  readonly contractAddress: Uint8Array;
  readonly coinPublicKey?: Uint8Array;
  readonly engine: MidnightEngine;
  proofData: PartialProofData;
}

/** Input context passed into a compiled Compact contract's `initialState`. */
export interface ConstructorContext<PS = unknown> {
  initialPrivateState: PS;
  currentPrivateState?: PS;
  currentState?: StateValue;
  readonly initialState?: StateValue;
  readonly contractAddress?: Uint8Array;
  readonly coinPublicKey?: Uint8Array;
  readonly engine?: MidnightEngine;
}

/** Return envelope of a compiled Compact impure circuit. */
export interface CircuitResults<PS = unknown, R = unknown> {
  readonly result: R;
  readonly context: CircuitContext<PS>;
}

/** Return envelope of a compiled Compact contract's `initialState`. */
export interface ConstructorResult<PS = unknown> {
  readonly currentContractState: StateValue;
  readonly currentPrivateState: PS;
}

type AnyExecutionContext<PS> = CircuitContext<PS> | ConstructorContext<PS>;

function ensureContextState<PS>(context: AnyExecutionContext<PS>): StateValue {
  if ("currentState" in context && context.currentState) {
    return context.currentState;
  }
  const engine = context.engine ?? context.initialState?.engine ?? getDefaultEngine();
  const state = context.initialState ? context.initialState.clone() : StateValue.empty(engine);
  context.currentState = state;
  return state;
}

function getContextEngine<PS>(context: AnyExecutionContext<PS>): MidnightEngine {
  return context.engine ?? context.currentState?.engine ?? getDefaultEngine();
}

/** Create a fresh `CircuitContext` for executing a compiled Compact circuit. */
export function createCircuitContext<PS>(options: {
  privateState: PS;
  state: StateValue;
  contractAddress?: Uint8Array;
  coinPublicKey?: Uint8Array;
  engine?: MidnightEngine;
}): CircuitContext<PS> {
  const engine = options.engine ?? options.state.engine ?? getDefaultEngine();
  return {
    currentPrivateState: options.privateState,
    currentState: options.state.clone(),
    contractAddress: options.contractAddress ?? new Uint8Array(32),
    coinPublicKey: options.coinPublicKey ?? new Uint8Array(32),
    engine,
    proofData: {
      privateTranscriptOutputsJson: [],
      verifiedOpsJson: [],
      events: [],
      gas: {
        readTimePs: 0n,
        computeTimePs: 0n,
        bytesWritten: 0n,
        bytesDeleted: 0n,
      },
    },
  };
}

/**
 * Finalize or initialize a contract's ledger state (called by `Contract.initialState`).
 *
 * Preserves any ledger writes performed during a constructor body prior to returning.
 */
export function emptyContractState<PS>(
  context: ConstructorContext<PS>,
  slotCount: number = 1,
): ConstructorResult<PS> {
  const engine = context.engine ?? context.initialState?.engine ?? getDefaultEngine();
  let state = context.currentState;
  if (!state) {
    state =
      context.initialState ??
      StateValue.array(
        Array.from({ length: slotCount }, () => StateValue.counter(0n, engine)),
        engine,
      );
  }
  const privateState =
    "currentPrivateState" in context && context.currentPrivateState !== undefined
      ? context.currentPrivateState
      : context.initialPrivateState;
  return {
    currentContractState: state,
    currentPrivateState: privateState,
  };
}

/** Invoke a user-provided witness callback, threading private state through `context`. */
export function callWitness<PS, R, A extends unknown[]>(
  witnessFn: (ctx: WitnessContext<unknown, PS>, ...args: A) => [PS, R],
  context: AnyExecutionContext<PS>,
  ...args: A
): R {
  if (typeof witnessFn !== "function") {
    throw new CompactError("Missing witness implementation");
  }
  const state = ensureContextState(context);
  const currentPs =
    "currentPrivateState" in context && context.currentPrivateState !== undefined
      ? context.currentPrivateState
      : (context as ConstructorContext<PS>).initialPrivateState;
  const witnessCtx: WitnessContext<unknown, PS> = {
    ledger: state,
    privateState: currentPs,
    contractAddress: context.contractAddress ?? new Uint8Array(32),
  };
  const [nextPs, result] = witnessFn(witnessCtx, ...args);
  context.currentPrivateState = nextPs;
  return result;
}

// ---------------------------------------------------------------------------
// Impact VM ledger execution & ADT operations
// ---------------------------------------------------------------------------

function encodeSmallUintPathKey(slot: number): Record<string, unknown> {
  if (!Number.isInteger(slot) || slot < 0 || slot > 255) {
    throw new CompactError(`Ledger slot index out of range: ${slot}`);
  }
  return {
    tag: "value",
    value: {
      value: [slot === 0 ? [] : [slot]],
      alignment: [{ tag: "atom", value: { tag: "bytes", length: 1 } }],
    },
  };
}

function normalizeImpactOps(ops: unknown[]): unknown[] {
  return ops.map((rawOp) => {
    if (typeof rawOp === "object" && rawOp !== null && "idx" in rawOp) {
      const idx = (rawOp as { idx: { cached: boolean; pushPath: boolean; path: unknown } }).idx;
      const rawPath = Array.isArray(idx.path) ? idx.path : [idx.path];
      const normalizedPath = rawPath.map((entry) =>
        typeof entry === "number" ? encodeSmallUintPathKey(entry) : entry,
      );
      return {
        idx: {
          cached: idx.cached,
          pushPath: idx.pushPath,
          path: normalizedPath,
        },
      };
    }
    return rawOp;
  });
}

/**
 * Execute Impact VM ledger ops on `context.currentState` via the active native/WASM engine,
 * updating `context.currentState` and recording verified transcript ops + gas in `context.proofData`.
 */
export function queryLedger<PS>(context: CircuitContext<PS>, ops: unknown[]): unknown[] {
  const normalized = normalizeImpactOps(ops);
  const res = context.engine.queryGatherJson(
    context.currentState.bytes,
    context.contractAddress,
    JSON.stringify(normalized),
  );
  context.currentState = new StateValue(res.stateBytes, context.engine, context.currentState.slots);

  const prevGas = context.proofData.gas;
  const newVerified = JSON.parse(res.verifiedOpsJson) as unknown[];
  const existingVerified = context.proofData.verifiedOpsJson.flatMap(
    (chunk) => JSON.parse(chunk) as unknown[],
  );
  context.proofData = {
    ...context.proofData,
    verifiedOpsJson: [JSON.stringify([...existingVerified, ...newVerified])],
    gas: {
      readTimePs: prevGas.readTimePs + res.gas.readTimePs,
      computeTimePs: prevGas.computeTimePs + res.gas.computeTimePs,
      bytesWritten: prevGas.bytesWritten + res.gas.bytesWritten,
      bytesDeleted: prevGas.bytesDeleted + res.gas.bytesDeleted,
    },
  };
  return JSON.parse(res.readsJson) as unknown[];
}

/** Read a `Cell` value at `path`. */
export function readCell<PS, T = unknown>(context: AnyExecutionContext<PS>, path: LedgerPath): T {
  const state = ensureContextState(context);
  return readPath(state.slots, path) as T;
}

/** Write a `Cell` value at `path`. */
export function writeCell<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  value: unknown,
): void {
  const state = ensureContextState(context);
  writePath(state.slots, path, cloneSlotValue(value));
}

/** Decode a `Cell` value at `slot` for `ledger(state)`. */
export function decodeCell<T = unknown>(state: StateValue, slot: number): T {
  return decodeAdtValue(state.slots.get(slot)) as T;
}

/** Read a `Counter` ledger field at slot `index` from a `StateValue`. */
export function decodeCounter(state: StateValue, index: number): bigint {
  const slotVal = state.slots.get(index);
  if (isAdtBox(slotVal) && slotVal.__adt === "Counter") {
    return slotVal.value;
  }
  return state.engine.readCounterAtBytes(state.bytes, index);
}

/** Increment a `Counter` at `path` (supports both top-level and nested map counters). */
export function counterIncrement<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  amount: bigint,
): void {
  const state = ensureContextState(context);
  const box = resolveContainer(state.slots, path, "Counter") as AdtCounterBox;
  box.value += amount;
}

/** Decrement a `Counter` at `path`. */
export function counterDecrement<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  amount: bigint,
): void {
  const state = ensureContextState(context);
  const box = resolveContainer(state.slots, path, "Counter") as AdtCounterBox;
  if (box.value < amount) {
    throw new CompactError(`Counter underflow: ${box.value} < ${amount}`);
  }
  box.value -= amount;
}

/** Compare a `Counter` at `path` against `threshold`. */
export function counterLessThan<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  threshold: bigint,
): boolean {
  const state = ensureContextState(context);
  const val = readPath(state.slots, path);
  const count = isAdtBox(val) && val.__adt === "Counter" ? val.value : 0n;
  return count < threshold;
}

/** Insert `(key, value)` into a `Map` at `path`. */
export function mapInsert<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  key: unknown,
  value: unknown,
): void {
  const state = ensureContextState(context);
  const box = resolveContainer(state.slots, path, "Map") as AdtMapBox;
  box.entries.set(canonicalKey(key), { key: cloneSlotValue(key), value: cloneSlotValue(value) });
}

/** Insert a default entry for `key` into a `Map` at `path` (preserves existing entry if already set). */
export function mapInsertDefault<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  key: unknown,
): void {
  const state = ensureContextState(context);
  const box = resolveContainer(state.slots, path, "Map") as AdtMapBox;
  const ck = canonicalKey(key);
  if (!box.entries.has(ck)) {
    box.entries.set(ck, { key: cloneSlotValue(key), value: { __adt: "Default" } });
  }
}

/** Check membership of `key` in a `Map` at `path`. */
export function mapMember<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  key: unknown,
): boolean {
  const state = ensureContextState(context);
  const val = readPath(state.slots, path);
  if (!isAdtBox(val) || val.__adt !== "Map") return false;
  return val.entries.has(canonicalKey(key));
}

/** Look up `key` in a `Map` at `path`. */
export function mapLookup<PS, V = unknown>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  key: unknown,
): V {
  const state = ensureContextState(context);
  const val = readPath(state.slots, path);
  if (!isAdtBox(val) || val.__adt !== "Map") {
    throw new CompactError(`Map lookup failed: slot is not a Map`);
  }
  const entry = val.entries.get(canonicalKey(key));
  if (!entry) {
    throw new CompactError(`Map lookup failed: key not found`);
  }
  return decodeAdtValue(entry.value) as V;
}

/** Decode a `Map` at `slot` for `ledger(state)`. */
export function decodeMap<K = unknown, V = unknown>(
  state: StateValue,
  slot: number,
): LedgerMapView<K, V> {
  const val = state.slots.get(slot);
  return makeMapView<K, V>(isAdtBox(val) && val.__adt === "Map" ? val : undefined);
}

/** Insert `elem` into a `Set` at `path`. */
export function setInsert<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  elem: unknown,
): void {
  const state = ensureContextState(context);
  const box = resolveContainer(state.slots, path, "Set") as AdtSetBox;
  box.entries.set(canonicalKey(elem), cloneSlotValue(elem));
}

/** Check membership of `elem` in a `Set` at `path`. */
export function setMember<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  elem: unknown,
): boolean {
  const state = ensureContextState(context);
  const val = readPath(state.slots, path);
  if (!isAdtBox(val) || val.__adt !== "Set") return false;
  return val.entries.has(canonicalKey(elem));
}

/** Decode a `Set` at `slot` for `ledger(state)`. */
export function decodeSet<T = unknown>(state: StateValue, slot: number): LedgerSetView<T> {
  const val = state.slots.get(slot);
  return makeSetView<T>(isAdtBox(val) && val.__adt === "Set" ? val : undefined);
}

/** Push `elem` onto the front of a `List` at `path`. */
export function listPushFront<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  elem: unknown,
): void {
  const state = ensureContextState(context);
  const box = resolveContainer(state.slots, path, "List") as AdtListBox;
  box.items.unshift(cloneSlotValue(elem));
}

/** Pop the front element of a `List` at `path`. */
export function listPopFront<PS>(context: AnyExecutionContext<PS>, path: LedgerPath): void {
  const state = ensureContextState(context);
  const box = resolveContainer(state.slots, path, "List") as AdtListBox;
  box.items.shift();
}

/** Return `Maybe<T>` for the head of a `List` at `path`. */
export function listHead<PS, T = unknown>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
): Maybe<T> {
  const state = ensureContextState(context);
  const val = readPath(state.slots, path);
  if (!isAdtBox(val) || val.__adt !== "List" || val.items.length === 0) {
    return { is_some: false, value: 0n as unknown as T };
  }
  return { is_some: true, value: decodeAdtValue(val.items[0]) as T };
}

/** Return the length of a `List` at `path` as `bigint`. */
export function listLength<PS>(context: AnyExecutionContext<PS>, path: LedgerPath): bigint {
  const state = ensureContextState(context);
  const val = readPath(state.slots, path);
  if (!isAdtBox(val) || val.__adt !== "List") return 0n;
  return BigInt(val.items.length);
}

/** Check whether a `List` at `path` is empty. */
export function listIsEmpty<PS>(context: AnyExecutionContext<PS>, path: LedgerPath): boolean {
  return listLength(context, path) === 0n;
}

/** Decode a `List` at `slot` for `ledger(state)`. */
export function decodeList<T = unknown>(state: StateValue, slot: number): LedgerListView<T> {
  const val = state.slots.get(slot);
  return makeListView<T>(isAdtBox(val) && val.__adt === "List" ? val : undefined);
}

/** Insert a leaf into a `MerkleTree` at `path` and update its root. */
export function merkleTreeInsert<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  leaf: unknown,
): void {
  const state = ensureContextState(context);
  const engine = getContextEngine(context);
  const box = resolveContainer(state.slots, path, "MerkleTree") as AdtMerkleTreeBox;
  box.leaves.push(cloneSlotValue(leaf));
  const root = computeMerkleRoot(box.leaves, engine, flattenToFieldBytes, leBytesToBigInt);
  box.roots.clear();
  box.roots.add(root.toString());
}

/** Check whether `root` matches the current root of a `MerkleTree` at `path`. */
export function merkleTreeCheckRoot<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  root: MerkleTreeDigest,
): boolean {
  const state = ensureContextState(context);
  const val = readPath(state.slots, path);
  if (!isAdtBox(val) || (val.__adt !== "MerkleTree" && val.__adt !== "HistoricMerkleTree")) {
    return root.field === 0n;
  }
  return val.roots.has(root.field.toString());
}

/** Check whether a `MerkleTree` at `path` is full. */
export function merkleTreeIsFull<PS>(
  _context: AnyExecutionContext<PS>,
  _path: LedgerPath,
): boolean {
  return false;
}

/** Insert a leaf into a `HistoricMerkleTree` at `path`, preserving all historic roots. */
export function historicMerkleTreeInsert<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  leaf: unknown,
): void {
  const state = ensureContextState(context);
  const engine = getContextEngine(context);
  const box = resolveContainer(state.slots, path, "HistoricMerkleTree") as AdtMerkleTreeBox;
  box.leaves.push(cloneSlotValue(leaf));
  const root = computeMerkleRoot(box.leaves, engine, flattenToFieldBytes, leBytesToBigInt);
  box.roots.add(root.toString());
}

/** Check whether `root` is any historic root of a `HistoricMerkleTree` at `path`. */
export function historicMerkleTreeCheckRoot<PS>(
  context: AnyExecutionContext<PS>,
  path: LedgerPath,
  root: MerkleTreeDigest,
): boolean {
  return merkleTreeCheckRoot(context, path, root);
}

/** Decode a `MerkleTree` / `HistoricMerkleTree` at `slot` for `ledger(state)`. */
export function decodeMerkleTree(state: StateValue, slot: number): LedgerMerkleTreeView {
  const val = state.slots.get(slot);
  return makeMerkleTreeView(
    isAdtBox(val) && (val.__adt === "MerkleTree" || val.__adt === "HistoricMerkleTree")
      ? val
      : undefined,
  );
}

/** Compute the root of a `MerkleTreePath<T>` using Poseidon. */
export function merkleTreePathRoot<T>(
  path: MerkleTreePath<T>,
  engine: MidnightEngine = getDefaultEngine(),
): MerkleTreeDigest {
  const leafFields = flattenToFieldBytes(path.leaf);
  let cur = leafFields.length === 1 ? leafFields[0]! : engine.transientHash(leafFields);
  for (const step of path.path) {
    const sib = bigIntToLeBytes(step.sibling.field, 32);
    cur = step.goes_left ? engine.transientHash([cur, sib]) : engine.transientHash([sib, cur]);
  }
  return { field: leBytesToBigInt(cur) };
}

/** Reset a ledger slot or nested ADT at `path` back to its empty default. */
export function resetToDefault<PS>(context: AnyExecutionContext<PS>, path: LedgerPath): void {
  const state = ensureContextState(context);
  const existing = readPath(state.slots, path);
  const next = isAdtBox(existing) ? defaultAdt(existing.__adt) : undefined;
  writePath(state.slots, path, next);
}

/** Record an emitted contract event on `context.proofData.events`. */
export function emitEvent<PS>(context: CircuitContext<PS>, event: unknown): void {
  context.proofData.events.push(cloneSlotValue(event));
}

/** Return the caller's coin public key (`{ bytes: Uint8Array }`). */
export function ownPublicKey<PS>(context: AnyExecutionContext<PS>): { readonly bytes: Uint8Array } {
  return { bytes: new Uint8Array(context.coinPublicKey ?? new Uint8Array(32)) };
}

/** Build canonical tagged `ProofPreimage` bytes from a completed `CircuitContext`. */
export function buildProofPreimage<PS>(
  context: CircuitContext<PS>,
  keyLocation: string,
  options?: {
    bindingInput?: Uint8Array;
    commCommRand?: Uint8Array;
  },
): Uint8Array {
  const verifiedOpsJson = context.proofData.verifiedOpsJson[0] ?? "[]";
  return context.engine.buildContractProofPreimageBytes({
    inputJson: context.proofData.inputJson,
    outputJson: context.proofData.outputJson,
    privateTranscriptOutputsJson:
      context.proofData.privateTranscriptOutputsJson.length > 0
        ? `[${context.proofData.privateTranscriptOutputsJson.join(",")}]`
        : undefined,
    verifiedOpsJson,
    bindingInput: options?.bindingInput,
    commCommRand: options?.commCommRand,
    keyLocation,
  });
}

// ---------------------------------------------------------------------------
// Value flattening & cryptographic builtins
// ---------------------------------------------------------------------------

function flattenToBytes(value: unknown): Uint8Array {
  const chunks: Uint8Array[] = [];
  const visit = (v: unknown): void => {
    if (v instanceof Uint8Array) {
      chunks.push(v);
    } else if (typeof v === "bigint") {
      chunks.push(bigIntToLeBytes(v, 32));
    } else if (typeof v === "boolean") {
      chunks.push(new Uint8Array([v ? 1 : 0]));
    } else if (typeof v === "number") {
      chunks.push(bigIntToLeBytes(BigInt(v), 8));
    } else if (typeof v === "string") {
      chunks.push(new TextEncoder().encode(v));
    } else if (Array.isArray(v)) {
      for (const item of v) visit(item);
    } else if (typeof v === "object" && v !== null) {
      for (const key of Object.keys(v as Record<string, unknown>)) {
        visit((v as Record<string, unknown>)[key]);
      }
    }
  };
  visit(value);
  const total = chunks.reduce((sum, c) => sum + c.length, 0);
  const out = new Uint8Array(total);
  let offset = 0;
  for (const c of chunks) {
    out.set(c, offset);
    offset += c.length;
  }
  return out;
}

function flattenToFieldBytes(value: unknown): Uint8Array[] {
  const out: Uint8Array[] = [];
  const visit = (v: unknown): void => {
    if (typeof v === "bigint") {
      out.push(bigIntToLeBytes(v, 32));
    } else if (typeof v === "boolean") {
      out.push(bigIntToLeBytes(v ? 1n : 0n, 32));
    } else if (typeof v === "number") {
      out.push(bigIntToLeBytes(BigInt(v), 32));
    } else if (v instanceof Uint8Array) {
      for (let i = 0; i < v.length; i += 31) {
        const slice = v.subarray(i, Math.min(i + 31, v.length));
        const padded = new Uint8Array(32);
        padded.set(slice);
        out.push(padded);
      }
      if (v.length === 0) out.push(new Uint8Array(32));
    } else if (Array.isArray(v)) {
      for (const item of v) visit(item);
    } else if (typeof v === "object" && v !== null) {
      for (const key of Object.keys(v as Record<string, unknown>)) {
        visit((v as Record<string, unknown>)[key]);
      }
    }
  };
  visit(value);
  return out;
}

/** Persistent SHA-256 hash builtin (`T -> Bytes<32>`). */
export function persistentHash(
  value: unknown,
  engine: MidnightEngine = getDefaultEngine(),
): Uint8Array {
  return engine.persistentHash(flattenToBytes(value));
}

/** Persistent SHA-256 commitment builtin (`(T, Bytes<32>) -> Bytes<32>`). */
export function persistentCommit(
  value: unknown,
  opening: Uint8Array,
  engine: MidnightEngine = getDefaultEngine(),
): Uint8Array {
  return engine.persistentCommit(flattenToBytes(value), opening);
}

/** Poseidon transient hash builtin (`Field[] | T -> Field`). */
export function transientHash(value: unknown, engine: MidnightEngine = getDefaultEngine()): bigint {
  const fields = flattenToFieldBytes(value);
  return leBytesToBigInt(engine.transientHash(fields));
}

/** Poseidon transient commitment builtin (`(T, Field) -> Field`). */
export function transientCommit(
  value: unknown,
  opening: bigint,
  engine: MidnightEngine = getDefaultEngine(),
): bigint {
  const fields = [bigIntToLeBytes(opening, 32), ...flattenToFieldBytes(value)];
  return leBytesToBigInt(engine.transientHash(fields));
}

/** Upgrade a transient `Field` to `Bytes<32>`. */
export function upgradeFromTransient(
  value: bigint,
  engine: MidnightEngine = getDefaultEngine(),
): Uint8Array {
  return engine.upgradeFromTransient(bigIntToLeBytes(value, 32));
}

/** Degrade a `Bytes<32>` value to a transient `Field`. */
export function degradeToTransient(
  bytes: Uint8Array,
  engine: MidnightEngine = getDefaultEngine(),
): bigint {
  return leBytesToBigInt(engine.degradeToTransient(bytes));
}

/** JubJub curve point addition builtin. */
export function ecAdd(
  a: JubjubPoint,
  b: JubjubPoint,
  engine: MidnightEngine = getDefaultEngine(),
): JubjubPoint {
  const pa: EcPoint = { x: bigIntToLeBytes(a.x, 32), y: bigIntToLeBytes(a.y, 32) };
  const pb: EcPoint = { x: bigIntToLeBytes(b.x, 32), y: bigIntToLeBytes(b.y, 32) };
  const sum = engine.ecAdd(pa, pb);
  return { x: leBytesToBigInt(sum.x), y: leBytesToBigInt(sum.y) };
}

/** JubJub curve point scalar multiplication builtin. */
export function ecMul(
  point: JubjubPoint,
  scalar: bigint,
  engine: MidnightEngine = getDefaultEngine(),
): JubjubPoint {
  const p: EcPoint = { x: bigIntToLeBytes(point.x, 32), y: bigIntToLeBytes(point.y, 32) };
  const prod = engine.ecMul(p, bigIntToLeBytes(scalar, 32));
  return { x: leBytesToBigInt(prod.x), y: leBytesToBigInt(prod.y) };
}

/** JubJub generator scalar multiplication builtin. */
export function ecMulGenerator(
  scalar: bigint,
  engine: MidnightEngine = getDefaultEngine(),
): JubjubPoint {
  const prod = engine.ecMulGenerator(bigIntToLeBytes(scalar, 32));
  return { x: leBytesToBigInt(prod.x), y: leBytesToBigInt(prod.y) };
}

/** JubJub curve point negation builtin. */
export function ecNeg(
  point: JubjubPoint,
  engine: MidnightEngine = getDefaultEngine(),
): JubjubPoint {
  const p: EcPoint = { x: bigIntToLeBytes(point.x, 32), y: bigIntToLeBytes(point.y, 32) };
  const neg = engine.ecNeg(p);
  return { x: leBytesToBigInt(neg.x), y: leBytesToBigInt(neg.y) };
}

/** Hash Compact value to an affine point on JubJub. */
export function hashToCurve(
  value: unknown,
  engine: MidnightEngine = getDefaultEngine(),
): JubjubPoint {
  const pt = engine.hashFieldsToCurve(flattenToFieldBytes(value));
  return { x: leBytesToBigInt(pt.x), y: leBytesToBigInt(pt.y) };
}

/** Construct a `JubjubPoint` struct. */
export function constructJubjubPoint(x: bigint, y: bigint): JubjubPoint {
  return { x, y };
}

/** Extract `x` coordinate of a `JubjubPoint`. */
export function jubjubPointX(p: JubjubPoint): bigint {
  return p.x;
}

/** Extract `y` coordinate of a `JubjubPoint`. */
export function jubjubPointY(p: JubjubPoint): bigint {
  return p.y;
}
