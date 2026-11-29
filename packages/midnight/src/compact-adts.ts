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
 * Structured ledger ADT containers (`Cell`, `Counter`, `Map`, `Set`, `List`,
 * `MerkleTree`, `HistoricMerkleTree`) and nested path traversal for `@rvcas/midnight/compact`.
 */

import type { MidnightEngine } from "./engine.js";

/** Discriminated Compact ADT kind string emitted by `compact-codegen-ts`. */
export type AdtKind =
  | "Map"
  | "Set"
  | "List"
  | "Counter"
  | "Cell"
  | "MerkleTree"
  | "HistoricMerkleTree";

/** Compact `Maybe<T>` shape emitted by `compact-codegen-ts`. */
export interface Maybe<T> {
  readonly is_some: boolean;
  readonly value: T;
}

/** Merkle tree digest wrapper. */
export interface MerkleTreeDigest {
  readonly field: bigint;
}

/** Merkle tree path entry. */
export interface MerkleTreePathEntry {
  readonly sibling: MerkleTreeDigest;
  readonly goes_left: boolean;
}

/** Merkle tree authentication path. */
export interface MerkleTreePath<T> {
  readonly leaf: T;
  readonly path: MerkleTreePathEntry[];
}

/** Internal container representations stored inside `StateValue.slots`. */
export interface AdtMapBox {
  readonly __adt: "Map";
  readonly entries: Map<string, { key: unknown; value: unknown }>;
}

export interface AdtSetBox {
  readonly __adt: "Set";
  readonly entries: Map<string, unknown>;
}

export interface AdtListBox {
  readonly __adt: "List";
  readonly items: unknown[];
}

export interface AdtCounterBox {
  readonly __adt: "Counter";
  value: bigint;
}

export interface AdtMerkleTreeBox {
  readonly __adt: "MerkleTree" | "HistoricMerkleTree";
  readonly leaves: unknown[];
  readonly roots: Set<string>;
}

/** Lazy default placeholder inserted by `Map.insertDefault(key)` until first typed access. */
export interface AdtDefaultBox {
  readonly __adt: "Default";
}

export type AdtBox =
  | AdtMapBox
  | AdtSetBox
  | AdtListBox
  | AdtCounterBox
  | AdtMerkleTreeBox
  | AdtDefaultBox;

/** Read-only view of a ledger `Map<K, V>` exposed by `ledger(state)`. */
export interface LedgerMapView<K = unknown, V = unknown> {
  isEmpty(): boolean;
  size(): bigint;
  member(key: K): boolean;
  lookup(key: K): V;
}

/** Read-only view of a ledger `Set<T>` exposed by `ledger(state)`. */
export interface LedgerSetView<T = unknown> {
  isEmpty(): boolean;
  size(): bigint;
  member(elem: T): boolean;
}

/** Read-only view of a ledger `List<T>` exposed by `ledger(state)`. */
export interface LedgerListView<T = unknown> {
  isEmpty(): boolean;
  length(): bigint;
  head(): Maybe<T>;
}

/** Read-only view of a ledger `MerkleTree` / `HistoricMerkleTree`. */
export interface LedgerMerkleTreeView {
  isFull(): boolean;
  checkRoot(root: MerkleTreeDigest): boolean;
  root(): MerkleTreeDigest;
}

/** Ledger path: either a top-level slot index or `[slot, key1, key2, ...]`. */
export type LedgerPath = number | readonly unknown[];

/** Produce a deterministic string key for arbitrary Compact values (`bigint`, `Uint8Array`, etc.). */
export function canonicalKey(value: unknown): string {
  if (typeof value === "bigint") return `bi:${value.toString(16)}`;
  if (typeof value === "boolean") return value ? "b:1" : "b:0";
  if (typeof value === "number") return `n:${value}`;
  if (typeof value === "string") return `s:${JSON.stringify(value)}`;
  if (value === null || value === undefined) return "null";
  if (value instanceof Uint8Array) {
    let hex = "u8:";
    for (let i = 0; i < value.length; i++) {
      hex += value[i]!.toString(16).padStart(2, "0");
    }
    return hex;
  }
  if (Array.isArray(value)) {
    return `[${value.map(canonicalKey).join(",")}]`;
  }
  if (typeof value === "object") {
    const rec = value as Record<string, unknown>;
    const keys = Object.keys(rec).sort();
    return `{${keys.map((k) => `${JSON.stringify(k)}:${canonicalKey(rec[k])}`).join(",")}}`;
  }
  return String(value);
}

/** Create a fresh default ADT container for `kind`. */
export function defaultAdt(kind: AdtKind | string): unknown {
  switch (kind) {
    case "Map":
      return { __adt: "Map", entries: new Map() } satisfies AdtMapBox;
    case "Set":
      return { __adt: "Set", entries: new Map() } satisfies AdtSetBox;
    case "List":
      return { __adt: "List", items: [] } satisfies AdtListBox;
    case "Counter":
      return { __adt: "Counter", value: 0n } satisfies AdtCounterBox;
    case "MerkleTree":
      return { __adt: "MerkleTree", leaves: [], roots: new Set(["0"]) } satisfies AdtMerkleTreeBox;
    case "HistoricMerkleTree":
      return {
        __adt: "HistoricMerkleTree",
        leaves: [],
        roots: new Set(["0"]),
      } satisfies AdtMerkleTreeBox;
    case "Cell":
    default:
      return undefined;
  }
}

export function isAdtBox(val: unknown): val is AdtBox {
  return typeof val === "object" && val !== null && "__adt" in val;
}

/** Deep-clone an ADT container or value so state transitions remain isolated. */
export function cloneSlotValue(val: unknown): unknown {
  if (val instanceof Uint8Array) return new Uint8Array(val);
  if (Array.isArray(val)) return val.map(cloneSlotValue);
  if (isAdtBox(val)) {
    switch (val.__adt) {
      case "Map": {
        const entries = new Map<string, { key: unknown; value: unknown }>();
        for (const [k, v] of val.entries) {
          entries.set(k, { key: cloneSlotValue(v.key), value: cloneSlotValue(v.value) });
        }
        return { __adt: "Map", entries } satisfies AdtMapBox;
      }
      case "Set": {
        const entries = new Map<string, unknown>();
        for (const [k, v] of val.entries) {
          entries.set(k, cloneSlotValue(v));
        }
        return { __adt: "Set", entries } satisfies AdtSetBox;
      }
      case "List":
        return { __adt: "List", items: val.items.map(cloneSlotValue) } satisfies AdtListBox;
      case "Counter":
        return { __adt: "Counter", value: val.value } satisfies AdtCounterBox;
      case "MerkleTree":
      case "HistoricMerkleTree":
        return {
          __adt: val.__adt,
          leaves: val.leaves.map(cloneSlotValue),
          roots: new Set(val.roots),
        } satisfies AdtMerkleTreeBox;
      case "Default":
        return { __adt: "Default" } satisfies AdtDefaultBox;
    }
  }
  if (typeof val === "object" && val !== null) {
    const out: Record<string, unknown> = {};
    for (const [k, v] of Object.entries(val as Record<string, unknown>)) {
      out[k] = cloneSlotValue(v);
    }
    return out;
  }
  return val;
}

export function normalizePath(path: LedgerPath): [number, ...unknown[]] {
  if (typeof path === "number") return [path];
  if (path.length === 0 || typeof path[0] !== "number") {
    throw new Error(`Invalid ledger path: expected leading numeric slot index`);
  }
  return [path[0], ...path.slice(1)];
}

/** Resolve (and lazily materialize intermediate maps for) a nested path in `slots`. */
export function resolveContainer(
  slots: Map<number, unknown>,
  path: LedgerPath,
  leafKind: AdtKind,
): unknown {
  const [slot, ...keys] = normalizePath(path);
  if (keys.length === 0) {
    let existing = slots.get(slot);
    if (
      existing === undefined ||
      (leafKind !== "Cell" && (!isAdtBox(existing) || existing.__adt === "Default"))
    ) {
      existing = defaultAdt(leafKind);
      slots.set(slot, existing);
    }
    return existing;
  }

  let cur = slots.get(slot);
  if (!isAdtBox(cur) || cur.__adt !== "Map") {
    cur = defaultAdt("Map");
    slots.set(slot, cur);
  }
  for (let i = 0; i < keys.length; i++) {
    const mapBox = cur as AdtMapBox;
    const key = keys[i];
    const ck = canonicalKey(key);
    const isLast = i === keys.length - 1;
    let entry = mapBox.entries.get(ck);
    if (!entry) {
      const next = isLast ? defaultAdt(leafKind) : defaultAdt("Map");
      entry = { key, value: next };
      mapBox.entries.set(ck, entry);
    } else if (!isLast && (!isAdtBox(entry.value) || entry.value.__adt !== "Map")) {
      entry.value = defaultAdt("Map");
    } else if (
      isLast &&
      leafKind !== "Cell" &&
      (!isAdtBox(entry.value) || entry.value.__adt === "Default")
    ) {
      entry.value = defaultAdt(leafKind);
    }
    cur = entry.value;
  }
  return cur;
}

/** Read a raw value at a top-level or nested path without mutating `slots`. */
export function readPath(slots: Map<number, unknown>, path: LedgerPath): unknown {
  const [slot, ...keys] = normalizePath(path);
  let cur: unknown = slots.get(slot);
  for (const key of keys) {
    if (!isAdtBox(cur) || cur.__adt !== "Map") return undefined;
    const entry = cur.entries.get(canonicalKey(key));
    if (!entry) return undefined;
    cur = entry.value;
  }
  return cur;
}

/** Write a value at a top-level or nested path inside `slots`. */
export function writePath(slots: Map<number, unknown>, path: LedgerPath, value: unknown): void {
  const [slot, ...keys] = normalizePath(path);
  if (keys.length === 0) {
    slots.set(slot, value);
    return;
  }
  const parentPath: readonly unknown[] = [slot, ...keys.slice(0, -1)];
  const parent = resolveContainer(slots, parentPath, "Map") as AdtMapBox;
  const leafKey = keys[keys.length - 1];
  parent.entries.set(canonicalKey(leafKey), { key: leafKey, value });
}

/** Compute a deterministic Poseidon Merkle root for a list of leaves using `engine`. */
export function computeMerkleRoot(
  leaves: readonly unknown[],
  engine: MidnightEngine,
  toFieldBytes: (v: unknown) => Uint8Array[],
  leBytesToBigInt: (b: Uint8Array) => bigint,
): bigint {
  if (leaves.length === 0) return 0n;
  let layer: Uint8Array[] = leaves.map((leaf) => {
    const fields = toFieldBytes(leaf);
    return fields.length === 1 ? fields[0]! : engine.transientHash(fields);
  });
  while (layer.length > 1) {
    const next: Uint8Array[] = [];
    for (let i = 0; i < layer.length; i += 2) {
      const left = layer[i]!;
      const right = layer[i + 1] ?? new Uint8Array(32);
      next.push(engine.transientHash([left, right]));
    }
    layer = next;
  }
  return leBytesToBigInt(layer[0]!);
}

/** Convert an internal slot/ADT box into the read-only view expected by `ledger(state)`. */
export function decodeAdtValue(val: unknown): unknown {
  if (!isAdtBox(val)) return val;
  switch (val.__adt) {
    case "Counter":
      return val.value;
    case "Map":
      return makeMapView(val);
    case "Set":
      return makeSetView(val);
    case "List":
      return makeListView(val);
    case "MerkleTree":
    case "HistoricMerkleTree":
      return makeMerkleTreeView(val);
    case "Default":
      return 0n;
  }
}

export function makeMapView<K = unknown, V = unknown>(box?: AdtMapBox): LedgerMapView<K, V> {
  const entries = box?.entries ?? new Map<string, { key: unknown; value: unknown }>();
  return {
    isEmpty(): boolean {
      return entries.size === 0;
    },
    size(): bigint {
      return BigInt(entries.size);
    },
    member(key: K): boolean {
      return entries.has(canonicalKey(key));
    },
    lookup(key: K): V {
      const entry = entries.get(canonicalKey(key));
      if (!entry) {
        throw new Error(`Map lookup failed: key not found (${canonicalKey(key)})`);
      }
      return decodeAdtValue(entry.value) as V;
    },
  };
}

export function makeSetView<T = unknown>(box?: AdtSetBox): LedgerSetView<T> {
  const entries = box?.entries ?? new Map<string, unknown>();
  return {
    isEmpty(): boolean {
      return entries.size === 0;
    },
    size(): bigint {
      return BigInt(entries.size);
    },
    member(elem: T): boolean {
      return entries.has(canonicalKey(elem));
    },
  };
}

export function makeListView<T = unknown>(box?: AdtListBox): LedgerListView<T> {
  const items = box?.items ?? [];
  return {
    isEmpty(): boolean {
      return items.length === 0;
    },
    length(): bigint {
      return BigInt(items.length);
    },
    head(): Maybe<T> {
      if (items.length === 0) {
        return { is_some: false, value: 0n as unknown as T };
      }
      return { is_some: true, value: decodeAdtValue(items[0]) as T };
    },
  };
}

export function makeMerkleTreeView(box?: AdtMerkleTreeBox): LedgerMerkleTreeView {
  const roots = box?.roots ?? new Set(["0"]);
  const latest = Array.from(roots).at(-1) ?? "0";
  return {
    isFull(): boolean {
      return false;
    },
    checkRoot(digest: MerkleTreeDigest): boolean {
      return roots.has(digest.field.toString());
    },
    root(): MerkleTreeDigest {
      return { field: BigInt(latest) };
    },
  };
}
