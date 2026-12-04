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
import { bytesToHex } from "./providers.js";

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

/** Compact `convertNumericToJubjubScalar(value)` helper: `value` reduced modulo the Jubjub order. */
export function convertNumericToJubjubScalar(value: bigint): bigint {
  return value % CompactTypeJubjubScalar.modulus;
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

/** Trim trailing zero bytes from a little-endian atom into FAB normal form. */
function trimTrailingZeros(bytes: Uint8Array): Uint8Array {
  let end = bytes.length;
  while (end > 0 && bytes[end - 1] === 0) {
    end--;
  }
  return bytes.slice(0, end);
}

/** Normalize a byte atom into a JSON byte array (trailing zero bytes trimmed). */
export function alignedAtom(bytes: Uint8Array): number[] {
  return Array.from(trimTrailingZeros(bytes));
}

function modPow(base: bigint, exp: bigint, mod: bigint): bigint {
  let res = 1n;
  let b = ((base % mod) + mod) % mod;
  let e = exp;
  while (e > 0n) {
    if ((e & 1n) === 1n) res = (res * b) % mod;
    b = (b * b) % mod;
    e >>= 1n;
  }
  return res;
}

/** Modular multiplicative inverse modulo `MAX_FIELD + 1n` (`a^(r - 2) mod r`). */
export function fieldInv(a: bigint): bigint {
  const mod = MAX_FIELD + 1n;
  const x = ((a % mod) + mod) % mod;
  if (x === 0n) {
    throw new CompactError("division by zero");
  }
  return modPow(x, mod - 2n, mod);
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

/** Runtime codec for Compact `enum` types (1-byte variant index). */
export const CompactTypeEnum: CompactType<number> = {
  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "bytes", length: 1 } }];
  },
  toValue(value: number): Value {
    return [trimTrailingZeros(bigIntToLeBytes(BigInt(value), 1))];
  },
  fromValue(value: Value): number {
    const atom = value.shift();
    if (!atom) throw new CompactError("Expected Enum atom");
    return Number(leBytesToBigInt(atom));
  },
};

/** Runtime codec for Compact `ContractAddress` (`{ bytes: Uint8Array }`). */
export const CompactTypeContract: CompactType<{ readonly bytes: Uint8Array }> = {
  alignment(): Alignment {
    return [{ tag: "atom", value: { tag: "bytes", length: 32 } }];
  },
  toValue(value: { readonly bytes: Uint8Array }): Value {
    if (value.bytes.length !== 32) {
      throw new CompactError(`Expected 32-byte contract address, got ${value.bytes.length}`);
    }
    return [new Uint8Array(value.bytes)];
  },
  fromValue(value: Value): { readonly bytes: Uint8Array } {
    const atom = value.shift();
    if (!atom) throw new CompactError("Expected Contract address atom");
    const bytes = new Uint8Array(32);
    bytes.set(atom.subarray(0, 32));
    return { bytes };
  },
};

/** Codec for types ZKIR encodes into several natives (points, foreign fields). */
export interface NativeEncodedType<A> extends CompactType<A> {
  toNatives(value: A): bigint[];
  fromNatives(natives: readonly bigint[]): A;
}

/** Runtime codec for Compact `JubjubPoint` (`{ x: bigint, y: bigint }`), encoded as `[x, y]`. */
export const CompactTypeJubjubPoint: NativeEncodedType<JubjubPoint> & {
  eq(a: JubjubPoint, b: JubjubPoint): boolean;
} = {
  alignment(): Alignment {
    return [
      { tag: "atom", value: { tag: "field" } },
      { tag: "atom", value: { tag: "field" } },
    ];
  },
  toValue(value: JubjubPoint): Value {
    return [...CompactTypeField.toValue(value.x), ...CompactTypeField.toValue(value.y)];
  },
  fromValue(value: Value): JubjubPoint {
    return {
      x: CompactTypeField.fromValue(value),
      y: CompactTypeField.fromValue(value),
    };
  },
  toNatives(value: JubjubPoint): bigint[] {
    return [value.x, value.y];
  },
  fromNatives(natives: readonly bigint[]): JubjubPoint {
    if (natives.length !== 2) {
      throw new CompactError(
        `Expected 2 native field elements for JubjubPoint, got ${natives.length}`,
      );
    }
    return { x: natives[0]!, y: natives[1]! };
  },
  eq(a: JubjubPoint, b: JubjubPoint): boolean {
    return a.x === b.x && a.y === b.y;
  },
};

/** Bits of a native field element that always fit below its modulus (`F::CAPACITY`). */
const NATIVE_FIELD_CAPACITY_BITS = 254;

/** Arithmetic modulo the prime `modulus`, on canonical values in `[0, modulus)`. */
export class PrimeField {
  readonly modulus: bigint;

  constructor(modulus: bigint) {
    this.modulus = modulus;
  }

  add(a: bigint, b: bigint): bigint {
    return (a + b) % this.modulus;
  }

  sub(a: bigint, b: bigint): bigint {
    return this.add(a, this.neg(b));
  }

  mul(a: bigint, b: bigint): bigint {
    return (a * b) % this.modulus;
  }

  neg(a: bigint): bigint {
    return a === 0n ? 0n : this.modulus - a;
  }

  inv(a: bigint): bigint {
    if (a === 0n) {
      throw new CompactError("division by zero");
    }
    return modPow(a, this.modulus - 2n, this.modulus);
  }

  /** Little-endian `bytes` reduced modulo the field, as ZKIR's `FromBytes` does. */
  fromBytes(bytes: Uint8Array): bigint {
    return leBytesToBigInt(bytes) % this.modulus;
  }

  /** Whether `a` is a canonical element, in `[0, modulus)`. */
  contains(a: bigint): boolean {
    return a >= 0n && a < this.modulus;
  }
}

/**
 * Runtime codec for Compact `JubjubScalar`: encoded as one native `Field` (ZKIR's embedded-curve
 * scalar), with arithmetic modulo the Jubjub subgroup order.
 */
export class CompactTypeJubjubScalarField extends PrimeField implements CompactType<bigint> {
  alignment(): Alignment {
    return CompactTypeField.alignment();
  }

  toValue(value: bigint): Value {
    return CompactTypeField.toValue(value);
  }

  fromValue(value: Value): bigint {
    return CompactTypeField.fromValue(value);
  }
}

export const CompactTypeJubjubScalar: CompactTypeJubjubScalarField =
  new CompactTypeJubjubScalarField(
    0x0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7n,
  );

/**
 * Foreign (emulated) field codec and arithmetic. Encoded as midnight-circuits does: `(v - 1) mod p`
 * split into little-endian limbs, packed into native elements.
 */
export class CompactTypeForeignField extends PrimeField implements NativeEncodedType<bigint> {
  readonly name: string;
  /** Bit width of each packed native field element, least significant first. */
  readonly batchBits: readonly number[];

  constructor(name: string, modulus: bigint, log2Base: number, nbLimbs: number) {
    super(modulus);
    this.name = name;
    const limbsPerBatch = Math.floor(NATIVE_FIELD_CAPACITY_BITS / log2Base);
    const batchBits: number[] = [];
    for (let limb = 0; limb < nbLimbs; limb += limbsPerBatch) {
      batchBits.push(Math.min(limbsPerBatch, nbLimbs - limb) * log2Base);
    }
    this.batchBits = batchBits;
  }

  alignment(): Alignment {
    return this.batchBits.map((bits) => ({
      tag: "atom",
      value: { tag: "bytes", length: Math.ceil(bits / 8) },
    }));
  }

  toNatives(value: bigint): bigint[] {
    this.check(value);
    let shifted = value === 0n ? this.modulus - 1n : value - 1n;
    return this.batchBits.map((bits) => {
      const batch = shifted & ((1n << BigInt(bits)) - 1n);
      shifted >>= BigInt(bits);
      return batch;
    });
  }

  fromNatives(natives: readonly bigint[]): bigint {
    if (natives.length !== this.batchBits.length) {
      throw new CompactError(
        `Expected ${this.batchBits.length} native field elements for ${this.name}, got ${natives.length}`,
      );
    }
    let shifted = 0n;
    let offset = 0n;
    for (let i = 0; i < natives.length; i++) {
      const bits = BigInt(this.batchBits[i]!);
      const batch = natives[i]!;
      if (batch < 0n || batch >= 1n << bits) {
        throw new CompactError(`Non-canonical ${this.name} encoding`);
      }
      shifted |= batch << offset;
      offset += bits;
    }
    if (shifted >= this.modulus) {
      throw new CompactError(`Non-canonical ${this.name} encoding`);
    }
    return shifted === this.modulus - 1n ? 0n : shifted + 1n;
  }

  toValue(value: bigint): Value {
    return this.toNatives(value).map((batch, i) =>
      trimTrailingZeros(bigIntToLeBytes(batch, Math.ceil(this.batchBits[i]! / 8))),
    );
  }

  fromValue(value: Value): bigint {
    const natives = this.batchBits.map(() => {
      const atom = value.shift();
      if (!atom) throw new CompactError(`Expected ${this.name} atom`);
      return leBytesToBigInt(atom);
    });
    return this.fromNatives(natives);
  }

  private check(value: bigint): void {
    if (value < 0n || value >= this.modulus) {
      throw new CompactError(`${this.name} value out of range: ${value}`);
    }
  }
}

/** Compact `Secp256k1Base`: secp256k1 base field, 4 limbs of 64 bits packed as `[192, 64]` bits. */
export const CompactTypeSecp256k1Base: CompactTypeForeignField = new CompactTypeForeignField(
  "Secp256k1Base",
  2n ** 256n - 2n ** 32n - 977n,
  64,
  4,
);

/** Compact `Secp256k1Scalar`: secp256k1 scalar field, 4 limbs of 64 bits packed as `[192, 64]` bits. */
export const CompactTypeSecp256k1Scalar: CompactTypeForeignField = new CompactTypeForeignField(
  "Secp256k1Scalar",
  0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n,
  64,
  4,
);

/** Compact `Secp256r1Base`: P-256 base field, 4 limbs of 64 bits packed as `[192, 64]` bits. */
export const CompactTypeSecp256r1Base: CompactTypeForeignField = new CompactTypeForeignField(
  "Secp256r1Base",
  2n ** 256n - 2n ** 224n + 2n ** 192n + 2n ** 96n - 1n,
  64,
  4,
);

/** Compact `Secp256r1Scalar`: P-256 scalar field, 4 limbs of 64 bits packed as `[192, 64]` bits. */
export const CompactTypeSecp256r1Scalar: CompactTypeForeignField = new CompactTypeForeignField(
  "Secp256r1Scalar",
  0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n,
  64,
  4,
);

/** Compact `Curve25519Base`: Curve25519 base field, 4 limbs of 64 bits packed as `[192, 64]` bits. */
export const CompactTypeCurve25519Base: CompactTypeForeignField = new CompactTypeForeignField(
  "Curve25519Base",
  2n ** 255n - 19n,
  64,
  4,
);

/** Compact `Curve25519Scalar`: Curve25519 scalar field, 5 limbs of 51 bits packed as `[204, 51]` bits. */
export const CompactTypeCurve25519Scalar: CompactTypeForeignField = new CompactTypeForeignField(
  "Curve25519Scalar",
  2n ** 252n + 27742317777372353535851937790883648493n,
  51,
  5,
);

/** `k · p` by double-and-add. */
function scalarMul<P>(add: (a: P, b: P) => P, identity: P, p: P, k: bigint): P {
  let acc = identity;
  let base = p;
  for (let e = k; e > 0n; e >>= 1n) {
    if ((e & 1n) === 1n) acc = add(acc, base);
    base = add(base, base);
  }
  return acc;
}

/** Short-Weierstrass point; the identity encodes as `(0, 0)` with `identity` set. */
export interface WeierstrassPoint {
  readonly x: bigint;
  readonly y: bigint;
  readonly identity: boolean;
}

const WEIERSTRASS_IDENTITY: WeierstrassPoint = { x: 0n, y: 0n, identity: true };

/** Compact `Secp256k1Point` (`{ x, y, identity }` over `Secp256k1Base`). */
export type Secp256k1Point = WeierstrassPoint;

/** Compact `Secp256r1Point` (`{ x, y, identity }` over `Secp256r1Base`). */
export type Secp256r1Point = WeierstrassPoint;

/** Twisted-Edwards point; the identity is `(0, 1)`. */
export interface EdwardsPoint {
  readonly x: bigint;
  readonly y: bigint;
}

/** Compact `Curve25519Point` (`{ x, y }` over `Curve25519Base`). */
export type Curve25519Point = EdwardsPoint;

/**
 * Codec and group law for the curve `y² = x³ + a·x + b`: `x` natives, `y` natives, then the
 * identity flag.
 */
export class CompactTypeWeierstrassPoint implements NativeEncodedType<WeierstrassPoint> {
  readonly name: string;
  readonly baseField: CompactTypeForeignField;
  readonly a: bigint;
  readonly b: bigint;
  readonly generator: WeierstrassPoint;

  constructor(
    name: string,
    baseField: CompactTypeForeignField,
    a: bigint,
    b: bigint,
    generator: { readonly x: bigint; readonly y: bigint },
  ) {
    this.name = name;
    this.baseField = baseField;
    this.a = a;
    this.b = b;
    this.generator = { ...generator, identity: false };
  }

  alignment(): Alignment {
    return [
      ...this.baseField.alignment(),
      ...this.baseField.alignment(),
      ...CompactTypeField.alignment(),
    ];
  }

  toNatives(value: WeierstrassPoint): bigint[] {
    const [x, y] = value.identity ? [0n, 0n] : [value.x, value.y];
    return [
      ...this.baseField.toNatives(x),
      ...this.baseField.toNatives(y),
      value.identity ? 1n : 0n,
    ];
  }

  fromNatives(natives: readonly bigint[]): WeierstrassPoint {
    const n = this.baseField.batchBits.length;
    if (natives.length !== 2 * n + 1) {
      throw new CompactError(
        `Expected ${2 * n + 1} native field elements for ${this.name}, got ${natives.length}`,
      );
    }
    return this.point(
      this.baseField.fromNatives(natives.slice(0, n)),
      this.baseField.fromNatives(natives.slice(n, 2 * n)),
      natives[2 * n]!,
    );
  }

  toValue(value: WeierstrassPoint): Value {
    const [x, y] = value.identity ? [0n, 0n] : [value.x, value.y];
    return [
      ...this.baseField.toValue(x),
      ...this.baseField.toValue(y),
      ...CompactTypeField.toValue(value.identity ? 1n : 0n),
    ];
  }

  fromValue(value: Value): WeierstrassPoint {
    const x = this.baseField.fromValue(value);
    const y = this.baseField.fromValue(value);
    return this.point(x, y, CompactTypeField.fromValue(value));
  }

  private point(x: bigint, y: bigint, flag: bigint): WeierstrassPoint {
    if (flag !== 0n && flag !== 1n) {
      throw new CompactError(`Non-canonical ${this.name} identity flag: ${flag}`);
    }
    if (flag === 1n && (x !== 0n || y !== 0n)) {
      throw new CompactError(`Non-canonical ${this.name} identity coordinates`);
    }
    return { x, y, identity: flag === 1n };
  }

  // An `identity: true` point is the identity whatever its coordinates, as its encoding is.
  add(p: WeierstrassPoint, q: WeierstrassPoint): WeierstrassPoint {
    if (p.identity) return q.identity ? WEIERSTRASS_IDENTITY : q;
    if (q.identity) return p;
    const f = this.baseField;
    let slope: bigint;
    if (p.x === q.x) {
      if (f.add(p.y, q.y) === 0n) return WEIERSTRASS_IDENTITY;
      slope = f.mul(f.add(f.mul(3n, f.mul(p.x, p.x)), this.a), f.inv(f.add(p.y, p.y)));
    } else {
      slope = f.mul(f.sub(q.y, p.y), f.inv(f.sub(q.x, p.x)));
    }
    const x = f.sub(f.sub(f.mul(slope, slope), p.x), q.x);
    return { x, y: f.sub(f.mul(slope, f.sub(p.x, x)), p.y), identity: false };
  }

  neg(p: WeierstrassPoint): WeierstrassPoint {
    return p.identity
      ? WEIERSTRASS_IDENTITY
      : { x: p.x, y: this.baseField.neg(p.y), identity: false };
  }

  mul(p: WeierstrassPoint, k: bigint): WeierstrassPoint {
    return scalarMul((a, b) => this.add(a, b), WEIERSTRASS_IDENTITY, p, k);
  }

  mulGenerator(k: bigint): WeierstrassPoint {
    return this.mul(this.generator, k);
  }

  eq(p: WeierstrassPoint, q: WeierstrassPoint): boolean {
    return p.identity || q.identity ? p.identity === q.identity : p.x === q.x && p.y === q.y;
  }

  fromCoordinates(x: bigint, y: bigint): WeierstrassPoint {
    const f = this.baseField;
    const rhs = f.add(f.mul(f.add(f.mul(x, x), this.a), x), this.b);
    if (!f.contains(x) || !f.contains(y) || f.mul(y, y) !== rhs) {
      throw new CompactError(`(${x}, ${y}) is not a ${this.name}`);
    }
    return { x, y, identity: false };
  }

  x(p: WeierstrassPoint): bigint {
    return this.affine(p).x;
  }

  y(p: WeierstrassPoint): bigint {
    return this.affine(p).y;
  }

  private affine(p: WeierstrassPoint): WeierstrassPoint {
    if (p.identity) {
      throw new CompactError(`Cannot extract coordinates of the ${this.name} identity`);
    }
    return p;
  }
}

const EDWARDS_IDENTITY: EdwardsPoint = { x: 0n, y: 1n };

/** Group law of the twisted-Edwards curve `-x² + y² = 1 + d·x²·y²` and its prime-order subgroup. */
export class EdwardsCurve {
  readonly name: string;
  readonly field: PrimeField;
  readonly d: bigint;
  readonly order: bigint;

  constructor(name: string, field: PrimeField, d: bigint, order: bigint) {
    this.name = name;
    this.field = field;
    this.d = d;
    this.order = order;
  }

  add(p: EdwardsPoint, q: EdwardsPoint): EdwardsPoint {
    const f = this.field;
    const t = f.mul(this.d, f.mul(f.mul(p.x, q.x), f.mul(p.y, q.y)));
    return {
      x: f.mul(f.add(f.mul(p.x, q.y), f.mul(p.y, q.x)), f.inv(f.add(1n, t))),
      y: f.mul(f.add(f.mul(p.y, q.y), f.mul(p.x, q.x)), f.inv(f.sub(1n, t))),
    };
  }

  neg(p: EdwardsPoint): EdwardsPoint {
    return { x: this.field.neg(p.x), y: p.y };
  }

  /** `k · p`, in projective coordinates so only the result needs an inversion. */
  mul(p: EdwardsPoint, k: bigint): EdwardsPoint {
    const f = this.field;
    type Projective = readonly [bigint, bigint, bigint];
    const add = ([x1, y1, z1]: Projective, [x2, y2, z2]: Projective): Projective => {
      const a = f.mul(z1, z2);
      const b = f.mul(a, a);
      const c = f.mul(x1, x2);
      const d = f.mul(y1, y2);
      const e = f.mul(this.d, f.mul(c, d));
      const [fe, ge] = [f.sub(b, e), f.add(b, e)];
      const cross = f.sub(f.sub(f.mul(f.add(x1, y1), f.add(x2, y2)), c), d);
      return [f.mul(f.mul(a, fe), cross), f.mul(f.mul(a, ge), f.add(d, c)), f.mul(fe, ge)];
    };
    const [x, y, z] = scalarMul(add, [0n, 1n, 1n], [p.x, p.y, 1n], k);
    const zInv = f.inv(z);
    return { x: f.mul(x, zInv), y: f.mul(y, zInv) };
  }

  eq(p: EdwardsPoint, q: EdwardsPoint): boolean {
    return p.x === q.x && p.y === q.y;
  }

  /** The point `(x, y)`; throws unless it is on the curve and in the prime-order subgroup. */
  fromCoordinates(x: bigint, y: bigint): EdwardsPoint {
    const f = this.field;
    const [xx, yy] = [f.mul(x, x), f.mul(y, y)];
    const onCurve = f.sub(yy, xx) === f.add(1n, f.mul(this.d, f.mul(xx, yy)));
    const canonical = f.contains(x) && f.contains(y);
    if (!canonical || !onCurve || !this.eq(this.mul({ x, y }, this.order), EDWARDS_IDENTITY)) {
      throw new CompactError(`(${x}, ${y}) is not a ${this.name}`);
    }
    return { x, y };
  }
}

/** Codec for an Edwards point over a foreign field: `x` natives then `y` natives. */
export class CompactTypeEdwardsPoint
  extends EdwardsCurve
  implements NativeEncodedType<EdwardsPoint>
{
  readonly baseField: CompactTypeForeignField;
  readonly generator: EdwardsPoint;

  constructor(
    name: string,
    baseField: CompactTypeForeignField,
    d: bigint,
    order: bigint,
    generator: EdwardsPoint,
  ) {
    super(name, baseField, d, order);
    this.baseField = baseField;
    this.generator = generator;
  }

  alignment(): Alignment {
    return [...this.baseField.alignment(), ...this.baseField.alignment()];
  }

  toNatives(value: EdwardsPoint): bigint[] {
    return [...this.baseField.toNatives(value.x), ...this.baseField.toNatives(value.y)];
  }

  fromNatives(natives: readonly bigint[]): EdwardsPoint {
    const n = this.baseField.batchBits.length;
    if (natives.length !== 2 * n) {
      throw new CompactError(
        `Expected ${2 * n} native field elements for ${this.name}, got ${natives.length}`,
      );
    }
    return {
      x: this.baseField.fromNatives(natives.slice(0, n)),
      y: this.baseField.fromNatives(natives.slice(n)),
    };
  }

  toValue(value: EdwardsPoint): Value {
    return [...this.baseField.toValue(value.x), ...this.baseField.toValue(value.y)];
  }

  fromValue(value: Value): EdwardsPoint {
    const x = this.baseField.fromValue(value);
    const y = this.baseField.fromValue(value);
    return { x, y };
  }

  mulGenerator(k: bigint): EdwardsPoint {
    return this.mul(this.generator, k);
  }

  x(p: EdwardsPoint): bigint {
    return p.x;
  }

  y(p: EdwardsPoint): bigint {
    return p.y;
  }
}

const JUBJUB_BASE = new PrimeField(MAX_FIELD + 1n);

/** Jubjub, for validating constructed points: `d = -10240/10241` over the BLS12-381 scalar field. */
const JUBJUB_CURVE = new EdwardsCurve(
  "JubjubPoint",
  JUBJUB_BASE,
  JUBJUB_BASE.neg(JUBJUB_BASE.mul(10240n, JUBJUB_BASE.inv(10241n))),
  CompactTypeJubjubScalar.modulus,
);

/** Runtime codec for Compact `Secp256k1Point`. */
export const CompactTypeSecp256k1Point: CompactTypeWeierstrassPoint =
  new CompactTypeWeierstrassPoint("Secp256k1Point", CompactTypeSecp256k1Base, 0n, 7n, {
    x: 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n,
    y: 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n,
  });

/** Runtime codec for Compact `Secp256r1Point`. */
export const CompactTypeSecp256r1Point: CompactTypeWeierstrassPoint =
  new CompactTypeWeierstrassPoint(
    "Secp256r1Point",
    CompactTypeSecp256r1Base,
    CompactTypeSecp256r1Base.modulus - 3n,
    0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604bn,
    {
      x: 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296n,
      y: 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5n,
    },
  );

/** Runtime codec for Compact `Curve25519Point` (Ed25519). */
export const CompactTypeCurve25519Point: CompactTypeEdwardsPoint = new CompactTypeEdwardsPoint(
  "Curve25519Point",
  CompactTypeCurve25519Base,
  CompactTypeCurve25519Base.mul(
    CompactTypeCurve25519Base.neg(121665n),
    CompactTypeCurve25519Base.inv(121666n),
  ),
  CompactTypeCurve25519Scalar.modulus,
  {
    x: 0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51an,
    y: 0x6666666666666666666666666666666666666666666666666666666666666658n,
  },
);

/** Runtime codec for fixed-arity Compact tuples. */
export class CompactTypeTuple<T extends unknown[]> implements CompactType<T> {
  readonly elemTypes: ReadonlyArray<CompactType<unknown>>;

  constructor(elemTypes: ReadonlyArray<CompactType<unknown>>) {
    this.elemTypes = elemTypes;
  }

  alignment(): Alignment {
    return this.elemTypes.flatMap((t) => t.alignment());
  }

  toValue(value: T): Value {
    const out: Value = [];
    for (let i = 0; i < this.elemTypes.length; i++) {
      out.push(...this.elemTypes[i]!.toValue(value[i]));
    }
    return out;
  }

  fromValue(value: Value): T {
    const out: unknown[] = [];
    for (const t of this.elemTypes) {
      out.push(t.fromValue(value));
    }
    return out as T;
  }
}

/** Runtime codec for Compact structs (and struct-encoded types such as `Maybe`/`Either`/`MerkleTreeDigest`). */
export class CompactTypeStruct<T extends Record<string, unknown>> implements CompactType<T> {
  readonly fields: ReadonlyArray<readonly [string, CompactType<unknown>]>;

  constructor(fields: ReadonlyArray<readonly [string, CompactType<unknown>]>) {
    this.fields = fields;
  }

  alignment(): Alignment {
    return this.fields.flatMap(([, t]) => t.alignment());
  }

  toValue(value: T): Value {
    const out: Value = [];
    for (const [name, codec] of this.fields) {
      out.push(...codec.toValue(value[name]));
    }
    return out;
  }

  fromValue(value: Value): T {
    const out: Record<string, unknown> = {};
    for (const [name, codec] of this.fields) {
      out[name] = codec.fromValue(value);
    }
    return out as T;
  }
}

function encodeAlignedJson<T>(
  codec: CompactType<T>,
  value: T,
): {
  value: number[][];
  alignment: Alignment;
} {
  return {
    value: codec.toValue(value).map((atom) => alignedAtom(atom)),
    alignment: codec.alignment(),
  };
}

function decodeAlignedJson<T>(codec: CompactType<T>, raw: { value: number[][] }): T {
  const atoms = raw.value.map((a) => new Uint8Array(a));
  return codec.fromValue(atoms);
}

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
  /** Calling contract; absent for a transaction's root call. */
  readonly caller?: Uint8Array;
  readonly crossContract?: CrossContractSession;
  readonly contractCalls: ContractCallNode[];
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
  contracts?: ContractResolver;
}): CircuitContext<PS> {
  const contractAddress = options.contractAddress ?? new Uint8Array(32);
  return newCircuitContext({
    privateState: options.privateState,
    state: options.state,
    contractAddress,
    coinPublicKey: options.coinPublicKey ?? new Uint8Array(32),
    engine: options.engine ?? options.state.engine ?? getDefaultEngine(),
    caller: undefined,
    crossContract: options.contracts
      ? {
          resolver: options.contracts,
          active: new Set([bytesToHex(contractAddress)]),
          callees: new Map(),
        }
      : undefined,
  });
}

function newCircuitContext<PS>(options: {
  readonly privateState: PS;
  readonly state: StateValue;
  readonly contractAddress: Uint8Array;
  readonly coinPublicKey: Uint8Array;
  readonly engine: MidnightEngine;
  readonly caller: Uint8Array | undefined;
  readonly crossContract: CrossContractSession | undefined;
}): CircuitContext<PS> {
  return {
    currentPrivateState: options.privateState,
    currentState: options.state.clone(),
    contractAddress: options.contractAddress,
    coinPublicKey: options.coinPublicKey,
    engine: options.engine,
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
    caller: options.caller,
    crossContract: options.crossContract,
    contractCalls: [],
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
// Cross-contract calls
// ---------------------------------------------------------------------------

/** A compiled `Contract` class, run as a cross-contract callee with witnesses that throw. */
export interface CalleeContractClass {
  // oxlint-disable-next-line no-explicit-any -- SAFETY: per-contract private state and witness types.
  new (witnesses: any): {
    // oxlint-disable-next-line no-explicit-any -- SAFETY: per-circuit argument types.
    readonly impureCircuits: Record<
      string,
      // oxlint-disable-next-line no-explicit-any -- SAFETY: per-circuit argument types.
      (context: any, ...args: any[]) => Promise<CircuitResults<unknown, unknown>>
    >;
  };
}

/** A cross-contract callee: its compiled `Contract` class and its current ledger state. */
export interface ResolvedCallee {
  readonly contract: CalleeContractClass;
  readonly state: StateValue;
}

/** Looks up cross-contract callees by address. */
export interface ContractResolver {
  resolve(address: Uint8Array): Promise<ResolvedCallee | undefined>;
}

/** One executed cross-contract call, with what a transaction needs to carry it. */
export interface ContractCallRecord {
  readonly address: Uint8Array;
  readonly circuitId: string;
  readonly caller: Uint8Array;
  readonly initialState: StateValue;
  readonly finalState: StateValue;
  readonly proofData: PartialProofData;
  /** Little-endian field element. */
  readonly commCommRand: Uint8Array;
}

/** A cross-contract call together with the calls it made. */
export interface ContractCallNode {
  readonly record: ContractCallRecord;
  readonly callees: readonly ContractCallNode[];
}

/** State shared by every circuit in one cross-contract call tree. */
export interface CrossContractSession {
  readonly resolver: ContractResolver;
  /** Hex addresses currently executing; re-entry is rejected. */
  readonly active: Set<string>;
  readonly callees: Map<string, ResolvedCallee>;
}

/** Why a cross-contract call could not run. */
export type ContractCallFailure =
  | "ResolverAbsent"
  | "UnknownContract"
  | "UnknownCircuit"
  | "Reentrancy"
  | "CalleeWitness";

/** Thrown when a cross-contract call cannot run (a contract or SDK setup mistake). */
export class ContractCallError extends CompactError {
  readonly _tag = "ContractCallError" as const;

  constructor(
    readonly reason: ContractCallFailure,
    readonly calleeAddress: string,
    readonly circuitId: string,
    message: string,
  ) {
    super(message);
    this.name = "ContractCallError";
  }
}

function forbiddenCalleeWitnesses(calleeAddress: string, circuitId: string): object {
  return new Proxy(
    {},
    {
      get: (_target, witnessName) => () => {
        throw new ContractCallError(
          "CalleeWitness",
          calleeAddress,
          circuitId,
          `Cross-contract callee ${calleeAddress} called witness '${String(witnessName)}'; ` +
            "callees cannot use witnesses",
        );
      },
    },
  );
}

/**
 * Run `circuitId` on another contract (emitted for `contractRef.circuit(args)`). The callee gets
 * its own context with `kernel.caller` set; its output and the commitment rand are appended to
 * the caller's private transcript.
 */
export async function callContract<PS>(
  context: CircuitContext<PS>,
  circuitId: string,
  contract: { readonly bytes: Uint8Array },
  ...args: unknown[]
): Promise<{ readonly result: unknown; readonly ccRand: bigint }> {
  const address = contract.bytes;
  const hex = bytesToHex(address);
  const session = context.crossContract;
  if (!session) {
    throw new ContractCallError(
      "ResolverAbsent",
      hex,
      circuitId,
      `Cannot call ${circuitId} on contract ${hex}: no contract resolver was supplied`,
    );
  }
  if (session.active.has(hex)) {
    throw new ContractCallError(
      "Reentrancy",
      hex,
      circuitId,
      `Cannot call ${circuitId} on contract ${hex}: it is already executing`,
    );
  }
  const callee = session.callees.get(hex) ?? (await session.resolver.resolve(address));
  if (!callee) {
    throw new ContractCallError(
      "UnknownContract",
      hex,
      circuitId,
      `Cannot call ${circuitId}: no contract is known at ${hex}`,
    );
  }
  const circuit = new callee.contract(forbiddenCalleeWitnesses(hex, circuitId)).impureCircuits[
    circuitId
  ];
  if (!circuit) {
    throw new ContractCallError(
      "UnknownCircuit",
      hex,
      circuitId,
      `Contract ${hex} has no impure circuit '${circuitId}'`,
    );
  }

  const calleeContext = newCircuitContext<Record<string, never>>({
    privateState: {},
    state: callee.state,
    contractAddress: address,
    coinPublicKey: context.coinPublicKey ?? new Uint8Array(32),
    engine: context.engine,
    caller: context.contractAddress,
    crossContract: session,
  });
  session.active.add(hex);
  let out: CircuitResults<unknown, unknown>;
  try {
    out = await circuit(calleeContext, ...args);
  } finally {
    session.active.delete(hex);
  }

  const finalState = calleeContext.currentState;
  session.callees.set(hex, { contract: callee.contract, state: finalState });
  const commCommRand = context.engine.sampleCommCommRand();
  const ccRand = leBytesToBigInt(commCommRand);
  context.contractCalls.push({
    record: {
      address,
      circuitId,
      caller: context.contractAddress,
      initialState: callee.state,
      finalState,
      proofData: calleeContext.proofData,
      commCommRand,
    },
    callees: calleeContext.contractCalls,
  });
  // The caller's ZKIR reads the callee's result wires, then `cc_rand`, as private inputs.
  context.proofData.privateTranscriptOutputsJson.push(
    calleeContext.proofData.outputJson ?? JSON.stringify({ value: [], alignment: [] }),
    JSON.stringify(encodeAlignedJson(CompactTypeField, ccRand)),
  );
  return { result: out.result, ccRand };
}

/** All cross-contract calls of one root call, in transaction order (call-tree pre-order). */
export function contractCallTrace<PS>(context: CircuitContext<PS>): ContractCallRecord[] {
  const flatten = (nodes: readonly ContractCallNode[]): ContractCallRecord[] =>
    nodes.flatMap((node) => [node.record, ...flatten(node.callees)]);
  return flatten(context.contractCalls);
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
 * Initialize a contract's Impact VM ledger state from its serialized slot layout
 * unless an explicit `context.initialState` was supplied by the caller.
 */
export function initContractState<PS>(
  context: ConstructorContext<PS>,
  initialStateJson: unknown,
): void {
  if (context.initialState) {
    context.currentState = context.initialState.clone();
    return;
  }
  const engine = getContextEngine(context);
  const res = engine.queryGatherJson(
    engine.emptyStateValueBytes(),
    context.contractAddress ?? new Uint8Array(32),
    JSON.stringify(["pop", { push: { storage: true, value: initialStateJson } }]),
  );
  context.currentState = new StateValue(res.stateBytes, engine);
}

/**
 * Execute Impact VM ledger ops on `context.currentState` via the active native/WASM engine,
 * updating `context.currentState` and recording verified transcript ops + gas in `context.proofData`.
 */
export function queryLedger<PS>(context: AnyExecutionContext<PS>, ops: unknown[]): unknown[] {
  const engine = getContextEngine(context);
  const state = ensureContextState(context);
  const normalized = normalizeImpactOps(ops);
  const res = engine.queryGatherJson(
    state.bytes,
    context.contractAddress ?? new Uint8Array(32),
    JSON.stringify(normalized),
    "caller" in context ? context.caller : undefined,
  );
  context.currentState = new StateValue(res.stateBytes, engine, state.slots);

  if ("proofData" in context && context.proofData) {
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
  }
  return JSON.parse(res.readsJson) as unknown[];
}

export type StatePath = number | unknown[];

function toStatePath(path: StatePath): unknown[] {
  return Array.isArray(path) ? path : [path];
}

function queryReadOnly(state: StateValue, ops: unknown[]): Array<{ value: number[][] }> {
  const normalized = normalizeImpactOps([{ dup: { n: 0 } }, ...ops]);
  const res = state.engine.queryGatherJson(
    state.bytes,
    new Uint8Array(32),
    JSON.stringify(normalized),
  );
  return JSON.parse(res.readsJson) as Array<{ value: number[][] }>;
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

/** Decode a `Cell` value at `path` for `ledger(state)`. */
export function decodeCell<T = unknown>(
  state: StateValue,
  path: StatePath,
  codec?: CompactType<T>,
): T {
  if (typeof path === "number" && state.slots.has(path)) {
    return decodeAdtValue(state.slots.get(path)) as T;
  }
  const reads = queryReadOnly(state, [
    { idx: { cached: false, pushPath: false, path: toStatePath(path) } },
    { popeq: { cached: false, result: null } },
  ]);
  const raw = reads[0];
  if (!raw) throw new CompactError("Failed to read Cell from Impact VM state");
  return decodeAlignedJson(codec ?? (CompactTypeField as unknown as CompactType<T>), raw);
}

/** Read a `Counter` ledger field at `path` from a `StateValue`. */
export function decodeCounter(state: StateValue, path: StatePath): bigint {
  if (typeof path === "number") {
    const slotVal = state.slots.get(path);
    if (isAdtBox(slotVal) && slotVal.__adt === "Counter") {
      return slotVal.value;
    }
    return state.engine.readCounterAtBytes(state.bytes, path);
  }
  const reads = queryReadOnly(state, [
    { idx: { cached: false, pushPath: false, path } },
    { popeq: { cached: false, result: null } },
  ]);
  const atom = reads[0]?.value[0];
  return atom ? leBytesToBigInt(new Uint8Array(atom)) : 0n;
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

/** Decode a `Map` at `path` for `ledger(state)`. */
export function decodeMap<K = unknown, V = unknown>(
  state: StateValue,
  path: StatePath,
  keyCodec?: CompactType<K>,
  valDecoder?: (state: StateValue, path: unknown[]) => V,
): LedgerMapView<K, V> {
  if (typeof path === "number" && state.slots.has(path)) {
    const val = state.slots.get(path);
    return makeMapView<K, V>(isAdtBox(val) && val.__adt === "Map" ? val : undefined);
  }
  const basePath = toStatePath(path);
  return {
    isEmpty(): boolean {
      return this.size() === 0n;
    },
    size(): bigint {
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: basePath } },
        "size",
        { popeq: { cached: false, result: null } },
      ]);
      const atom = reads[0]?.value[0];
      return atom ? leBytesToBigInt(new Uint8Array(atom)) : 0n;
    },
    member(key: K): boolean {
      if (!keyCodec) throw new CompactError("Missing Map key codec");
      const kJson = encodeAlignedJson(keyCodec, key);
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: basePath } },
        { push: { storage: false, value: { tag: "cell", content: kJson } } },
        "member",
        { popeq: { cached: false, result: null } },
      ]);
      return (reads[0]?.value[0]?.[0] ?? 0) !== 0;
    },
    lookup(key: K): V {
      if (!keyCodec || !valDecoder) throw new CompactError("Missing Map lookup codec");
      if (!this.member(key)) {
        throw new CompactError("Map lookup failed: key not found");
      }
      const kJson = encodeAlignedJson(keyCodec, key);
      return valDecoder(state, [...basePath, { tag: "value", value: kJson }]);
    },
  };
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

/** Decode a `Set` at `path` for `ledger(state)`. */
export function decodeSet<T = unknown>(
  state: StateValue,
  path: StatePath,
  elemCodec?: CompactType<T>,
): LedgerSetView<T> {
  if (typeof path === "number" && state.slots.has(path)) {
    const val = state.slots.get(path);
    return makeSetView<T>(isAdtBox(val) && val.__adt === "Set" ? val : undefined);
  }
  const basePath = toStatePath(path);
  return {
    isEmpty(): boolean {
      return this.size() === 0n;
    },
    size(): bigint {
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: basePath } },
        "size",
        { popeq: { cached: false, result: null } },
      ]);
      const atom = reads[0]?.value[0];
      return atom ? leBytesToBigInt(new Uint8Array(atom)) : 0n;
    },
    member(elem: T): boolean {
      if (!elemCodec) throw new CompactError("Missing Set element codec");
      const kJson = encodeAlignedJson(elemCodec, elem);
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: basePath } },
        { push: { storage: false, value: { tag: "cell", content: kJson } } },
        "member",
        { popeq: { cached: false, result: null } },
      ]);
      return (reads[0]?.value[0]?.[0] ?? 0) !== 0;
    },
  };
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

/** Decode a `List` at `path` for `ledger(state)`. */
export function decodeList<T = unknown>(
  state: StateValue,
  path: StatePath,
  elemCodec?: CompactType<T>,
  defaultVal?: T,
): LedgerListView<T> {
  if (typeof path === "number" && state.slots.has(path)) {
    const val = state.slots.get(path);
    return makeListView<T>(isAdtBox(val) && val.__adt === "List" ? val : undefined);
  }
  const basePath = toStatePath(path);
  return {
    isEmpty(): boolean {
      return this.length() === 0n;
    },
    length(): bigint {
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: [...basePath, 2] } },
        { popeq: { cached: false, result: null } },
      ]);
      const atom = reads[0]?.value[0];
      return atom ? leBytesToBigInt(new Uint8Array(atom)) : 0n;
    },
    head(): Maybe<T> {
      if (this.length() === 0n) {
        return { is_some: false, value: defaultVal ?? (0n as unknown as T) };
      }
      if (!elemCodec) throw new CompactError("Missing List element codec");
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: [...basePath, 0] } },
        { popeq: { cached: false, result: null } },
      ]);
      const raw = reads[0];
      if (!raw) throw new CompactError("Failed to read List head from Impact VM state");
      return { is_some: true, value: decodeAlignedJson(elemCodec, raw) };
    },
  };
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

/** Decode a `MerkleTree` at `path` for `ledger(state)`. */
export function decodeMerkleTree(
  state: StateValue,
  path: StatePath,
  depth: number = 32,
): LedgerMerkleTreeView {
  if (typeof path === "number" && state.slots.has(path)) {
    const val = state.slots.get(path);
    return makeMerkleTreeView(
      isAdtBox(val) && (val.__adt === "MerkleTree" || val.__adt === "HistoricMerkleTree")
        ? val
        : undefined,
    );
  }
  const basePath = toStatePath(path);
  return {
    isFull(): boolean {
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: [...basePath, 1] } },
        { popeq: { cached: false, result: null } },
      ]);
      const atom = reads[0]?.value[0];
      const nextIdx = atom ? leBytesToBigInt(new Uint8Array(atom)) : 0n;
      return nextIdx >= 1n << BigInt(depth);
    },
    checkRoot(digest: MerkleTreeDigest): boolean {
      return this.root().field === digest.field;
    },
    root(): MerkleTreeDigest {
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: [...basePath, 0] } },
        "root",
        { popeq: { cached: false, result: null } },
      ]);
      const atom = reads[0]?.value[0];
      return { field: atom ? leBytesToBigInt(new Uint8Array(atom)) : 0n };
    },
  };
}

/** Decode a `HistoricMerkleTree` at `path` for `ledger(state)`. */
export function decodeHistoricMerkleTree(
  state: StateValue,
  path: StatePath,
  depth: number = 32,
): LedgerMerkleTreeView {
  if (typeof path === "number" && state.slots.has(path)) {
    const val = state.slots.get(path);
    return makeMerkleTreeView(
      isAdtBox(val) && (val.__adt === "MerkleTree" || val.__adt === "HistoricMerkleTree")
        ? val
        : undefined,
    );
  }
  const basePath = toStatePath(path);
  const view = decodeMerkleTree(state, basePath, depth);
  return {
    isFull: () => view.isFull(),
    root: () => view.root(),
    checkRoot(digest: MerkleTreeDigest): boolean {
      const kJson = encodeAlignedJson(CompactTypeField, digest.field);
      const reads = queryReadOnly(state, [
        { idx: { cached: false, pushPath: false, path: [...basePath, 2] } },
        { push: { storage: false, value: { tag: "cell", content: kJson } } },
        "member",
        { popeq: { cached: false, result: null } },
      ]);
      return (reads[0]?.value[0]?.[0] ?? 0) !== 0;
    },
  };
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

/** Record a circuit's arguments as the proof's input (emitted at the start of impure circuits). */
export function recordCircuitInput<PS, T>(
  context: CircuitContext<PS>,
  codec: CompactType<T>,
  args: T,
): void {
  context.proofData = {
    ...context.proofData,
    inputJson: JSON.stringify(encodeAlignedJson(codec, args)),
  };
}

/** Record a circuit's return value as the proof's output. */
export function recordCircuitOutput<PS, T>(
  context: CircuitContext<PS>,
  codec: CompactType<T>,
  result: T,
): void {
  context.proofData = {
    ...context.proofData,
    outputJson: JSON.stringify(encodeAlignedJson(codec, result)),
  };
}

/** Append an executed witness's result to the proof's private transcript. */
export function recordPrivateOutput<PS, T>(
  context: CircuitContext<PS>,
  codec: CompactType<T>,
  value: T,
): void {
  context.proofData.privateTranscriptOutputsJson.push(
    JSON.stringify(encodeAlignedJson(codec, value)),
  );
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

/**
 * Compact `constructJubjubPoint`: throws unless `(x, y)` is in Jubjub's prime-order subgroup, as
 * the circuit requires of both coordinates.
 */
export function constructJubjubPoint(x: bigint, y: bigint): JubjubPoint {
  return JUBJUB_CURVE.fromCoordinates(x, y);
}

/** Extract `x` coordinate of a `JubjubPoint`. */
export function jubjubPointX(p: JubjubPoint): bigint {
  return p.x;
}

/** Extract `y` coordinate of a `JubjubPoint`. */
export function jubjubPointY(p: JubjubPoint): bigint {
  return p.y;
}
