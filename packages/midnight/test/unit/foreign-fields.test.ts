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

import { describe, expect, test } from "vite-plus/test";

import {
  CompactError,
  CompactTypeCurve25519Base,
  CompactTypeCurve25519Point,
  CompactTypeCurve25519Scalar,
  CompactTypeSecp256k1Base,
  CompactTypeSecp256k1Point,
  CompactTypeSecp256k1Scalar,
  CompactTypeSecp256r1Base,
  CompactTypeSecp256r1Point,
  CompactTypeSecp256r1Scalar,
  type CompactType,
  type CompactTypeForeignField,
  type Value,
} from "../../src/compact.js";

const FIELDS: ReadonlyArray<readonly [CompactTypeForeignField, number[]]> = [
  [CompactTypeSecp256k1Base, [24, 8]],
  [CompactTypeSecp256k1Scalar, [24, 8]],
  [CompactTypeSecp256r1Base, [24, 8]],
  [CompactTypeSecp256r1Scalar, [24, 8]],
  [CompactTypeCurve25519Base, [24, 8]],
  [CompactTypeCurve25519Scalar, [26, 7]],
];

const SECP256K1_G = {
  x: 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n,
  y: 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n,
  identity: false,
};

const ED25519_B = {
  x: 15112221349535400772501151409588531511454012693041857206046113283949847762202n,
  y: 46316835694926478169428394003475163141307993866256225615783033603165251855960n,
};

/** Encode then decode through the FAB `Value` path, as ledger cells and proof data do. */
function valueRoundTrip<T>(codec: CompactType<T>, value: T): T {
  const atoms: Value = codec.toValue(value);
  expect(atoms).toHaveLength(codec.alignment().length);
  return codec.fromValue(atoms);
}

describe("foreign-field codecs (midnight-circuits public-input encoding)", () => {
  test.each(FIELDS.map(([field, bytes]) => [field.name, field, bytes] as const))(
    "%s round-trips 0, 1, p-1 and a middle value",
    (_name, field, bytes) => {
      expect(field.alignment()).toEqual(
        bytes.map((length) => ({ tag: "atom", value: { tag: "bytes", length } })),
      );
      const p = field.modulus;
      for (const v of [0n, 1n, 2n, p / 2n, p - 2n, p - 1n]) {
        expect(field.fromNatives(field.toNatives(v))).toBe(v);
        expect(valueRoundTrip(field, v)).toBe(v);
      }
      // Values shift down by one, so 1 encodes as all zeros and 0 as the bits of p - 1.
      expect(field.toNatives(1n)).toEqual([0n, 0n]);
      const lowBits = BigInt(field.batchBits[0]!);
      expect(field.toNatives(0n)).toEqual([(p - 1n) & ((1n << lowBits) - 1n), (p - 1n) >> lowBits]);
      expect(field.toNatives(p - 1n)).toEqual([
        (p - 2n) & ((1n << lowBits) - 1n),
        (p - 2n) >> lowBits,
      ]);
      expect(() => field.toNatives(p)).toThrow(CompactError);
      expect(() => field.toNatives(-1n)).toThrow(CompactError);
    },
  );

  test("packs Curve25519 scalars as 4 + 1 limbs of 51 bits", () => {
    expect(CompactTypeCurve25519Scalar.batchBits).toEqual([204, 51]);
    expect(CompactTypeSecp256k1Base.batchBits).toEqual([192, 64]);
    // l - 1 = 2^252 + c - 1 with c < 2^125: the high batch holds only 2^(252 - 204).
    const l = CompactTypeCurve25519Scalar.modulus;
    expect(CompactTypeCurve25519Scalar.toNatives(0n)).toEqual([l - 1n - (1n << 252n), 1n << 48n]);
  });

  test("rejects non-canonical encodings", () => {
    const field = CompactTypeSecp256k1Base;
    const p = field.modulus;
    // `p` itself (shifted value p - 1 + 1) is out of range.
    expect(() => field.fromNatives([p & ((1n << 192n) - 1n), p >> 192n])).toThrow(CompactError);
    // A batch wider than its limbs.
    expect(() => field.fromNatives([1n << 192n, 0n])).toThrow(CompactError);
    expect(() => field.fromNatives([0n])).toThrow(CompactError);
    expect(() =>
      CompactTypeSecp256k1Point.fromNatives([...field.toNatives(0n), ...field.toNatives(0n), 2n]),
    ).toThrow(CompactError);
    expect(() =>
      CompactTypeSecp256k1Point.fromNatives([...field.toNatives(1n), ...field.toNatives(0n), 1n]),
    ).toThrow(CompactError);
  });

  test("field arithmetic is modulo the emulated modulus", () => {
    const field = CompactTypeSecp256k1Base;
    const p = field.modulus;
    expect(field.mul(p - 1n, 3n)).toBe(p - 3n);
    expect(field.add(p - 1n, 5n)).toBe(4n);
    expect(field.neg(0n)).toBe(0n);
    expect(field.neg(1n)).toBe(p - 1n);
    expect(field.mul(field.inv(12345n), 12345n)).toBe(1n);
    expect(() => field.inv(0n)).toThrow(CompactError);
  });
});

describe("foreign-curve point codecs", () => {
  test("Weierstrass points encode x, y and a Field identity flag", () => {
    for (const codec of [CompactTypeSecp256k1Point, CompactTypeSecp256r1Point]) {
      const base = codec.baseField;
      expect(codec.alignment()).toEqual([
        ...base.alignment(),
        ...base.alignment(),
        { tag: "atom", value: { tag: "field" } },
      ]);
      const identity = { x: 0n, y: 0n, identity: true };
      // The identity's coordinates encode as 0, i.e. as the bits of p - 1.
      expect(codec.toNatives(identity)).toEqual([...base.toNatives(0n), ...base.toNatives(0n), 1n]);
      expect(codec.fromNatives(codec.toNatives(identity))).toEqual(identity);
      expect(valueRoundTrip(codec, identity)).toEqual(identity);
      // Coordinates of an identity point are ignored.
      expect(codec.toNatives({ x: 5n, y: 7n, identity: true })).toEqual(codec.toNatives(identity));
    }
    expect(CompactTypeSecp256k1Point.toNatives(SECP256K1_G)).toEqual([
      ...CompactTypeSecp256k1Base.toNatives(SECP256K1_G.x),
      ...CompactTypeSecp256k1Base.toNatives(SECP256K1_G.y),
      0n,
    ]);
    expect(
      CompactTypeSecp256k1Point.fromNatives(CompactTypeSecp256k1Point.toNatives(SECP256K1_G)),
    ).toEqual(SECP256K1_G);
    expect(valueRoundTrip(CompactTypeSecp256k1Point, SECP256K1_G)).toEqual(SECP256K1_G);
  });

  test("Edwards points encode x then y", () => {
    const codec = CompactTypeCurve25519Point;
    expect(codec.alignment()).toHaveLength(4);
    for (const point of [ED25519_B, { x: 0n, y: 1n }]) {
      expect(codec.toNatives(point)).toEqual([
        ...CompactTypeCurve25519Base.toNatives(point.x),
        ...CompactTypeCurve25519Base.toNatives(point.y),
      ]);
      expect(codec.fromNatives(codec.toNatives(point))).toEqual(point);
      expect(valueRoundTrip(codec, point)).toEqual(point);
    }
  });
});
