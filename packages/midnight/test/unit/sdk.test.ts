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

import { bytesToHex, createMemoryPrivateStateProvider, hexToBytes } from "../../src/index.js";
import * as compactNode from "../../src/compact-node.js";
import * as compactWasm from "../../src/compact-wasm.js";
import { nativeEngine } from "../../src/node.js";
import { wasmEngine } from "../../src/wasm.js";
import { createContractSimulator as createNodeSimulator } from "../../src/testing-node.js";
import { createContractSimulator as createWasmSimulator } from "../../src/testing-wasm.js";
import { compact as compactVitePlugin } from "../../src/vite.js";

describe("@rvcas/midnight core", () => {
  test("hex codecs and memory private state provider", async () => {
    const raw = new Uint8Array([0x00, 0xde, 0xad, 0xbe, 0xef]);
    const hex = bytesToHex(raw);
    expect(hex).toBe("00deadbeef");
    expect(hexToBytes(`0x${hex}`)).toEqual(raw);

    const store = createMemoryPrivateStateProvider<{ secret: bigint }>();
    expect(await store.get("alice")).toBeNull();
    await store.set("alice", { secret: 42n });
    expect(await store.get("alice")).toEqual({ secret: 42n });

    const sk = nativeEngine.sampleSigningKey();
    await store.setSigningKey("0x1234", sk);
    expect(await store.getSigningKey("0x1234")).toEqual(sk);
    await store.clear();
    expect(await store.get("alice")).toBeNull();
  });

  test("native (napi-rs) and browser (WASM) engines produce identical crypto and work with zero setup", () => {
    // Neither entry requires any manual `useNativeEngine()` or `init()` call.
    const hNode = compactNode.transientHash([1n, 2n]);
    const hWasm = compactWasm.transientHash([1n, 2n]);
    expect(hNode).toBe(hWasm);
    expect(hNode).not.toBe(compactNode.transientHash([2n, 1n]));

    const tcNode = compactNode.transientCommit([10n, 20n], 99n);
    const tcWasm = compactWasm.transientCommit([10n, 20n], 99n);
    expect(tcNode).toBe(tcWasm);

    const phNode = compactNode.persistentHash([new Uint8Array([1, 2, 3]), 42n]);
    const phWasm = compactWasm.persistentHash([new Uint8Array([1, 2, 3]), 42n]);
    expect(phNode).toEqual(phWasm);
    expect(phNode.length).toBe(32);

    const opening = new Uint8Array(32).fill(7);
    const pcNode = compactNode.persistentCommit([42n], opening);
    const pcWasm = compactWasm.persistentCommit([42n], opening);
    expect(pcNode).toEqual(pcWasm);
    expect(pcNode).not.toEqual(compactNode.persistentCommit([43n], opening));

    const upgradedNode = compactNode.upgradeFromTransient(12345n);
    const upgradedWasm = compactWasm.upgradeFromTransient(12345n);
    expect(upgradedNode).toEqual(upgradedWasm);
    expect(compactNode.degradeToTransient(upgradedNode)).toBe(12345n);
    expect(compactWasm.degradeToTransient(upgradedWasm)).toBe(12345n);

    const g1Node = compactNode.ecMulGenerator(1n);
    const g1Wasm = compactWasm.ecMulGenerator(1n);
    expect(g1Node).toEqual(g1Wasm);

    const g2Mul = compactWasm.ecMulGenerator(2n);
    const g2Add = compactNode.ecAdd(g1Node, g1Node);
    expect(g2Mul).toEqual(g2Add);

    const negNode = compactNode.ecNeg(g1Node);
    const negWasm = compactWasm.ecNeg(g1Wasm);
    expect(negNode).toEqual(negWasm);
    const identity = compactNode.ecAdd(g1Node, negNode);
    expect(identity).toEqual({ x: 0n, y: 1n });

    const htcNode = compactNode.hashToCurve([1n, 2n, 3n]);
    const htcWasm = compactWasm.hashToCurve([1n, 2n, 3n]);
    expect(htcNode).toEqual(htcWasm);

    // Cross-verify Schnorr signature signed in native and verified in WASM (and vice versa).
    const sk = nativeEngine.sampleSigningKey();
    const vk = wasmEngine.signatureVerifyingKey(sk);
    const msg = new TextEncoder().encode("midnight-sdk");
    const sig = nativeEngine.signData(sk, msg);
    expect(wasmEngine.verifySignature(vk, msg, sig)).toBe(true);
    expect(wasmEngine.verifySignature(vk, new TextEncoder().encode("other"), sig)).toBe(false);
  });
});

describe("@rvcas/midnight/compact", () => {
  test("round-trips Field, Boolean, Uint, Bytes, Vector, and OpaqueString codecs", () => {
    const {
      CompactTypeField,
      CompactTypeBoolean,
      CompactTypeUnsignedInteger,
      CompactTypeBytes,
      CompactTypeVector,
      CompactTypeOpaqueString,
      equal,
      assert,
    } = compactNode;

    expect(CompactTypeField.fromValue(CompactTypeField.toValue(123456789n))).toBe(123456789n);
    expect(CompactTypeField.fromValue(CompactTypeField.toValue(0n))).toBe(0n);

    expect(CompactTypeBoolean.fromValue(CompactTypeBoolean.toValue(true))).toBe(true);
    expect(CompactTypeBoolean.fromValue(CompactTypeBoolean.toValue(false))).toBe(false);

    const u64 = new CompactTypeUnsignedInteger((1n << 64n) - 1n, 8);
    expect(u64.fromValue(u64.toValue(0x1234_5678_9abc_defn))).toBe(0x1234_5678_9abc_defn);

    const b4 = new CompactTypeBytes(4);
    const bytes = new Uint8Array([1, 2, 3, 4]);
    expect(b4.fromValue(b4.toValue(bytes))).toEqual(bytes);

    const vec = new CompactTypeVector(3, u64);
    expect(vec.fromValue(vec.toValue([10n, 20n, 30n]))).toEqual([10n, 20n, 30n]);

    expect(CompactTypeOpaqueString.fromValue(CompactTypeOpaqueString.toValue("hello"))).toBe(
      "hello",
    );

    expect(equal({ a: 1n, b: new Uint8Array([9, 8]) }, { a: 1n, b: new Uint8Array([9, 8]) })).toBe(
      true,
    );
    expect(() => assert(false, "boom")).toThrow("failed assert: boom");
  });

  test("rejects point coordinates outside the base field, even when they reduce to a valid point", () => {
    const {
      constructJubjubPoint,
      CompactTypeSecp256k1Point,
      CompactTypeCurve25519Point,
      MAX_FIELD,
    } = compactNode;
    const jubjubP = MAX_FIELD + 1n;
    expect(constructJubjubPoint(0n, 1n)).toEqual({ x: 0n, y: 1n });
    expect(() => constructJubjubPoint(jubjubP, 1n)).toThrow("is not a JubjubPoint");
    expect(() => constructJubjubPoint(0n, jubjubP + 1n)).toThrow("is not a JubjubPoint");

    for (const curve of [CompactTypeSecp256k1Point, CompactTypeCurve25519Point]) {
      const g = curve.generator;
      const p = curve.baseField.modulus;
      expect(curve.fromCoordinates(g.x, g.y)).toEqual(g);
      expect(() => curve.fromCoordinates(g.x + p, g.y)).toThrow(`is not a ${curve.name}`);
      expect(() => curve.fromCoordinates(g.x, g.y - p)).toThrow(`is not a ${curve.name}`);
    }
  });

  test("executes Impact VM counter identically on both native (napi-rs) and WASM engines with zero setup", async () => {
    for (const [runtime, makeSimulator] of [
      [compactNode, createNodeSimulator],
      [compactWasm, createWasmSimulator],
    ] as const) {
      const contract = {
        witnesses: {},
        impureCircuits: {
          async increment(
            context: compactNode.CircuitContext<Record<string, never>>,
          ): Promise<compactNode.CircuitResults<Record<string, never>, []>> {
            runtime.queryLedger(context, [
              { idx: { cached: false, pushPath: true, path: 0 } },
              { addi: { immediate: 1 } },
              { ins: { cached: true, n: 1 } },
            ]);
            return { result: [], context };
          },
        },
        async initialState(
          context: compactNode.ConstructorContext<Record<string, never>>,
        ): Promise<compactNode.ConstructorResult<Record<string, never>>> {
          return runtime.emptyContractState(context);
        },
      };

      // Zero `engine` option needed — conditional export entries auto-bind native/WASM.
      const sim = await makeSimulator({
        contract,
        ledger: (state: compactNode.StateValue) => ({ round: runtime.decodeCounter(state, 0) }),
        initialPrivateState: {},
      });

      expect(sim.getLedger().round).toBe(0n);
      const s1 = await sim.call("increment");
      expect(s1.ledger.round).toBe(1n);
      expect(s1.gas.computeTimePs).toBeGreaterThan(0n);
      expect(s1.preimageBytes.length).toBeGreaterThan(0);

      const s2 = await sim.call("increment");
      expect(s2.ledger.round).toBe(2n);
    }
  });

  test("supports MerkleTree, HistoricMerkleTree, merkleTreePathRoot, and callWitness identically on Node and WASM", () => {
    for (const runtime of [compactNode, compactWasm]) {
      const ctx = runtime.createCircuitContext({
        privateState: { calls: 0 },
        state: runtime.StateValue.empty(),
      });

      const witnessResult = runtime.callWitness(
        ({ privateState }, delta: bigint) => [{ calls: privateState.calls + 1 }, delta * 2n],
        ctx,
        21n,
      );
      expect(witnessResult).toBe(42n);
      expect(ctx.currentPrivateState.calls).toBe(1);

      runtime.historicMerkleTreeInsert(ctx, 0, 100n);
      const root1 = runtime.decodeMerkleTree(ctx.currentState, 0).root();
      expect(runtime.historicMerkleTreeCheckRoot(ctx, 0, root1)).toBe(true);

      runtime.historicMerkleTreeInsert(ctx, 0, 200n);
      const root2 = runtime.decodeMerkleTree(ctx.currentState, 0).root();
      expect(root2.field).not.toBe(root1.field);
      // HistoricMerkleTree retains earlier roots alongside the latest root.
      expect(runtime.historicMerkleTreeCheckRoot(ctx, 0, root1)).toBe(true);
      expect(runtime.historicMerkleTreeCheckRoot(ctx, 0, root2)).toBe(true);

      // Verify single-step Poseidon Merkle path root matches two-leaf tree root.
      const pathRoot = runtime.merkleTreePathRoot({
        leaf: 100n,
        path: [{ sibling: { field: 200n }, goes_left: true }],
      });
      expect(pathRoot.field).toBe(root2.field);

      // Regular MerkleTree only accepts its latest root.
      runtime.merkleTreeInsert(ctx, 1, 100n);
      const mRoot1 = runtime.decodeMerkleTree(ctx.currentState, 1).root();
      runtime.merkleTreeInsert(ctx, 1, 200n);
      const mRoot2 = runtime.decodeMerkleTree(ctx.currentState, 1).root();
      expect(runtime.merkleTreeCheckRoot(ctx, 1, mRoot1)).toBe(false);
      expect(runtime.merkleTreeCheckRoot(ctx, 1, mRoot2)).toBe(true);
    }
  });

  test("vite plugin configures SSR externals and optimizeDeps exclusions for fullstack apps", () => {
    const plugin = compactVitePlugin();
    const cfg = plugin.config();
    expect(cfg.ssr.external).toContain("@rvcas/midnight-native");
    expect(cfg.optimizeDeps.exclude).toContain("@rvcas/midnight-native");
    expect(cfg.optimizeDeps.exclude).toContain("@rvcas/midnight-wasm");
  });
});
