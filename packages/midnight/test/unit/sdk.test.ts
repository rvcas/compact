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
import { createContractSimulator } from "../../src/testing.js";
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

    const g1Node = compactNode.ecMulGenerator(1n);
    const g1Wasm = compactWasm.ecMulGenerator(1n);
    expect(g1Node).toEqual(g1Wasm);

    const g2Mul = compactWasm.ecMulGenerator(2n);
    const g2Add = compactNode.ecAdd(g1Node, g1Node);
    expect(g2Mul).toEqual(g2Add);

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

  test("executes Impact VM counter identically on both native (napi-rs) and WASM engines", () => {
    for (const runtime of [compactNode, compactWasm]) {
      const contract = {
        witnesses: {},
        impureCircuits: {
          increment(
            context: compactNode.CircuitContext<Record<string, never>>,
          ): compactNode.CircuitResults<Record<string, never>, []> {
            runtime.queryLedger(context, [
              { idx: { cached: false, pushPath: true, path: 0 } },
              { addi: { immediate: 1 } },
              { ins: { cached: true, n: 1 } },
            ]);
            return { result: [], context };
          },
        },
        initialState(
          context: compactNode.ConstructorContext<Record<string, never>>,
        ): compactNode.ConstructorResult<Record<string, never>> {
          return runtime.emptyContractState(context);
        },
      };

      const sim = createContractSimulator({
        contract,
        ledger: (state: compactNode.StateValue) => ({ round: runtime.decodeCounter(state, 0) }),
        initialPrivateState: {},
        engine: runtime === compactNode ? nativeEngine : wasmEngine,
      });

      expect(sim.getLedger().round).toBe(0n);
      const s1 = sim.call("increment");
      expect(s1.ledger.round).toBe(1n);
      expect(s1.gas.computeTimePs).toBeGreaterThan(0n);
      expect(s1.preimageBytes.length).toBeGreaterThan(0);

      const s2 = sim.call("increment");
      expect(s2.ledger.round).toBe(2n);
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
