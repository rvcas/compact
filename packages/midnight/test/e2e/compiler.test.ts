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
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import type { AddressInfo } from "node:net";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import {
  connectContract as connectNodeContract,
  createProver as createNodeUnifiedProver,
  deployContract as deployNodeContract,
} from "../../src/index-node.js";
import {
  connectContract as connectWasmContract,
  createProver as createWasmUnifiedProver,
  deployContract as deployWasmContract,
} from "../../src/index-wasm.js";
import {
  CompactTypeCurve25519Point,
  CompactTypeJubjubScalar,
  CompactTypeCurve25519Scalar,
  CompactTypeSecp256k1Base,
  CompactTypeSecp256k1Point,
  CompactTypeSecp256r1Point,
  MAX_FIELD,
  ecAdd,
  ecMulGenerator,
  type JubjubPoint,
  type Secp256k1Point,
  type Secp256r1Point,
} from "../../src/compact-node.js";
import { createFsZkConfigProvider } from "../../src/node.js";
import type { ArtifactManifest, ProverHandle } from "../../src/providers.js";
import { bytesToHex } from "../../src/providers.js";
import {
  createContractSimulator as createNodeSimulator,
  createLocalNetwork as createNodeLocalNetwork,
  createSimulatedContracts as createNodeSimulatedContracts,
  createTestSrs as createNodeTestSrs,
} from "../../src/testing-node.js";
import type { TestSrs } from "../../src/testing.js";
import {
  createContractSimulator as createWasmSimulator,
  createLocalNetwork as createWasmLocalNetwork,
  createSimulatedContracts as createWasmSimulatedContracts,
  createTestSrs as createWasmTestSrs,
} from "../../src/testing-wasm.js";

const TEST_DIR = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(TEST_DIR, "../../../..");
const COMPACT_BIN = join(REPO_ROOT, "target/debug/compact");

const RUNTIME_TARGETS = [
  {
    label: "node",
    bundleUrl: pathToFileURL(resolve(TEST_DIR, "../../dist/compact-node.mjs")).href,
    createSimulator: createNodeSimulator,
    createSimulatedContracts: createNodeSimulatedContracts,
    createProver: createNodeUnifiedProver,
    makeProver: (mod: { artifacts: ArtifactManifest }) =>
      createNodeUnifiedProver(mod, { unsafeTestParams: true }),
  },
  {
    label: "wasm",
    bundleUrl: pathToFileURL(resolve(TEST_DIR, "../../dist/compact-wasm.mjs")).href,
    createSimulator: createWasmSimulator,
    createSimulatedContracts: createWasmSimulatedContracts,
    createProver: createWasmUnifiedProver,
    makeProver: (_mod: { artifacts: ArtifactManifest }, outDir: string) =>
      createWasmUnifiedProver(createFsZkConfigProvider(outDir), {
        unsafeTestParams: true,
      }),
  },
] as const;

/**
 * Largest circuit in the LocalNetwork tests: proof_io's `hash_bytes` has 2^13 rows. Deploying
 * builds keys for every circuit, so each test SRS must cover it.
 */
const TEST_SRS_MAX_K = 13;

/**
 * LocalNetwork targets. Every prover in a test and the network share one test SRS, so the ledger
 * verifies each call's proof for real (offline) while keys still come from `unsafeTestParams`.
 */
const LEDGER_TARGETS = [
  {
    label: "node",
    bundleUrl: RUNTIME_TARGETS[0].bundleUrl,
    createTestSrs: createNodeTestSrs,
    createNetwork: createNodeLocalNetwork,
    deploy: deployNodeContract,
    connect: connectNodeContract,
    makeProver: (mod: { artifacts: ArtifactManifest }, _outDir: string, srs: TestSrs) =>
      createNodeUnifiedProver(mod, { unsafeTestParams: true, params: srs.params }),
    /** A prover with its own random setup, whose proofs the test-SRS ledger must reject. */
    makeUnsharedProver: (mod: { artifacts: ArtifactManifest }) =>
      createNodeUnifiedProver(mod, { unsafeTestParams: true }),
  },
  {
    label: "wasm",
    bundleUrl: RUNTIME_TARGETS[1].bundleUrl,
    createTestSrs: createWasmTestSrs,
    createNetwork: createWasmLocalNetwork,
    deploy: deployWasmContract,
    connect: connectWasmContract,
    makeProver: (_mod: { artifacts: ArtifactManifest }, outDir: string, srs: TestSrs) =>
      createWasmUnifiedProver(createFsZkConfigProvider(outDir), {
        unsafeTestParams: true,
        params: srs.params,
      }),
    /** A prover with its own random setup, whose proofs the test-SRS ledger must reject. */
    makeUnsharedProver: (_mod: { artifacts: ArtifactManifest }, outDir: string) =>
      createWasmUnifiedProver(createFsZkConfigProvider(outDir), { unsafeTestParams: true }),
  },
] as const;

type ProofIoWitnesses = {
  secret_point: (ctx: { privateState: object }) => [object, JubjubPoint];
  secret_scalar: (ctx: { privateState: object }) => [object, bigint];
};

const proofIoWitnesses: ProofIoWitnesses = {
  secret_point: ({ privateState }) => [privateState, ecMulGenerator(7n)],
  secret_scalar: ({ privateState }) => [privateState, 10n],
};

const SECP256K1_G: Secp256k1Point = {
  x: 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n,
  y: 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n,
  identity: false,
};

const SECP_IDENTITY: Secp256k1Point = { x: 0n, y: 0n, identity: true };

const P256_G: Secp256r1Point = {
  x: 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296n,
  y: 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5n,
  identity: false,
};

/** Witness-check, prove, and verify one simulated call's proof preimage. */
async function expectProves(
  prover: ProverHandle,
  preimageBytes: Uint8Array,
  circuitId: string,
): Promise<void> {
  // `check` throws on any witness or transcript mismatch; non-null entries only mark guarded
  // public-transcript segments a branch skipped.
  await prover.check(preimageBytes, circuitId);
  const proved = await prover.prove(preimageBytes, circuitId);
  expect(await prover.verify(proved.proofBytes, circuitId, proved.publicInputs)).toBe(true);
}

/** The ledger view of examples/dex/fungible_token.compact. */
type TokenLedger = {
  readonly balances: {
    member(owner: Uint8Array): boolean;
    lookup(owner: Uint8Array): bigint;
  };
};

/** A compiled module of one of the examples/dex contracts. */
type DexExampleModule<L> = {
  Contract: new (witnesses: Record<string, never>) => any;
  ledger: (state: any) => L;
  artifacts: ArtifactManifest;
};

function padded32(text: string): Uint8Array {
  const bytes = new Uint8Array(32);
  bytes.set(new TextEncoder().encode(text));
  return bytes;
}

const TRADER = padded32("trader");
const FEE = padded32("fee");
const SUPPLY = 1_000_000n;
const A_FOR_B = { amountIn: 10_000n, amountOut: 9_700n, fee: 30n };
const B_FOR_A = { amountIn: 5_000n, amountOut: 4_850n, fee: 15n };

function balanceOf(ledger: TokenLedger, owner: Uint8Array): bigint {
  return ledger.balances.member(owner) ? ledger.balances.lookup(owner) : 0n;
}

/**
 * Assert both token ledgers after seeding the DEX with all of token_b and swapping a-for-b then
 * b-for-a (`swaps` = how many of those two swaps ran).
 */
function expectDexBalances(
  tokenA: TokenLedger,
  tokenB: TokenLedger,
  dex: Uint8Array,
  swaps: 1 | 2,
): void {
  const back = swaps === 2 ? B_FOR_A : { amountIn: 0n, amountOut: 0n, fee: 0n };
  expect(balanceOf(tokenA, TRADER)).toBe(SUPPLY - A_FOR_B.amountIn + back.amountOut);
  expect(balanceOf(tokenA, dex)).toBe(A_FOR_B.amountIn - back.amountOut - back.fee);
  expect(balanceOf(tokenA, FEE)).toBe(back.fee);
  expect(balanceOf(tokenB, TRADER)).toBe(A_FOR_B.amountOut - back.amountIn);
  expect(balanceOf(tokenB, dex)).toBe(SUPPLY - A_FOR_B.amountOut - A_FOR_B.fee + back.amountIn);
  expect(balanceOf(tokenB, FEE)).toBe(A_FOR_B.fee);
}

function compileContract(sourceRelPath: string, outDir: string, runtimeSpecifier: string): void {
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, "package.json"), JSON.stringify({ type: "module" }));
  execFileSync(
    COMPACT_BIN,
    ["build", join(REPO_ROOT, sourceRelPath), outDir, "--skip-zk", "--runtime", runtimeSpecifier],
    { stdio: "pipe" },
  );
}

describe("compiler <-> @rvcas/midnight e2e", () => {
  test("compact build defaults to @rvcas/midnight/compact and supports opting into a custom --runtime", () => {
    const tmp = mkdtempSync(join(tmpdir(), "midnight-sdk-runtime-flag-"));
    try {
      const defaultOut = join(tmp, "default");
      mkdirSync(defaultOut, { recursive: true });
      execFileSync(
        COMPACT_BIN,
        ["build", join(REPO_ROOT, "examples/counter.compact"), defaultOut, "--skip-zk"],
        { stdio: "pipe" },
      );
      expect(readFileSync(join(defaultOut, "contract/index.js"), "utf8")).toContain(
        'import * as __compactRuntime from "@rvcas/midnight/compact";',
      );
      expect(readFileSync(join(defaultOut, "contract/index.d.ts"), "utf8")).toContain(
        'import * as __compactRuntime from "@rvcas/midnight/compact";',
      );

      const customOut = join(tmp, "custom");
      compileContract("examples/counter.compact", customOut, "custom-runtime/compact");
      expect(readFileSync(join(customOut, "contract/index.js"), "utf8")).toContain(
        'import * as __compactRuntime from "custom-runtime/compact";',
      );
      expect(readFileSync(join(customOut, "contract/index.d.ts"), "utf8")).toContain(
        'import * as __compactRuntime from "custom-runtime/compact";',
      );
    } finally {
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  test("compiles examples/counter.compact and runs Impact VM + offline Halo2 keygen, prove, and cross-engine verify on both Node (napi-rs) and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-counter-"));
    try {
      for (const target of RUNTIME_TARGETS) {
        const outDir = join(tmpRoot, target.label);
        compileContract("examples/counter.compact", outDir, target.bundleUrl);

        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: Record<string, never>) => any;
          ledger: (state: any) => { readonly round: bigint };
          artifacts: ArtifactManifest;
        };

        // Compiler emits `artifacts` with `new URL(..., import.meta.url)` for every proof circuit.
        expect(mod.artifacts.increment?.ir).toBeInstanceOf(URL);

        // Zero `engine` setup required — conditional exports auto-bind Node/WASM.
        const sim = await target.createSimulator({
          contract: new mod.Contract({}),
          ledger: mod.ledger,
          initialPrivateState: {},
        });

        expect(sim.getLedger().round).toBe(0n);

        const step1 = await sim.call("increment");
        expect(step1.result).toEqual([]);
        expect(step1.ledger.round).toBe(1n);
        expect(step1.gas.computeTimePs).toBeGreaterThan(0n);

        const step2 = await sim.call("increment");
        expect(step2.ledger.round).toBe(2n);

        // Single unified `createProver` handles witness check, keygen, proving, and verification.
        const prover = target.makeProver(mod, outDir);
        const skips = await prover.check(step1.preimageBytes, "increment");
        expect(skips.every((s) => s === null)).toBe(true);

        const proved = await prover.prove(step1.preimageBytes, "increment");
        expect(proved.proofBytes.length).toBeGreaterThan(0);
        expect(proved.publicInputs.length).toBeGreaterThan(0);
        expect(await prover.verify(proved.proofBytes, "increment", proved.publicInputs)).toBe(true);

        // Tampering with a public input must fail verification.
        const tamperedInputs = proved.publicInputs.map((pi, idx) => {
          const copy = new Uint8Array(pi);
          if (idx === 0) copy[0] = (copy[0]! + 1) & 0xff;
          return copy;
        });
        expect(await prover.verify(proved.proofBytes, "increment", tamperedInputs)).toBe(false);
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  });

  test("unified createProver fetches bundler-hashed static asset manifests over HTTP on both Node and WASM", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "midnight-sdk-hashed-assets-"));
    const outDir = join(tmp, "counter");
    compileContract("examples/counter.compact", outDir, RUNTIME_TARGETS[0].bundleUrl);

    const irBytes = readFileSync(join(outDir, "zkir/increment.bzkir"));
    const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
      Contract: new (witnesses: Record<string, never>) => any;
      ledger: (state: any) => { readonly round: bigint };
    };
    const sim = await createNodeSimulator({
      contract: new mod.Contract({}),
      ledger: mod.ledger,
      initialPrivateState: {},
    });
    const step1 = await sim.call("increment");

    // Simulate Vite/Next/Cloudflare serving content-hashed static assets over HTTP.
    const server = createServer((req, res) => {
      if (req.url === "/assets/increment-a1b2c3d4.bzkir") {
        res.writeHead(200, { "content-type": "application/octet-stream" });
        res.end(irBytes);
        return;
      }
      res.writeHead(404);
      res.end();
    });

    try {
      await new Promise<void>((res) => server.listen(0, "127.0.0.1", () => res()));
      const { port } = server.address() as AddressInfo;
      const base = `http://127.0.0.1:${port}`;
      const hashedManifest: ArtifactManifest = {
        increment: {
          ir: new URL("/assets/increment-a1b2c3d4.bzkir", base),
          proverKey: new URL("/assets/increment-e5f60718.prover", base),
          verifierKey: new URL("/assets/increment-90abcdef.verifier", base),
        },
      };

      for (const createProver of [createNodeUnifiedProver, createWasmUnifiedProver]) {
        const prover = createProver(hashedManifest, { unsafeTestParams: true });
        const { proofBytes, publicInputs } = await prover.prove(step1.preimageBytes, "increment");
        expect(await prover.verify(proofBytes, "increment", publicInputs)).toBe(true);
      }
    } finally {
      await new Promise<void>((res) => server.close(() => res()));
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  test("deploys, proves, calls, and reconnects examples/counter.compact against a real Midnight v9 LocalNetwork that verifies every proof, on both Node (napi-rs) and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-ledger-v9-"));
    try {
      for (const t of LEDGER_TARGETS) {
        const outDir = join(tmpRoot, t.label);
        compileContract("examples/counter.compact", outDir, t.bundleUrl);

        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: Record<string, never>) => any;
          ledger: (state: any) => { readonly round: bigint };
          artifacts: ArtifactManifest;
        };

        const srs = t.createTestSrs(TEST_SRS_MAX_K);

        const network = t.createNetwork({ verifyProofs: srs });
        let balancedCount = 0;
        const wallet = {
          coinPublicKey: "00".repeat(32),
          encryptionPublicKey: "00".repeat(32),
          async balanceTx(txBytes: Uint8Array): Promise<Uint8Array> {
            balancedCount += 1;
            return txBytes;
          },
        };

        const deployed = await t.deploy(mod, {
          network,
          prover: t.makeProver(mod, outDir, srs),
          wallet,
        });

        expect(deployed.address).toMatch(/^[0-9a-f]{64}$/);
        expect(deployed.deployTxHash).toMatch(/^[0-9a-f]{64}$/);
        expect((await deployed.ledger()).round).toBe(0n);

        // Call typed `deployed.call.increment()` -> real ledger-v9 call tx + Halo2 proof + LedgerState.apply!
        const r1 = await deployed.call.increment();
        expect(r1.txHash).toMatch(/^[0-9a-f]{64}$/);
        expect(r1.txBytes.length).toBeGreaterThan(0);
        expect(r1.finalized?.status).toBe("succeed");
        expect(r1.ledger.round).toBe(1n);

        const r2 = await deployed.call.increment();
        expect(r2.ledger.round).toBe(2n);
        expect(balancedCount).toBe(3); // 1 deploy + 2 calls

        // Reconnect by address and verify live state read directly from LedgerState.
        const attached = await t.connect(mod, {
          address: deployed.address,
          network,
          prover: t.makeProver(mod, outDir, srs),
        });
        expect((await attached.ledger()).round).toBe(2n);
        expect(network.blockHeight()).toBe(3n);
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  }, 300_000);

  test("compiles and executes examples/tiny.compact (constructor, witnesses, persistentHash, Cells, auth asserts) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-tiny-"));
    try {
      for (const target of RUNTIME_TARGETS) {
        const outDir = join(tmpRoot, target.label);
        compileContract("examples/tiny.compact", outDir, target.bundleUrl);

        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: {
            private$secret_key: (ctx: {
              privateState: { secretKey: Uint8Array };
            }) => [{ secretKey: Uint8Array }, Uint8Array];
          }) => any;
          ledger: (state: any) => { readonly value: bigint };
          pureCircuits: { public_key(sk: Uint8Array): Uint8Array };
        };

        const aliceSk = new Uint8Array(32).fill(0xaa);
        const bobSk = new Uint8Array(32).fill(0xbb);

        const contract = new mod.Contract({
          private$secret_key: ({ privateState }) => [privateState, privateState.secretKey],
        });

        const sim = await target.createSimulator({
          contract,
          ledger: mod.ledger,
          initialPrivateState: { secretKey: aliceSk },
          constructorArgs: [42n],
        });

        expect(sim.getLedger().value).toBe(42n);

        // Pure circuit derives deterministic 32-byte public key via persistentHash.
        const alicePk = mod.pureCircuits.public_key(aliceSk);
        expect(alicePk.length).toBe(32);
        expect(alicePk).not.toEqual(mod.pureCircuits.public_key(bobSk));

        // get() returns Maybe.some(42n).
        const got1 = await sim.call("get");
        expect(got1.result).toEqual({ is_some: true, value: 42n });

        // Calling set() while already set fails the Compact assert.
        await expect(sim.call("set", 99n)).rejects.toThrow(
          "set: attempted to overwrite recorded value",
        );

        // Bob cannot clear Alice's value.
        sim.setPrivateState({ secretKey: bobSk });
        await expect(sim.call("clear")).rejects.toThrow(
          "clear: attempted clear without proper authorization",
        );

        // Alice clears the value -> state becomes unset.
        sim.setPrivateState({ secretKey: aliceSk });
        await sim.call("clear");
        expect((await sim.call("get")).result).toEqual({ is_some: false, value: 0n });

        // Now Bob can set a new value (99n) and becomes the new authority.
        sim.setPrivateState({ secretKey: bobSk });
        await sim.call("set", 99n);
        expect(sim.getLedger().value).toBe(99n);
        expect((await sim.call("get")).result).toEqual({ is_some: true, value: 99n });
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  });

  test("proves circuits with arguments, return values, and witness results (examples/tiny.compact) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-tiny-proofs-"));
    try {
      for (const target of RUNTIME_TARGETS) {
        const outDir = join(tmpRoot, target.label);
        compileContract("examples/tiny.compact", outDir, target.bundleUrl);
        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: {
            private$secret_key: (ctx: {
              privateState: { secretKey: Uint8Array };
            }) => [{ secretKey: Uint8Array }, Uint8Array];
          }) => any;
          ledger: (state: any) => { readonly value: bigint };
          artifacts: ArtifactManifest;
        };
        const sim = await target.createSimulator({
          contract: new mod.Contract({
            private$secret_key: ({ privateState }) => [privateState, privateState.secretKey],
          }),
          ledger: mod.ledger,
          initialPrivateState: { secretKey: new Uint8Array(32).fill(0xaa) },
          constructorArgs: [42n],
        });
        const prover = target.makeProver(mod, outDir);

        // Return value (Maybe<Field>), no arguments.
        const got = await sim.call("get");
        expect(got.result).toEqual({ is_some: true, value: 42n });
        await expectProves(prover, got.preimageBytes, "get");

        // Witness result feeding an authorization check.
        await expectProves(prover, (await sim.call("clear")).preimageBytes, "clear");

        // Argument plus witness result.
        const set = await sim.call("set", 7n);
        expect(set.ledger.value).toBe(7n);
        await expectProves(prover, set.preimageBytes, "set");
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  }, 300_000);

  test("proves curve-point, foreign-field, opaque, and byte arguments/results plus curve-point witnesses (examples/proof_io.compact) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-proof-io-"));
    try {
      const p = ecMulGenerator(5n);
      for (const target of RUNTIME_TARGETS) {
        const outDir = join(tmpRoot, target.label);
        compileContract("examples/proof_io.compact", outDir, target.bundleUrl);
        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: ProofIoWitnesses) => any;
          ledger: (state: any) => {
            readonly total: bigint;
            readonly last_secp: Secp256k1Point;
            readonly last_ed_scalar: bigint;
          };
          artifacts: ArtifactManifest;
        };
        const sim = await target.createSimulator({
          contract: new mod.Contract(proofIoWitnesses),
          ledger: mod.ledger,
          initialPrivateState: {},
        });
        const prover = target.makeProver(mod, outDir);

        const doubled = await sim.call("double_point", p);
        expect(doubled.result).toEqual(ecAdd(p, p));
        await expectProves(prover, doubled.preimageBytes, "double_point");

        const shifted = await sim.call("add_secret_point", p);
        expect(shifted.result).toEqual(ecMulGenerator(12n));
        await expectProves(prover, shifted.preimageBytes, "add_secret_point");

        const sum = await sim.call("scaled_sum", 3n, 4n, "label");
        expect(sum.result).toBe(43n);
        await expectProves(prover, sum.preimageBytes, "scaled_sum");

        const hashed = await sim.call(
          "hash_bytes",
          new Uint8Array(32).fill(1),
          new Uint8Array(20).fill(2),
        );
        expect(hashed.result).toHaveLength(32);
        await expectProves(prover, hashed.preimageBytes, "hash_bytes");

        // Foreign-field arithmetic wraps modulo the emulated modulus.
        const secpP = CompactTypeSecp256k1Base.modulus;
        const product = await sim.call("mul_base", secpP - 1n, 3n);
        expect(product.result).toBe(secpP - 3n);
        await expectProves(prover, product.preimageBytes, "mul_base");

        for (const point of [SECP256K1_G, SECP_IDENTITY]) {
          const echoed = await sim.call("echo_secp", point);
          expect(echoed.result).toEqual(point);
          await expectProves(prover, echoed.preimageBytes, "echo_secp");
        }

        const p256 = await sim.call("echo_p256", P256_G);
        expect(p256.result).toEqual(P256_G);
        await expectProves(prover, p256.preimageBytes, "echo_p256");

        const edL = CompactTypeCurve25519Scalar.modulus;
        const edSum = await sim.call("add_ed_scalar", edL - 1n, 5n);
        expect(edSum.result).toBe(4n);
        await expectProves(prover, edSum.preimageBytes, "add_ed_scalar");

        // Default ledger cells hold the identity point and 0.
        expect(sim.getLedger().last_secp).toEqual(SECP_IDENTITY);
        expect(sim.getLedger().last_ed_scalar).toBe(0n);
        const defaults = await sim.call("read_foreign");
        expect(defaults.result).toEqual([SECP_IDENTITY, 0n]);
        await expectProves(prover, defaults.preimageBytes, "read_foreign");

        const stored = await sim.call("store_foreign", SECP256K1_G, edL - 1n);
        expect(stored.result).toEqual(SECP256K1_G);
        expect(stored.ledger.last_secp).toEqual(SECP256K1_G);
        expect(stored.ledger.last_ed_scalar).toBe(edL - 1n);
        await expectProves(prover, stored.preimageBytes, "store_foreign");

        const reread = await sim.call("read_foreign");
        expect(reread.result).toEqual([SECP256K1_G, edL - 1n]);
        await expectProves(prover, reread.preimageBytes, "read_foreign");
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  }, 600_000);

  test("simulates curve-point arithmetic and equality, Jubjub scalars, and bytes-to-field casts as the circuits compute them (examples/curve_ops.compact) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-curve-ops-"));
    const secp = CompactTypeSecp256k1Point;
    const p256 = CompactTypeSecp256r1Point;
    const ed = CompactTypeCurve25519Point;
    const jubjubOrder = CompactTypeJubjubScalar.modulus;
    try {
      // Independent vector: 2·G on secp256k1.
      expect(secp.add(secp.generator, secp.generator)).toEqual({
        x: 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5n,
        y: 0x1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52an,
        identity: false,
      });
      for (const target of RUNTIME_TARGETS) {
        const outDir = join(tmpRoot, target.label);
        compileContract("examples/curve_ops.compact", outDir, target.bundleUrl);
        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: Record<string, never>) => any;
          ledger: (state: any) => unknown;
          artifacts: ArtifactManifest;
        };
        const sim = await target.createSimulator({
          contract: new mod.Contract({}),
          ledger: mod.ledger,
          initialPrivateState: {},
        });
        const prover = target.makeProver(mod, outDir);
        // `check` re-runs the circuit in ZKIR on the recorded proof data and throws on any
        // value that differs from the simulator's.
        const checked = async (circuitId: string, ...args: unknown[]): Promise<unknown> => {
          const call = await sim.call(circuitId, ...args);
          await prover.check(call.preimageBytes, circuitId);
          return call.result;
        };

        const g7 = secp.mulGenerator(7n);
        expect(await checked("secp256k1_ops", 7n, secp.generator)).toEqual([
          secp.mulGenerator(14n),
          secp.mulGenerator(14n),
          g7.x,
          true,
        ]);
        expect(await checked("secp256k1_ops", 7n, secp.neg(secp.generator))).toEqual([
          { x: 0n, y: 0n, identity: true },
          secp.mulGenerator(14n),
          g7.x,
          false,
        ]);
        expect(await checked("secp256k1_ops", 7n, secp.mulGenerator(2n))).toEqual([
          secp.mulGenerator(21n),
          secp.mulGenerator(14n),
          g7.x,
          false,
        ]);

        expect(await checked("p256_ops", 5n, p256.generator)).toEqual([
          p256.mulGenerator(10n),
          false,
        ]);
        expect(await checked("p256_ops", 5n, p256.mulGenerator(5n))).toEqual([
          p256.mulGenerator(30n),
          true,
        ]);
        // A flagged identity with nonzero coordinates encodes, and so compares, as the identity.
        expect(await checked("p256_ops", 0n, { x: 1n, y: 2n, identity: true })).toEqual([
          { x: 0n, y: 0n, identity: true },
          true,
        ]);

        const g9 = ed.mulGenerator(9n);
        expect(await checked("ed25519_ops", 9n, ed.generator)).toEqual([
          ed.mulGenerator(18n),
          g9.x,
          g9.y,
          false,
        ]);
        expect(await checked("ed25519_ops", 9n, g9)).toEqual([
          ed.mulGenerator(90n),
          g9.x,
          g9.y,
          true,
        ]);
        expect(await checked("ed25519_ops", 0n, ed.generator)).toEqual([
          { x: 0n, y: 1n },
          0n,
          1n,
          false,
        ]);

        // Equal Jubjub points built separately are distinct JS objects.
        const three = ecMulGenerator(3n);
        expect(
          await checked("jubjub_eq", three, ecAdd(ecMulGenerator(1n), ecMulGenerator(2n))),
        ).toBe(true);
        expect(await checked("jubjub_eq", three, ecMulGenerator(4n))).toBe(false);

        // Jubjub scalars wrap at the Jubjub order, not the BLS12-381 modulus.
        expect(await checked("jubjub_scalar_mul", jubjubOrder - 1n, 2n)).toBe(jubjubOrder - 2n);
        expect(await checked("jubjub_scalar_mul", jubjubOrder + 5n, 3n)).toBe(15n);

        // 2^256 - 1 = 2·(2^255 - 19) + 37.
        expect(await checked("bytes_to_ed_base", new Uint8Array(32).fill(0xff))).toBe(37n);

        // Constructed Jubjub points must pass the circuit's exact-coordinate subgroup check.
        const six = ecMulGenerator(6n);
        expect(await checked("jubjub_from_coordinates", six.x, six.y)).toEqual(six);
        expect(await checked("jubjub_from_coordinates", 0n, 1n)).toEqual({ x: 0n, y: 1n });
        // Off the curve; the identity's y with a wrong x of the same parity (ZKIR's off-chain
        // decoding accepts it, the circuit does not); the order-2 point (0, -1).
        for (const [x, y] of [
          [1n, 1n],
          [2n, 1n],
          [0n, MAX_FIELD],
        ]) {
          await expect(sim.call("jubjub_from_coordinates", x, y)).rejects.toThrow(
            "is not a JubjubPoint",
          );
        }
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  }, 600_000);

  test("calls circuits with arguments and witnesses on a real Midnight v9 LocalNetwork (examples/proof_io.compact) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-proof-io-ledger-"));
    try {
      const p = ecMulGenerator(5n);
      for (const t of LEDGER_TARGETS) {
        const outDir = join(tmpRoot, t.label);
        compileContract("examples/proof_io.compact", outDir, t.bundleUrl);
        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: ProofIoWitnesses) => any;
          ledger: (state: any) => { readonly total: bigint; readonly calls: bigint };
          artifacts: ArtifactManifest;
        };
        const srs = t.createTestSrs(TEST_SRS_MAX_K);
        const network = t.createNetwork({ verifyProofs: srs });
        const deployed = await t.deploy(mod, {
          network,
          prover: t.makeProver(mod, outDir, srs),
          witnesses: proofIoWitnesses,
        });

        const sum = await deployed.call.scaled_sum(3n, 4n, "label");
        expect(sum.finalized?.status).toBe("succeed");
        expect(sum.result).toBe(43n);
        expect(sum.ledger.total).toBe(43n);

        const doubled = await deployed.call.double_point(p);
        expect(doubled.finalized?.status).toBe("succeed");
        expect(doubled.result).toEqual(ecAdd(p, p));
        expect(doubled.ledger.calls).toBe(2n);
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  }, 300_000);

  test("swaps between two token contracts through cross-contract calls in the simulator and proves the DEX call (examples/dex) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-dex-sim-"));
    try {
      for (const target of RUNTIME_TARGETS) {
        const tokenOut = join(tmpRoot, target.label, "token");
        const dexOut = join(tmpRoot, target.label, "dex");
        compileContract("examples/dex/fungible_token.compact", tokenOut, target.bundleUrl);
        compileContract("examples/dex/dex.compact", dexOut, target.bundleUrl);
        const token = (await import(
          pathToFileURL(join(tokenOut, "contract/index.js")).href
        )) as DexExampleModule<TokenLedger>;
        const dexModule = (await import(
          pathToFileURL(join(dexOut, "contract/index.js")).href
        )) as DexExampleModule<unknown>;

        const addressA = new Uint8Array(32).fill(0xa1);
        const addressB = new Uint8Array(32).fill(0xb2);
        const addressDex = new Uint8Array(32).fill(0xd3);
        const contracts = target.createSimulatedContracts();
        const makeToken = (contractAddress: Uint8Array) =>
          target.createSimulator({
            contract: new token.Contract({}),
            ledger: token.ledger,
            initialPrivateState: {},
            constructorArgs: [TRADER, SUPPLY],
            contractAddress,
            contracts,
          });
        const tokenA = await makeToken(addressA);
        const tokenB = await makeToken(addressB);
        const dex = await target.createSimulator({
          contract: new dexModule.Contract({}),
          ledger: dexModule.ledger,
          initialPrivateState: {},
          constructorArgs: [{ bytes: addressA }, { bytes: addressB }, FEE],
          contractAddress: addressDex,
          contracts,
        });

        await tokenB.call("transfer", TRADER, addressDex, SUPPLY);

        const forward = await dex.call(
          "swap",
          true,
          TRADER,
          A_FOR_B.amountIn,
          A_FOR_B.amountOut,
          A_FOR_B.fee,
        );
        expect(forward.result).toBe(A_FOR_B.amountIn + A_FOR_B.amountOut + A_FOR_B.fee);
        expect(forward.contractCalls.map((c) => [bytesToHex(c.address), c.circuitId])).toEqual([
          [bytesToHex(addressA), "transfer"],
          [bytesToHex(addressB), "multi_transfer"],
        ]);
        expectDexBalances(tokenA.getLedger(), tokenB.getLedger(), addressDex, 1);
        // The DEX proof binds both callee results and commitment rands from its private transcript.
        await expectProves(target.makeProver(dexModule, dexOut), forward.preimageBytes, "swap");

        const reverse = await dex.call(
          "swap",
          false,
          TRADER,
          B_FOR_A.amountIn,
          B_FOR_A.amountOut,
          B_FOR_A.fee,
        );
        expect(reverse.result).toBe(B_FOR_A.amountIn + B_FOR_A.amountOut + B_FOR_A.fee);
        expectDexBalances(tokenA.getLedger(), tokenB.getLedger(), addressDex, 2);
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  }, 600_000);

  test("swaps between two token contracts in one multi-call transaction on a real Midnight v9 LocalNetwork that verifies every proof (examples/dex) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-dex-ledger-"));
    try {
      for (const t of LEDGER_TARGETS) {
        const tokenOut = join(tmpRoot, t.label, "token");
        const dexOut = join(tmpRoot, t.label, "dex");
        compileContract("examples/dex/fungible_token.compact", tokenOut, t.bundleUrl);
        compileContract("examples/dex/dex.compact", dexOut, t.bundleUrl);
        const token = (await import(
          pathToFileURL(join(tokenOut, "contract/index.js")).href
        )) as DexExampleModule<TokenLedger>;
        const dexModule = (await import(
          pathToFileURL(join(dexOut, "contract/index.js")).href
        )) as DexExampleModule<unknown>;

        const srs = t.createTestSrs(TEST_SRS_MAX_K);

        const network = t.createNetwork({ verifyProofs: srs });
        const deployToken = () =>
          t.deploy(token, {
            network,
            prover: t.makeProver(token, tokenOut, srs),
            args: [TRADER, SUPPLY],
          });
        const tokenA = await deployToken();
        const tokenB = await deployToken();
        const dex = await t.deploy(dexModule, {
          network,
          prover: t.makeProver(dexModule, dexOut, srs),
          args: [{ bytes: tokenA.addressBytes }, { bytes: tokenB.addressBytes }, FEE],
        });

        const seeded = await tokenB.call.transfer(TRADER, dex.addressBytes, SUPPLY);
        expect(seeded.finalized?.status).toBe("succeed");

        const forward = await dex.call.swap(
          true,
          TRADER,
          A_FOR_B.amountIn,
          A_FOR_B.amountOut,
          A_FOR_B.fee,
        );
        expect(forward.finalized?.status).toBe("succeed");
        expect(forward.result).toBe(A_FOR_B.amountIn + A_FOR_B.amountOut + A_FOR_B.fee);
        expectDexBalances(await tokenA.ledger(), await tokenB.ledger(), dex.addressBytes, 1);

        const reverse = await dex.call.swap(
          false,
          TRADER,
          B_FOR_A.amountIn,
          B_FOR_A.amountOut,
          B_FOR_A.fee,
        );
        expect(reverse.finalized?.status).toBe("succeed");
        expectDexBalances(await tokenA.ledger(), await tokenB.ledger(), dex.addressBytes, 2);

        // The ledger really checks proofs: a contract keyed and proven under a different setup
        // deploys (no proof needed) but its call is rejected, leaving its state untouched.
        const unshared = await t.deploy(token, {
          network,
          prover: t.makeUnsharedProver(token, tokenOut),
          args: [TRADER, SUPPLY],
        });
        await expect(unshared.call.transfer(TRADER, FEE, 1n)).rejects.toThrow(/InvalidProof/);
        expect(balanceOf(await unshared.ledger(), TRADER)).toBe(SUPPLY);
        expect(balanceOf(await unshared.ledger(), FEE)).toBe(0n);
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  }, 600_000);

  test("compiles and executes examples/adt_showcase.compact (nested Maps, Counters, Lists, Sets, resetToDefault) on both Node and WASM", async () => {
    const tmpRoot = mkdtempSync(join(tmpdir(), "midnight-sdk-adt-"));
    try {
      for (const target of RUNTIME_TARGETS) {
        const outDir = join(tmpRoot, target.label);
        compileContract("examples/adt_showcase.compact", outDir, target.bundleUrl);

        const mod = (await import(pathToFileURL(join(outDir, "contract/index.js")).href)) as {
          Contract: new (witnesses: Record<string, never>) => any;
          ledger: (state: any) => {
            readonly balances: {
              isEmpty(): boolean;
              size(): bigint;
              member(k: bigint): boolean;
              lookup(k: bigint): bigint;
            };
            readonly nested: {
              isEmpty(): boolean;
              size(): bigint;
              member(k: boolean): boolean;
              lookup(k: boolean): {
                isEmpty(): boolean;
                size(): bigint;
                member(k: bigint): boolean;
                lookup(k: bigint): bigint;
              };
            };
            readonly queue: {
              isEmpty(): boolean;
              length(): bigint;
              head(): { is_some: boolean; value: bigint };
            };
            readonly queues_by_key: {
              isEmpty(): boolean;
              size(): bigint;
              member(k: bigint): boolean;
              lookup(k: bigint): {
                isEmpty(): boolean;
                length(): bigint;
                head(): { is_some: boolean; value: bigint };
              };
            };
            readonly members: {
              isEmpty(): boolean;
              size(): bigint;
              member(e: bigint): boolean;
            };
          };
          pureCircuits: {
            check_bounds(a: bigint, b: bigint, limit: bigint): boolean;
          };
        };

        expect(mod.pureCircuits.check_bounds(3n, 5n, 20n)).toBe(true);
        expect(mod.pureCircuits.check_bounds(3n, 5n, 10n)).toBe(false);

        const sim = await target.createSimulator({
          contract: new mod.Contract({}),
          ledger: mod.ledger,
          initialPrivateState: {},
        });

        // Nested Map<Boolean, Map<Field, Counter>> with increment(2 * 3) = 6n
        await sim.call("init_nested");
        const l1 = sim.getLedger();
        expect(l1.nested.size()).toBe(2n);
        expect(l1.nested.lookup(true).lookup(1n)).toBe(0n);
        expect(l1.nested.lookup(false).lookup(2n)).toBe(6n);

        // Vector<3, Field> -> List<Field> pushFront
        const batch = await sim.call("enqueue_batch", [10n, 20n, 30n]);
        expect(batch.result).toBe(3n);
        expect(batch.ledger.queue.length()).toBe(3n);
        expect(batch.ledger.queue.head()).toEqual({
          is_some: true,
          value: 30n,
        });

        // Range loop seeding Map<Field, Counter> and Set<Field>
        await sim.call("seed_range");
        const l2 = sim.getLedger();
        expect(l2.balances.size()).toBe(4n);
        expect(l2.balances.lookup(3n)).toBe(0n);
        expect(l2.members.size()).toBe(4n);
        expect(l2.members.member(2n)).toBe(true);
        expect(l2.members.member(99n)).toBe(false);

        // Map<Field, List<Field>> via insertDefault + pushFront + popFront on global queue
        const managed = await sim.call("manage_queue", 7n, 777n);
        expect(managed.result).toEqual({ is_some: true, value: 777n });
        expect(managed.ledger.queues_by_key.member(7n)).toBe(true);
        expect(managed.ledger.queues_by_key.lookup(7n).head()).toEqual({
          is_some: true,
          value: 777n,
        });
        expect(managed.ledger.queue.length()).toBe(2n);

        // resetToDefault clears every ADT back to empty
        await sim.call("reset_all");
        const l3 = sim.getLedger();
        expect(l3.balances.isEmpty()).toBe(true);
        expect(l3.nested.isEmpty()).toBe(true);
        expect(l3.queue.isEmpty()).toBe(true);
        expect(l3.queues_by_key.isEmpty()).toBe(true);
        expect(l3.members.isEmpty()).toBe(true);
      }
    } finally {
      rmSync(tmpRoot, { recursive: true, force: true });
    }
  });
});
