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
 * `@rvcas/midnight/vite` — Vite plugin for Compact smart contracts & fullstack Midnight apps.
 *
 * 1. Configures Vite SSR and dependency pre-bundling so `@rvcas/midnight-native` stays external
 *    in Node server environments while `@rvcas/midnight-wasm` serves `.wasm` assets cleanly in
 *    client environments.
 * 2. Watches `.compact` source files and invokes the `compact` CLI (`compact build`) automatically.
 */

import { execFile } from "node:child_process";
import { promisify } from "node:util";

const execFileAsync = promisify(execFile);

/** Options for the `compact()` Vite plugin. */
export interface CompactVitePluginOptions {
  /** Path to the `compact` CLI binary (defaults to `"compact"` on `PATH`). */
  readonly binary?: string;
  /** Entry `.compact` source files to compile (optional if using the plugin only for SSR/WASM config). */
  readonly contracts?: ReadonlyArray<{
    readonly source: string;
    readonly outDir: string;
    readonly skipZk?: boolean;
    /** Runtime import specifier (defaults to `"@rvcas/midnight/compact"`). */
    readonly runtime?: string;
  }>;
}

/** Minimal Vite plugin shape (avoids hard runtime dependency on `vite`). */
export interface CompactVitePlugin {
  readonly name: string;
  config(): {
    readonly ssr: { readonly external: string[] };
    readonly optimizeDeps: { readonly exclude: string[] };
  };
  buildStart(): Promise<void>;
  handleHotUpdate?(ctx: { file: string }): Promise<void>;
}

/** Create a Vite plugin for fullstack Midnight apps and `.compact` contract compilation. */
export function compact(options: CompactVitePluginOptions = {}): CompactVitePlugin {
  const bin = options.binary ?? "compact";
  const contracts = options.contracts ?? [];

  async function compileOne(
    entry: NonNullable<CompactVitePluginOptions["contracts"]>[number],
  ): Promise<void> {
    const args = ["build", entry.source, entry.outDir];
    if (entry.runtime) args.push("--runtime", entry.runtime);
    if (entry.skipZk) args.push("--skip-zk");
    await execFileAsync(bin, args);
  }

  return {
    name: "@rvcas/midnight/vite",
    config() {
      return {
        ssr: {
          external: ["@rvcas/midnight-native"],
        },
        optimizeDeps: {
          exclude: ["@rvcas/midnight", "@rvcas/midnight-native", "@rvcas/midnight-wasm"],
        },
      };
    },
    async buildStart(): Promise<void> {
      await Promise.all(contracts.map(compileOne));
    },
    async handleHotUpdate(ctx: { file: string }): Promise<void> {
      if (!ctx.file.endsWith(".compact") || contracts.length === 0) return;
      const matching = contracts.filter((c) => ctx.file.endsWith(c.source));
      await Promise.all((matching.length > 0 ? matching : contracts).map(compileOne));
    },
  };
}
