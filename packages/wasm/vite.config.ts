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

import { existsSync } from "node:fs";
import { defineConfig } from "vite-plus";

// On macOS, Apple's /usr/bin/clang omits the wasm32 target required to compile blst;
// prefer Homebrew LLVM when present and fall back to system clang (e.g. on Linux CI).
const llvmBin = "/opt/homebrew/opt/llvm/bin";
const envPrefix =
  process.platform === "darwin" && existsSync(`${llvmBin}/clang`)
    ? `CC_wasm32_unknown_unknown=${llvmBin}/clang AR_wasm32_unknown_unknown=${llvmBin}/llvm-ar `
    : "";

export default defineConfig({
  run: {
    tasks: {
      build: {
        command: [
          `${envPrefix}cargo build -p midnight-wasm --target wasm32-unknown-unknown --profile wasm`,
          "wasm-bindgen --target web --out-dir packages/wasm target/wasm32-unknown-unknown/wasm/midnight_wasm.wasm",
        ],
        cwd: "../..",
        cache: false,
      },
    },
  },
});
