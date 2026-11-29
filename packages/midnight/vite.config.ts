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

import { defineConfig } from "vite-plus";

export default defineConfig({
  pack: {
    entry: [
      "src/index.ts",
      "src/index-node.ts",
      "src/index-wasm.ts",
      "src/compact.ts",
      "src/compact-node.ts",
      "src/compact-wasm.ts",
      "src/node.ts",
      "src/wasm.ts",
      "src/testing.ts",
      "src/testing-node.ts",
      "src/testing-wasm.ts",
      "src/vite.ts",
    ],
    format: ["esm"],
    dts: true,
    sourcemap: true,
    clean: true,
  },
  run: {
    tasks: {
      build: {
        command: "vp pack",
        dependsOn: [{ task: "build", from: "dependencies" }],
      },
    },
  },
});
