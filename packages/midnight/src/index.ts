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
 * `@rvcas/midnight` — Generic Midnight protocol SDK (zero Compact coupling).
 *
 * For Compact smart contract execution & generated contract bindings, import from
 * `@rvcas/midnight/compact`. For Node.js native proving and filesystem adapters,
 * import from `@rvcas/midnight/node`. For browser WASM proving, import from
 * `@rvcas/midnight/wasm`.
 */

export {
  getDefaultEngine,
  setDefaultEngine,
  type BuildCallsTxInput,
  type BuildPreimageInput,
  type BuiltDeployTx,
  type CompiledKeys,
  type ContractCallTxInput,
  type DeployOperation,
  type EcPoint,
  type GasSummary,
  type LocalApplyResult,
  type LocalLedgerEngine,
  type MidnightEngine,
  type ProveResult,
  type ProvenTx,
  type VmQueryResult,
} from "./engine.js";

export {
  bytesToHex,
  createFetchZkConfigProvider,
  createIndexerPublicDataProvider,
  createManifestZkConfigProvider,
  createMemoryPrivateStateProvider,
  createMemoryZkConfigProvider,
  createNodeRpcProvider,
  hexToBytes,
  type ArtifactManifest,
  type CircuitArtifactUrls,
  type FinalizedTxData,
  type IndexerProviderConfig,
  type KeyRegistration,
  type MidnightProvider,
  type MidnightProviders,
  type NetworkId,
  type NetworkProvider,
  type NodeRpcProviderConfig,
  type ParamsFetcher,
  type ParamsSource,
  type PrivateStateProvider,
  type ProofProvider,
  type ProverHandle,
  type ProverOptions,
  type ProverSource,
  type ProvingKeyMaterial,
  type PublicDataProvider,
  type WalletProvider,
  type ZKConfigProvider,
} from "./providers.js";

export {
  createContractDirectory,
  type BoundCircuits,
  type CallTxResult,
  type ConnectContractOptions,
  type ContractDirectory,
  type ContractEntry,
  type ContractModule,
  type DeployContractOptions,
  type DeployedContract,
} from "./client.js";
