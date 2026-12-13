# Compact / Midnight CLI UX Specification

A concrete reference of CLI commands and terminal outputs for the native Rust Compact toolchain + Midnight SDK runtime.

**Design goals:**
- **Zero Docker, zero JS boilerplate:** In-process Halo2 proving (`NativeProver`), native Impact VM + MIR interpreter (`midnight-runtime`), and an embedded `LocalLedger` sandbox out of the box.
- **Cargo-style status on `stderr`, clean data on `stdout`:** Right-aligned 12-char progress verbs (`Compiling`, `Rehearsing`, `Proving`, `Deploying`, `Calling`, `Verified`, `Finished`) stay off `stdout` so piping and `--json` always work cleanly.
- **Readable errors via `miette`:** Assertion failures, missing witnesses, constraint violations, and ledger rejections show actionable context instead of raw hex or stack traces.
- **Capsule-ready by default:** Local state and derived secrets are scoped by `(account, contract_address)` rather than global files.

---

## Command Map

| Group | Command | Status | Purpose |
|---|---|---|---|
| **Compiler** | `compact build` (`compile`, `c`) | Implemented | Compile `.compact` → `zkir/`, `keys/`, `contract/` (`contract.ir.json` + JS/TS), `compiler/` |
| | `compact check` | Implemented | Parse, type-check, and run Witness Protection Pass without emitting files |
| | `compact format` (`fmt`) | Implemented | Wadler-Lindig formatter |
| | `compact fix` (`fixup`) | Implemented | Language migrator + formatter |
| **Inspect & Pure** | `compact inspect` | Proposed | Show circuits, `k` sizes, ledger schema, witnesses, and artifact hashes |
| | `compact pure` | Proposed | Run a `pure circuit` locally with zero state/network |
| **Rehearse & Prove** | `compact run` | Proposed | Off-chain MIR rehearsal, ZKIR witness check, event logs, `--block-time`, and optional local Halo2 proof |
| **Local Sandbox** | `compact local` | Proposed | Persistent zero-Docker `LocalLedger` (`init`, `status`, `time`, `reset`) |
| **On-Chain Lifecycle** | `compact deploy` | Proposed | Run constructor, build sealed deploy tx, submit, wait for finality, save alias |
| | `compact call` | Proposed | Fetch state, rehearse (incl. cross-contract), prove in-process, balance & submit |
| | `compact state` | Proposed | Fetch and type-decode on-chain ledger state (`Counter`, `Map`, `Set`, `MerkleTree`, ...) |
| | `compact tx` | Proposed | Query transaction status, block height, and apply stage |
| **Accounts & Capsules** | `compact account` | Proposed | Manage logical profiles/accounts (`new`, `list`, `use`, `balance`) |
| | `compact capsule` | Proposed | Inspect `(account, contract)` local state, transcripts, and derived secrets |
| **Networks** | `compact network` | Proposed | Manage target networks (`local`, `preview`, `preprod`, `mainnet`) |

### Global Flags (Available on All Runtime Commands)
- `--network <name>` (`-n`) — `local` (default for dev), `preview`, `preprod`, `mainnet`, or custom from `compact.toml`
- `--account <name>` — Logical account/profile (defaults to active account)
- `--json` — Emit machine-readable JSON to `stdout` (suppresses decorative tables)
- `-q`, `--quiet` — Suppress Cargo-style progress lines on `stderr`

---

## 1. Compiler Commands (Existing)

### `compact build`
```text
$ compact build examples/counter.compact out/counter
   Compiling examples/counter.compact (1 proof circuit)
      Keygen increment (k=10)
    Emitting out/counter/contract/contract.ir.json
    Emitting out/counter/contract/index.js
    Finished `examples/counter.compact` -> `out/counter` in 1.42s
```

### `compact check`
```text
$ compact check examples/counter.compact
    Checking examples/counter.compact
    Finished `examples/counter.compact` in 0.01s
```

---

## 2. Inspection & Pure Execution (Zero Network)

### `compact inspect <contract>`
Accepts either a build directory (`out/counter`), a `contract.ir.json` file, or a `.compact` source file (compiles in-memory).

```text
$ compact inspect out/counter
Contract: out/counter (IR v1)

Ledger Storage:
  [0] round : Counter  (exported)

Constructor:
  (none — initializes default ADT state)

Circuits:
  increment() -> []                  [proof, k=10, pk=412 KiB, vk=1.8 KiB]

Witnesses:
  (none)
```

With a richer contract (witnesses, constructor, pure circuits, ADTs):

```text
$ compact inspect out/vault
Contract: out/vault (IR v1)

Ledger Storage:
  [0] owner_hash : Cell<Bytes<32>>        (exported)
  [1] unlocks    : Counter                (exported)
  [2] members    : Set<Uint<64>>          (exported)
  [3] tree       : MerkleTree<4, Bytes<32>> (exported)

Constructor:
  constructor(expected_hash: Bytes<32>)

Circuits:
  unlock() -> Uint<64>               [proof, k=12, pk=1.9 MiB, vk=2.1 KiB]
  add_fields(a: Field, b: Field) -> Field  [pure]

Witnesses:
  secret_key() -> Bytes<32>
```

### `compact pure <contract> <circuit> [args...]`
```text
$ compact pure out/vault add_fields 19 23
Field(42)
```

```text
$ compact pure out/vault add_fields 19 23 --json
{"circuit":"add_fields","output":{"type":"Field","value":"42"}}
```

---

## 3. Off-Chain Rehearsal & Local Proving (Zero Network)

### `compact run <contract> <circuit> [args...]`
Rehearses a circuit locally in pure Rust using `midnight-runtime`, without touching a chain. Great for rapid contract iteration, witness testing, gas profiling, and checking ZKIR satisfaction.

```text
$ compact run out/counter increment
  Rehearsing counter::increment()
      Result ()
         Gas read=0.04ms  compute=0.11ms  write=8B  del=0B

Ledger Diff:
  round: 0 -> 1
```

With `--witness`, `--block-time`, `--check`, `--prove`, and `--trace`:

```text
$ compact run out/vault unlock \
    --ctor-args 0x425ed4e4a36b30ea21b90e21c712c649e8214c29b7eaf68089d1039c6e55384c \
    --witness secret_key=0x4242424242424242424242424242424242424242424242424242424242424242 \
    --block-time 1765592640 \
    --check --prove --trace

  Rehearsing vault::unlock() (block_time=1765592640)
    Witness  secret_key() -> Bytes<32>(0x4242...4242)
   Impact VM 9 ops (1 read, 1 write)
    Checking ZKIR preimage against zkir/unlock.bzkir (k=12) ... ok (0 skipped PIs)
     Proving vault::unlock (Halo2, 8 threads) ... 0.38s (proof=4.2 KiB)
    Verified Halo2 proof against keys/unlock.verifier

      Result 1
         Gas read=0.12ms  compute=0.29ms  write=8B  del=0B

Events (1):
  [0] Unlocked { by: 0x425e...384c, count: 1 }

Ledger Diff:
  unlocks: 0 -> 1
```

When an assertion fails during rehearsal:

```text
$ compact run out/vault unlock \
    --ctor-args 0x425ed4e4a36b30ea21b90e21c712c649e8214c29b7eaf68089d1039c6e55384c \
    --witness secret_key=0x0000000000000000000000000000000000000000000000000000000000000000

Error: midnight_runtime::assertion_failed

  × contract assertion failed: invalid secret key
  │
  ├─ circuit:   vault::unlock
  ├─ witnesses: secret_key() -> 0x0000...0000
  └─ hint:      no transaction was proved or submitted
```

When a required witness is omitted:

```text
$ compact run out/vault unlock --ctor-args 0x425e...384c

Error: midnight_runtime::missing_witness

  × missing witness implementation `secret_key`
  │
  ├─ signature: witness secret_key(): Bytes<32>
  └─ help:      pass `--witness secret_key=<value>` or `--witness-file witnesses.json`
```

---

## 4. Local Sandbox (`compact local` — Zero Docker)

Backed by a persisted `LocalLedger` (`LedgerState<InMemoryDB>` serialized to `.compact-local/ledger.bin`) + local contract registry (`address -> build dir`), so deploy/call/state/cross-contract workflows run locally in milliseconds.

### `compact local init`
```text
$ compact local init --verify-proofs test-srs
    Creating .compact-local/ (network=undeployed, proofs=test-srs k<=14)
    Finished local ledger initialized at block #0 (time=2026-12-12T02:24:00Z)
```

### `compact local status`
```text
$ compact local status
Local Ledger: .compact-local/ledger.bin
Network ID:   undeployed
Block Height: 4
Block Time:   2026-12-12T02:24:18Z
Proof Mode:   test-srs (max k=14)
Balancing:    disabled

Deployed Contracts (2):
  counter   0x7a3f...91c2   out/counter   (1 circuit)
  vault     0x19e0...44b8   out/vault     (1 circuit)
```

### `compact local time` / `compact local reset`
```text
$ compact local time +3600
    Advanced local block time by +3600s -> 2026-12-12T03:24:18Z
```

```text
$ compact local reset
     Cleared .compact-local/ (reset to block #0)
```

---

## 5. On-Chain Lifecycle (`deploy`, `call`, `state`, `tx`)

The exact same commands work against `--network local` (default if `.compact-local/` exists) and live networks (`--network preview|preprod|mainnet`).

### `compact deploy <contract> [ctor-args...]`
```text
$ compact deploy out/counter --alias counter
 Constructor default ADT state (1 field: round)
    Building deploy transaction (network=undeployed, 1 verifier key)
  Submitting 0x9f2a81c4...e71b -> local
   Finalized block #1 (status=succeed)

Contract deployed:
  Alias:   counter
  Address: 0x7a3f0c8819e4b2d0a1f73c5690e21b4488c17d9a3e55f002b1448e91c2a03f12
  Tx Hash: 0x9f2a81c47b10d3e8f612a9c4005e721a8c3b9f1144d2e087a1c3f90b221de71b
```

With constructor arguments and `--json`:

```text
$ compact deploy out/vault 0x425ed4...384c --alias vault --json
{
  "alias": "vault",
  "network": "undeployed",
  "address": "19e04a7b2c881f90d4a26e3c10b97f54c2e18a0093b47d66f102c88e44b8910a",
  "tx_hash": "3c81f02a99b4e17d55a0c3882b1f490e77a1c6d23390b8e41a2f66d09c4412ef",
  "block_height": 2,
  "status": "succeed"
}
```

### `compact call <address-or-alias> <circuit> [args...]`
```text
$ compact call counter increment
    Fetching state for counter (0x7a3f...3f12)
  Rehearsing counter::increment()
     Proving counter::increment (Halo2, k=10) ... 0.14s
  Submitting 0x5d11a0fe...802c -> local
   Finalized block #2 (status=succeed, proof=verified)

Result: ()
Tx Hash: 0x5d11a0fe982b1c44d3e710a9f221b800c74a1e92b5530d18a91c64e20b77802c
Gas:     read=0.04ms  compute=0.11ms  write=8B  del=0B

Ledger Diff (counter):
  round: 0 -> 1
```

Cross-contract call (automatically resolves registered callees and proves every call in the tree):

```text
$ compact call router forward 5
    Fetching state for router (0x4b12...a901)
  Rehearsing router::forward(5)
    Callee   callee::bump(5) at 0x8e01...c330 -> 5
     Proving 2 circuits in parallel: router::forward (k=11), callee::bump (k=11) ... 0.29s
  Submitting 0xab44c910...31fa -> local
   Finalized block #3 (status=succeed, 2 proofs verified)

Result: 5
Tx Hash: 0xab44c910f12e88c340b712a5990c18e2f63d7a1044b980e1c23a77f5109931fa

Ledger Diff:
  router (0x4b12...a901):
    last_result: 0 -> 5
  callee (0x8e01...c330):
    hits:        0 -> 5
    last_caller: 0x0000...0000 -> 0x4b12...a901
```

Dry-run mode (`--dry-run`) runs fetch + rehearsal + ZKIR check without proving or submitting:

```text
$ compact call counter increment --dry-run
    Fetching state for counter (0x7a3f...3f12)
  Rehearsing counter::increment()
    Checking ZKIR preimage ... ok
    Dry-run complete (no transaction submitted)

Result: ()
Ledger Diff (predicted):
  round: 1 -> 2
```

### `compact state <address-or-alias> [field] [key]`
Decodes raw on-chain `StateValue` bytes using `contract.ir.json` — covering `Counter`, `Cell`, `Set`, `Map` (including nested maps/lists/counters), `List`, `MerkleTree`, `HistoricMerkleTree`, and `Opaque<T>` without any JS runtime.

```text
$ compact state vault
Contract: vault (0x19e0...910a) on undeployed @ block #3

  owner_hash  Bytes<32>                        0x425ed4e4a36b30ea21b90e21c712c649e8214c29b7eaf68089d1039c6e55384c
  topic       Opaque<"string">                 "Treasury Proposal #1"
  unlocks     Counter                          1
  members     Set<Uint<64>>                    {1, 2} (len=2)
  balances    Map<Uint<64>, Uint<64>>          {1 => 500, 2 => 750} (len=2)
  recent      List<Uint<64>>                   [500, 750] (len=2)
  tree        HistoricMerkleTree<4, Bytes<32>> count=2  root=Field(3736060304652501143488775643274086543492542321156851155273152254985075726048)
```

Field-level lookup (script-friendly):

```text
$ compact state vault balances 2
750
```

```text
$ compact state vault members --has 2
true
```

### `compact tx <tx-hash>`
```text
$ compact tx 0x5d11a0fe...802c
Tx Hash:      0x5d11a0fe982b1c44d3e710a9f221b800c74a1e92b5530d18a91c64e20b77802c
Network:      undeployed
Status:       succeed (SucceedEntirely)
Block Height: 2
Block Hash:   0x0000000000000000000000000000000000000000000000000000000000000002
```

---

## 6. Accounts, Secrets & Capsules (Capsule-Ready)

Aligns local CLI state with **MIP-0015** (wallet-derived secrets) and **MIP-0025** (`(account, contract_address)` isolation + encrypted transcript log).

### `compact account`
```text
$ compact account new dev
     Created account #1 `dev` (encrypted keystore: ~/.compact/accounts/1.enc)
   Coin Pub: 0x3b8a10f4...c921
   Enc  Pub: 0x91d2e7a0...440f
      Active account set to `dev`
```

```text
$ compact account list
  * #1  dev     coin=0x3b8a...c921  (active)
    #2  staging coin=0x77c1...0e4a
```

### `compact capsule`
```text
$ compact capsule list
Account: #1 (dev)

  Contract   Address         Status       Transcripts  Pending
  counter    0x7a3f...3f12   initialized  2 settled    0 in-flight
  vault      0x19e0...910a   initialized  1 settled    0 in-flight
```

```text
$ compact capsule secret vault --domain "vault:auth:v1"
Derived secret for account=#1 (dev), contract=0x19e0...910a:
  domain:  vault:auth:v1
  hash:    0x88ab120f...772e (pass --reveal to print raw secret bytes)
```

---

## 7. Networks & Project Config (`compact.toml`)

```text
$ compact network list
  * local     undeployed  .compact-local/ledger.bin   (active)
    preview   preview     https://indexer.preview.midnight.network/api/v1/graphql
    preprod   preprod     https://indexer.preprod.midnight.network/api/v1/graphql
    mainnet   mainnet     https://indexer.midnight.network/api/v1/graphql
```

Optional `compact.toml` in a project root eliminates repeating flags:

```toml
[project]
network = "local"
account = "dev"

[contracts.counter]
source = "examples/counter.compact"
out = "out/counter"

[networks.preview]
network_id = "preview"
indexer_http = "https://indexer.preview.midnight.network/api/v1/graphql"
indexer_ws = "wss://indexer.preview.midnight.network/api/v1/graphql/ws"
node_rpc = "https://rpc.preview.midnight.network"
```

---

## 8. End-to-End Developer Flow (4 Commands, Zero Docker)

```text
$ compact build examples/counter.compact out/counter --skip-zk
   Compiling examples/counter.compact (1 proof circuit)
    Emitting out/counter/contract/contract.ir.json
    Emitting out/counter/contract/index.js
    Finished `examples/counter.compact` -> `out/counter` in 0.04s

$ compact local init --verify-proofs test-srs
    Creating .compact-local/ (network=undeployed, proofs=test-srs k<=14)
    Finished local ledger initialized at block #0

$ compact deploy out/counter --alias counter
 Constructor default ADT state (1 field: round)
      Keygen increment (k=10, test-srs) ... 0.08s
    Building deploy transaction (network=undeployed, 1 verifier key)
  Submitting 0x9f2a81c4...e71b -> local
   Finalized block #1 (status=succeed)
  Address: 0x7a3f...3f12

$ compact call counter increment
    Fetching state for counter (0x7a3f...3f12)
  Rehearsing counter::increment()
     Proving counter::increment (Halo2, k=10) ... 0.14s
  Submitting 0x5d11a0fe...802c -> local
   Finalized block #2 (status=succeed, proof=verified)
  Result: ()
  round: 0 -> 1
```

---

## UX Decisions

- **Single binary (`compact`):** Keep compiler, rehearsal, local sandbox, and network/capsule lifecycle under one `compact` binary (Cargo-style).
- **Missing witnesses fail fast:** Never prompt interactively on TTY; immediately emit a `miette` diagnostic showing the witness signature and `--witness` / `--witness-file` hint.

### Open Questions to Dial In

1. **Argument encoding on the CLI:**
   - Positional shorthand for primitives (`19`, `true`, `0xabcd...`, `"[1, 2]"`) + JSON/TOML for structs (`'{"amount": 500, "to": "0x..."}'` or `--args-file`)?
