# Compact CLI Reference

Reference of every working `compact` CLI command, flag, environment variable, and terminal output as of this PR.

- **Status output:** Cargo-style right-aligned progress lines (`Compiling`, `Checking`, `Fetching`, `Keygen`, `Rehearsing`, `Checked`, `Proving`, `Verified`, `Finished`) print to `stderr`.
- **Command results:** Human-readable output (or `--json`) prints cleanly to `stdout`.
- **Diagnostics:** Compiler errors, missing witnesses, and assertion failures render via `miette`.

---

## Command Summary

| Command                                       | Aliases        | Purpose                                                                                                             |
| --------------------------------------------- | -------------- | ------------------------------------------------------------------------------------------------------------------- |
| `compact build <SOURCE> <TARGET>`             | `compile`, `c` | Compile a `.compact` contract to ZKIR, keys, `contract.ir.json`, JS/TS bindings, and manifests                      |
| `compact check <SOURCE>`                      | —              | Parse, type-check, and validate a contract without writing output files                                             |
| `compact format <SOURCE> [TARGET]`            | `fmt`          | Format a `.compact` file (writes to `stdout` when `TARGET` is omitted)                                              |
| `compact fix <SOURCE> [TARGET]`               | `fixup`        | Apply language migrations and format a `.compact` file                                                              |
| `compact inspect <CONTRACT>`                  | —              | Inspect ledger schema, constructor, circuits (`k` / key sizes), and witnesses                                       |
| `compact pure <CONTRACT> <CIRCUIT> [ARGS...]` | —              | Execute an exported `pure circuit` locally via `midnight-runtime`                                                   |
| `compact run <CONTRACT> <CIRCUIT> [ARGS...]`  | —              | Rehearse an exported circuit via `midnight-runtime`, with optional state persistence, ZKIR check, and Halo2 proving |

Global options: `-h` / `--help`, `-V` / `--version`.

```text
$ compact --help
The Compact smart contract compiler toolchain

Usage: compact <COMMAND>

Commands:
  build    Compile a Compact contract [aliases: compile, c]
  check    Parse and type-check a Compact contract without generating outputs
  format   Format a Compact source file [alias: fmt]
  fix      Apply language migrations and format a Compact source file [alias: fixup]
  inspect  Inspect a compiled contract (`out/`, `contract.ir.json`, or `.compact`)
  pure     Execute an exported `pure circuit` locally via `midnight-runtime`
  run      Rehearse (and optionally check/prove) an exported circuit via `midnight-runtime`
  help     Print this message or the help of the given subcommand(s)

Options:
  -h, --help     Print help
  -V, --version  Print version
```

---

## 1. `compact build` (`compile`, `c`)

Compiles a Compact contract into ZKIR circuits, Halo2 proving/verifier keys, the language-agnostic `contract.ir.json` bundle, JS/TS bindings, and compiler manifests.

### Usage & Options

```text
compact build [OPTIONS] <SOURCE> <TARGET>
```

| Flag                        | Default                   | Description                                                                           |
| --------------------------- | ------------------------- | ------------------------------------------------------------------------------------- |
| `--skip-zk`                 | `false`                   | Skip Halo2 proving and verifier key generation                                        |
| `-j`, `--jobs <N>`          | auto                      | Max circuits to keygen concurrently (falls back to `COMPACT_JOBS`; must be `>= 1`)    |
| `--runtime <SPEC>`          | `@rvcas/midnight/compact` | Runtime module specifier imported by generated JS/TS                                  |
| `-O`, `--opt-level <LEVEL>` | `default`                 | Optimization level: `none` (`0`), `default` (`1`), `O2` (`o2`, `2`), `O3` (`o3`, `3`) |
| `--ledger-opt`              | `false`                   | Enable Tier C cross-statement ledger optimizations                                    |

### Output

```text
$ compact build examples/counter.compact out/counter --skip-zk
   Compiling examples/counter.compact
    Checking examples/counter.compact
    Finished `examples/counter.compact` -> `out/counter` in 0.04s
```

Without `--skip-zk`, `compact build` prefetches KZG SRS parameters once and runs bounded-parallel keygen:

```text
$ compact build examples/counter.compact out/counter
   Compiling examples/counter.compact
    Checking examples/counter.compact
    Fetching KZG parameters for k={6}
      Keygen increment (k=6, 48 rows) [1/1]
    Finished `examples/counter.compact` -> `out/counter` in 1.42s
```

### Emitted Directory Layout

```text
out/counter/
├── compiler/
│   ├── contract-info.json       # Contract ABI / metadata
│   └── contract-manifest.json   # SHA-256 inventory of emitted artifacts
├── contract/
│   ├── contract.ir.json         # Versioned off-chain IR bundle (compact-ir v1)
│   ├── index.d.ts               # TypeScript declarations
│   ├── index.js                 # Generated ESM contract bindings
│   └── index.js.map             # Source map
├── keys/                        # Omitted when --skip-zk is set
│   ├── increment.prover
│   └── increment.verifier
└── zkir/
    ├── increment.bzkir
    └── increment.zkir
```

---

## 2. `compact check`

Parses, type-checks, and runs semantic validation (including the Witness Protection Pass) without writing artifacts.

```text
$ compact check examples/counter.compact
    Checking examples/counter.compact
    Finished `examples/counter.compact` in 0.01s
```

---

## 3. `compact format` (`fmt`)

Formats a Compact source file. Writes to `stdout` when `<TARGET>` is omitted, or to `<TARGET>` when provided.

```text
compact format [--line-length <N>] <SOURCE> [TARGET]   # default --line-length 100
```

```text
$ compact format examples/counter.compact
import CompactStandardLibrary;

export ledger round: Counter;

export circuit increment(): [] {
  round.increment(1);
}
```

---

## 4. `compact fix` (`fixup`)

Applies Compact language migrations and formats the result. Any migration warnings print to `stderr` via `miette`.

```text
compact fix [OPTIONS] <SOURCE> [TARGET]
```

| Flag                                            | Default         | Description                                                                       |
| ----------------------------------------------- | --------------- | --------------------------------------------------------------------------------- |
| `--line-length <N>`                             | `100`           | Target maximum line length                                                        |
| `--update-uint-ranges` (`--update-Uint-ranges`) | `false`         | Increment constant `Uint<0..N>` upper bounds by 1 and warn on generic size bounds |
| `--compact-path <PATH>`                         | `$COMPACT_PATH` | Search path list for resolving `include` and external `import` files              |

---

## 5. `compact inspect`

Inspects a compiled build directory (`out/tiny`), a `contract.ir.json` file, or a `.compact` source file (compiled in memory).

```text
compact inspect [--json] <CONTRACT>
```

```text
$ compact inspect examples/proof_io.compact
Contract: examples/proof_io.compact (IR v1)

Ledger Storage:
  [0] calls : Counter  (exported)
  [1] last_point : JubjubPoint  (exported)
  [2] total : Field  (exported)
  [3] last_secp : Secp256k1Point  (exported)
  [4] last_ed_scalar : Curve25519Scalar  (exported)

Constructor:
  (none — initializes default ADT state)

Circuits:
  double_point(p: JubjubPoint) -> JubjubPoint                                  [proof, k=7]
  add_secret_point(p: JubjubPoint) -> JubjubPoint                              [proof, k=7]
  scaled_sum(a: Field, b: Field, label: Opaque<"string">) -> Field             [proof, k=7]
  hash_bytes(x: Bytes<32>, y: Bytes<20>) -> Bytes<32>                          [proof, k=13]
  mul_base(a: Secp256k1Base, b: Secp256k1Base) -> Secp256k1Base                [proof, k=11]
  echo_secp(p: Secp256k1Point) -> Secp256k1Point                               [proof, k=11]
  echo_p256(p: Secp256r1Point) -> Secp256r1Point                               [proof, k=11]
  add_ed_scalar(a: Curve25519Scalar, b: Curve25519Scalar) -> Curve25519Scalar  [proof, k=11]
  read_foreign() -> [Secp256k1Point, Curve25519Scalar]                         [proof, k=12]
  store_foreign(p: Secp256k1Point, s: Curve25519Scalar) -> Secp256k1Point      [proof, k=12]

Witnesses:
  witness secret_point(): JubjubPoint
  witness secret_scalar(): Field
```

---

## 6. `compact pure`

Executes an exported `pure circuit` locally in pure Rust via `midnight-runtime` (accepts a build dir, `contract.ir.json`, or `.compact` file).

```text
compact pure [--json] <CONTRACT> <CIRCUIT> [ARGS...]
```

```text
$ compact pure examples/tiny.compact public_key \
    0x1111111111111111111111111111111111111111111111111111111111111111
0xbf69bdfbf4f23b0fa5da7fddbc30dc2df7710634b566874fed7043101a6a0f89
```

---

## 7. `compact run`

Rehearses an exported circuit locally in pure Rust via `midnight-runtime` against either a build directory (`out/counter`), a `contract.ir.json` file, or a `.compact` source file.

### Usage & Options

```text
compact run [OPTIONS] <CONTRACT> <CIRCUIT> [ARGS...]
```

| Flag                           | Default | Description                                                                                    |
| ------------------------------ | ------- | ---------------------------------------------------------------------------------------------- |
| `--ctor-arg <VAL>`             | —       | Constructor argument for fresh state initialization (repeatable, in parameter order)           |
| `-w`, `--witness <NAME=VALUE>` | —       | Supply a witness return value (repeatable; accepts exact name or suffix like `secret_key=...`) |
| `--witness-file <PATH>`        | —       | JSON file mapping witness names to return values                                               |
| `--state <PATH>`               | —       | Load existing serialized contract state instead of running the constructor                     |
| `--save-state <PATH>`          | —       | Save updated contract state after rehearsal succeeds                                           |
| `--persist <PATH>`             | —       | Load state from file if it exists (otherwise run constructor) and save updated state back      |
| `--contract-address <HEX32>`   | zero    | Simulated 32-byte contract address                                                             |
| `--coin-public-key <HEX32>`    | zero    | Simulated 32-byte coin public key                                                              |
| `--block-time <SECS>`          | —       | Simulated block timestamp in Unix seconds (for `blockTime*` assertions)                        |
| `--check`                      | `false` | Check the generated `ProofPreimage` against `.bzkir`                                           |
| `--prove`                      | `false` | Generate and verify a Halo2 proof locally in-process                                           |
| `--test-srs`                   | `false` | Use an ephemeral offline test SRS for `--prove` (no KZG download or prebuilt `keys/` needed)   |
| `-q`, `--quiet`                | `false` | Suppress Cargo-style progress lines on `stderr`                                                |
| `--json`                       | `false` | Emit machine-readable JSON to `stdout`                                                         |

### Argument & Witness Value Syntax

- **`Field` / `Uint<N>`:** decimal (`42`) or hex (`0x2a`)
- **`Boolean`:** `true` or `false`
- **`Bytes<N>` / `Contract`:** hex (`0x1111...`) or `utf8:<text>`
- **`Enum`:** numeric tag (`0`) or variant name
- **`Opaque<"string">`:** string text; **`Opaque<"Uint8Array">`:** `0x...` hex or text
- **`Vector` / `Tuple` / `Struct` / curve points:** JSON literal (`[1, 2]`, `{"a": 1, "b": "0x..."}`)

### Examples

Rehearse, check ZKIR, prove & verify a Halo2 proof offline, and persist state across calls (using `--persist`, or explicit `--state`/`--save-state`):

```text
$ compact run examples/counter.compact increment \
    --check --prove --test-srs --persist counter.state
  Rehearsing increment
    Checking increment ZKIR preimage (k=6)
     Checked increment ZKIR ok (3 skipped PIs)
     Proving increment (Halo2, k=6, test-srs)
    Verified increment Halo2 proof (3845 B, test-srs) in 0.10s
Result: ()
Gas:    read=0.17ms  compute=1.32ms  write=36B  del=36B  ops=3

Ledger Diff:
  round: 0 -> 1
```

Continue from the saved state:

```text
$ compact run examples/counter.compact increment --persist counter.state
  Rehearsing increment
Result: ()
Gas:    read=0.17ms  compute=1.32ms  write=36B  del=36B  ops=3

Ledger Diff:
  round: 1 -> 2
```

Run a contract with typed circuit arguments and a witness (from either `.compact` or a built `out/` directory):

```text
$ compact run examples/proof_io.compact scaled_sum 10 25 "hello" \
    --witness secret_scalar=3 --check
  Rehearsing scaled_sum
    Checking scaled_sum ZKIR preimage (k=7)
     Checked scaled_sum ZKIR ok (6 skipped PIs)
Result: Field(85)
Gas:    read=0.26ms  compute=2.56ms  write=936B  del=934B  ops=6

Ledger Diff:
  calls: 0 -> 1
  total: Field(0) -> Field(85)
```

Missing witnesses fail fast with a read-only dry-run that collects all reachable missing witnesses (marking guard-dependent ones as `(conditional)`) and prints their declared signatures with a single copy-pastable `--witness` hint:

```text
$ compact run examples/proof_io.compact scaled_sum 10 25 "hello"
  Rehearsing scaled_sum
Error:   × missing witness implementation `secret_scalar` while running `scaled_sum`
  │ (witness secret_scalar(): Field)
  help: pass `--witness secret_scalar=<value>` or `--witness-file
        witnesses.json`
```

Enums in results and ledger diffs render with their declared names (e.g. `STATE::set -> STATE::unset`).
