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
$ compact inspect examples/tiny.compact
Contract: examples/tiny.compact (IR v1)

Ledger Storage:
  [0] authority : Bytes<32>  (private)
  [1] value : Field  (exported)
  [2] state : STATE  (private)

Constructor:
  constructor(v: Field)

Circuits:
  set(v: Field) -> []                      [proof, k=13]
  get() -> Maybe                           [proof, k=7]
  clear() -> []                            [proof, k=13]
  public_key(sk: Bytes<32>) -> Bytes<32>   [pure]

Witnesses:
  witness private$secret_key(): Bytes<32>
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

Rehearse, check ZKIR, prove & verify a Halo2 proof offline, and persist state across calls:

```text
$ compact run examples/counter.compact increment \
    --check --prove --test-srs --save-state counter.state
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
$ compact run examples/counter.compact increment --state counter.state --save-state counter.state
  Rehearsing increment
Result: ()
Gas:    read=0.17ms  compute=1.32ms  write=36B  del=36B  ops=3

Ledger Diff:
  round: 1 -> 2
```

Run a contract with a constructor and witness (from either `.compact` or a built `out/` directory):

```text
$ compact run examples/tiny.compact get \
    --ctor-arg 42 \
    --witness secret_key=0x1111111111111111111111111111111111111111111111111111111111111111 \
    --check
  Rehearsing get
    Checking get ZKIR preimage (k=7)
     Checked get ZKIR ok (6 skipped PIs)
Result: { is_some: true, value: Field(42) }
Gas:    read=0.34ms  compute=2.50ms  write=0B  del=0B  ops=6

Ledger State (unchanged):
  authority: 0xbf69bdfbf4f23b0fa5da7fddbc30dc2df7710634b566874fed7043101a6a0f89
  value: Field(42)
  state: Enum(1)
```

Missing witnesses fail fast with the declared signature and flag hint:

```text
$ compact run examples/tiny.compact get --ctor-arg 42
Error:   × missing witness implementation `private$secret_key` while running `get`
  │ (witness private$secret_key(): Bytes<32>)
  help: pass `--witness private$secret_key=<value>` or `--witness-file
        witnesses.json`
```
