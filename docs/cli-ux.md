# Compact CLI Reference

Reference of every `compact` CLI command, flag, environment variable, and terminal output available today.

- **Status output:** Cargo-style right-aligned progress lines (`Compiling`, `Checking`, `Fetching`, `Keygen`, `Finished`) print to `stderr`.
- **Diagnostics:** Compiler errors and warnings render with source spans via `miette`.

---

## Command Summary

| Command | Aliases | Purpose |
|---|---|---|
| `compact build <SOURCE> <TARGET>` | `compile`, `c` | Compile a `.compact` contract to ZKIR, keys, `contract.ir.json`, JS/TS bindings, and manifests |
| `compact check <SOURCE>` | — | Parse, type-check, and validate a contract without writing output files |
| `compact format <SOURCE> [TARGET]` | `fmt` | Format a `.compact` file (writes to `stdout` if `TARGET` is omitted) |
| `compact fix <SOURCE> [TARGET]` | `fixup` | Apply language migrations and format a `.compact` file |

Global options: `-h` / `--help`, `-V` / `--version`.

```text
$ compact --help
The Compact smart contract compiler toolchain

Usage: compact <COMMAND>

Commands:
  build   Compile a Compact contract [aliases: compile, c]
  check   Parse and type-check a Compact contract without generating outputs
  format  Format a Compact source file [alias: fmt]
  fix     Apply language migrations and format a Compact source file [alias: fixup]
  help    Print this message or the help of the given subcommand(s)

Options:
  -h, --help     Print help
  -V, --version  Print version
```

---

## 1. `compact build` (`compile`, `c`)

Compiles a Compact contract into ZKIR circuits, Halo2 proving/verifier keys, the language-agnostic `contract.ir.json` bundle (used by `midnight-runtime`), JS/TS bindings, and compiler manifests.

### Usage

```text
compact build [OPTIONS] <SOURCE> <TARGET>
```

### Options & Environment Variables

| Flag | Default | Description |
|---|---|---|
| `--skip-zk` | `false` | Skip Halo2 proving and verifier key generation |
| `-j`, `--jobs <N>` | auto | Max circuits to keygen concurrently (falls back to `COMPACT_JOBS`; must be `>= 1`) |
| `--runtime <SPEC>` | `@rvcas/midnight/compact` | Runtime module specifier imported by generated JS/TS |
| `-O`, `--opt-level <LEVEL>` | `default` | Optimization level: `none` (`0`), `default` (`1`), `O2` (`o2`, `2`), `O3` (`o3`, `3`) |
| `--ledger-opt` | `false` | Enable Tier C cross-statement ledger optimizations |

### Output (`--skip-zk`)

```text
$ compact build examples/counter.compact out/counter --skip-zk
   Compiling examples/counter.compact
    Checking examples/counter.compact
    Finished `examples/counter.compact` -> `out/counter` in 0.04s
```

### Output (with ZK keygen)

When `--skip-zk` is omitted, `compact build` prefetches the required KZG SRS parameters once and runs bounded-parallel keygen:

```text
$ compact build examples/counter.compact out/counter
   Compiling examples/counter.compact
    Checking examples/counter.compact
    Fetching KZG parameters for k={10}
      Keygen increment (k=10, 512 rows) [1/1]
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

Parses, type-checks, and runs semantic validation (including the Witness Protection Pass) without emitting artifacts.

### Usage

```text
compact check <SOURCE>
```

### Output

```text
$ compact check examples/counter.compact
    Checking examples/counter.compact
    Finished `examples/counter.compact` in 0.01s
```

---

## 3. `compact format` (`fmt`)

Formats a Compact source file. Writes to `stdout` when `<TARGET>` is omitted, or to `<TARGET>` when provided.

### Usage

```text
compact format [OPTIONS] <SOURCE> [TARGET]
```

### Options

| Flag | Default | Description |
|---|---|---|
| `--line-length <N>` | `100` | Target maximum line length |

### Output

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

Applies Compact language migrations and formats the result. Writes to `stdout` when `<TARGET>` is omitted; any migration warnings print to `stderr` via `miette`.

### Usage

```text
compact fix [OPTIONS] <SOURCE> [TARGET]
```

### Options & Environment Variables

| Flag | Default | Description |
|---|---|---|
| `--line-length <N>` | `100` | Target maximum line length |
| `--update-uint-ranges` (`--update-Uint-ranges`) | `false` | Increment constant `Uint<0..N>` upper bounds by 1 and warn on generic size bounds |
| `--compact-path <PATH>` | `$COMPACT_PATH` | Search path list for resolving `include` and external `import` files |

---

## 5. Consuming `contract/contract.ir.json` in Rust (`midnight-runtime`)

`compact build` emits `contract/contract.ir.json`, which can be executed directly in pure Rust via the `midnight-runtime` crate (zero Node.js, zero generated JS):

- **Load:** `ContractRuntime::from_json(&ir_json)`
- **Initialize state / constructor:** `runtime.initial_state(&args, &mut witnesses, contract_addr, coin_pk)`
- **Pure circuits:** `runtime.call_pure("fn_name", &args)`
- **Impure rehearsal (incl. cross-contract calls, events, block time):** `runtime.rehearse("circuit", &args, state, &mut witnesses, &opts)`
- **Typed ledger inspection:** `runtime.ledger(&state)` (`Counter`, `Cell`, `Set`, `Map`, nested `Map`/`List`/`Counter`, `MerkleTree`, `HistoricMerkleTree`, `Opaque<T>`)
- **Proving & local ledger verification:** `rehearsal.to_contract_call_input(...)` feeds directly into `midnight-core`'s `build_calls_tx`, `NativeProver`, and `LocalLedger`.
