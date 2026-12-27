# Reproducing this fork's builds and benchmarks

This fork (see `FORK.md`) is a16z's Binary Jolt with our lanes merged in. Everything
below is reproducible from this checkout alone: the toolchain is pinned, the dependency
graph is locked, the guests and fixtures are checked in, and the generated admission
artifacts are checked in with their hashes recorded.

## Pins

| Pin | Value |
| --- | --- |
| Rust toolchain | `rust-toolchain.toml`: `1.99.1`, targets `riscv32imac-unknown-none-elf`, `riscv64imac-unknown-none-elf` |
| Dependencies | `Cargo.lock` (always build with `--locked`) |
| Lean toolchain | `BinaryJoltQed/lean-toolchain`: `leanprover/lean4:v4.36.0` |
| External fixtures | `scripts/binary-jolt-epoch-artifacts.json` records the generator and sha256 of every regenerated artifact |

Any host with a Rust 1.99.1 toolchain (or rustup, which reads `rust-toolchain.toml`) can
build:

```sh
cargo build --locked --workspace
```

The CPU-heavy proving lanes use the hardware they find; the magnetar SIMD lane is at its
best with AVX-512 (VPOPCNTDQ, VPCLMULQDQ, IFMA/VPMADD52) — check with
`grep -o 'avx512[^ ]*' /proc/cpuinfo` and expect the throughput of
`docs/reports/magnetar-virtual-spartan.md` only on a host that has them.

## Quick gates

```sh
just clippy   # the same -D warnings gate the upstream CI runs
just test     # cargo nextest over the workspace suites
```

## The production benchmark

The harness and method are `docs/book/src/guide/benchmarks.md`: every number is the
median of three runs after one warm-up, each in a fresh process, and every timed proof
verifies. The reproduction run:

```sh
cargo bench --locked -p binary-jolt-bench-prod --bench real_programs -- \
  --profile all-features-production --log-t 20 --threads 16 --samples 3 --json results.json
```

`results.json` carries every sample's prover time, end-to-end time, peak memory, proof
size and verify time. The paper's reference host is one Apple M4 Max (16 cores,
64 GiB); report the host and the flags with any number you take from it. The
floor scorecard adds our lane knobs:

```sh
cargo run --locked -p binary-jolt-prover --example floor_scorecard -- \
  --threads 16 --pad-log-t 26 --verify-threads 1
```

`--whir-set <id>` pins the trace parameter set; without it the working-set policy picks
by `--pad-log-t` (the release default). `--pq-io` and `--eth-memory` switch the
signature-aggregation and Ethereum-block profiles.

Our recorded results and their hosts are in `docs/reports/` — the magnetar dual-SIMD
R1CS, the router and SHRINCS throughput on the instbox 6vgem host, the SHA-256 netlist
and carry-hint trades, the BEEP and Kestrel analyses, and the leanVM/leanXMSS
comparisons. Each report names its host, its flags and the commit it ran.

## Regenerating the generated artifacts

The admission catalogue is generated code, and its certificate binds the sources that
produced it. After any merge that touches the family or admission sources (including
upstream syncs), regenerate on a full host and commit the pair together:

```sh
bash scripts/binary_jolt_family_level_inputs.sh --write \
  crates/binary-jolt-planner/data/family-level-inputs.json \
  crates/binary-jolt-verifier/src/admission/descriptor/soundness_generated.rs
python3 scripts/binary_jolt_regen.py --check cpu   # verify the remaining stages
```

The same scripts in `--check` mode are what CI uses to catch a stale certificate; the
current checked-in pair is the upstream bd443d02 pair carried through the merge and
must be refreshed against the merged sources before a release measurement.

## The Lean formalization

```sh
cd BinaryJoltQed && lake build   # lean-toolchain pins v4.36.0
```

`BinaryJoltQed/MODULES.md` inventories every module, including our Blake2s and Sha256
bridge files and the upstream stage-domain sweep; `CheckAxioms.lean` runs the
zero-custom-axiom audit of the root import.
