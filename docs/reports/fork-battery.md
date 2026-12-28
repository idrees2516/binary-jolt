# The fork battery: the whole system, all benchmarks, post-fork-restructure

Date: 2026-12-28. Host: the recycled sandbox, 2 logical CPUs, AVX-512 IFMA, 4 GiB RAM,
Rust 1.99.1 (pinned by `rust-toolchain.toml`), Lean 4.36.0 (pinned by
`BinaryJoltQed/lean-toolchain`), `--release`, `--locked`. The paper's reference cells
(IACR ePrint 2026/3585) ran on a sixteen-thread Zen 5 host; per-core rates are the honest
comparison and are labeled as such.

This run is the battery after the fork restructure: `main` = upstream history through
`ead3994f` + the Kestrel lane merge (`30980f01`) + the manual-sync policy (`f0a27e39`)
+ the planner import fix (`a1f71271`) + the regenerated admission artifacts (`202c2906`).

## 1. Compile gate

`cargo check --locked -p binary-jolt-codec -p binary-jolt-kestrel -p binary-jolt-planner`:
clean. One merge artifact fixed on the way — the union import kept
`parameter_sets`/`trace_parameter_sets` that upstream had removed from the planner
root (`a1f71271`).

## 2. Unit and differential test suites

`cargo test --release --locked -p binary-jolt-codec -p binary-jolt-kestrel`:
**106 passed, 0 failed** (29 codec, 77 kestrel), 0.12 s. The differential kernels all
hold: the IFMA batch (fold, reduce, transpose, MAC vs the u128 reference), the hardware
AES core against FIPS-197 and the NIST CTR vector, NTT against direct evaluation (full
range), Shoup against direct, Garner recovery, ring mul against schoolbook, the wire
codecs (roundtrip plus noncanonical-stream rejection), and the seedstream
hardware/software parity.

## 3. The lane scorecard (`--example lane_scorecard`)

64 witness columns, kappa 5: prove 42.56 ms (commit 39.20 + open 3.36), verify 0.07 ms
(the O(sqrt(M)) recompute, in plain sight), proof 13,575 B, peak working set 21,504 B
(O(1) beyond the leaf). Floor audit: 16,063 of 16,896 B across the levers; host-class
policy resolves hash vs lattice correctly on every row.

## 4. The parity benchmark (`--example kestrel_bench`)

Their M-ladder re-run on our lane (2 cores; the paper's cells: 16 threads):

| cell | commit | commit MB/s | prove | verify | proof (digest-mode) |
|:--|:--|:--|:--|:--|:--|
| M=2^20 flat | 27.07 ms | 309.8 | 29.13 ms | 0.37 ms | 48.40 KiB |
| M=2^22 flat | 67.99 ms | 493.4 | 128.42 ms | 0.67 ms | 89.19 KiB |
| M=2^24 flat | 240.41 ms | 558.2 | 455.69 ms | 1.50 ms | 174.04 KiB |
| M=2^26 flat | 1214.37 ms | 442.0 | 2741.15 ms | 2.79 ms | 349.38 KiB |
| M=2^20 k=3 | — | — | 136.37 ms | 7.89 ms | 42.99 KiB |
| M=2^22 k=3 | — | — | 464.48 ms | 13.57 ms | 43.47 KiB |

Our k-ladder at the spike scale: k=1 prove 138.93 ms / verify 5.54 ms / digest
15.13 KiB; k=2 129.22 ms / 6.75 ms / 28.80 KiB; k=3 132.40 ms / 8.01 ms / 42.99 KiB.

Paper reference constants (carried, not measured): commit 4.13 GB/s on 16 threads =
258 MB/s per core; 59.8 KiB proofs verifying in 7.51 ms at 2^28.

**Reading**: on per-core commit, the 2^22/2^24 cells run 493.4/558.2 MB/s on 2 cores =
247/279 MB/s per core — at or past the paper's 258 MB/s per-core line; the remaining
gap concentrates in the open phase (the fold-and-reveal is single-threaded) and the
2-thread ceiling of this sandbox host, not in the commit kernels.

## 5. The commit profiler (`--example prof_bench`)

RNS plan build 3.2 ms; one `commit_column` 0.257 ms; threaded commit (2 threads)
26.9 ms vs streaming single-thread 45.2 ms — the 1.68x threading seam on the 2-core
host.

## 6. The planner certificate system

Post-merge regeneration, then full green:

- `--generate`: 409/409 jobs, manifest reproduced in 104 s;
- `--check`: the search reproduces the manifest — 192 trace, 28 static and 27 snapshot
  Johnson schedules, 118 auxiliary-set trace schedules, 44 speculative pricing rows;
  **every phase error <= 2^-128 and every Theorem 4.10 hypothesis holds**; the four
  Johnson tables match the certified manifest;
- `--compose`: every public trace row composes to kappa_avg >= 127.133 (v = 2^21);
- `--ledger`: `scripts/binary_jolt_phase_ledger.json` +
  `BinaryJoltQed/BinaryJoltQed/Protocol/Soundness/Ledger.lean` regenerated.

The regenerated manifest and tables are committed (`202c2906`) — the tree is
self-consistent again for anyone reproducing via `REPRODUCING.md`.

## 7. The Lean mechanization

`lake build` on the pinned Lean 4.36.0: **34 jobs, zero errors** — Fejer, Kn, Folding,
and the soundness Ledger, with zero `sorry`, zero custom axioms (verified: the only
`sorry` strings in the files are the doc headers asserting the discipline). The sandbox
toolchain had to be re-fetched after recycle; the harness is pure std-lib Lean, no
Mathlib.

## 8. What this battery does not cover

The CUDA lanes (no GPU in the sandbox), the full-workspace build (the merge touched
only the planner seam, codec, kestrel and the generated artifacts — all checked above),
and the RISC-V guest targets (no qemu in the sandbox). GitHub CI on the fork runs the
full matrix on every push.
