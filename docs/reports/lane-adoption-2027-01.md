# Lane adoption decisions: adopt-or-archive against block-level measurements

Date: 2027-01-02. This sheet records the adopt-or-archive decision
framework for the four research lanes and the measurement that decides
each one. The rule: **a lane joins the production path only with a
block-level measured gain, and a lane that cannot show one inside its
window is archived with its report intact** — searchable research, off
the critical path.

## 1. The decision table

| Lane | Crate | What it offers | The measured record today | The block-level test that decides | Window | Default |
|---|---|---|---|---|---|---|
| Magnetar (Virtual Spartan) | `binary-jolt-magnetar` | Flat reduction over the SHA-256 netlist: proofs 2.5–3.4× smaller than GKR at 9–12% more prove time | Microbenchmarks: 2^8 proves 3.375 s, 66–79 proofs/s on 2 vCPU | A SHA-256-heavy guest (leanXMSS) proves end to end through the integrated prover with the magnetar path against the GKR path: cycles/gas, prove seconds, proof bytes, all three compared | Q1 2027 | Archive unless the end-to-end proof size wins by ≥1.5× at ≤1.15× prove time |
| Flock (zero-check kernels) | `binary-jolt-flock` | Per-layer zero-checks plus one batching sum-check: 4.5–5.0 M cells/prove-second, 21.03 mults/cell | Microbenchmarks; the queue backend schedules SHA-256 at 87.5 calls/s under a 64 MiB budget | The integrated zero-check swap on the same guest: prove time at equal proof size, plus the queue's memory ceiling on the block trace | Q1 2027 | Adopt only on a prove-time win at equal soundness and size |
| Router (BinaryRouter) | `binary-jolt-router` | Sparse shift-extension and sub-word store routing: 15–23 M target bits/prove-second, 18 µs increment check | Routing-check microbenchmarks; word-level packing unmeasured | The byte-heavy block (RLP, trie nibbles) with and without the router's tensors: block cycles/gas | Q1–Q2 2027 | Adopt on a cycles/gas win; the word-level packing measurement is the missing prerequisite |
| BEEP (fold rounds, IOPP) | `binary-jolt-beep` | DEEP samples before every fold challenge; four regimes with exact Johnson/DKT counts; the Falcon netlist | Standalone numerics reproduced (222 < 2^23, 20 = 20); 2^20 table prove 371.6 ms, 3,088 B proof; zero measured effect on the production pcs ladder | The pcs ladder with and without the BEEP round on the same WHIR schedule: prove time and phase error from the planner's certificates | Q2 2027 | Adopt only if the certified phase error holds with fewer queries or less prove time; `beep_fold_sound` stays owed either way |

## 2. The measurement protocol (the block-level harness)

One host class (the InstaBox box), one block corpus, one harness:

1. **The corpus**: mainnet blocks 25698070 and 25698189 (the trace the
   fork already carries — 2,264,932,138 cycles in 34 chunks) plus two
   SHA-256-heavy signature guests (leanXMSS 1,164 and leanSPHINCS
   equivalents) — the block-level *and* the leanVM-shaped workload, so
   the decisions cover both products.
2. **The readings per lane test**: cycles/gas on the block; prove seconds
   wall; proof bytes; verify milliseconds; peak memory. All under the
   release profile, `--locked`, `RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq"`,
   the same flags the battery pins.
3. **The comparison discipline**: every reading taken twice — the lane's
   path on and the path off, same commit, same corpus, same host, median
   of three. The delta is the claim; nothing else is.
4. **The record**: each lane's row in this table gets its readings, the
   commit, and the verdict (adopt / archive), and the archived lanes keep
   their reports and a pointer line here.

## 3. What has already decided

- **The aggregate lane adopted itself today**: the real reducers
  (`68c6f51d`) mean the lane's throughput now measures real statements —
  the block-level harness above reads the same lane on real chunks, and
  the chunk reducer is the adapter the recursion lane fills.
- **SHA-256 stays the next integration regardless of lane outcomes**: it
  is the leanVM workload itself; the integration ticket (prover +
  verifier wiring of `binary-jolt-sha256-gkr`) is independent of
  magnetar's and flock's adoption rows.
- **The IVC skeleton is on the adopted path**: the proof-carrying fold
  hook and the digest chain (`be6d7cb6`) are the pieces the streaming
  aggregator and the future logarithmic artifact build on.
