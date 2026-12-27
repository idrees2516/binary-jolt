# binary-jolt-guan

The Guan IVC compiler: the interval-merging scheduler, the witness lanes'
guards, and the proof-carrying-data composition.

## The scheduler

One increment of a chain is one unit interval; equal-height adjacent
segments fold the moment both stand complete — Bentley–Saxe's online
merging. The frontier stays the binary expansion of the push count: at
most `⌊log2 n⌋ + 1` open segments, amortized one fold per increment, and
a balanced `⌊log2 n⌋`-deep fold tree instead of a linear chain. The
scheduler is pure bookkeeping — its laws are proved once and for all in
Lean (`BinaryJoltQed/Guan/`), tested as identities over sweeps of `n`,
and `flush_to_root` finalizes an unfinished frontier into one root
claim.

The deferred policy (`MergePolicy::Deferred { max_open }`) is the
retention-versus-depth trade: folds wait for the frontier's cap, the
fold count for an unfinished chain drops to `n − max_open`-ish, and the
fold tree skews — the tallest segment's height tracks the merge count.
Eager merging releases a step's witness with the first fold covering it;
the deferred schedule holds un-folded intervals longer. Both policies
keep the coverage law, and the walk replays whichever policy the
material pins.

## The two witness lanes

- **Deterministic (IVC-for-P)**: statements recompute from the public
  source — `SeededDigestSource` is the reference — and the verifier
  recomputes every statement from it; the artifact's copies are not
  trusted at all. No witness material is held.
- **Streaming (streaming NP)**: statements and witnesses arrive once, as
  `StreamingInput`; the witnesses are captured into host-only material
  under a budget that rejects a push rather than drop it, released as
  folds close intervals, and never serialized. The verifier takes the
  statements as the input's own claims — the io relation's soundness is
  the caller's per-step proof.

The lanes are two driver types, `DeterministicIvc` and `StreamingIvc`, so
the discipline is in the API.

## The composition

Every fold pins its inputs and outputs in a `FoldReceipt` — the challenge
derives from the fold's own inputs, not the chain's history — so any
subtree verifies standalone: a completed segment's material crosses a
trust boundary as a `PcdMessage`, verifies on its own, and continues
inside another chain through `adopt`. `finish` closes a chain as its
standing frontier; `finish_rooted` folds the frontier into one root
claim first. The sequential `Transcript` binds the whole log in order
into the artifact's 32-byte public digest, the O(1)-per-increment
publishable claim.

A chain adopting messages nests the adopted material, and the codec
carries at most `MAX_ADMISSION_DEPTH` levels. The **PCD relay**
(`PcdRelay`) keeps the depth bounded instead: when the current chain's
nesting approaches the bound it rolls over — closes the chain into a
standalone message, records it, and continues a fresh chain at the
closed interval's end. The relay's artifact is the flat log of closed
messages; every message verifies standalone, the intervals are
contiguous, and the relay's own public digest — a Blake3 cascade over
the messages' segments and claims — is the O(1) claim the whole relay
publishes: the DAG shape, not the linear nest. The driver's fold hooks
(`FoldHook`) are where the caller's real per-fold proofs ride —
host-side only, never serialized; the reference receipts stand in for
them.

## The guards

No serde in the crate at all — the `codec` module is the only encoding
path, and the host types are unreachable from the artifact types. Every
encoding is scanned against the host canary before it leaves the prover;
the streaming budget rejects rather than drops; the witness of a step
releases with the first fold covering it.

## Security

The fold algebra and the transcript are Blake3 cascades — binding in the
random-oracle model, no QROM claim. The reference leaf attestation binds
the statement's fields, it does not prove the io relation. Every artifact
carries its `SecurityBasis` annotation.

## The paper's workload

`Sha256ChainSource` is the Guan paper's benchmark workload — iterated
SHA-256 over a 32-byte state, memoized so a verifier's in-order walk
recomputes each step's statement in O(1): the `--paper` suite of the
harness runs the fixed trace lengths with the contract metrics.

## The Lean corpus

`BinaryJoltQed/Guan/` proves the composition's exact-bookkeeping laws in
core Lean: the eager frontier is the binary expansion of the push count
(the weights of the set bits sum to `n`), the fold tree is balanced
(`2^h ≤ n`), the coverage tiling holds, the merge count is
`n = frontier + folds`, and the fold algebra's binding — leaf,
challenge, parent — is carried by the hash's injectivity as a
hypothesis, no axiom. The deferred policy's laws stay with the Rust
tests. `lake build` checks the library; `owed-proofs.txt` stays empty of
Guan names.

The throughput sheet is `docs/reports/guan-ivc-pcd.md`; the harness is
`examples/throughput.rs` (`--json=PATH`, `--quick`, `--paper`).
