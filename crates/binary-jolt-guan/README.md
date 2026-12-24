# binary-jolt-guan

The Guan IVC compiler: the interval-merging scheduler, the witness lanes'
guards, and the proof-carrying-data composition.

## The scheduler

One increment of a chain is one unit interval; equal-height adjacent
segments fold the moment both stand complete — Bentley–Saxe's online
merging. The frontier stays the binary expansion of the push count: at
most `⌊log2 n⌋ + 1` open segments, amortized one fold per increment, and
a balanced `⌊log2 n⌋`-deep fold tree instead of a linear chain. The
scheduler is pure bookkeeping — its laws are tested as identities over
sweeps of `n` — and `flush_to_root` finalizes an unfinished frontier into
one root claim.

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

The throughput sheet is `docs/reports/guan-ivc-pcd.md`; the harness is
`examples/throughput.rs` (`--json=PATH`, `--quick`).
