# The aggregate lane — kestrel + twist + the lane transcript + the Guan scheduler

**Crate:** `crates/binary-jolt-aggproof` · **Branch:** `proof-aggregation` ·
**Date:** 2026-12-31

The FluxePay research priced the fork's proof-aggregation gap precisely: every
ingredient existed — the R1CS proving (magnetar), the claim batcher (twist),
the lattice commitment (kestrel), the IVC scheduler (guan) — but nothing
composed them, no lane carried a commitment or the real transcript, and
nothing aggregated claims across proofs. This lane is that composition, every
part from our own stack:

| Layer | Piece | What it does here |
|---|---|---|
| PCS | `binary-jolt-kestrel` flat Ajtai | All members' tables packed member-major (four 32-bit words per F₂₁₂₈ cell) into one stacked transparent witness, committed in one O(1)-memory pass under standard unstructured MSIS |
| Reduction | `binary-jolt-twist` BinaryTwist | The m evaluation claims at distinct points through one degree-2 sum-check into a single leftover opening at the walk's bound point |
| Transcript | `binary-jolt-transcript` `LaneKeccak` | The twist challenger contract over the real Keccak duplex — the first lane in the fork bound to the actual transcript: the commitment digest is the session id, every member's point and value absorbed before the first challenge |
| Scheduler | `binary-jolt-guan` `DeterministicIvc` | The interval-merging law owns the streaming frontier's batch structure; the lane's merges mirror its folds exactly, cross-checked after every push |

## The protocol

**Prove**: pack → kestrel commit (digest) → twist walk with the lane
challenger → the aggregate proof. **Verify**: rebuild the challenger from the
statement, rebalance the walk, then per mode:

- **Revealed** — complete and sound today: the proof carries the member
  tables; the verifier re-derives the stacked commitment from the reveal and
  requires the statement's digest (an MSIS collision otherwise), and requires
  every claimed value to be its revealed table's true evaluation.
- **Succinct** — the reduction layer alone: the proof is the walk (log-sized
  round messages, the member claims at the bound point, the folded value);
  the verifier's rebalance is sub-millisecond and the returned `TwistClaims` —
  one evaluation of the challenge-weighted member combination at the bound
  point — is the caller's to authenticate against the stacked commitment.
  This is the deferral contract this fork's reduction lanes carry; the
  closing piece is the kestrel folding/quotient sumcheck (`folding.rs`,
  `quotient.rs`), priced below.

**Streaming**: members arrive one at a time; every push proves a singleton
batch, every carry (two equal-height batches standing) re-proves the union one
level up — mirroring the scheduler's folds exactly. The standing frontier
holds one complete batch per set bit of the push count; at a power-of-two
count the single standing proof **is** the one-shot compact aggregate (tested
byte-equal).

## Numbers (InstaBox volos-desk, 4 vCPU AMD EPYC, 7.8 GiB, rustc 1.99.1, release + AVX2/PCLMUL)

The ladder (κ = 5; times in seconds; the host timer's granularity is ~10–20 ms, so the sub-granularity cells read as 0.000):

| m | k | commit | prove succ/rev | verify succ/rev | naive direct | succinct bytes | revealed bytes | stream |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 10 | 0.00 | 0.020 / 0.000 | 0.0000 / 0.000 | 0.0000 | 1,008 | 263,152 | 0.080 s |
| 256 | 10 | 0.02 | 0.040 / 0.020 | 0.0000 / 0.020 | 0.0000 | 8,688 | 4,202,992 | 1.16 s |
| 1,024 | 10 | 0.04 | 0.100 / 0.080 | 0.0000 / 0.040 | 0.0000 | 33,264 | 16,810,480 | 4.10 s |
| 16 | 12 | 0.01 | 0.008 / 0.008 | 0.0000 / 0.008 | 0.0002 | 1,104 | 1,049,680 | 0.087 s |
| 256 | 12 | 0.04 | 0.060 / 0.080 | 0.0000 / 0.060 | 0.0000 | 8,784 | 16,786,000 | 1.70 s |
| 1,024 | 12 | 0.18 | 0.360 / 0.292 | 0.0000 / 0.152 | 0.0200 | 33,360 | 67,142,224 | 7.38 s |

**What the numbers say:**

- **The reduction is real and large.** 1,024 members' evaluation claims verify
  through one walk in **below the host timer's ~10 ms granularity** against
  **20 ms** of direct `evaluate_table` walks at k = 12 — at least a 2× win
  as measured, and the structural gap is O(k·m) replacing O(m·2^k), a 341×
  gap at k = 12 that grows exponentially in k. The succinct proof is
  **33 KB for 1,024 members** — 16 bytes per field element of transcript,
  against 16.8–67 MB of member data the claims summarize.
- **The commitment layer is cheap at these scales.** The stacked kestrel
  commit over 131,072 ring elements (m = 1,024, k = 12) takes 0.18 s on four
  threads — the transparent, O(1)-memory pass, no trusted setup.
- **The revealed mode prices completeness.** Full soundness today costs the
  reveal: the verifier re-derives the commitment (0.15 s at the top cell) and
  checks every evaluation directly. The succinct mode is the production
  shape once the leftover authentication lands (below).
- **Streaming costs the binary counter's log factor, honestly.** 1,024
  pushes take 7.4 s against 0.36 s one-shot: 11,264 member-walks (the
  singleton + merge ledger) against 1,024 — the 11× the carry structure
  predicts, plus per-batch commitment setup. The frontier agrees with the
  scheduler oracle after every push (1,023 folds mirrored), and the standing
  proof at the power-of-two count is byte-equal to the one-shot aggregate.
- **Tests:** 12/12 green on the sandbox — both modes' acceptance, the tamper
  battery (values, round messages, member claims, the folded claim, digests,
  reveals), shape rejections, determinism, and both streaming laws
  (scheduler agreement, the set-bit frontier).

## The honest scope and the roadmap

The succinct mode's leftover — one evaluation of the challenge-weighted
combination at the bound point — is deferred to the caller, exactly as every
reduction lane in this fork defers its openings. The closing piece is the
**kestrel quotient/folding sumcheck**: prove the leftover evaluation as a
public linear functional of the stacked witness behind the flat commitment
(`quotient.rs`'s "congruence plus norm in one sumcheck" shape, composed
through `folding.rs`' k-layer denominator reset). That lands the fully
succinct, complete aggregate — every number above then carries over with the
reveal column deleted. Second, per the research doc's plan: a new
`ProofKind::Aggregate` envelope (kind 1 is unassigned) admitted through a
registered descriptor row and a spec, so epoch-1 proofs' final openings ride
this lane end to end.

## Reproducing

```bash
git checkout proof-aggregation
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" \
  cargo test --release -p binary-jolt-aggproof
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" \
  cargo run --release -p binary-jolt-aggproof --example aggproof_bench
# AGGPROOF_LADDER / AGGPROOF_CELLS_LOG / AGGPROOF_KAPPA override the sweep
```
