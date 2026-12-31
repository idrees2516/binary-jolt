# The streaming aggregate lane — kestrel + shout + twist + the lane transcript + the Guan scheduler

**Crate:** `crates/binary-jolt-aggproof` · **Branch:** `proof-aggregation` ·
**Spec:** `specs/aggproof-streaming-aggregation.md` · **Date:** 2026-12-31

The FluxePay research priced the fork's proof-aggregation gap precisely: every
ingredient existed — the flat-lattice commitment (kestrel), the batched
vanishing and evaluation checks (shout, twist), the Keccak lane transcript,
the IVC scheduler (guan) — but nothing composed them: no lane carried a
commitment or the real transcript, and nothing reduced the claims of many
statements into one proof. This lane is that composition, every part from our
own stack, shaped so any statement family feeds it:

| Layer | Piece | What it does here |
|---|---|---|
| Seam | `profile.rs` — `Profile`, `Member`, `StatementReducer` | The shape every lane's reduction has: vanishing residuals + evaluation claims over a common cube; a lane plugs in by implementing the reducer for its witness type |
| PCS | `binary-jolt-kestrel` flat Ajtai | Every member's tables (residuals, then evaluation tables) stacked into one transparent witness, committed in one pass under standard unstructured MSIS |
| Vanishing | `binary-jolt-twist` BinaryShout | The `m·r` residual tables through one degree-2 sum-check on the placed cube — every residual vanishes, one leftover |
| Evaluation | `binary-jolt-twist` BinaryTwist | The `m·e` evaluation claims through one degree-2 sum-check into a single leftover at the bound point |
| Transcript | `binary-jolt-transcript` `LaneKeccak` | Both walk contracts over one Keccak duplex — the first lane in the fork bound to the real transcript: digest as session id, the profile and every member's claims bound before the first challenge |
| Scheduler | `binary-jolt-guan` `DeterministicIvc` | The interval-merging law owns the streaming frontier; the lane's merges mirror its folds, cross-checked after every push |

## The protocol

**Prove**: stack → kestrel commit (digest) → one challenger → shout over the
residuals → twist over the evaluation claims → the aggregate proof.
**Verify**: rebuild the challenger from the statement, rebalance both walks,
then per mode:

- **Revealed** — complete and sound today: the proof carries the members;
  the verifier checks every residual vanishes and every claimed value is its
  table's true evaluation, then re-derives the stacked commitment and
  requires the statement's digest (an MSIS collision otherwise).
- **Succinct** — the two walks; the verifier's rebalance takes ~1 ms and the
  returned `Leftover` (one evaluation per walk) is the caller's to
  authenticate against the stacked commitment — the deferral contract this
  fork's reduction lanes carry, closed by the kestrel folding/quotient
  sumcheck.

**Streaming**: members arrive one at a time; every push proves a singleton
batch, every carry re-proves the union one level up — mirroring the
scheduler's folds exactly. The standing frontier holds one complete batch per
set bit of the push count; at a power-of-two count the single standing proof
**is** the one-shot compact aggregate (tested byte-equal).

## Numbers (InstaBox `binary-jolt-6vgem`, 4 vCPU AMD EPYC, 7.8 GiB, rustc 1.99.0, `cargo bench`)

Profile: `κ = 5`, 2 residuals and 2 evaluations per member. Times in seconds.

| m | k | prove succ / rev | verify succ / rev | naive direct | bytes succ / rev | stream |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 10 | 0.014 / 0.011 | 0.0000 / 0.009 | 0.0002 | 2,256 / 1,050,832 | 0.118 s |
| 256 | 10 | 0.121 / 0.113 | 0.0003 / 0.077 | 0.0030 | 17,808 / 16,795,024 | 2.32 s |
| 1,024 | 10 | 0.430 / 0.413 | 0.0012 / 0.570 | 0.0117 | 67,056 / 67,175,920 | 9.89 s |
| 16 | 12 | 0.034 / 0.030 | 0.0000 / 0.022 | 0.0007 | 2,448 / 4,196,752 | 0.26 s |
| 256 | 12 | 0.381 / 0.385 | 0.0004 / 0.230 | 0.0108 | 18,000 / 67,126,864 | 5.91 s |
| 1,024 | 12 | 2.883 / 1.921 | **0.0014** / 0.986 | 0.0430 | **67,248** / 268,502,704 | 30.5 s |

**What the numbers say:**

- **The reduction is real.** 1,024 members carrying 2,048 residuals and
  2,048 evaluation claims verify through two walks in **1.4 ms**, against
  **43 ms** of direct verification (31×) and **986 ms** for the complete
  revealed mode (700×). The structural gap is O(k·m) against O(m·2^k) — 341×
  at k = 12, and it doubles with every cube dimension.
- **The succinct proof is small and flat.** 67 KB for 1,024 members — the
  shout's 23 rounds and the twist's 12 rounds are a few hundred bytes; the
  bulk is the 2·m·e member claims and fold weights (16 bytes each) that the
  leftover authentication will absorb. Against 268 MB of member data.
- **Both walks ride one transcript.** The shout and the twist draw from one
  challenger bound to the commitment digest; the composed transcript is
  what the QROM analysis owes.
- **Streaming costs the binary counter's log factor, honestly.** 1,024
  pushes take 30.5 s against 2.9 s one-shot: 11,264 member-walks — the
  singleton + merge ledger — against 1,024, plus per-batch commitment setup.
  The frontier agrees with the scheduler oracle after every push (1,023 folds
  mirrored) and ends byte-equal to the one-shot aggregate.
- **Tests:** 17 green — both modes' acceptance, single-walk profiles, the
  tamper battery (values, round messages, member claims, folded claim, shout
  messages and final claim, digests, swapped and non-vanishing reveals), a
  systematic sweep over every succinct field (46 flips, all rejected), shape
  rejections, determinism, both streaming laws, and the reference reducer's
  ground truth. Clippy-clean; the repo's style, file-size, spec-index and
  citation checks pass for the lane's files.

## The honest scope and the roadmap

The succinct mode's leftovers — the placed residuals' and the
challenge-weighted combination's evaluations at their bound points — are
deferred to the caller, as every reduction lane in this fork defers its
openings. The closing piece is the **kestrel quotient/folding sumcheck**
(`quotient.rs`'s "congruence plus norm in one sumcheck" through
`folding.rs`' k-layer reset): it proves each leftover as a public linear
functional of the stacked witness. Then a `ProofKind::Aggregate` envelope
(kind 1 is unassigned) admitted through a registered descriptor row, so
epoch-1 proofs' final openings ride this lane end to end. The Ethereum
statement families — Keccak-f[1600] permutations, BLS12-381 and secp256k1
signature checks, KZG openings — land as `StatementReducer` implementations
over the fork's existing GKR lanes.

## Reproducing

```bash
git checkout proof-aggregation
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo test --release -p binary-jolt-aggproof
RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo bench -p binary-jolt-aggproof --bench aggproof_bench
# AGGPROOF_LADDER, AGGPROOF_CELLS_LOG, AGGPROOF_RESIDUALS, AGGPROOF_EVALUATIONS, AGGPROOF_KAPPA override the sweep
```
