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

The provers' per-member work runs across the rayon pool (`parallel`, the
lane's default feature); the proofs are byte-identical to the serial
provers'. Profile: `κ = 5`, 2 residuals and 2 evaluations per member; the
succinct mode. Times in seconds.

| m | k | prove | verify | naive direct | bytes succ / rev | stream |
|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 5 | 0.02 | 0.0008 | 0.0003 | 66,576 / 2,163,728 | 3.8 s (11,264 walks, 1,023 folds) |
| 16,384 | 5 | 0.20 | 0.0121 | 0.0092 | 1,049,808 / 34,604,240 | — |
| 65,536 | 5 | 0.78 | 0.0490 | 0.0398 | 4,195,632 / 138,413,360 | — |
| 1,024 | 8 | 0.08 | 0.0010 | 0.0037 | 66,864 / 16,844,080 | 6.7 s (11,264 walks, 1,023 folds) |
| 16,384 | 8 | 1.41 | 0.0163 | 0.0584 | 1,050,096 / 269,485,552 | — |
| 65,536 | 8 | 7.33 | 0.0658 | 0.2415 | 4,195,920 / 1,077,937,744 | — |
| 256 | 12 | 0.35 | 0.0004 | 0.0107 | 18,000 / 67,126,864 | 5.9 s (2,304 walks, 255 folds) |
| 1,024 | 12 | 1.25 | **0.0014** | 0.0421 | **67,248** / 268,502,704 | 26.8 s (11,264 walks, 1,023 folds) |
| 4,096 | 12 | 6.17 | 0.0055 | 0.1659 | 263,952 / 1,074,005,776 | — |

**What the numbers say:**

- **The verifier's win opens with the cube.** At k = 12, 1,024 members
  carrying 2,048 residuals and 2,048 evaluation claims verify through two
  walks in **1.4 ms** against **42 ms** of direct evaluation (30×); the
  structural gap is O(k·m) against O(m·2^k) — 341× at k = 12 — and it
  doubles with every cube dimension. At the minimum cube the walks are not
  cheaper than direct evaluation (49 ms against 40 ms at 65,536 members): a
  32-cell table is too small to amortize the per-claim bookkeeping. Both
  figures exclude the binding — the succinct verifier returns the leftovers
  for the caller to authenticate, and the revealed verifier pays the commit
  again (0.84 s at k = 12, m = 1,024) and checks every claim directly.
- **The succinct proof is linear in the members today**: 64–66 bytes per
  member — 67 KB for 1,024, 4.2 MB for 65,536. The shout's rounds and the
  twist's rounds are a few hundred bytes; the bulk is the 2·m·e member claims
  and fold weights (16 bytes each) that the leftover authentication will
  absorb. Against 268 MB of member data at k = 12.
- **Both walks ride one transcript.** The shout and the twist draw from one
  challenger bound to the commitment digest; the composed transcript is
  what the QROM analysis owes.
- **Streaming costs the binary counter's log factor, honestly.** 1,024
  pushes take 26.8 s at k = 12 against 1.25 s one-shot: 11,264 member-walks
  — the singleton + merge ledger — against 1,024, plus per-batch commitment
  setup. The frontier agrees with the scheduler oracle after every push
  (1,023 folds mirrored) and ends byte-equal to the one-shot aggregate.
- **Tests:** 17 green — both modes' acceptance, single-walk profiles, the
  tamper battery (values, round messages, member claims, folded claim, shout
  messages and final claim, digests, swapped and non-vanishing reveals), a
  systematic sweep over every succinct field (46 flips, all rejected), shape
  rejections, determinism, both streaming laws, and the reference reducer's
  ground truth; the twist suite's 25 tests pass with and without
  `parallel`. Clippy reports nothing in the crate when its lint levels are
  capped to warnings (a plain run stops first in the fork's pre-existing
  `binary-jolt-kestrel`, which carries 37 deny-level findings); the repo's
  style, file-size, spec-index and citation checks pass for the lane's
  files.

## Throughput and the paper's frontier

The Kestrel paper's signature-aggregation headline (Table 10) is Peregrine's
**73,213 Falcon-512 signatures/s** on a 16-vCPU Zen 5 — the "~65,000
proofs/s" frontier. Our provers now split their per-member work across the
pool (`binary-jolt-twist`'s `parallel` feature: byte-identical proofs, the
serial verifiers pin it), and the stage-timed ladder reads:

| k | members | witness / member | commit | shout | twist | prove | **proofs/s** | witness rate |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 16,384 | 2 KB | 0.15 s | 0.04 s | 0.03 s | 0.20 s | 81,518 | 0.17 GB/s |
| 5 | 65,536 | 2 KB | 0.49 s | 0.13 s | 0.12 s | **0.78 s** | **83,604** | 0.17 GB/s |
| 8 | 16,384 | 16 KB | 0.92 s | 0.31 s | 0.17 s | 1.41 s | 11,655 | 0.19 GB/s |
| 8 | 65,536 | 16 KB | 5.02 s | 1.17 s | 0.96 s | 7.33 s | 8,943 | 0.15 GB/s |
| 12 | 1,024 | 64 KB | 0.84 s | 0.29 s | 0.10 s | 1.25 s | 819 | 0.21 GB/s |
| 12 | 4,096 | 64 KB | 5.71 s | 1.07 s | 0.40 s | 6.17 s | 664 | 0.17 GB/s |

**The honest reading:**

- **The frontier is crossed at the minimum cube, on the lane's unit**:
  65,536 members of 2 KB (two residuals and two evaluation claims over
  32-cell tables) aggregate in 0.78 s on four vCPUs — 83,604 proofs/s,
  above the paper's 73,213/s on sixteen. The paper's unit is one Falcon-512
  check inside a single 95.5 KB aggregate of 32,768; ours is a member
  statement of tables and claims, at 64 bytes per member today.
- **The proofs-per-second figure is a function of the member's witness
  size, and the ladder shows it honestly**: the witness rate holds at
  0.15–0.21 GB/s across every row, because the kestrel commit — 62–92% of
  the prove — is linear in witness bits. A 16 KB member runs at ~9–12K/s, a
  64 KB member at ~700–800/s. A Falcon-512 verification or a Keccak-f
  permutation carries more witness than 2 KB, so matching the paper's rate
  on *those* statements needs the commit-rate work below, not a smaller
  member.
- **Per vCPU, the commit stage is behind the paper's engine**: 0.069 GB/s
  of witness here (134 MB in 0.49 s on four vCPUs) against the paper's
  4.13 GB/s for Kestrel_F2's 2.72-billion-bit commit on sixteen Zen 5
  vCPUs — 0.26 GB/s per vCPU, about 3.7× ours. The sandbox's EPYC exposes
  AVX-512 and GFNI and the kestrel engine detects them at runtime, so the
  gap is the flat engine's per-ring cost, not a missing instruction set.
- **The walks are no longer the bottleneck**: the parallel twist runs the
  65,536-member evaluation batch in 0.12 s at k = 5 and 0.96 s at k = 8;
  before the feature the serial walks dominated (the k = 12, 1,024-member
  prove was 2.88 s; it is 1.25 s now).
- **The GPU numbers are a different hardware class**: flock-pack's 33,344
  lattice client proofs/s for 75 KB proofs runs on a Blackwell GPU; its own
  64-core CPU rate is ~1,700/s. No GPU sits in this sandbox.

**The path to the frontier on statement-sized members**: (1) the commit
engine's per-ring cost — the profiler puts 87% of the commit in the fork's
`rns.rs` NTT/MAC blocks, the paper's first engineering spike, and the
paper's engine runs 3.7× faster per vCPU; (2) the closing leftover
authentication, which turns today's 64 bytes per member into a proof
logarithmic in the batch, as the paper's 95.5 KB is for 32,768 signatures;
(3) statement reducers over the fork's GKR lanes, so a Keccak-f permutation
or a Falcon check is the member — the seam this lane already exposes.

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
