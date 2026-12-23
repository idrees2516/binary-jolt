# Spec: QUASI beyond 187 parties — the multi-cohort profiles and Construction 3

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-23                    |
| Status | current |
| PR          |                                |

## Summary

The two remaining QUASI constructions land as guest statements in the pq-sig
tree, taking the aggregate hash-based lane beyond the single codeword's
187-party bound: the paper's Section 4.2 cohort partitioning as
`quasi-cohorts-374` (two cohorts, `f = 124`, quorum 249) and
`quasi-cohorts-561` (three cohorts, `f = 186`, quorum 373), and its Section 6
Construction 3 as `quasi-ternary-243` (compact labels over `F₃^5`, `L = 12`
levels, two parity bytes, `m̂ = 34`, `d = 12` a party, `f = 80`, quorum 161).
The qAttests wire into the BEEP folding path (`crates/binary-jolt-beep`
`attest` module): the attestation's claims pack into the ladder's `F₂^128`
table, the qAttest digest seeds the transcript, and the evaluation point the
folds reduce is drawn from it.

## Intent

### Goal

- **Multi-cohort beyond 187**: the codeword and qShare shapes stay fixed
  (RS 32→187 over GF(2^8), one byte a party) while the party count grows
  through `K = ⌈n / m̂⌉` cohorts of contiguous party blocks, party `i` of
  block `g` on coordinate `i mod s`. The coverage lemma (`f + 1 > (m − 1) K`
  gives `⌈(f + 1)/K⌉ ≥ m` distinct coordinates) is the security argument, and
  it is proved in Lean (`BinaryJoltQed/PqSig/Quasi/Cohorts.lean`) and tested
  adversarially at every worst-case corrupt coalition.
- **Construction 3**: the complementary construction — short codewords
  (`m̂ = m + 2e`, `e = ⌈m/(3L−2)⌉`) on a ternary-tree assignment: `n₀ = 3^r`
  parties carry labels, `L` levels carry linear forms `z_ℓ(x) = ⟨v_ℓ, x⟩ mod 3`
  (compact labels `v_ℓ = (1, b_ℓ)`, three-wise independent by the paper's
  Lemma 7, an orthogonal array of strength three by its Lemma 6), and party
  `x` authenticates the coordinates of the groups its digits select — one a
  complete triplet, `d = ⌈m̂/3⌉` bytes a party, padded with a repeat of its
  first coordinate. Two parity bytes at 243 parties keep every `f + 1` party
  set to at most `2e` holes under the `m̂ − m + 1` minimum distance (the
  paper's Theorem 9).
- **leanQOTS at `d ≥ 3`**: the paper's WOTS — `d` value chains of 255 and the
  checksum chain of `d · 255`, the verification walk a constant `d · 255`
  permutations — with `d = 12` the Construction 3 share width. The word
  binding is proved in Lean (`Wots.lean`) under the no-cycle hash assumption.
- **The qAttest folding path**: `binary-jolt-beep`'s `attest` module folds a
  qAttest's claims bytes through the BEEP ladder — the digest binds the
  transcript, the point is verifier-drawn, and the final word is the caller's
  commitment check — with the guests' real fixtures as the tests.

### Non-Goals

- No tree-labeled Construction 3 profile at scale (the miniature
  `r = L = 2` instance in the tests covers the label kind; tree labels need
  `n₀ = 3^L` parties).
- No `d ≥ 3` beyond 12, and no `r ≥ 6` labels: `243 parties, d = 12` is the
  paper's headline instance and the arrays the guest instantiates.
- Lemma 8's cohort-union bound and Theorem 9's holes bound through it stay
  Rust-tested and Lean-owed, not Lean-proved.

## Design

### The multi-cohort statement

Public input `q | M | n verification keys (6 words a party) | q party indices
| END`, untrusted advice `q` qShares in party order; the guest re-encodes the
statement once to length `m̂`, reads each quorum party's byte at its block
coordinate, and walks the complementary chains. `K = ⌈n/m̂⌉` and the block size
`s = ⌈n/K⌉` are public functions of the profile, so the guest derives every
party's cohort and coordinate from its index alone.

### The ternary statement

Same layout with `chain_count(d) = 13` chains a key (39 words), the party's
`d` bytes the codeword at its assigned coordinates — the assignment recomputed
per share from the profile's level vectors. The statement's `e` parity bytes
are the Reed–Solomon encoding's own: `m̂ = 34` carries `m = 32` plus two parity
symbols, the "two parity bytes" of the construction's name.

### The folding wiring

`attest::qattest_table` packs the claims bytes (a power-of-two word count),
`fold_qattest` absorbs the domain label and the 32-byte qAttest digest into
the challenger, draws the point, and reduces `v = <table, eq(point)>` through
the BEEP rounds; `verify_qattest` replays the transcript and rejects a point
that does not match its own draws. The test runs every committed fixture of the
QUASI guests through the fold.

## Open Items

- The Lean obligations `BinaryJoltQed.Piop.Beep.beep_fold_sound` (the fold
  round's Theorem 3.4), the ternary Lemma 8 / Theorem 9 chain, and the general
  per-triplet count lemma are in `BinaryJoltQed/owed-proofs.txt`.
- The QUASI profiles beyond these (the paper's `3^6 = 729` rows and the
  `d = 1` single-cohort at `n < 187`) reuse the same machinery; nothing
  blocks them but fixture budgets.
