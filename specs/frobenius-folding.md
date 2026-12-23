# Spec: The Frobenius fold of the dual SIMD flavors

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-23                    |
| Status | proposed |
| PR          |                                |

## Summary

The Magnetar paper's folding lands as the new crate
`binary-jolt-frobenius`, proved against the fixed SHA-256 compression
netlist that `binary-jolt-sha256-gkr` pins. The fold rides the Frobenius
powers of GF(2^128) — `(x + y)^{2^k} = x^{2^k} + y^{2^k}` and
`(x·y)^{2^k} = x^{2^k}·y^{2^k}`, both exact — and runs the dual model's
word level as a zero-check on a cube sixteen times smaller than the bit
level's: the packed residual's Frobenius images, challenge-weighted into
one folded table, certified to vanish with the `σ_0 = id` term as the
anchor and no packing error analysis at all. The twist — the diagonal
selector one challenge's Frobenius orbit builds — is the fold's selector
family, and the orbit-keyed compression stays the crate's recorded open
item. It changes no proof bytes of the existing families; it is a new,
self-contained kernel whose measurements the book's open items ask for.

## Intent

### Goal

Give the dual SIMD model's word level its own sound standalone check: the
packed residual — the exact packing of the sixteen bit residuals — proven
to vanish on the word level's (segment, row) cube through the Frobenius
identities alone, closing, for the folded check, the word-level soundness
open item the magnetar crate records.

### Invariants

- The packed residual is the exact packing of the sixteen bit residuals:
  the projection of the packed product through the RMFE kernel, XOR the
  packed affine-output column; the tests certify it bit for bit.
- The fold: `T(s, r) = Σ_k γ_k·σ_k(R_word(s, r))` over the (segment, row)
  cube, one Frobenius power per packed cell, `σ_0 = id` the anchor; the
  claimed total is zero, the weight the public `eq(τ, ·)`, the sum-check
  of degree 2.
- The Frobenius identities are exact and tested on random pairs; the
  anchor's Schwartz-Zippel bound over the fold's challenges is
  `2^{-128}`.
- The twist is the table of `β^{idx}` over a cube, built from one
  challenge's orbit exactly as the equality table of a point is built;
  its diagonal entries are the orbit's powers, tested against direct
  power computation.
- The sum-check leaves the folded value and the three packed columns'
  evaluations at the bound point; the caller authenticates them against
  its word-level view before accepting, recomputing the fold from the
  returned challenges. The challenger contract is the caller's, as in the
  Keccak and SHA-256 GKR crates: no Fiat-Shamir analysis here.

### Non-Goals

- The downstream authentication: the crate supplies the fold kernel, not
  the word-level commitment scheme the caller applies.
- The orbit-keyed compression of the fold's challenges: the paper's twist
  replaces sixteen independent challenges with one challenge's orbit at a
  `2^{-113}` bound; it is recorded here as the open item, not implemented.
- Zero-knowledge; proofs remain transparent.
- Any change to the layered GKR crates, the port-call ABI, or the flat
  paths of the magnetar, flock and router crates.

## Evaluation

### Acceptance Criteria

- [ ] An honest SHA-256 compression batch proves and verifies end to end;
      the packed claims are authentic against the word-level columns and
      the folded value against the folded view.
- [ ] A tampered witness fails to prove (the packed residual's vanishing
      is checked before any message is sent), and tampered proofs are
      rejected by the verifier.
- [ ] The Frobenius identities are pinned by tests on random pairs: both
      exact, every power.
- [ ] The twist's diagonal is pinned against direct power computation.
- [ ] The throughput runner measures prove, verify, rate and proof size
      across the batch sweep with the repository's discipline: adaptive
      repetitions, medians with interquartile ranges, and exact
      multiplication counts under `mul-count`.

### Testing Strategy

Integration tests in `binary-jolt-frobenius` keep the tags of the test
policy: `(a)` the round trip through the honest witness with the packed
claims and the folded value authenticated, `(c)` the exact identities, the
twist's diagonal, the packed residual's bit-for-bit view, and the cube
counts, and `(e)` tampered witnesses and tampered proofs rejected. The
crate rides the existing SHA-256 witness generation, so no new fixtures
appear.

### Performance

The runner `examples/throughput.rs` records the folded kernel against the
bit-level zero-check's published numbers on the same host class: the
word-level cube is sixteen times smaller than the bit level's, the proof
is a few dozen field elements, and the fold's sixteen squarings per cell
are the prover's own cost — the measurement states the tradeoff, it does
not promise a win.

## Design

### Architecture

- **`frobenius`**: the powers `σ_k` by squaring, and the orbit of one
  challenge.
- **`twist`**: the diagonal selector family — the table of `β^{idx}`
  over a cube, the Boolean evaluation, the orbit-keyed view.
- **`shout`**: the folded zero-check — the packed columns, the packed
  residual, the folded table, the degree-2 sum-check, and the returned
  claims.

### Alternatives Considered

- **The plain zero-check of the packed residual**: the same statement
  without the fold; the fold's images cost the prover sixteen squarings
  per cell and buy the challenge-weighted statement the twist keys.
- **The bit-level outer alone**: the soundness anchor the flat paths ride;
  the fold gives the word level a sound statement of its own on its own
  cube, which is the point.

## Documentation

The crate's README holds the model and the counts; the book's `In the code`
map gains the crate. The measurements land in
`docs/reports/frobenius-fold-throughput.md` under the repository's method.

## Execution

The crate lands first with its tests and runner, then the report, then the
book row. This spec and the router's fold into the book's families chapter
when the Magnetar phases after them land.

## References

- The fixed netlist and the RMFE kernel: `crates/binary-jolt-sha256-gkr`.
- The dual SIMD model whose word level this crate folds:
  `crates/binary-jolt-magnetar`.
- The kernel discipline this crate follows: `crates/binary-jolt-flock`.
- The measurement discipline: `docs/reports/sha256-netlist-throughput.md`.
