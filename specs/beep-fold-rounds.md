# Spec: BEEP fold rounds on the binary tower

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-22                    |
| Status | proposed |
| PR          |                                |

## Summary

The fold rounds of the WHIR ladder over `F_2^128` take the BEEP
modification — `m` DEEP samples before every fold challenge, the
list-decoding soundness of "BEEP: IOPPs from List Decoding with Better
Elimination of Pretenders" (Bloemen and Garreta, World Foundation,
November 2026) — so the folding error needs only the Johnson-radius list
decodability of the binary tower's codes, never mutual correlated
agreement. `crates/binary-jolt-beep` lands the round: the multilinear
evader, the one-pass fold, the error budget that selects the samples per
level, and the honest and pretender tests.

## Intent

### Goal

Adopt the BEEP fold-round reduction for the binary tower:

- the verifier draws `m` DEEP points `z_1..z_m` in `F^(d-1)` per level,
  the prover answers the two halves' multilinear extensions at each
  point, then sends the round polynomial `[h(0), h_2]`;
- the fold challenge `r` and the batching coefficients `zeta_1..zeta_m`
  come from one squeeze behind the fold grinding;
- the state moves to `f' = f_0 + r (f_0 + f_1)`, `W' = W_0 + r (W_0 +
  W_1) + sum zeta_i eq(z_i)` and `v' = h(r) + sum zeta_i ((1+r) b_{i,0}
  + r b_{i,1})`;
- the error accounting is the paper's Theorem 4.6 under the
  BEEP-Ligerito conventions: the DEEP points
  `(M L)^3 (mu/|F|)^m / (t (t-1) (t-N))` with the multilinear evader's
  per-point error `mu/|F|` (`mu` the message variables, the
  Schwartz-Zippel bound of a multilinear polynomial), the fold squeeze
  `(t - 1 + 3L)/|F|` ground at the numerator `t + 3L`, the claim
  batching `(L + 2)/|F|` and the query batching `L' ceil(log2 Q)/|F|`.

### Non-Goals

- No Fiat-Shamir analysis of the ladder: the [`Challenger`] contract
  stays the caller's, as in the GKR crates.
- No change to the commitment's queries or the Merkle machinery: BEEP
  replaces the fold round, not the spot checks.
- No affine-fold variant: the affine challenge ladder of the CWYZ26
  direction stays the existing affine arm's, to be revisited against
  BEEP's affine Theorem 5.3 separately.

## Design

### The round

`crates/binary-jolt-beep/src/round.rs` runs the level's rounds, the
lowest variable folded first, one record per round: the `2m` DEEP
answers and the pair `[h(0), h_2]`. The prover's pass folds the table
and the weight in one sweep and computes the round polynomial's
coefficients in the same sweep, the one-pass-per-round layout of the
reference implementation's `rounds_fast`. The claim chain folds through
`round_value(claim, [h(0), h_2], r) = h(0) + r (claim + h_2) + r^2
h_2` — in characteristic two the claim's middle coefficient is `v +
h_2` — plus the batched folded answers `sum zeta_i (b_{i,0} + r (b_{i,0}
+ b_{i,1}))`.

The final word's soundness check — `v_final = f_final · W_final` under
the replayed weight — is the caller's, against its commitment: the
reduction returns the pair, the check that Theorem 3.4's analysis
reduces to.

### The budget

`src/budget.rs` carries the per-level accounting in bits and the
reference selection: per `m` up to eight, the least threshold `t >=
N + 1` whose DEEP error reaches the target, then the pair with the least
grinding, then the fewest samples. The paper's rule of thumb falls out
at the reference parameters — `2^20` words at rate `1/2`, slack
`0.001`, `M = |F|`: five samples; with a DKT-style MCA error `M`, two.

### The grinding

A squeeze whose challenge is bad with probability at most `M/|F|` needs
a proof of work a nonce passes with probability `target / 2^64`, with
`target = floor((2^64 - 1)/M)`, so `M · target < 2^64` and the product
stays below `2^-128`. `budget::grinding_target` lands the threshold; the
ladder's squeeze grinding itself is the existing transcript's.

## Open Items

- The Lean obligation `BinaryJoltQed.Piop.Beep.beep_fold_sound` (the
  Theorem 3.4 statement adapted to the round's `A_z`) is in
  `BinaryJoltQed/owed-proofs.txt`.
- The binding of the round into the production ladder's
  `binary-jolt-pcs` levels — the rounds' state and the one-squeeze
  challenge order against the existing position grinding — is the
  follow-up, on this spec's ABI.
