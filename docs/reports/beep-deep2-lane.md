# The BEEP v2 lane: DEEP Revisited, the pinned order, and the parameterized profiles

This report records Part 4A of the upgrade plan: the BEEP update's
("DEEP Revisited") IOR over `F_2^128` tables — the pinned order in which
`m` DEEP sample points are drawn once per stage and serve every fold of
the stage — alongside the parameterized query-and-folding profiles of the
paper's example instantiations, with the strict unique-decoding-radius
Ligerito profile beside the Johnson and beyond-Johnson ones.

The BEEP repository (worldfnd/BEEP, commit `2d743ce`, "BEEP v2",
December 23) is the reference: the paper's Section "Example
instantiations" and its script `paper/scripts/fold_numbers.py` — every
number a formula of the paper, none typed by hand — are the spec this
lane ports, and the tests pin the script's exact values.

## What landed

`crates/binary-jolt-beep`, two new modules beside the v1 lane:

- `src/deep2.rs` — the pinned-order IOR. A stage of arity `k = 2^r`
  folds the first `r` variables of a table under one tuple of `m` pinned
  DEEP points: the sample round takes `m` answers; each fold round takes
  one answer per point — the half the zero-evader link does not already
  determine, the paper's remark after the construction — plus the round
  polynomial `[h(0), h_2]`; the verifier derives the other half from the
  link `b_{j-1,i} = (1 + z_{i,j}) b_{j,1,i} + z_{i,j} b_{j,2,i}` and
  checks the sumcheck identity. All other linear claims — the previous
  stage's sumcheck claim and its `m` DEEP claims — are batched into the
  next stage's single input claim by one squeeze of `gamma` per boundary.
  The prover sends `m (r + 1) = m (log k + 1)` DEEP evaluations per
  stage, the count the BEEP update states, against v1's fresh `m` points
  every round.
- `src/profiles.rs` — the numerics port: the four regimes
  (`ligerito-strict` at the unique decoding radius, `whir-johnson` list
  decoding, `whir-johnson-mca` with the DKT26 exceptional-challenge
  count, `whir-capacity` with exponential list sizes), the pinned
  integer quantities (the agreement, the Johnson list, the pretender
  bound, the DKT count — exact in integers, not floats), the error
  formulas in bits, and the split search over stage plans — the paper's
  paragraph "Which configuration to use", the best arity about
  `2^sqrt(m - 1)`.

The evader's eq tensor and MLE evaluation now build by the doubling
recurrence (`eq_k = eq_{k-1} ⊗ [1 + z_k, z_k]`): one product per entry,
`O(2^v)` instead of `O(2^v · v)` per point — both lanes and the bench
share it.

## The pinned numbers

The tests (`tests/profiles.rs`) pin the reference script's values
exactly, at the reference code — `2^128` field, dimension `2^20`, rate
`1/2`, 128 bits of target:

| Quantity | Reference | Pinned |
| --- | --- | --- |
| Johnson agreements (eta 0.05..0.001) | 1,587,769 .. 1,485,008 | same, exact |
| Johnson lists (eta 0.05..0.001) | 14, 35, 70, 141, 707 | same, exact |
| DKT26 counts (eta 0.05..0.001) | 4.5e9 .. 4.2e14 | same, exact integers |
| First table's `m` (k = 2, multilinear) | 4 | 4 |
| First table's `m` (k = 2, with MCA) | 2 | 2 |
| Query counts (eta 0.05..0.001) | 319 .. 258 | same |
| Second table's `m` (k = 2 / k = 32) | 28 / 33 | 28 / 33 |
| Single arity-32 execution's evals | 198 | 198 (`33 · 6`) |
| Fold round's error at `t = 2^20` | 108 bits | 108 bits, exact |

The introduction's univariate suits — the update's own announcement: for
`k = 32` and `L = 2^1000` the prover sends fewer than 223 DEEP evals,
and for RS codes at Johnson with the MCA error it sends 20:

| Regime | Best split | Evals | Points |
| --- | --- | ---: | ---: |
| plain Johnson (all five slacks) | `(2, 3)` | 46 | 13 |
| Johnson with MCA (eta 0.05, 0.02) | `(1, 1, 1, 1, 1)` | 20 | 10 |
| Johnson with MCA (eta 0.01, 0.005, 0.001) | `(2, 1, 1, 1)`, `(2, 2, 1)`, ties | 24, 28, 30 | 10, 10, 11 |
| capacity, `L = 2^1000` (all three slacks) | `(5,)` — one stage, `k = 32` | 222 | 37 |

222 < 223 and 20 = 20: the update's two headline counts reproduce from
the ported formulas.

## The protocol tests

`tests/deep2.rs` (all green, with the v1 lane untouched beside them):

- the honest round trip in the pinned order — the challenge log is
  exactly the stages' points, one boundary squeeze per stage after the
  first and one fold challenge per round, nothing else; the final claim
  matches the folded word under the replayed weight, the boundary
  batchings included;
- the count the update states: a two-stage plan of `m = 2` over a
  sixty-four-word ladder sends 16 DEEP values, a single arity-64 stage
  with `m = 1` sends 7 — `m (log k + 1)` exactly, no more;
- tampering: a wrong round polynomial is rejected by the claim chain; a
  wrong half-answer in a mid-stage round surfaces at the boundary-batched
  claim, in the last stage's last round at the final answers; a wrong
  initial answer surfaces at the final answers;
- the zero-coordinate branch — a zeroing challenger drives the link's
  other arm (the prover sends the second half's answer, the verifier
  takes the first from the previous value) through the honest path;
- malformed plans (folds that do not cover the table, a stage without
  points) are rejected;
- the profile's selected plan proves and verifies end to end.

## The sandbox benchmark

`benches/deep2.rs` — one warmup, then the measured run, at the four
numbers of the lane's contract (prover time, verifier time, proof size,
peak RSS), on the instabox.sh sandbox (4 vCPU Intel Xeon, 7 GiB,
`--profile ci`, one thread), at fixed table sizes under each regime's
selected plan:

| Regime | Table | Evals | Points | Prove | Verify | Proof | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| johnson/multilinear | 2^14 | 102 | 34 | 4.6 ms | 0.13 ms | 2,176 B | 5 MiB |
| johnson-mca/univariate | 2^14 | 54 | 26 | 4.1 ms | 0.05 ms | 1,376 B | 5 MiB |
| capacity/univariate | 2^14 | 548 | 68 | 13.3 ms | 0.91 ms | 9,760 B | 5 MiB |
| ligerito-strict/multilinear | 2^14 | 100 | 35 | 6.2 ms | 0.12 ms | 2,096 B | 5 MiB |
| johnson/multilinear | 2^18 | 132 | 44 | 85.8 ms | 0.17 ms | 2,784 B | 37 MiB |
| johnson-mca/univariate | 2^18 | 76 | 35 | 97.4 ms | 0.09 ms | 1,856 B | 37 MiB |
| capacity/univariate | 2^18 | 712 | 102 | 230.4 ms | 1.12 ms | 12,528 B | 37 MiB |
| ligerito-strict/multilinear | 2^18 | 130 | 45 | 123.8 ms | 0.16 ms | 2,704 B | 41 MiB |
| johnson/multilinear | 2^20 | 147 | 49 | 371.6 ms | 0.21 ms | 3,088 B | 138 MiB |
| johnson-mca/univariate | 2^20 | 88 | 39 | 416.5 ms | 0.10 ms | 2,112 B | 157 MiB |
| capacity/univariate | 2^20 | 788 | 103 | 899.7 ms | 1.27 ms | 13,792 B | 158 MiB |
| ligerito-strict/multilinear | 2^20 | 145 | 50 | 543.6 ms | 0.20 ms | 3,008 B | 174 MiB |
| johnson/multilinear | 2^22 | 162 | 54 | 1.68 s | 0.22 ms | 3,392 B | 595 MiB |
| johnson-mca/univariate | 2^22 | 100 | 43 | 1.96 s | 0.11 ms | 2,368 B | 708 MiB |
| capacity/univariate | 2^22 | 878 | 135 | 4.21 s | 1.40 ms | 15,280 B | 708 MiB |
| ligerito-strict/multilinear | 2^22 | 160 | 55 | 2.42 s | 0.20 ms | 3,312 B | 709 MiB |

The prover's time scales with the table (a fourfold table doubles the
work per stage and the plan grows by one stage: 2^14 to 2^22 spans a
forty-five-fold prove-time range for the Johnson lanes, near-linear in
the table at the fixed plan shape), and the DEEP evaluation counts grow
only as the plans' `m` steps one per stage — the pinned order's own
economy: the protocol's communication is `O(m (log k + 1))` per stage
while the table folds. The raw JSON is `download/beep-deep2-bench.json`
(the sandbox run of December 24; the sandbox's whole beep suite — the v1
and v2 lanes together, twenty-nine tests — passed beside the bench).

## Security basis annotations

Every profile carries its [`SecurityBasis`] line, quoted by the lane's
artifacts — the guard the four lane rules ask for: which radius the
proximity is taken at, whether an MCA error is used, and whether the
list size is a bound or an assumption:

- `ligerito-strict` — "unique-decoding radius: proximity below Delta/2,
  list size one, no MCA": nothing about the code beyond its minimum
  distance is used.
- `whir-johnson` — "Johnson-radius list decoding of any linear code,
  `M = |F|`, no MCA": the BEEP-Ligerito reference run's regime.
- `whir-johnson-mca` — "Johnson radius of Reed-Solomon with the DKT26
  MCA count, fold carries 2L": the count in exact integers, `M` the
  exceptional challenges.
- `whir-capacity` — "beyond-Johnson exponential list size, an
  assumption of the hypothetical code": no such code is known to exist;
  the numbers illustrate the scheme beyond the Johnson bound, never a
  deployment configuration.

The reduction is a completeness- and soundness-critical protocol without
a Fiat-Shamir analysis: the challenger contract is the caller's, as in
the GKR crates; the final word's authentication against its commitment
and the codeswitch rounds are the caller's, as the v1 lane's are. The
crate stays behind no feature flag of the core prover — the lane is a
standalone research crate, and the core's CI and golden tests are
untouched.

## What is next

The codeswitch side of the v2 IOR — the optional new oracle of Round 1
and the `Q` queries of Round 2 against a commitment — is the caller's
here, as the v1 lane's final-word check is; wiring it to the PCS crate's
commitments (the WHIR bridge's query paths) is the natural next step of
the Part 4A lane, alongside the two-batch sampling remark the paper
plans to fold back in a later update.
