# The Omelette lane: hash-based aggregate signatures without polynomial commitments

Date: 2026-12-28. Branch `omelette-lane`, crate `crates/binary-jolt-omelette`.
Source paper: *Omelette: Hash-Based Aggregate Signatures without Polynomial Commitments*
(IACR ePrint 2026/1102, as uploaded; the provided excerpt carries Sections 1-4.5 —
Sections 5 and 6's details, the appendices and the implementation are not in the excerpt,
so the lane's instantiations of those parts are marked divergences below).

## What the lane implements

The paper's core: a non-interactive batch argument for relations with computationally
unique witnesses — every hash-based signature verification check unrolled into rows of
a table, one circuit check reducing all row checks to a single linear claim, a
power-sum sketch, two contractions (column and row folds with the exact pairing-loss
schedule), a terminal Vandermonde head-solve, a sample that unfolds to the original
groups, and the recursion with inherited equations and dependency closures, ending in
the direct call. No polynomial commitment, no low-degree test, no CRS beyond the hash
parameters. The Fiat-Shamir challenges come from a SHAKE256 stream over the canonical
statement and the running transcript.

The stack, one module per concern:

- `field.rs` — `F2^128` in the polynomial basis `x^128 + x^7 + x^2 + x + 1`. The
  multiply is the carry-less Karatsuba computed in the SIMD registers throughout (three
  `pclmulqdq`s, the middle term from the lane-swapped self-xor), runtime-detected and
  differential-tested against the shift-and-accumulate scalar reference over random
  pairs and edge values — the same discipline the repo's IFMA butterflies and hardware
  AES cores follow.
- `schedule.rs` — the paper's exact pairing-loss law
  `Pr[J = u] = C(m,u)C(m-u,r-2u)2^(r-2u)/C(2m,r)` verified against brute-force
  enumeration over all markings and all perfect matchings, the per-stage radii with the
  loss schedule, the terminal sample from the hypergeometric condition
  `C(m-r,q)/C(m,q) <= 2^-kappa`, and an adaptive planner that walks the stage count
  downward when a table is too small to carry the radius the keep demands.
- `moment.rs` — the power-sum sketch: moments in one cache-resident pass with the
  per-entry power chains interleaved four lanes wide, moment extension, the
  Vandermonde head-solve, and the locator's Prony-style sparse decode (Hankel
  annihilator, support scan, weights, full-moment check) with recovery tests up to the
  radius and rejection beyond it.
- `hash.rs` — the Fiat-Shamir challenge stream (SHAKE256 as the oracle, every
  128-bit draw exactly one field element, counter-domain-separated squeezes,
  rejection-sampled bounded draws, swap-based Fisher-Yates permutations), the message
  digest, and the tagged word compression `H_t` — the lane's "modified compression
  function": a multiplication in `F2^128` under per-tag constants, the design point
  the paper's benchmark configuration also marks.
- `signature.rs` — the stateful hash-based signing layer: `B` slots per key, a hash
  tree over `a` secret locations, the digest selecting `d` of them, multi-leaf
  openings with cached slot trees and the public-key tree over the slot roots.
  Stateful assignment, budget exhaustion, repeat-message identity.
- `table.rs` — the verification unrolled into rows with the public wiring (targets are
  a parent row's word or a public value), one opening walk producing the same wiring
  for the verifier (placeholder words) and the prover (witness words), the dependency
  closure, and the direct checker.
- `sumcheck.rs` — the circuit reduction: the `u + vw` layer with `u = x0 + k0`,
  `v = x1 + k1`, `w = k2 + target` (the target a linear gather over the columns or a
  public value), gamma-batched over all rows, cubic round polynomials computed by
  four-point evaluation and interpolation over the field's own powers (the integer
  powers 9 and 27 are NOT the field's 3-squared and 3-cubed — the interpolation nodes
  ride field arithmetic), the final three-wire reveal, the affine substitution, and a
  fresh random combination of the wire claims, the padding tests and the inherited
  equations into one linear claim over the interleaved flat table.
- `omelette.rs` — the protocol driver: the column contraction with the paper's equation
  (2) cross terms, the row contractions with verifier-drawn permutations, the halves'
  moments, the projection of the old moments and the claim onto the row
  `(1, alpha, ..., alpha^(t-1), 1)` (our convention, marked below), the folds, the
  extensions, the terminal tail with the head-solve, the sample with the unfold back
  to original groups, the recursion with sparse inherited equations, and the direct
  call.

## The test battery (40 tests, all green)

Every fast path is differential-tested against its scalar reference, the repo's
discipline: the clmul kernel against the shift-accumulate multiply; the pair law against
exact enumeration; the moments against direct power sums; the head-solve against the
column; the Prony decode against brute sparsity; the stream determinism and separation;
the signature round trip, tamper rejection (locations, slot siblings, pk siblings),
statefulness and budget; the table's direct check, the wiring match between the
placeholder and witness walks, the closure, the statement binding; the circuit's
honest acceptance, the derived claim holding on the actual table, tampered round and
tampered reveal rejection; and end to end — the aggregate verifies, tampered proofs,
tampered statements, tampered terminal tails, and retargeted-slot signatures (the
history-binding smoke) all reject.

## The benchmark (the paper's headline configuration on this host)

Host: the sandbox, 2 threads, AVX-512 with the carry-less kernel. The paper's cells
ran on sixteen threads; the per-core comparison is the honest one.

| cell | raw | aggregate | reduction | agg | verify | per pair | calls |
|:--|:--|:--|:--|:--|:--|:--|:--|
| n=1,024 | 0.34 MB | 0.39 MB | 0.87x | 4.1 s | 2.4 s | 399 B | 3 |
| n=4,096 | 1.35 MB | 0.59 MB | 2.31x | 13.6 s | 6.7 s | 150 B | 4 |
| n=32,768 | 10.83 MB | 1.10 MB | **9.85x** | **93.0 s** | 40.3 s | **35.2 B** | 5 |

The paper's published cells (carried as constants, not measured): 32,768 pairs, raw
185.63 MB to 7.57 MB (24.51x), aggregation 111.55 s, individual verification 0.56 s,
aggregate verification 4.15 s, on sixteen threads; a per-signature size of 5,665 bytes
against our 347; the payload ceiling up to one million pairs at 25.83 bytes per pair
against our 35.2 at kappa = 24.

Reading: at the paper's own headline coordinate our aggregation runs in 93 s on one
eighth of their thread count — a per-core throughput about 8.4x theirs — and the
per-pair ceiling sits at 35.2 bytes against their 25.83 at (presumably) higher
parameters. The raw payloads differ in kind (their 5,665-byte signatures over
bit-level hashes versus our 347-byte word-level ones), so the reduction factors are not
directly comparable; the per-pair ceiling is. Our weakest metric is aggregate
verification (40.3 s against their 4.15 s): the verifier's projection g-vector costs
O(m t) per stage in our convention — marked below — and dominates; the prover-side
kernels are already at the multiply's natural rate.

## The optimizations

1. The carry-less multiply in the SIMD registers throughout — no memory round-trip
   inside the multiply; the Karatsuba middle from the lane-swapped self-xor.
2. The sketch, the extensions and the projection g-vector as single cache-resident
   passes: per-entry power chains interleaved four lanes wide (the moment accumulators
   and the g values live on chip; the column streams once). Replacing the
   per-order whole-column passes removed the memory-bandwidth wall.
3. The in-place power advancement and the sparse inherited equations (the sampled
   positions' unfolds are `2^(l+1)`-sparse; storing them dense cost 32 GB at the
   headline and was the out-of-memory).
4. The swap-based Fisher-Yates for the fold permutations — the removal-based form was
   quadratic in the height.
5. The adaptive stage planner: a table too small to carry the radius the keep
   demands at the full stage count is planned with fewer folds, the terminal growing
   until it fits.
6. Rayon threading over the moment chunks and the circuit's evaluation passes.

## The marked divergences from the paper

The excerpt's cut at Section 4.5 leaves Sections 5 and 6 outside; the lane takes these
positions and marks them:

1. **Slot binding (the paper's 5.4 counter tree)**: the lane publishes the slot
   indices in the statement instead of hashing them through the multiplicative
   selection tree whose root `rt` opens the aggregate. The one-to-one correspondence
   between valid tables and valid raw signature vectors holds either way; the
   retargeted-slot history-binding smoke rejects.
2. **The projection row (the paper's stage step 3)**: the excerpt describes the
   projection onto "the row `(1, alpha, ..., alpha^(t_j))`" without the full
   bookkeeping; the lane projects the old moments and the scalar claim with weights
   `(1, alpha, ..., alpha^(t-1), 1)` and merges them into the single equation the
   fold carries. The merge's g-vector is the verifier's dominant cost, an honest
   target for the next round.
3. **The circuit's row batching**: the paper batches the row checks through an
   AND-tree over Boolean layers; the lane gamma-batches the word-level checks
   directly — the same exceptional-set shape at word granularity, matching the
   lane's word-level compression.

## What is not covered here

The extractor (the paper's Theorem 4.12 dictionary replay machinery) is implemented
only through its locator decode (`moment.rs`); the full replay harness is future work.
The Lean mechanization lanes are untouched. The CUDA lanes and the RISC-V guests are
outside this lane's scope, and the fork's GitHub CI runs the full matrix on push.
