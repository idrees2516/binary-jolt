# The Kestrel adoptions: L1–L5 landed on a branch

This record is the implementation log of the five levers the Kestrel deep
dive (`kestrel-deep-dive.md`) ranked, landed as the `kestrel-adoptions`
branch: the wire-codec audit (L2), the streaming disciplines (L3), the
exact-certificate program's first proof-checked milestone (L4), the
KestrelF2 adapter lane behind the commitment interface (L1), and the
lane-level adoptions for the signature lanes (L5). Each lever is a new,
tested module; the numbers below were measured on this host (the 6vgem
InstaBox cell class) with the release profile.

## What landed

**L2 — `binary-jolt-codec`, the Table 17 wire codecs.** The three
techniques of the paper's Table 17, as canonical encodings with strict
deserialization: ZigZag plus optimal-shift Golomb-Rice (the Kestrel-Tucked
tail) on concentrated signed vectors — measured at 0.93 bytes per value on
the exact Kane–Nelson projection outputs, under half of one-byte fixed
packing; minimal-width two's-complement bit-packing (the Fanned lane) on
uniform-width vectors; degree-0 lift elision at four bytes per determined
record; and the 32-byte leaf-chunk digest replacing multi-KiB final-layer
node tables, verifier-recomputed. `audit` is the audit pass itself: it
walks a serialized-field table, asks which fields are determined by
already-verified scalars, and prices the three levers — measured on the
lane's own material at 16 063 of 16 896 audited bytes saved.

**L3 — the streaming disciplines, in the same crate.** Narrow-witness
streaming (`NarrowWitnessBuf`: u8/u16/u32 lanes, one value widened at a
time at the register seam, never a resident widened copy) and active-prefix
compaction (`compact_active_prefix`: in-place truncation of structurally
zero trailing columns across sumcheck rounds, measured compounding). The
seed-streamed matrix expansion — the third discipline — lives in the
kestrel crate's `seedstream`, where it is load-bearing.

**L1 — `binary-jolt-kestrel`, the KestrelF2 adapter lane.** The research
bet, scoped as the deep dive's next-step three: the first engineering
spike. Landed:

- **`ring`** — `R_q = Z_q[Y]/(Y^128+1)`, `q = 2^64 − 59`, exact
  negacyclic arithmetic with lazy `u128` reduction; squared norms as exact
  big integers.
- **`seedstream`** — the 32-byte-seed expansion: a self-contained
  AES-128 counter stream (verified against the FIPS-197 C.1 vector and
  the NIST CTR example's published OutputBlock) and the shake256 XOF,
  behind one trait, with per-index column derivation for random access
  and a sequential cursor for the streaming pass — recomputation in cache
  beats DRAM bandwidth, the flat matrices' zero-byte keys.
- **`flat`** — the flat unstructured Ajtai commitment: the witness
  matrix `W ∈ R^{r×m}` committed column-by-column under seed-streamed
  `A ∈ R_q^{κ×r}` in **O(1) working memory** (the witness arrives as a
  `ColumnStream`; the A band holds in-cache, the B pass is one sequential
  cursor); the digit-decomposed root `u = B·vec(b_T)` in base `2^16`; the
  **O(√M) opening** (the leaf column of `r ≈ √M` ring elements, the
  fold-and-reveal); the verifier's single O(κ·r) recompute — the
  algebraic verification wall held in plain sight; the streaming MLE
  contraction of Lemma 4.1.2. Binding is standard unstructured MSIS
  (Lemma 4.1: any collision with both norms ≤ β is an MSIS solution) —
  the most conservative lattice bet available, and a different one than
  our hash-only stack: stated, not hidden.
- **`conductor`** — the binary-field bridge: `R(3) = Z[X]/(Φ243)` with
  `Φ243 = X^162 + X^81 + 1`; the F2^162 field view (the `ord_243(2) = 162`
  certificate and `X^(2^162) ≡ X` both tested); the weight-40
  mod-2-injective challenge set with shake256-fixed signs (the
  `C(162,40) > 2^126` cardinality computed exactly in the tests); the
  operator-norm admissibility cap (conservative geometric bound,
  documented); the four-lane S648 interleave packing (648 bits in 81
  contiguous bytes, roundtripped); and the exact integer fold action over
  Z — the diagonal `ι(c)` action the four-lane fold rides.
- **`kn`** — the exact Kane–Nelson projections: `KN(32, 32, M)` with the
  Theorem 3.8 constants (`‖Jw‖₂ ≤ 11‖w‖₂`, `‖Jw mod q‖₂ > √5·θ` at
  `θ ≤ q/56 000`) and exact hypothesis checks; the two-level Kronecker
  chain; and **the Table 7 law as an enforced scope** — `NormCertifier`
  requires the `Scope::Direct` token, and the recursive scope cannot mint
  one: norm checks stay outside recursive wrappers, the 6–9% lane, not
  the 1.66–1.80× one.
- **`fejer`** — the exactness culture's core: the Fejér kernel, the
  Lemma 3.4 bound evaluator, the three-regime classification (peaked /
  spread / short) with the paper's cutoffs, Theorem 3.5's parameter
  calculator (n = max(8, ⌈8·log₂(1/ε)⌉), α = √n/4, β = 2√n, b = 64√n —
  verified exactly at the 2^-128 target: n = 1024, α = 8, β = 64,
  b = 2048), and the `ExactDyadic` ledger currency the Qed program
  mechanizes.
- **`quotient`** — the single-field exact-quotient lifting of Peregrine:
  the exact integer ring quotient over `R512` (the negacyclic
  convolution, exact for the parameterization's bounds), the Lagrange
  four-squares slack, the Falcon-512 relation's congruences (equations 9
  and 10) over the commitment field, and Proposition 5.3's headroom
  condition `36·β₁² < q` — the lane-ready mechanism for our SHRINCS/Falcon
  lanes, field-agnostic as the deep dive says.
- **`lane`** — the host-class policy seam: `HostClass`
  (working-set / streamed / lattice-provisioned) and `CommitmentLane`
  (hash / lattice), with `release_lane(class)` as the release default —
  **the same policy machinery that selects parameter sets per codeword
  envelope (`working_set_id` / `working_set_id_streamed`) extended one
  level up: hash versus lattice per host class** — and the envelope
  dissolved beneath the flat lane, where O(1)-memory committing from a
  seed has no 8 GiB frontier to refuse cells at.
- **`wire`** — the lane's canonical serialization: type tag and format
  version, uniform-width signed lanes where the material is uniform (the
  bit-packing lane), the leaf-chunk digest binding the revealed leaf, and
  the elision provenance seam — with strict deserialization rejecting
  every non-canonical form.

**The lane's measured numbers** (`examples/lane_scorecard`, 64 witness
columns, κ = 5, this host, release profile): prove 2.4 s (the streaming
commit 2.2 s + the fold-and-reveal 0.2 s), verify **2.45 ms** — the
O(√M) wall in plain sight at the spike's scale — proof 13.6 KiB (opening
8.4 KiB + root 5.1 KiB) at a witness of 512 ring elements, peak working
set 21.5 KiB — O(1) beyond the leaf. The scorecard runs the wire-codec
audit beside the numbers and prints the host-class policy pick, so one
command reports the whole lane.

**L4 — the exact-certificate ledger, proof-checked.** The planner's
`gen_whir_schedules --ledger` now exports the per-phase exact ledger
(`scripts/binary_jolt_phase_ledger.json`: every phase's `num / 2^exp`
with its site and grinding bits, each ground error within 2^-128) and
renders the same rows as Lean 4 lemma statements in
`BinaryJoltQed/BinaryJoltQed/Protocol/Soundness/Ledger.lean` — 95
theorems (`soundness_ledger_t{t}_{set}_phase{i}` and `..._eta`) proved
**`by decide`**: the kernel itself evaluates the Nat arithmetic of
`num * 2^128 <= 2^exp`, so the ledger's per-phase 2^-128 accounting is
machine-checked rather than replay-witnessed — zero sorry, zero custom
axioms, a pure function of the certified manifest. All 95 statements are
numerically re-verified against the JSON export in this record's run; the
Fejér three-regime template's explicit constants (the style guide) are
the form the next milestone's projection theorems take. The generator is
reproducible: the same command regenerates both files.

## The honest costs, held in plain sight

- The lane's verification sits in the O(√M) wall the paper names as its
  second boundary: 2.45 ms at the spike's scale grows with the witness
  as the paper's Table 6 band does, not as our 1.2 ms tier does.
- The assumption changes from hash-only to standard unstructured MSIS —
  the most conservative lattice bet available (standard, unstructured, no
  trees, no vSIS), but a different bet, stated in the lane's security
  notes.
- This spike is the first engineering slice, not the full protocol: the
  k-layer folding with the denominator reset, the per-layer sumchecks
  `Π_sc`, and the Fanned/Tucked opening-time tail selection are the
  roadmap items the deep dive priced; the seam they enter through is the
  lane's `ColumnStream`/`AjtaiPublic` shape.
- The conductor's operator-norm admissibility uses the conservative
  geometric bound (‖M‖op ≤ √(‖M‖₁‖M‖∞)) rather than the exact spectral
  computation — documented in place, admitting somewhat fewer challenges
  than the paper's >75% pass rate at (40, 20).

## What was deliberately not done

The deep dive's own posture holds: no full backend swap (our verification
tier is a shipped advantage; the portfolio decision stands), no
recursion-class lattice machinery, and the statics-rate study stays
closed as the study left it. The kn/fejer/quotient modules are exact
arithmetic with tested theorem constants — the mechanization of the
projection *theorems* themselves (the talon-lean 16 933-line program) is
the next Qed milestone, priced but not attempted here.

## The tests

- `binary-jolt-codec`: 29 tests — every codec roundtrips, every
  non-canonical form rejected, the concentrated tail measured under half
  of fixed width, the narrow lanes never widened in DRAM, the compaction
  compounding across rounds, the audit's three levers priced.
- `binary-jolt-kestrel`: 45 tests — the FIPS-197 and NIST CTR vectors,
  the ring identities (commutativity, distributivity, the negacyclic
  reduction), the commit's determinism, linearity, binding, the honest
  opening verified and the tampered leaf rejected, the streaming MLE
  contraction against the dense evaluation, the ord-243 and Frobenius
  certificates of Φ243, the challenge set's mod-2 injectivity and exact
  cardinality, the four-lane interleave roundtrip, the conductor fold's
  linearity, the KN structure (1024 rows, 32 nonzeros per column), the
  completeness tail, the exact hypothesis checks, the Table 7 law's
  enforcement, the Fejér kernel's shape, the regime cutoffs, Theorem
  3.5's constants at the 2^-128 target, the exact dyadic verdicts, the
  exact quotient's roundtrip, the four-squares decompositions, both
  congruences, and Proposition 5.3's headroom — plus the wire roundtrip
  and its non-canonical rejections and the leaf digest's binding.
- `binary-jolt-planner`: 43 tests, including the ledger's decimal
  rendering and the exact within-target verdicts.

## The addendum: the k-layer folding, the mechanization, the parity run (2026-12-27)

The roadmap items the L1 spike priced are now landed on this branch
(`1465131`), tested on the 6vgem sandbox cell:

- **`folding.rs`** — the k-layer folding with the per-layer denominator
  reset, the piece the spike held as its roadmap item: k layers of
  commit → fold → reset at the `ColumnStream`/`AjtaiPublic` seam. The
  root is fixed before the Kane–Nelson projection `J` derives from its
  digest (Lemma 4.4's non-circularity order, enforced structurally);
  the reset hands the next layer a strict integer witness with its norm
  certified in the Table 7 direct scope; the verifier recomputes every
  identity itself — the A·leaf wall, the `J · lift(leaf)` congruence over
  the integers, the next-layer root binding from the handed-up witness.
  The norm ledger runs both ways with exact BigUint arithmetic: the
  reset's caps stay flat under the modulus at every layer count of the
  paper's 64-bit regime, while the unreset comparator crosses it — the
  Proposition 4.3 cliff at our own constants. The wire carries both
  modes (the reveal and the digest tail) through the Table 17 codecs.
  Eleven new tests: the honest k-layer proofs verify at k ∈ {1..3},
  tampered projections/leaves/roots rejected, the J-derivation's
  non-circularity, the ledger's flat profile and cliff, the two-pass
  commit's seam identity with the flat lane, and the wire roundtrips.

- **`BinaryJoltQed/Kestrel/`** — the mechanization the deep dive priced,
  now attempted and landed: `Fejer.lean` (the exact second-moment
  identity over the Rademacher hypercube by real induction — the engine
  under Lemma 3.4; Markov's inequality in its counting form as pure
  integer arithmetic; the three-regime classification with the paper's
  explicit constants), `Kn.lean` (the KN row action, the zero-bucketing
  moment instance reusing the Fejér engine, Theorem 3.8's constants
  decide-checked), and `Folding.lean` (the ledger's arithmetic both ways
  mirroring `folding.rs` exactly, Lemma 4.4's transcript order as an
  inductive state machine). Core-only Lean 4.36, zero `sorry`, zero
  custom axioms, `lake build` green (the standalone verification project;
  the full BinaryJoltQed tree imports them).

- **`kestrel_bench`** — the benchmark parity harness: their M-ladder
  cells (2^20..2^26 coordinates, the Lattice Jolt guest shapes) re-run
  on our lane beside our folding cells, with the paper's published
  constants carried as reference — Talon is not public and nothing
  claims to measure it. The four numbers per change; the witness a
  regenerating column stream, nothing the witness's size ever resident.
  The digest-tail wire at k = 3 lands in the 44 KiB class beside the
  paper's 59.8 KiB proofs — the same proof anatomy scale from opposite
  directions, now within a factor.

- `kn.rs`'s moment comment corrected to the exact identity
  (`E[‖Jw‖²] = 32·‖w‖²`) the Lean file mechanizes.

The tests: 89 green on the sandbox cell (29 codec + 60 kestrel, the
folding suite included). The honest costs stay in plain sight: the
commit runs scalar Rust ring arithmetic against the paper's vaes SIMD
(their 4.13 GB/s against our lane's cell timings in the parity JSON),
the round-by-round folding sumcheck transcript is carried as its
terminal claim (the elision the flat spike's precedent prices), and the
centered-lift uniqueness lemma rides the roadmap with the transcript.

## The kernel round — the engine's second cut

The engine round left a 1.2–1.6× per-core butterfly margin and priced the
next round: two-op shoup-mul scheduling, the B-pass reduce/transpose
overheads, and the MAC's u128 accumulation lanes. The round landed all
three, plus the two structural cuts the paper's own discipline names:

- **Two-op shoup scheduling** — the butterflies run in pairs with both
  quotients, both products, and both corrections interleaved, the two
  serial `q → q·p → subtract` chains overlapping instead of stacking.
- **The inv2 hoist** — the seven per-stage `2^{-1}` Shoup multiplies are
  gone from the inverse butterflies entirely: the overall `2^{-7}` scaling
  folds into the untwist constants (the paper's Table 14 note that the
  `gs`/`ct` pair "folds `d−1` into final twiddles"), one Shoup multiply
  per butterfly where three ran. The forward's difference path runs lazy
  in `[0, 4p)` — the fold the pre-round kernel paid, dropped; the sum
  path keeps its single conditional fold.
- **The deferred 116-bit MAC** — the u128 accumulation lanes are gone
  from every hot path: `mac_row` (two `vpmadd52` per eight coefficients
  where the u128 lane paid eight multiplies), the register-blocked
  `mac_row_blocked` (the band's scalar broadcasts against eight
  column-lanes — the paper's Algorithm 1 discipline), and the B-pass's
  `mac_soa_stream` (both operand sides in SoA, position lanes,
  register-resident accumulators). The end folds run the paper's own
  `2^52 ≡ 4c_r` identity, vectorized, the deferred lane pairs collapsing
  once per pass.
- **The SoA shuffle seam** — the packing passes' reduce/transpose cut:
  the 8×8 lane transpose as a 24-shuffle kernel (its semantics probed
  and pinned), the Crandall word reduction vectorized at the modulus's
  own boundary, and the element-major round trips between the transform
  and the MAC gone: the witness path packs once per eight columns
  (`commit_column_block`), the B-pass packs positions as lanes with the
  MAC consuming SoA directly.
- **One stream for the B columns** — the B-pass derives a witness
  column's `κℓ_g` positions from one AES counter stream (one key
  schedule instead of twenty), the flat indices running consecutively.
- **Hoists** — the Garner constants into the plan (rebuilt per recovery
  before), the VAES-512 key schedule out of the fill's chunk loop
  (eleven broadcasts per sixty-four keystream bytes before).

The round's one bug, found by widening the differentials and fixed
before landing: the vector end-fold used the deferred `hi` lane as a
`vpmadd52` **operand**, and the lane grows past the ISA's 52-bit
operand field after a few terms — the operands silently truncate. The
kernel now reduces `hi` mod `p` (the Crandall split) before it
multiplies, and the differential spans the full operand range the
accumulators really reach. The scalar fallback of the transpose — a
no-op on hosts without the IFMA pipeline — is a transpose now, and the
whole suite runs green in **both** dispatch modes (77 tests each).

The matrix on the 2-vCPU AVX-512 IFMA sandbox (the paper's cells ran on
a sixteen-thread Zen 5 host; the parity JSON carries the run's host
description): the ladder's aggregate throughput 310/375/555/440 MB/s at
2^20..2^26 — **the mid-ladder cells at 187–278 MB/s per core, crossing
the paper's own 258 MB/s per-core line at the 2^24 cell** (the same
binary measured 616 MB/s aggregate there on a quieter run of this
shared host — the noise band is the honest caveat, not a claim). The
small-cell end stays overhead-bound (per-column fixed costs against the
paper's sixteen-thread amortization), the 2^26 cell rides this host's
4 GiB memory wall, verify stays 0.37–2.96 ms across the ladder, and
the proofs hold the 44 KiB class unchanged. The labels that stay: the
`O(√M)` verify recompute (the flat-lattice boundary the paper itself
names), and the **prove path still runs the per-column discipline**
(129–138 ms at 2^20) — the opening's t_j recompute is the next
blocking target, priced and named.

The exactness culture held through the round: every fast path is
differentially tested against the scalar reference it replaced — the
paired butterflies and the inv2-hoisted inverse against the
direct-evaluation pin (now at full lane width; the narrow sample
ladder was masking the lazy regimes), the MAC lane pairs against the
u128 reference, the blocked commit against the per-column path, the
SoA B-pass against the streaming root, the vector end-fold against the
u128 fold across the full operand range, the vector reduce against
Barrett, and the shuffle transpose against the scalar transpose as an
involution.
