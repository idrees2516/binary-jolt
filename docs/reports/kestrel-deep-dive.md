# The Kestrel deep dive: flat-lattice commitments against our WHIR stack

This report records the deep read of *Birds of a Feather Fold Together*
(IACR ePrint 2026/3585, Prashanth Ramakrishna, Strobe Labs, December 2026)
against our stack on the morning after the WHIR parameter-set succinctness
upgrade. The paper introduces Kestrel — a transparent, non-recursive
multilinear polynomial commitment scheme from standard unstructured
Module-SIS — with its Falcon aggregator (Peregrine), its binary-field
lane (KestrelF2), and its pure-Rust workspace (Talon), and it benchmarks
the whole family at hardware parity against Akita, Lattice Jolt, Aerie,
RoKoko, WHIR, Flock/Ligerito and FRI-Binius on a single Zen 5 host.

The paper's conclusion names us explicitly: tightening its worst-case
conductor-1944 trinomial bounds would make two-prime KestrelF2 "a
natural companion for binary-field zkVMs such as Binary Jolt". This
report is our answer to that sentence.

## The paper's claims, verified by reading

Two walls bound every succinct lattice commitment: shortness
certification without central-limit heuristics, and folding compression
without the 2^k − 1 denominator wall. The paper breaks both:

- **Exact modular projections.** A shift-uniform Fejér small-ball lemma
  stated directly on Z_q replaces Gaussian approximation; dense Bin1
  gets a CLT-free modular soundness theorem over every modulus q ≥ 2
  (settling RoKoko's open scaling conjecture), and block-sparse
  Kane–Nelson matrices KN(32, 32, M) — 1024 rows, 32 nonzeros per
  column, half the randomness of dense Bin1 — get exact 2^-128 bounds
  through a three-regime template (peaked / spread / short). Composed
  Kronecker chains KN(ℓ) cut projection verification to O(M^(1/ℓ))
  with zero union-bound loss across blocks.
- **The Orthus v1 cautionary tale.** A two-sparse witness holds pass
  probability (7/8)^256 = 2^-49.3 under the dense-Bin1 infinity-norm
  check — 79 bits lost — and a four-sparse witness rules out any
  256-row ℓ∞ bound at γ ≥ 1/2 outright. The first version of Orthus
  shipped exactly that heuristic. This is the discipline reminder for
  every conjectured bound in the field, ours included.
- **The denominator reset.** The layer's commitment root is sent before
  the projection is sampled, so relaxed MSIS binding pins a unique
  centered lift independent of the projection; the projection theorem
  then certifies the lift's norm and hands the layer above a strict
  integer witness with denominator one. Extracted norms stay flat —
  log2 β_ext caps at 26.9 with the reset, against 72.4 at k = 2 and
  142.2 at k = 3 without (overflowing our-class 64-bit moduli).
- **The proof-size floor.** Folklore 1 (Proposition 4.7): any
  non-recursive, linearly folded MSIS scheme hits an AM-GM fixed-point
  floor of roughly 90–115 KiB over a 64-bit ring and 35–41 KiB over a
  32-bit ring, regardless of folding depth or schedule. Kestrel-Tucked's
  commitment nodes and opening leaf land at 41.6 KiB, directly on the
  floor; the remaining 17.6 KiB pays the non-recursive sumchecks
  (10.5) and the CLT-free projections (7.1).
- **The two tails.** The outer commitment encodes no opening schedule,
  so the same bytes open through Kestrel-Fanned (direct 64-bit tail,
  5.94 ms verification at M = 2^28 on 16 threads) or Kestrel-Tucked
  (limb-bridged 32-bit tail, 59.1 KiB proofs). Committing is one
  sequential pass in O(1) working memory from a 32-byte seed —
  zero-byte commitment keys, no global NTTs.
- **The mechanization.** Every projection theorem and concrete 2^-128
  parameter is mechanized in Lean 4 (talon-lean: 32 files, 16,933
  lines, zero sorrys, zero custom axioms) — the model our BinaryJoltQed
  directory should grow toward.

## The numbers against ours

Our side: the measured InstaBox cells of the WHIR set-switch lane
(4 vCPU, 7.8 GiB). Their side: the Zen 5 16-vCPU host. Structural
reading, not clock-for-clock:

| System / cell | Proof | Verify | Peak RAM | Security basis |
| --- | --- | --- | --- | --- |
| Ours: r6-t1 t=20 committed (1M cyc) | 112.7 KiB | 1.21 ms | 1.00 GiB | 2^-128 ledger, conjectured Johnson |
| Ours: r6-t1 t=20 public mode | 89.6 KiB | 1.08 ms | 0.99 GiB | same |
| Ours: r6-t1 t=22 (8 GiB codeword) | 123.2 KiB | 1.29 ms | 6.79 GiB | same |
| Ours: r5-t1 t=23 | 137.6 KiB | 1.34 ms | 7.25 GiB | same |
| Lattice Jolt + Kestrel-Tucked 2^22 | 89.2 KB | 10.1 ms 16t | 0.87 GiB | MSIS 128.5b PQ |
| KestrelF2(2,3) Tucked, 2.72B bits | 59.8 KiB | 7.51 ms 16t | 0.66 GiB | MSIS 184/129b PQ, universal |
| Kestrel-Tucked κ=5 standalone 2^28 | 59.1 KiB | 8.68 ms 16t | 1.30 GiB | MSIS 128.5b PQ |
| WHIR 128b PQ Johnson 2^28 | 285.7 KiB | 0.83 ms | 25.51 GiB | conjectured Johnson |

Three structural reads:

1. **Proof size.** The lattice route holds the provable-security
   corner outright: 59–60 KiB with MSIS Core-SVP certificates against
   our 112.7 KiB committed tier on the conjectured bound — and the hash
   family's own provable alternative (unique decoding radius) runs
   287–691 KB. The paper's security-slope law: +18 PQ bits costs
   Kestrel-Tucked 5.8 KiB because MSIS rank scales only the short outer
   commitment, while every soundness bit in a Reed–Solomon IOPP comes
   from Merkle queries and inflates proofs 2.4×.
2. **Memory.** Their provers hold 0.66–1.30 GiB at 1.3–2.1× the raw
   witness; our r6-t1 tier carries a 2 GiB level-0 codeword at t=20 and
   meets the 8 GiB codeword frontier at t=22 with 6.8 GiB resident.
   The streamed-host policy we exported for hosts that stream more
   than 8 GiB codewords is a constraint that does not exist on the
   flat-lattice side: O(1)-memory committing from a seed has no
   frontier to refuse cells at.
3. **Verification.** Our 1.21–1.34 ms band keeps the one axis we
   clearly win. Their Fanned tail runs 5.94 ms and Tucked 8.68 ms on
   sixteen threads; their own conclusion names the O(√M) algebraic
   verifier wall as the first of the two boundaries left between flat
   lattices and hash IOPPs.

And the wire-anatomy comparison for our residual study: our 112.7 KiB
committed proof decomposes into roughly 75.7 KiB trace opening (the
parameter set's term, already minimized by r6-t1), 23.1 KiB
committed-program static opening (the public-mode lever, measured), and
a 13.9 KiB floor of outer constraint sumchecks and round records. Their
59.1 KiB proof decomposes into 41.6 KiB nodes-plus-leaf on their floor,
10.5 KiB sumchecks, 7.1 KiB projections. Our trace term is the size of
their entire proof; our floor is the size of their sumcheck-plus-
projection overhead. The two systems have converged on similar overhead
scales from opposite directions — the remaining distance is the
commitment mechanism itself.

## What we take from it, ranked

- **L2 — the wire-codec audit (now, zero risk).** Their Table 17
  techniques attack exactly our 13.9 KiB floor class: degree-0 lift
  elision where a serialized constant coefficient is determined by an
  already-verified scalar; a 32-byte shake256 leaf-chunk digest
  replacing multi-KiB commitment nodes before the leaf challenge;
  ZigZag plus adaptive Golomb-Rice on short signed integer vectors.
  Wire-only levers, no soundness content, compounding across every
  tier we ship.
- **L3 — the streaming discipline (low effort).** Seed-streamed vaes
  matrix expansion inside L2 rather than 10–120 MiB of keys from DRAM;
  narrow witnesses never widened to 64-bit in DRAM; active-prefix
  compaction across sumchecks. The paper notes this is the same
  DRAM-bandwidth bet our architecture already makes for virtual trace
  columns — the discipline transfers.
- **L4 — the Qed program (methodology).** Mechanize the per-phase
  2^-128 ledger accounting our soundness certificate certifies by
  replay as Lean lemmas, with talon-lean as the model and the Fejér
  three-regime template as the style guide. The Orthus v1 79-bit break
  is the paired lesson for our conjectured-Johnson reliance.
- **L1 — the KestrelF2 backend lane (the research bet).** The only
  route we have seen to halve our proof size while holding 128-bit
  post-quantum security under a provable assumption, and it dissolves
  the codeword-DRAM host classes entirely. The engineering is real:
  their binary lane commits over the conductor-243 rings with S_648
  packing and 15-bit RNS primes against our F_2^128 tower, and their
  Talon is pure Rust with drop-in adapters for Lattice Jolt and Aerie
  front-ends — the pattern to copy is the adapter seam behind our
  existing commitment interface, so the same release-default policy
  machinery that selects parameter sets per host envelope selects
  backend per host class.
- **L5 — lane-level (SHRINCS/Falcon).** Peregrine's single-field
  exact-quotient lifting (61.3 KiB / 73K sig/s / 5.88 ms epoch verify
  at 32K) is the bar for our aggregation lanes, and the Table 7 law
  holds everywhere: keep norm checks outside recursive commitments —
  LaBRADOR-family provers paid 6–9% with the projection outside
  recursion, Orthus paid 1.66–1.80× with it inside and OOM'd at 64K.

What we do **not** adopt: a full backend swap now (our verification tier
is a shipped advantage; the posture is a portfolio decision, not a
correctness fix), recursion-class lattice machinery (the paper's own
tables show the flat route dominating it on our axes), and the
statics-rate study stays closed as the study left it — the
fused-auxiliary mechanism is the lattice analog of what our
public-mode lever already removes outright.

## Future directions

The design pattern worth internalizing is their opening-time tail
selection — one commitment, two proofs, the choice deferred to the
verifier's budget. Our release default already encodes a working-set
policy over parameter sets; the natural evolution is a release in which
the same trace opens through the hash backend for the sub-2 ms
verification tier or through a lattice backend for the sub-60 KiB
proof and sub-GiB memory tier, selected by the same policy machinery.
Their roadmap is aimed at us (two-prime KestrelF2 universal extraction
at full streaming speed), and their two open boundaries — the 35–41 KiB
linear-MSIS floor and the O(√M) verifier wall, with the explicit
question of whether any single transparent scheme crosses both — are
the field's frame for the next few release cycles. On the folding side,
the paper prices our Symphony thread's remaining costs exactly: dense
JL blocks needing roughly 1 MB of public randomness to check norms,
and an external decider for final succinctness; its KN(ℓ) chains attack
both (fourfold sparser columns, halved randomness, provable bounds),
with end-to-end folding integration left as future work — the concrete
entry point if we resume that line.

## Next steps

1. Wire-codec audit of our floor against the paper's Table 17
   techniques, measured with the standard four-numbers-per-change
   bench discipline.
2. A BinaryJoltQed milestone stating the per-phase 2^-128 ledger
   bound as a Lean lemma.
3. A scoped KestrelF2 adapter lane behind our commitment interface,
   the F_2^162 packing bridge as the first engineering spike.
4. A benchmark-parity run of their Lattice Jolt cells on a
   sixteen-core host when Talon drops, feeding the same matrix
   pipeline the WHIR upgrade used.
5. The KN(ℓ)-in-folding study on the backlog with the paper's
   projection duality as the placement guide: KN(2) on large outer
   witnesses, Bin1 inside compact tails.
