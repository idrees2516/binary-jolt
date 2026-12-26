# binary-jolt-kestrel

The KestrelF2 adapter lane: the flat-lattice commitment backend the
Kestrel deep dive scoped as the research bet, behind the commitment
interface as an alternative backend — selected per host class by the
same release-default policy machinery that alternates parameter sets
(`lane::release_lane`).

- **`flat`** — the flat unstructured Ajtai commitment over
  `R_q = Z_q[Y]/(Y^128+1)`, `q = 2^64−59`: O(1)-memory streaming commit
  from a 32-byte seed, the digit-decomposed root, the O(√M)
  fold-and-reveal opening, the verifier's O(κ·r) recompute (the
  verification wall, in plain sight), and the streaming MLE contraction.
  Binding: standard unstructured MSIS.
- **`conductor`** — the conductor-243 binary bridge: Φ243, the F2^162
  view, weight-40 mod-2-injective challenges, the four-lane S648
  packing, the exact integer fold.
- **`kn`** — the exact Kane–Nelson projections KN(32, 32, M) with
  Theorem 3.8's constants and the Table 7 law enforced: norm checks stay
  outside recursive wrappers.
- **`fejer`** — the Fejér three-regime machinery and Theorem 3.5's
  exact constants.
- **`quotient`** — Peregrine's single-field exact-quotient lifting:
  the integer ring quotient, four-squares slacks, the Falcon-512
  congruences, Proposition 5.3's headroom.
- **`seedstream`** — the seed-streamed expansion (AES-128 CTR and
  shake256): recomputation in cache beats DRAM bandwidth.
- **`wire`** — the canonical serialization through
  `binary-jolt-codec`'s Table 17 encodings.

`examples/lane_scorecard` reports the four numbers per change: prove,
verify, proof bytes, peak working set — plus the wire-codec audit and
the host-class policy pick.

The spike's honest scope is in `docs/reports/kestrel-adoptions.md`: the
k-layer folding with the denominator reset and the opening-time tail
selection are the roadmap items the deep dive priced.
