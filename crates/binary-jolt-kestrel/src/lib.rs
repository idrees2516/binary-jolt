//! The KestrelF2 adapter lane: the flat-lattice commitment backend the deep dive
//! scoped as the research bet, brought up behind our commitment interface as an
//! alternative backend the way we already alternate parameter sets.
//!
//! The paper is *Birds of a Feather Fold Together* (IACR ePrint 2026/3585):
//! Kestrel — a transparent, non-recursive multilinear polynomial commitment from
//! standard unstructured Module-SIS, its Falcon aggregator Peregrine, its binary
//! lane KestrelF2, and its pure-Rust workspace Talon. This crate is our first
//! engineering spike of that lane, the depth-first cut of the deep dive's
//! next-step three: the F2^162 packing bridge, behind the adapter seam.
//!
//! # The lane
//!
//! - **[`flat`]** — the flat unstructured Ajtai commitment over
//!   `R_q = Z_q[Y]/(Y^128 + 1)` with `q = 2^64 − 59`: the witness matrix
//!   committed column-by-column under a seed-streamed flat matrix
//!   `A ∈ R_q^{κ×r}` (Lemma 4.1), the root `u = B·vec(b_T)` compressing the
//!   digit decomposition through a second flat matrix, and the O(√M) opening:
//!   the leaf column of `r ≈ √M` ring elements the fold leaves, the
//!   verifier's one O(κ·r) pass recomputing `A·w*` — the algebraic
//!   O(√M) verification wall of the paper's second boundary, held here in
//!   its exact shape.
//! - **[`conductor`]** — the binary-field bridge: the conductor-243 ring
//!   `R(3) = Z[X]/(Φ243)` with `Φ243 = X^162 + X^81 + 1`, its F2^162 view
//!   (Lemma 5.6: Φ243 irreducible over F2, so `R(3)/2R(3) ≅ F2^162`), the
//!   weight-40 mod-2-injective challenge set with signs derived from the sorted
//!   support, the operator-norm admissibility cap, and the four-lane packing
//!   into the S648 superring's interleaved 648-bit form — the packing bridge
//!   of the first engineering spike.
//! - **[`kn`]** — the exact Kane–Nelson projections: `KN(32, 32, M)` — 1024
//!   rows, 32 nonzeros per column, fourfold sparser columns and half the
//!   randomness of dense Bin1 — with Theorem 3.8's exact 2^-128 bounds
//!   (`‖Jw‖₂ ≤ 11‖w‖₂`, `‖Jw mod q‖₂ > √5·θ` at `θ ≤ q/56 000`) and the
//!   Kronecker chains `KN(ℓ)` of Theorem 3.14, plus the Table 7 engineering
//!   law as an enforced scope: **norm checks stay outside recursive
//!   wrappers**.
//! - **[`fejer`]** — the Fejér three-regime machinery the whole exactness
//!   culture rests on: the shift-uniform Fejér small-ball lemma (Lemma 3.4),
//!   the regime classification (peaked / spread / short) with explicit
//!   constants, and Theorem 3.5's parameter calculator for dense Bin1 — the
//!   style guide for stating bounds so they can be mechanized.
//! - **[`quotient`]** — the single-field exact-quotient lifting of
//!   Peregrine: commit the integer quotient over one field and prove the
//!   congruence plus norm in one sumcheck — the four-squares slacks, the
//!   Falcon-512 relation's shape (p = 12289, R512, β²_F), and Proposition
//!   5.3's headroom condition `36·β₁² < q`.
//! - **[`seedstream`]** — the streaming discipline: the seed-streamed
//!   expansion of the flat matrices from one 32-byte seed — the paper's
//!   Talon (vaes): here a hardware AES-128 counter stream (AES-NI/VAES-512,
//!   byte-identical to the FIPS-197 core it is differentially tested
//!   against) and a shake256 stream behind one trait, expanding ring
//!   element columns inside cache, never materializing the 10–120 MiB of
//!   keys from DRAM.
//! - **[`rns`]** — the arithmetic engine: the paper's Appendix B.2 residue
//!   number system over its own 50-bit fully-splitting NTT primes, the
//!   Shoup-domain negacyclic transforms on the AVX-512 IFMA units (eight
//!   transforms per register, `vpmadd52` pairs), the centered Garner
//!   recovery and the Crandall fold into `R_q` — the exactness contract
//!   the lane's commit and verify paths ride, regime-selected by the
//!   declared bound the way the paper's Table 15 does.
//! - **[`lane`]** — the host-class policy seam: the release-default
//!   machinery that already selects parameter sets per codeword envelope
//!   (`working_set_id` / `working_set_id_streamed`) extended one level up —
//!   **the same policy machinery selects hash versus lattice per host class**,
//!   with the flat lane's O(1)-memory committing dissolving the codeword
//!   envelope the host classes managed.
//! - **[`folding`]** — the k-layer folding with the per-layer denominator
//!   reset, the paper's Section 4.2 protocol: the single-layer reduction of
//!   knowledge composed `k` times at the [`ColumnStream`]/[`AjtaiPublic`]
//!   seam — commit first, then the Kane–Nelson projection from the root's
//!   digest (Lemma 4.4's non-circularity order), then the strict integer
//!   witness handed up with its norm certified in the direct scope — the
//!   norm ledger flat with the reset against the unreset comparator's
//!   modulus cliff, both computed exactly.
//! - **[`wire`]** — the canonical wire serialization of the lane's proofs:
//!   the Table 17 codecs through the `binary-jolt-codec` crate — signed
//!   bit-packing for uniform-width vectors, ZigZag plus adaptive
//!   Golomb-Rice for the concentrated tails, the leaf-chunk digest binding
//!   the final layer, and degree-0 lift elision on the determined fields.
//!
//! # Security
//!
//! The lane's binding rests on standard unstructured MSIS over the flat
//! seed-expanded matrices (Lemma 4.1: any collision with both norms ≤ β yields
//! an MSIS_{κ,L,q,2β} solution) — the most conservative lattice bet
//! available: standard, unstructured, no trees, no vSIS — but a different bet
//! than our hash-only stack. The projection theorems' constants here are
//! exact and the hypothesis checks are arithmetic, not heuristics; what is
//! *not* done in this spike is the full k-layer folding protocol with its
//! denominator reset, which stays the roadmap item the deep dive priced.
//! Verification moves from our 1.2 ms band into the paper's 5.9–8.7 ms band:
//! the O(√M) verifier wall is structural, and this crate keeps it in plain
//! sight rather than hiding it behind a constant.

pub mod conductor;
pub mod fejer;
pub mod flat;
pub mod folding;
pub mod ring;
pub mod kn;
pub mod lane;
pub mod quotient;
pub mod rns;
pub mod seedstream;
pub mod wire;

pub use flat::{
    AjtaiParams, AjtaiPublic, ColumnStream, Commitment, FlatColumns, FoldChallenges, OpenError,
    Opening, OwnedColumns,
};
pub use folding::{
    FoldChallenge, FoldError, FoldingParams, FoldingProof, KestrelFolding, LayerBytes, LayerRecord,
    NormLedger, CHALLENGE_DIFFERENCE_SQUARED_NORM, CHALLENGE_SQUARED_NORM, MAX_LAYERS,
    RESET_GROWTH_SQUARED, UNRESET_FACTOR_SQUARED,
};
pub use kn::{KaneNelson, KnChain, Scope};
pub use lane::{CommitmentLane, HostClass, release_lane};
pub use seedstream::{AesCtr128, SeedStream, ShakeStream};
pub use rns::{RnsPlan, PRIMES, MAX_PRIMES, NTT_LEN};

/// The Kestrel core modulus: `q = 2^64 − 59` over `R_q = Z_q[Y]/(Y^128 + 1)`.
pub const RING_Q: u64 = (1_u64 << 63).wrapping_mul(2).wrapping_sub(59);
pub use ring::RING_DIM;
