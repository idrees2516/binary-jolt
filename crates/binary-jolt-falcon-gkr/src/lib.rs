//! Falcon-512 lattice signature verification as a fixed netlist and its
//! layered GKR reduction over GF(2^128), the microlotus arithmetization
//! carried to the binary tower.
//!
//! This crate proves the verification statement of the Falcon-512 lattice
//! signature (the NIST post-quantum finalist) on Binary Jolt's constraint
//! system, the statement microlotus proves natively over `F_12289` — the
//! tiny-field lane the microlotus project built for lattice primitives —
//! here carried to the binary tower's integer constraints: the ring
//! identity `s1 = t - h * s2` in `Z_q[x]/(x^N + 1)` with the norm bound
//! `||s||^2 <= S`, all at the bit level over `F_2^128`, the BitZ lane of
//! the paper's integer arithmetic. The two lanes are complementary:
//! microlotus arithmetizes Falcon's small-prime arithmetic natively over
//! its odd-characteristic towers; this crate pays the bit-level cost so
//! the same proof rides the zkVM's one commitment.
//!
//! # The decomposition
//!
//! The ring identity is checked in the NTT domain: the negacyclic number
//! theoretic transform over `q = 12289` turns it into `N` independent
//! componentwise relations
//!
//! ```text
//! N(s1)_i + N(h)_i · N(s2)_i ≡ N(t)_i   (mod q),
//! ```
//!
//! each one small-integer arithmetic — the shape the shared kernel's
//! carry-checked sums serve. The netlist commits the four coefficient
//! vectors `h, t, s1, s2`, the twists and the Cooley-Tukey layers of the
//! four transforms, the pointwise products `P_i = N(h)_i · N(s2)_i` as
//! integers, and the norm chain; every check is a carry relation or an
//! AND-checked schoolbook product, the builder's primitives:
//!
//! * the twists and the butterflies' odd sides are `mulmod`-by-constant
//!   checks — the product's partials by the constant's bits, carry-save
//!   reduced, then the `q k + r` reduction with the quotient's partials;
//! * the butterflies' even sides check `a + b = t_e + eps q` with the
//!   correction bit `eps`, forced to the true carry by the layer's range
//!   check below `q`;
//! * the pointwise identity checks `P = N(h)_i · N(s2)_i` by the
//!   data-times-data schoolbook and
//!   `P + N(s1)_i = N(t)_i + kappa q` with the quotient `kappa`;
//! * the norm chain accumulates the squares with carry-checked sums whose
//!   intermediates are top-bit-checked — no thirty-two-bit wraparound —
//!   and closes with `sum + d = S`, `d`'s high bits checked zero, which
//!   forces `sum <= S` exactly.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as in
//! the other GKR crates. The returned [`Opening`] is an ordinary
//! multilinear evaluation of `Q`; authenticate it before accepting. No PCS
//! is supplied. The netlist soundness argument — an assignment passing
//! every check equals a correct Falcon verification — is recorded in this
//! crate's documentation and left to the Lean development for proof.

#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod falcon;
pub mod netlist;
pub mod params;
pub mod witness;

pub use binary_jolt_sha256_gkr::sumcheck::{Challenger, Opening, Proof, Timings};
pub use binary_jolt_sha256_gkr::witness::Boundary;
pub use binary_jolt_sha256_gkr::{ProveError, ShapeError, VerifierError, F128, MAX_LOG_INSTANCES};
pub use falcon::verify as verify_statement;
pub use falcon::{negacyclic_convolution, ntt, trace, FalconStatement, Generator, Layout, Trace};
pub use netlist::{boundary_words, netlist, netlist_for};
pub use params::{
    layer_twiddle, norm_bound, pow_mod, primitive_root, twist_twiddle, LOG_RING, NORM_BOUND_512, Q,
};
pub use witness::generate_honest;

/// The transcript domain label of the default ring, Falcon-512's.
pub const FALCON_GKR_DOMAIN: &[u8] = b"binary-jolt-falcon-gkr-v1";

/// The transcript domain label of a ring of `2^log_ring` coefficients.
#[must_use]
pub fn domain_for(log_ring: usize) -> Vec<u8> {
    format!("binary-jolt-falcon-gkr-v1-{log_ring}").into_bytes()
}

/// Prove that the committed boundary follows the default ring's Falcon
/// verification netlist, Falcon-512's.
///
/// Bind the commitment digest to the challenger before calling. The proof
/// opens `Q` at the point returned by [`verify`]; the caller authenticates
/// the value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range or a
/// witness whose length does not match the batch.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &binary_jolt_sha256_gkr::witness::HonestWitness,
) -> Result<Proof, ProveError> {
    prove_for(LOG_RING, challenger, log_instances, witness)
}

/// Prove on a smaller ring's netlist, the tests' and the benchmarks' entry.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range or a
/// witness whose length does not match the batch.
pub fn prove_for<T: Challenger>(
    log_ring: usize,
    challenger: &mut T,
    log_instances: usize,
    witness: &binary_jolt_sha256_gkr::witness::HonestWitness,
) -> Result<Proof, ProveError> {
    binary_jolt_sha256_gkr::sumcheck::prove_netlist(
        challenger,
        log_instances,
        &netlist_for(log_ring),
        &domain_for(log_ring),
        &witness.boundary.words,
    )
}

/// Verify a reduction proof of the default ring and return the opening on
/// `Q`.
///
/// Bind the same commitment digest to the challenger before calling.
/// Authenticate the returned [`Opening`] against the committed table
/// before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sumcheck that does
/// not balance, or a claim inconsistent with the netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    verify_for(LOG_RING, log_instances, proof, challenger)
}

/// Verify a reduction proof of a smaller ring's netlist.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sumcheck that does
/// not balance, or a claim inconsistent with the netlist.
pub fn verify_for<T: Challenger>(
    log_ring: usize,
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    binary_jolt_sha256_gkr::sumcheck::verify_netlist(
        log_instances,
        &netlist_for(log_ring),
        &domain_for(log_ring),
        proof,
        challenger,
    )
}
