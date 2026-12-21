//! Fixed BLAKE2s compression netlist and its layered GKR reduction over GF(2^128).
//!
//! This crate holds the next item the book's precompile design owes
//! (`docs/book/src/future/precompiles.md`): the fixed BLAKE2s compression netlist,
//! the second consumer of the family template `binary-jolt-sha256-gkr` generalized
//! past its 256-word boundary table. The record commits the four sums of every G
//! call — 320 words, 10,240 advice bits, the book's own figure — and the circuit
//! checks every sum by carry relations instead of computing it, through the shared
//! builder of [`binary_jolt_sha256_gkr::builder`].
//!
//! # Model
//!
//! The netlist follows the model of [`binary_jolt_sha256_gkr`]: a batch of `2^n`
//! compressions, one committed boundary table `Q(instance, word, bit)` (LSB-first)
//! per witness, an instance point sampled after commitment, and a reduction whose
//! returned claims the caller authenticates with its commitment scheme. The
//! boundary rows 355 words, so the table zero-pads to 512 words — fourteen word
//! coordinates — where SHA-256's 208 words padded to 256; the generalized
//! reduction serves both through the shared crate's family-generic entry points.
//!
//! # Reduction
//!
//! [`prove`] reduces "the committed boundary follows the BLAKE2s compression" to one
//! opening on `Q`, delegating to `binary_jolt_sha256_gkr::sumcheck`'s
//! family-generic core with this crate's netlist and domain label. Per layer one
//! cubic sumcheck over (instance, gate) indices with a weight table that mixes the
//! residual zero-tests of the layer's check gates with the claims absorbed from the
//! layers above; after the bottom layer one quadratic sumcheck collapses the
//! boundary claims into the returned point opening. The round computation —
//! table folding with the RMFE-packed AND kernel riding the zeroth round — is the
//! shared crate's, with the measurements its report records.
//!
//! # Security
//!
//! The reduction is a completeness- and soundness-critical protocol without a
//! Fiat-Shamir analysis: the [`Challenger`] contract is the caller's, as in the
//! Keccak GKR. The returned [`Opening`] is an ordinary multilinear evaluation of
//! `Q`; authenticate it before accepting. No PCS is supplied. The netlist soundness
//! argument (an assignment passing every check equals the honest compression) is
//! recorded in this crate's README and left to the Lean development for proof.

#![deny(missing_docs)]
#![warn(clippy::match_same_arms, clippy::unnecessary_wraps)]

pub mod blake2s;
pub mod witness;

pub use binary_jolt_sha256_gkr::sumcheck::{Challenger, Opening, Proof, Timings};
pub use binary_jolt_sha256_gkr::witness::Boundary;
pub use binary_jolt_sha256_gkr::{ProveError, ShapeError, VerifierError, F128, MAX_LOG_INSTANCES};
pub use blake2s::{compress, digest, netlist, BOUNDARY_WORDS, IV};
pub use blake2s::{ADVICE_BITS, ADVICE_WORDS};
pub use witness::{generate_honest, CompressInput, HonestWitness};

/// The transcript domain label, distinct from the SHA-256 family's.
pub const BLAKE2S_GKR_DOMAIN: &[u8] = b"binary-jolt-blake2s-gkr-v1";

/// Prove that the committed boundary follows the BLAKE2s compression.
///
/// Bind the commitment digest to the challenger before calling. The proof opens `Q`
/// at the point returned by [`verify`]; the caller authenticates the value.
///
/// # Errors
/// Returns [`ProveError`] for a batch outside the admitted range or a witness whose
/// length does not match the batch.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    binary_jolt_sha256_gkr::sumcheck::prove_netlist(
        challenger,
        log_instances,
        &netlist(),
        BLAKE2S_GKR_DOMAIN,
        &witness.boundary.words,
    )
}

/// Prove, returning the phase timings of the run.
///
/// The same reduction as [`prove`], with [`Timings`] for the host-calibration
/// measurements the book's open items ask for; the instrumentation observes no
/// challenges and changes no messages.
///
/// # Errors
/// Returns the same errors as [`prove`].
pub fn prove_timed<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<(Proof, Timings), ProveError> {
    binary_jolt_sha256_gkr::sumcheck::prove_timed_netlist(
        challenger,
        log_instances,
        &netlist(),
        BLAKE2S_GKR_DOMAIN,
        &witness.boundary.words,
    )
}

/// Verify a reduction proof and return the opening on `Q`.
///
/// Bind the same commitment digest to the challenger before calling. Authenticate
/// the returned [`Opening`] against the committed table before accepting.
///
/// # Errors
/// Returns [`VerifierError`] for a malformed proof, a sumcheck that does not
/// balance, or a claim inconsistent with the netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    binary_jolt_sha256_gkr::sumcheck::verify_netlist(
        log_instances,
        &netlist(),
        BLAKE2S_GKR_DOMAIN,
        proof,
        challenger,
    )
}
