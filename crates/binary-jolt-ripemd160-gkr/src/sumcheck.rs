//! The layered GKR reduction of the RIPEMD-160 compression netlist, over the
//! shared kernel.
//!
//! One batch of `2^n` compressions shares one boundary table
//! `Q(instance, word, bit)`, zero-padded to 256 words per instance. The reduction
//! is the kernel's ([`binary_jolt_precompile_gkr::sumcheck`]) with this circuit's
//! fixed netlist, this crate's domain label and its 186-word rows.

use binary_jolt_precompile_gkr::sumcheck as kernel;
use binary_jolt_precompile_gkr::netlist::Netlist;
use binary_jolt_precompile_gkr::{HonestWitness, ProveError, Timings, VerifierError};

use crate::ripemd160::netlist as ripemd160_netlist;
use crate::RIPEMD160_GKR_DOMAIN;

pub use kernel::{BoundaryProof, Challenger, LayerProof, Opening, Proof};
#[cfg(feature = "test-utils")]
pub use kernel::test_challenger;

/// Prove that the committed boundary follows the RIPEMD-160 compression.
///
/// Bind the commitment digest to the challenger before calling. The proof opens `Q`
/// at the point returned by [`verify`]; the caller authenticates the value.
///
/// # Errors
/// Returns the kernel's [`ProveError`](crate::ProveError) for a batch outside the
/// admitted range or a witness whose length does not match the batch.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    let net = ripemd160_netlist();
    kernel::prove(
        challenger,
        &net,
        RIPEMD160_GKR_DOMAIN,
        log_instances,
        witness,
    )
}

/// Prove, returning the phase timings of the run.
///
/// # Errors
/// Returns the same errors as [`prove`].
pub fn prove_timed<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<(Proof, Timings), ProveError> {
    let net = ripemd160_netlist();
    kernel::prove_timed(
        challenger,
        &net,
        RIPEMD160_GKR_DOMAIN,
        log_instances,
        witness,
    )
}

/// Verify a reduction proof and return the opening on `Q`.
///
/// Bind the same commitment digest to the challenger before calling. Authenticate
/// the returned [`Opening`] against the committed table before accepting.
///
/// # Errors
/// Returns the kernel's [`VerifierError`](crate::VerifierError) for a malformed
/// proof, a sumcheck that does not balance, or a claim inconsistent with the
/// netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    let net: Netlist = ripemd160_netlist();
    kernel::verify(&net, RIPEMD160_GKR_DOMAIN, log_instances, proof, challenger)
        .map_err(VerifierError::from)
}
