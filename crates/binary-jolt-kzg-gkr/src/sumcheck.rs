//! The layered GKR reduction of the field-kernel netlist, over the shared kernel.

use binary_jolt_precompile_gkr::sumcheck as kernel;
use binary_jolt_precompile_gkr::{HonestWitness, Netlist, ProveError, Timings, VerifierError};

use crate::kzg::step_netlist;
use crate::KZG_GKR_DOMAIN;

pub use kernel::{BoundaryProof, Challenger, LayerProof, Opening, Proof};
#[cfg(feature = "test-utils")]
pub use kernel::test_challenger;

/// Prove that the committed boundary follows the field multiplication.
///
/// # Errors
/// Returns the kernel's [`ProveError`] for a batch outside the admitted range or
/// a witness whose length does not match the batch.
pub fn prove<T: Challenger>(
    challenger: &mut T,
    log_instances: usize,
    witness: &HonestWitness,
) -> Result<Proof, ProveError> {
    let net: Netlist = step_netlist();
    kernel::prove(challenger, &net, KZG_GKR_DOMAIN, log_instances, witness)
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
    let net: Netlist = step_netlist();
    kernel::prove_timed(challenger, &net, KZG_GKR_DOMAIN, log_instances, witness)
}

/// Verify a reduction proof and return the opening on `Q`.
///
/// # Errors
/// Returns the kernel's [`VerifierError`] for a malformed proof, a sumcheck that
/// does not balance, or a claim inconsistent with the netlist.
pub fn verify<T: Challenger>(
    log_instances: usize,
    proof: &Proof,
    challenger: &mut T,
) -> Result<Opening, VerifierError> {
    let net: Netlist = step_netlist();
    kernel::verify(&net, KZG_GKR_DOMAIN, log_instances, proof, challenger)
}
