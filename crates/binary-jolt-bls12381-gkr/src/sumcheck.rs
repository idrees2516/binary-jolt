//! The layered GKR reduction of the field-tower netlist, over the shared kernel.

use crate::fp::step_netlist;
use crate::BLS12381_GKR_DOMAIN;
use binary_jolt_precompile_gkr::sumcheck as kernel;
use binary_jolt_precompile_gkr::{HonestWitness, Netlist, ProveError, Timings, VerifierError};

pub use kernel::{BoundaryProof, Challenger, LayerProof, Opening, Proof};
#[cfg(feature = "test-utils")]
pub use kernel::test_challenger;

/// Prove that the committed boundary follows the field multiplications.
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
    kernel::prove(challenger, &net, BLS12381_GKR_DOMAIN, log_instances, witness)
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
    kernel::prove_timed(challenger, &net, BLS12381_GKR_DOMAIN, log_instances, witness)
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
    kernel::verify(&net, BLS12381_GKR_DOMAIN, log_instances, proof, challenger)
}
