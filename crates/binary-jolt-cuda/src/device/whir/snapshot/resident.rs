//! Two-copy worker certificate authorization digest.

use binary_jolt_prover::continuation::worker_authorization_digest as prover_worker_authorization_digest;
use binary_jolt_verifier::snapshot::{SnapshotContext, SnapshotRequest};
use thiserror::Error;

use crate::device::budget::WORKER_AUTH_BYTES;

#[derive(Debug, Error)]
pub enum C2Error {
    #[error("C2 worker authorization digest or adjacency mismatch")]
    Authorization,
}

/// Computes the 32-byte domain-separated, length-framed SHA3-256 worker
/// authorization digest by calling the single prover owner.
pub fn worker_authorization_digest(
    context: &SnapshotContext,
    generation: u64,
    out: &SnapshotRequest,
    input: &SnapshotRequest,
    seals: &[[u8; 32]; 2],
) -> Result<[u8; 32], C2Error> {
    let digest = prover_worker_authorization_digest(context, generation, out, input, seals)
        .map_err(|_| C2Error::Authorization)?;
    debug_assert_eq!(digest.len() as u64, WORKER_AUTH_BYTES);
    Ok(digest)
}
