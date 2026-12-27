//! The error surface of the twist family's protocols.

use thiserror::Error;

/// A prover-side rejection.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// A member table's length is not a power of two, or the members'
    /// lengths disagree.
    #[error("the member shapes do not form one cube")]
    Shape,
    /// A member's length does not match its point's coordinates.
    #[error("a member length does not match its point")]
    InputLength,
    /// A residual does not vanish — no proof exists.
    #[error("a residual does not vanish")]
    NonVanishing,
    /// An allocation refused.
    #[error("the prover is out of memory")]
    Memory,
}

/// A verifier-side rejection.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum VerifierError {
    /// The proof's dimensions do not match the statement's.
    #[error("the proof's shape does not match the statement")]
    Shape,
    /// A message count disagrees with the claimed cube.
    #[error("the message count disagrees with the cube")]
    MessageCount,
    /// A round message breaks the sum-check's balance.
    #[error("a round message breaks the balance")]
    RoundMismatch,
    /// A final claim breaks the protocol's balance.
    #[error("a final claim breaks the balance")]
    ClaimMismatch,
}
