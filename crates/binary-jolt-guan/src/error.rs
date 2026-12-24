//! The error surface of the Guan IVC compiler.

use thiserror::Error;

/// A prover-side (driver-side) rejection.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum ProveError {
    /// A witness lane's method was called on the other lane's driver.
    #[error("the witness lane does not match the driver")]
    LaneMismatch,
    /// A streaming-lane push would push the retained host material past its
    /// budget; the driver refuses instead of dropping material silently.
    #[error("the streaming witness budget is exhausted")]
    WitnessBudget,
    /// An adoption is malformed: a non-single frontier, a gap or overlap
    /// against the chain's covered interval, or a lane mismatch.
    #[error("the adopted message does not continue this chain")]
    BadAdmission,
    /// A statement arrived for a step that is not the chain's next.
    #[error("the statement's step is not the chain's next step")]
    StatementStep,
    /// The admission nesting exceeds the codec's depth bound.
    #[error("the admission nesting exceeds the codec's bound")]
    AdmissionDepth,
    /// An encoded artifact carries host-only material: the leak guard's
    /// canary matched inside the bytes.
    #[error("host-only material leaked into an encoded artifact")]
    HostLeak,
}

/// A scheduler-side rejection: the online merge bookkeeping was misused.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum SchedulerError {
    /// An open segment does not start where the chain currently stands.
    #[error("the open segment does not continue the covered interval")]
    OpenStart,
    /// An open segment is empty or degenerate.
    #[error("the open segment is empty")]
    OpenEmpty,
    /// An open segment's height exceeds the supported bound.
    #[error("the open segment's height exceeds the supported bound")]
    OpenHeight,
}

/// A verifier-side rejection.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum VerifierError {
    /// The artifact's counts do not line up with the scheduler's replay.
    #[error("the artifact's shape does not match the replay")]
    Shape,
    /// A leaf's step does not continue the covered interval.
    #[error("a leaf's step does not continue the interval")]
    StepOrder,
    /// A deterministic-lane leaf disagrees with its recomputed statement.
    #[error("a leaf statement disagrees with the source")]
    LeafMismatch,
    /// A receipt count disagrees with the scheduler's merge events.
    #[error("the receipt count disagrees with the merges")]
    ReceiptCount,
    /// A receipt's pinned fields disagree with the replay's frontier.
    #[error("a receipt's fields disagree with the replay")]
    ReceiptMismatch,
    /// A receipt's challenge is not the one the fold inputs derive.
    #[error("a receipt's challenge does not derive from its inputs")]
    ReceiptChallenge,
    /// A receipt's parent claim is not the one the fold algebra gives.
    #[error("a receipt's parent claim does not fold from its children")]
    ReceiptParent,
    /// A receipt carries an unsupported security-basis annotation.
    #[error("a receipt's security basis is not the scheme's")]
    BasisMismatch,
    /// The frontier the replay builds is not the artifact's.
    #[error("the replayed frontier does not match the artifact")]
    FrontierMismatch,
    /// The final transcript digest is not the artifact's public digest.
    #[error("the public digest does not match the transcript's")]
    DigestMismatch,
    /// A witness lane is missing its verifier input: the deterministic
    /// lane needs a source, the streaming lane takes none.
    #[error("the verifier's inputs do not match the witness lane")]
    LaneMismatch,
    /// Host-only material appeared where an artifact's bytes are verified.
    #[error("host-only material appeared in the artifact's bytes")]
    HostLeak,
    /// The codec's bytes are malformed: a truncated or impossible
    /// encoding.
    #[error("the artifact's encoding is malformed")]
    Codec,
}
