//! The Guan compiler's two witness lanes and their type discipline.
//!
//! The compiler separates the lanes the plan separates:
//!
//! - [`WitnessLane::Deterministic`] is **IVC for `P`**: the program's step
//!   statements are a pure function of the public input — the chain's
//!   public seed and the step index — so the verifier recomputes every
//!   statement from the [`StepSource`] instead of trusting the artifact's
//!   copy, and the driver never holds witness material at all. The
//!   reference source is [`SeededDigestSource`]: one Blake3 digest per
//!   step.
//! - [`WitnessLane::Streaming`] is **streaming NP**: each step's statement
//!   and witness arrive once, as [`StreamingInput`]; the driver captures
//!   the witness into host-only material (see [`crate::host`]) and the
//!   verifier takes the statements as the input's own claims — the
//!   io relation's soundness is the caller's per-step proof, the lane
//!   here only guarantees the composition.
//!
//! The drivers are distinct types ([`crate::driver::DeterministicIvc`] and
//! [`crate::driver::StreamingIvc`]); a lane's method on the other lane's
//! driver does not compile, and the artifact's lane is pinned and checked
//! at verification.

use crate::pcd::{StepStatement, DIGEST_BYTES};

/// The two witness lanes of the Guan IVC compiler.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WitnessLane {
    /// IVC for `P`: statements recompute from the public input.
    Deterministic,
    /// Streaming NP: statements and witnesses arrive once.
    Streaming,
}

impl WitnessLane {
    /// The lane's transcript discriminant.
    #[must_use]
    pub fn discriminant(self) -> u64 {
        match self {
            Self::Deterministic => 0,
            Self::Streaming => 1,
        }
    }

    /// The lane's label, for reports and annotations.
    #[must_use]
    pub fn label(self) -> &'static str {
        match self {
            Self::Deterministic => "deterministic-ivc-for-p",
            Self::Streaming => "streaming-np",
        }
    }
}

/// The source of the deterministic lane's statements: the pure function
/// `P`'s public part. One call per step; the driver and the verifier call
/// the same method, and the artifact's leaves must agree with it.
pub trait StepSource {
    /// The statement of step `step`.
    fn statement_at(&self, step: u64) -> StepStatement;
}

/// The streaming lane's one increment: the statement and the witness as
/// they arrive. The witness bytes are host-only material — they enter the
/// [`crate::host::PendingProverConfig`] buffer and never any artifact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamingInput {
    /// The arriving statement.
    pub statement: StepStatement,
    /// The arriving witness, opaque to the compiler.
    pub witness: Vec<u8>,
}

/// The reference deterministic source: `P` is "one digest per step" — the
/// statement of step `i` is `H(seed, i)` under Blake3. Cheap to recompute
/// per step on the verifier side, and enough to exercise the whole
/// composition discipline.
#[derive(Clone, Debug)]
pub struct SeededDigestSource {
    seed: [u8; DIGEST_BYTES],
}

impl SeededDigestSource {
    /// A source over a public seed.
    #[must_use]
    pub fn new(seed: [u8; DIGEST_BYTES]) -> Self {
        Self { seed }
    }

    /// The public seed.
    #[must_use]
    pub fn seed(&self) -> [u8; DIGEST_BYTES] {
        self.seed
    }
}

impl StepSource for SeededDigestSource {
    fn statement_at(&self, step: u64) -> StepStatement {
        let mut hasher = blake3::Hasher::new();
        let _ = hasher
            .update(b"guan-seeded-digest-source")
            .update(&self.seed)
            .update(&step.to_le_bytes());
        let digest = hasher.finalize();
        let mut io_digest = [0u8; DIGEST_BYTES];
        io_digest.copy_from_slice(digest.as_bytes());
        StepStatement {
            step,
            io_digest,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{SeededDigestSource, StepSource, WitnessLane};

    #[test]
    fn the_source_is_pure_in_the_step() {
        let source = SeededDigestSource::new([7u8; 32]);
        let first = source.statement_at(5);
        let second = source.statement_at(5);
        assert_eq!(first, second);
        assert_eq!(first.step, 5);
        assert_ne!(source.statement_at(5).io_digest, source.statement_at(6).io_digest);
    }

    #[test]
    fn the_lane_labels_are_distinct() {
        assert_ne!(WitnessLane::Deterministic.label(), WitnessLane::Streaming.label());
        assert_ne!(
            WitnessLane::Deterministic.discriminant(),
            WitnessLane::Streaming.discriminant()
        );
    }
}
