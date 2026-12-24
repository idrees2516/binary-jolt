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
        StepStatement { step, io_digest }
    }
}

/// The Guan paper's benchmark workload as a step source: iterated
/// SHA-256 over a 32-byte state. The statement of step `i` carries the
/// state after `i + 1` iterations — `x_{i+1} = SHA-256(x_i)` from the
/// public seed — so the whole chain is one SHA-256 chain of `T` digests,
/// the workload the paper's implementation is competitive on.
///
/// The chain is a pure function of `(seed, step)`, but recomputing step
/// `i` from scratch costs `i` hashes. Callers walk the steps in order —
/// the driver pushes `0, 1, 2, …` and the verifier's walk replays the
/// same order — so the source keeps an internal cursor: a forward call
/// fast-forwards from the cursor, an exact hit returns the memoized
/// state, and a backward call recomputes from the seed. The cursor is
/// memoization only; two sources over one seed agree on every statement.
#[derive(Clone, Debug)]
pub struct Sha256ChainSource {
    seed: [u8; DIGEST_BYTES],
    cursor: std::cell::RefCell<Sha256Cursor>,
}

/// The memoization cursor: the next step to be hashed and the state that
/// stands there.
#[derive(Clone, Debug)]
struct Sha256Cursor {
    next_step: u64,
    state: [u8; DIGEST_BYTES],
}

impl Sha256ChainSource {
    /// A source over a public seed: step zero starts from the seed
    /// itself.
    #[must_use]
    pub fn new(seed: [u8; DIGEST_BYTES]) -> Self {
        Self {
            seed,
            cursor: std::cell::RefCell::new(Sha256Cursor {
                next_step: 0,
                state: seed,
            }),
        }
    }

    /// The public seed.
    #[must_use]
    pub fn seed(&self) -> [u8; DIGEST_BYTES] {
        self.seed
    }

    /// The state at `step`, computed from the seed with no memoization —
    /// the definition the cursor serves.
    #[must_use]
    pub fn state_from_scratch(&self, step: u64) -> [u8; DIGEST_BYTES] {
        let mut state = self.seed;
        for _ in 0..step {
            state = sha256_digest(&state);
        }
        state
    }

    /// The state at `step` through the cursor: forward calls hash
    /// forward from where the cursor stands, backward calls recompute
    /// from the seed.
    fn state_at(&self, step: u64) -> [u8; DIGEST_BYTES] {
        if let Ok(mut cursor) = self.cursor.try_borrow_mut() {
            if step >= cursor.next_step {
                while cursor.next_step < step {
                    cursor.state = sha256_digest(&cursor.state);
                    cursor.next_step += 1;
                }
                return cursor.state;
            }
        }
        // A backward call (or a contended cursor) recomputes from the
        // seed; the cursor is memoization only.
        self.state_from_scratch(step)
    }
}

impl StepSource for Sha256ChainSource {
    fn statement_at(&self, step: u64) -> StepStatement {
        let io_digest = self.state_at(step + 1);
        StepStatement { step, io_digest }
    }
}

/// One SHA-256 digest of a 32-byte input.
fn sha256_digest(input: &[u8; DIGEST_BYTES]) -> [u8; DIGEST_BYTES] {
    use sha2::Digest as _;
    let digest = sha2::Sha256::digest(input);
    let mut out = [0u8; DIGEST_BYTES];
    out.copy_from_slice(&digest);
    out
}

#[cfg(test)]
mod tests {
    use super::{SeededDigestSource, Sha256ChainSource, StepSource, WitnessLane};
    use crate::DIGEST_BYTES;

    #[test]
    fn the_source_is_pure_in_the_step() {
        let source = SeededDigestSource::new([7u8; 32]);
        let first = source.statement_at(5);
        let second = source.statement_at(5);
        assert_eq!(first, second);
        assert_eq!(first.step, 5);
        assert_ne!(
            source.statement_at(5).io_digest,
            source.statement_at(6).io_digest
        );
    }

    #[test]
    fn the_lane_labels_are_distinct() {
        assert_ne!(
            WitnessLane::Deterministic.label(),
            WitnessLane::Streaming.label()
        );
        assert_ne!(
            WitnessLane::Deterministic.discriminant(),
            WitnessLane::Streaming.discriminant()
        );
    }

    #[test]
    fn the_sha256_chain_matches_the_definition() {
        let source = Sha256ChainSource::new([0x2a; DIGEST_BYTES]);
        // Forward through the cursor, then against the definition.
        for step in [0u64, 1, 2, 7, 100] {
            let forward = source.statement_at(step);
            let scratch = source.state_from_scratch(step + 1);
            assert_eq!(forward.io_digest, scratch);
            assert_eq!(forward.step, step);
        }
        // A backward call recomputes from the seed and agrees too.
        let source = Sha256ChainSource::new([0x2a; DIGEST_BYTES]);
        let _ = source.statement_at(50);
        let backward = source.statement_at(3);
        assert_eq!(backward.io_digest, source.state_from_scratch(4),);
        // Distinct seeds and distinct steps give distinct statements.
        assert_ne!(
            source.statement_at(5).io_digest,
            Sha256ChainSource::new([0x2b; DIGEST_BYTES])
                .statement_at(5)
                .io_digest
        );
        assert_ne!(
            source.statement_at(5).io_digest,
            source.statement_at(6).io_digest
        );
    }

    #[test]
    fn two_sources_over_one_seed_agree() {
        let one = Sha256ChainSource::new([0x11; DIGEST_BYTES]);
        let other = Sha256ChainSource::new([0x11; DIGEST_BYTES]);
        // One cursor walks far forward; the other stays put; every
        // statement must still agree.
        for step in 0..64 {
            let _ = one.statement_at(step);
        }
        for step in [0u64, 1, 5, 32, 63, 70] {
            assert_eq!(one.statement_at(step), other.statement_at(step));
        }
    }
}
