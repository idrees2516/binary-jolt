//! The bounded proof-carrying-data relay.
//!
//! One chain adopting another's message nests the adopted material, and
//! the codec carries the nesting at most
//! [`MAX_ADMISSION_DEPTH`](crate::codec::MAX_ADMISSION_DEPTH) levels
//! deep. A relay — a chain of chains, each segment handed to the next
//! party — would overflow that bound linearly. The relay here keeps the
//! depth bounded instead: it flattens the composition by **rolling
//! over** — when the current chain's nesting approaches the bound, the
//! relay closes the chain into a standalone message, records it, and
//! continues a fresh chain whose origin is the closed interval's end.
//!
//! The relay's artifact is the flat log of the closed messages: every
//! message verifies standalone (each is an ordinary
//! [`IvcArtifact`](crate::IvcArtifact)), the intervals are contiguous,
//! and the relay's own public digest — a Blake3 cascade over the
//! messages' segments and claims, in order — is the O(1) claim the
//! whole relay publishes. Nothing the relay builds nests deeper than the
//! bound, and the relay runs for however many segments the lane
//! carries: the DAG shape, not the linear nest.
//!
//! The relay here drives the deterministic lane — the paper's IVC for
//! `P`, whose statements recompute from the source — so the verifier
//! re-derives every message's leaves from the same source over the
//! global step indices. The streaming lane's relay rides the same
//! rollover with the aggregation lane.

use crate::driver::{DeterministicIvc, IvcArtifact};
use crate::error::ProveError;
use crate::error::VerifierError;
use crate::host::CANARY_LEN;
use crate::pcd::{PcdMessage, DIGEST_BYTES};
use crate::scheduler::MergePolicy;
use crate::transcript::Transcript;
use crate::witness::{StepSource, WitnessLane};

/// How many nesting levels the relay leaves as headroom below the
/// codec's bound: the relay rolls its current chain over when its
/// material would nest deeper than the bound minus this.
const ROLLOVER_HEADROOM: u32 = 4;

/// The relay's finished artifact: the closed messages in order and the
/// relay's public digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayArtifact {
    /// The relay's domain bytes.
    pub domain: Vec<u8>,
    /// The deterministic lane's public seed.
    pub public_seed: [u8; DIGEST_BYTES],
    /// The closed messages, in relay order.
    pub messages: Vec<IvcArtifact>,
    /// The relay's public digest: the cascade over the messages'
    /// segments and claims.
    pub public_digest: [u8; DIGEST_BYTES],
}

/// The bounded PCD relay over the deterministic lane.
#[derive(Debug)]
pub struct PcdRelay {
    domain: Vec<u8>,
    public_seed: [u8; DIGEST_BYTES],
    canary: [u8; CANARY_LEN],
    policy: MergePolicy,
    current: DeterministicIvc,
    closed: Vec<IvcArtifact>,
}

impl PcdRelay {
    /// A relay over `domain` whose steps derive from `public_seed`,
    /// guarded by `canary`, starting at step zero.
    #[must_use]
    pub fn new(domain: &[u8], public_seed: [u8; DIGEST_BYTES], canary: [u8; CANARY_LEN]) -> Self {
        Self::resumed(domain, public_seed, canary, 0, MergePolicy::Eager)
    }

    /// A relay over `domain` continuing from `origin` under `policy` —
    /// the form that picks up where other messages ended.
    #[must_use]
    pub fn resumed(
        domain: &[u8],
        public_seed: [u8; DIGEST_BYTES],
        canary: [u8; CANARY_LEN],
        origin: u64,
        policy: MergePolicy,
    ) -> Self {
        Self {
            domain: domain.to_vec(),
            public_seed,
            canary,
            policy,
            current: DeterministicIvc::new_resumed(domain, public_seed, canary, origin)
                .with_policy(policy),
            closed: Vec::new(),
        }
    }

    /// Push the next step's statement onto the current chain, rolling
    /// over first when the current chain's nesting approaches the
    /// codec's bound.
    ///
    /// # Errors
    /// [`ProveError::StatementStep`] when the source's statement is not
    /// the chain's next step.
    pub fn push(&mut self, source: &dyn StepSource) -> Result<u64, ProveError> {
        self.roll_over_if_due();
        self.current.push(source)
    }

    /// Adopt a verified message onto the current chain, rolling over
    /// first when the current chain's nesting would cross the codec's
    /// bound.
    ///
    /// # Errors
    /// [`ProveError::AdmissionDepth`] when the message itself nests too
    /// deep to admit anywhere; any adoption rejection the driver raises
    /// otherwise.
    pub fn adopt(&mut self, message: &PcdMessage) -> Result<u64, ProveError> {
        if message.admission_depth() + ROLLOVER_HEADROOM > crate::codec::MAX_ADMISSION_DEPTH {
            return Err(ProveError::AdmissionDepth);
        }
        self.roll_over_if_due();
        self.current.adopt(message)
    }

    /// Close the current chain and finish the relay: the closed
    /// messages' flat log and the relay's public digest.
    ///
    /// # Errors
    /// Never in this version; the result keeps the relay's close
    /// fallible like the chain's own.
    pub fn finish(mut self) -> Result<RelayArtifact, ProveError> {
        self.close_current();
        let mut transcript = Transcript::new(&self.domain);
        transcript.absorb_u64(b"relay-lane", WitnessLane::Deterministic.discriminant());
        transcript.absorb_bytes(b"relay-seed", &self.public_seed);
        for message in &self.closed {
            let Some(entry) = message.material.frontier.first() else {
                return Err(ProveError::BadAdmission);
            };
            transcript.absorb_u64(b"relay-start", entry.segment.start);
            transcript.absorb_u64(b"relay-end", entry.segment.end);
            transcript.absorb_u64(b"relay-height", u64::from(entry.segment.height));
            transcript.absorb_digest(b"relay-claim", &entry.claim);
        }
        let public_digest = transcript.challenge32(b"guan-relay-digest");
        Ok(RelayArtifact {
            domain: self.domain,
            public_seed: self.public_seed,
            messages: self.closed,
            public_digest,
        })
    }

    /// The steps the relay's current chain covers — the absolute next
    /// step, the resumed chain's origin included.
    #[must_use]
    pub fn steps(&self) -> u64 {
        self.current.steps()
    }

    /// The messages the relay has closed so far.
    #[must_use]
    pub fn closed_len(&self) -> usize {
        self.closed.len()
    }

    /// Roll the current chain over when its nesting approaches the
    /// codec's bound.
    fn roll_over_if_due(&mut self) {
        if self.nesting_due() {
            self.close_current();
        }
    }

    /// Whether the current chain's nesting is due to roll over: the
    /// chain's material would nest deeper than the codec's bound minus
    /// the headroom.
    fn nesting_due(&self) -> bool {
        self.current.material_depth() + ROLLOVER_HEADROOM > crate::codec::MAX_ADMISSION_DEPTH
    }

    /// Close the current chain into a message and continue fresh: the
    /// relay's flattening step. An empty chain closes to nothing.
    fn close_current(&mut self) {
        if self.current.steps() == self.current.origin() {
            return;
        }
        // `finish_rooted` consumes the driver: move the chain out and
        // stand a placeholder in, then continue from the closed end.
        let origin = self.current.steps();
        let moved = std::mem::replace(
            &mut self.current,
            DeterministicIvc::new_resumed(&self.domain, self.public_seed, self.canary, origin),
        );
        if let Ok(artifact) = moved.finish_rooted() {
            let end = artifact.material.covered_end();
            self.closed.push(artifact);
            self.current =
                DeterministicIvc::new_resumed(&self.domain, self.public_seed, self.canary, end)
                    .with_policy(self.policy);
        }
    }
}

/// Verify a relay artifact: every message verifies standalone against
/// the source over the global steps, the messages' intervals tile the
/// relay's span contiguously from `origin`, and the relay's public
/// digest matches the cascade over the messages' claims.
///
/// # Errors
/// Any [`VerifierError`] a message's own verification raises, plus the
/// relay's own: a coverage gap, a lane mismatch, a digest mismatch.
pub fn verify_relay(
    artifact: &RelayArtifact,
    origin: u64,
    source: &dyn StepSource,
) -> Result<[u8; DIGEST_BYTES], VerifierError> {
    let mut transcript = Transcript::new(&artifact.domain);
    transcript.absorb_u64(b"relay-lane", WitnessLane::Deterministic.discriminant());
    transcript.absorb_bytes(b"relay-seed", &artifact.public_seed);
    let mut cursor = origin;
    for message in &artifact.messages {
        if message.material.lane != WitnessLane::Deterministic {
            return Err(VerifierError::LaneMismatch);
        }
        if message.material.origin != cursor {
            return Err(VerifierError::StepOrder);
        }
        let _ = crate::verify_deterministic(message, source)?;
        let entry = match message.material.frontier.first() {
            Some(entry) => entry,
            None => return Err(VerifierError::Shape),
        };
        transcript.absorb_u64(b"relay-start", entry.segment.start);
        transcript.absorb_u64(b"relay-end", entry.segment.end);
        transcript.absorb_u64(b"relay-height", u64::from(entry.segment.height));
        transcript.absorb_digest(b"relay-claim", &entry.claim);
        cursor = entry.segment.end;
    }
    let digest = transcript.challenge32(b"guan-relay-digest");
    if digest != artifact.public_digest {
        return Err(VerifierError::DigestMismatch);
    }
    Ok(digest)
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

    use super::{verify_relay, PcdRelay};
    use crate::canary_from_seed;
    use crate::scheduler::MergePolicy;
    use crate::{DeterministicIvc, SeededDigestSource, DIGEST_BYTES};

    /// One rooted message over `[origin, origin + steps)`: a resumed
    /// chain's rooted export.
    fn message_over(
        domain: &[u8],
        source: &SeededDigestSource,
        canary: [u8; 16],
        origin: u64,
        steps: u64,
    ) -> crate::PcdMessage {
        let mut chain = DeterministicIvc::new_resumed(domain, source.seed(), canary, origin);
        for _ in 0..steps {
            let _ = chain.push(source).unwrap();
        }
        chain.finish_rooted().unwrap().material
    }

    /// A nested message `depth` levels deep covering `[start, start +
    /// depth + 1)`: each level is a fresh chain at the same origin
    /// adopting the previous message and pushing one more step — the
    /// linear relay shape the codec's bound rejects, built small.
    fn nested_message(
        domain: &[u8],
        source: &SeededDigestSource,
        canary: [u8; 16],
        depth: u32,
        start: u64,
    ) -> crate::PcdMessage {
        let mut message = message_over(domain, source, canary, start, 2);
        for _ in 1..depth {
            let mut chain = DeterministicIvc::new_resumed(domain, source.seed(), canary, start);
            let _ = chain.adopt(&message).unwrap();
            let _ = chain.push(source).unwrap();
            message = chain.finish_rooted().unwrap().material;
        }
        message
    }

    #[test]
    fn a_short_relay_is_one_message() {
        let source = SeededDigestSource::new([0x77; DIGEST_BYTES]);
        let mut relay = PcdRelay::new(b"relay-domain", source.seed(), canary_from_seed(3));
        for _ in 0..50 {
            let _ = relay.push(&source).unwrap();
        }
        let artifact = relay.finish().unwrap();
        assert_eq!(artifact.messages.len(), 1);
        let digest = verify_relay(&artifact, 0, &source).unwrap();
        assert_eq!(digest, artifact.public_digest);
    }

    #[test]
    fn a_relay_of_flat_adoptions_stays_two_deep() {
        // Flat messages adopted repeatedly do not deepen: the relay
        // never rolls over, and every closed message nests one level.
        let source = SeededDigestSource::new([0x88; DIGEST_BYTES]);
        let canary = canary_from_seed(6);
        let domain = b"relay-domain";
        let mut relay = PcdRelay::new(domain, source.seed(), canary);
        for _ in 0..4 {
            let _ = relay.push(&source).unwrap();
        }
        for _ in 0..20 {
            let covered = relay.steps();
            let message = message_over(domain, &source, canary, covered, 4);
            let _ = relay.adopt(&message).unwrap();
        }
        let artifact = relay.finish().unwrap();
        assert_eq!(artifact.messages.len(), 1);
        assert_eq!(artifact.messages[0].material.admission_depth(), 2);
        let digest = verify_relay(&artifact, 0, &source).unwrap();
        assert_eq!(digest, artifact.public_digest);
    }

    #[test]
    fn a_deep_adoption_rolls_the_relay_over() {
        // A depth-60 message: adopting it puts the chain at depth 61,
        // past the headroom, so the next push rolls the chain over and
        // the relay's messages stay inside the codec's bound.
        let source = SeededDigestSource::new([0x89; DIGEST_BYTES]);
        let canary = canary_from_seed(9);
        let domain = b"relay-domain";
        let deep = nested_message(domain, &source, canary, 60, 0);
        assert_eq!(deep.admission_depth(), 60);
        assert_eq!(deep.origin, 0);
        assert_eq!(deep.covered_end(), 61);

        let mut relay = PcdRelay::new(domain, source.seed(), canary);
        for _ in 0..4 {
            let _ = relay.push(&source).unwrap();
        }
        // The deep message continues at the relay's covered step.
        let deep = nested_message(domain, &source, canary, 60, 4);
        let _ = relay.adopt(&deep).unwrap();
        for _ in 0..4 {
            let _ = relay.push(&source).unwrap();
        }
        let artifact = relay.finish().unwrap();
        // The rolled-over chain is one closed message that carries the
        // deep admission inside the bound, and the tail continues
        // fresh: two messages, each within the bound.
        assert_eq!(artifact.messages.len(), 2);
        for message in &artifact.messages {
            assert!(message.material.admission_depth() <= crate::codec::MAX_ADMISSION_DEPTH);
        }
        let digest = verify_relay(&artifact, 0, &source).unwrap();
        assert_eq!(digest, artifact.public_digest);
    }

    #[test]
    fn an_over_deep_message_is_refused() {
        let source = SeededDigestSource::new([0x8a; DIGEST_BYTES]);
        let canary = canary_from_seed(10);
        let domain = b"relay-domain";
        // Depth 61 plus the headroom crosses the bound: refused.
        let too_deep = nested_message(domain, &source, canary, 61, 1);
        let mut relay = PcdRelay::new(domain, source.seed(), canary);
        let _ = relay.push(&source).unwrap();
        let rejected = relay.adopt(&too_deep);
        assert_eq!(rejected.err(), Some(crate::ProveError::AdmissionDepth));
    }

    #[test]
    fn a_deferred_relay_pins_its_policy() {
        let source = SeededDigestSource::new([0x79; DIGEST_BYTES]);
        let mut relay = PcdRelay::resumed(
            b"relay-domain",
            source.seed(),
            canary_from_seed(5),
            0,
            MergePolicy::Deferred { max_open: 4 },
        );
        for _ in 0..1000 {
            let _ = relay.push(&source).unwrap();
        }
        let artifact = relay.finish().unwrap();
        let digest = verify_relay(&artifact, 0, &source).unwrap();
        assert_eq!(digest, artifact.public_digest);
        // The deferred messages pin the deferred policy.
        for message in &artifact.messages {
            assert_eq!(
                message.material.policy,
                MergePolicy::Deferred { max_open: 4 }
            );
        }
    }

    #[test]
    fn a_tampered_relay_digest_is_rejected() {
        let source = SeededDigestSource::new([0x8b; DIGEST_BYTES]);
        let mut relay = PcdRelay::new(b"relay-domain", source.seed(), canary_from_seed(11));
        for _ in 0..16 {
            let _ = relay.push(&source).unwrap();
        }
        let mut artifact = relay.finish().unwrap();
        artifact.public_digest[0] ^= 0x80;
        let rejected = verify_relay(&artifact, 0, &source);
        assert_eq!(rejected.err(), Some(crate::VerifierError::DigestMismatch));
    }
}
