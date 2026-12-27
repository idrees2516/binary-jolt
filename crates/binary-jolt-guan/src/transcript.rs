//! The deterministic Fiat–Shamir transcript of the Guan chains.
//!
//! The transcript is a one-state cascade over Blake3: every absorb mixes the
//! running state with a label and a length-prefixed payload, and every
//! challenge derives from the state and a label, then advances the state.
//! The mixing is canonical — one fixed tag per operation, little-endian
//! lengths — so the same absorb sequence yields the same challenges on any
//! host, and the verifiers replay the drivers' sequences exactly.
//!
//! The PCD folds do **not** ride this cascade: their challenges are pure
//! functions of the fold's own inputs (see [`crate::pcd`]), which is what
//! lets one chain's frontier segment be verified standalone and adopted by
//! another chain. This transcript serves the sequential side — the chain's
//! public digest that binds the whole log in order.
//!
//! # Security
//!
//! The cascade is Fiat–Shamir in the random-oracle model of its hash; no
//! QROM analysis is claimed. The binding the artifact's public digest gets
//! from the cascade is Blake3's collision resistance.

use crate::witness::WitnessLane;

/// The transcript's state width, in bytes: one Blake3 digest.
pub const STATE_BYTES: usize = 32;

/// The deterministic Fiat–Shamir transcript.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transcript {
    state: [u8; STATE_BYTES],
}

impl Transcript {
    /// A fresh transcript over a chain domain: the domain bytes are the
    /// first material the state pins.
    #[must_use]
    pub fn new(domain: &[u8]) -> Self {
        Self {
            state: mix(b"guan-domain", &[0u8; STATE_BYTES], b"domain", domain),
        }
    }

    /// The transcript a chain starts with: the domain, the witness lane and,
    /// on the deterministic lane, the public seed the statements derive
    /// from.
    #[must_use]
    pub fn for_chain(
        domain: &[u8],
        lane: WitnessLane,
        public_seed: Option<[u8; STATE_BYTES]>,
    ) -> Self {
        let mut transcript = Self::new(domain);
        transcript.absorb_u64(b"guan-lane", lane.discriminant());
        if let Some(seed) = public_seed {
            transcript.absorb_bytes(b"guan-seed", &seed);
        }
        transcript
    }

    /// The transcript's current state.
    #[must_use]
    pub fn state(&self) -> [u8; STATE_BYTES] {
        self.state
    }

    /// Absorb a labeled byte string.
    pub fn absorb_bytes(&mut self, label: &[u8], payload: &[u8]) {
        self.state = mix(b"guan-absorb", &self.state, label, payload);
    }

    /// Absorb a labeled `u64`, little-endian.
    pub fn absorb_u64(&mut self, label: &[u8], value: u64) {
        self.absorb_bytes(label, &value.to_le_bytes());
    }

    /// Absorb a labeled digest.
    pub fn absorb_digest(&mut self, label: &[u8], digest: &[u8; STATE_BYTES]) {
        self.absorb_bytes(label, digest);
    }

    /// Derive a labeled 32-byte challenge and advance the state past it.
    #[must_use]
    pub fn challenge32(&mut self, label: &[u8]) -> [u8; STATE_BYTES] {
        let challenge = mix(b"guan-challenge", &self.state, label, &[]);
        self.state = mix(b"guan-evolve", &self.state, label, &challenge);
        challenge
    }
}

/// One cascade step: `H(tag, state, label, len(payload), payload)`.
fn mix(tag: &[u8], state: &[u8; STATE_BYTES], label: &[u8], payload: &[u8]) -> [u8; STATE_BYTES] {
    let mut hasher = blake3::Hasher::new();
    let _ = hasher
        .update(tag)
        .update(state)
        .update(label)
        .update(
            &u64::try_from(payload.len())
                .unwrap_or(u64::MAX)
                .to_le_bytes(),
        )
        .update(payload);
    let digest = hasher.finalize();
    let mut out = [0u8; STATE_BYTES];
    out.copy_from_slice(digest.as_bytes());
    out
}

#[cfg(test)]
mod tests {
    use super::Transcript;

    #[test]
    fn the_same_sequence_gives_the_same_challenges() {
        let mut a = Transcript::new(b"domain-a");
        let mut b = Transcript::new(b"domain-a");
        a.absorb_u64(b"step", 7);
        b.absorb_u64(b"step", 7);
        a.absorb_bytes(b"io", &[1, 2, 3]);
        b.absorb_bytes(b"io", &[1, 2, 3]);
        assert_eq!(a.challenge32(b"frontier"), b.challenge32(b"frontier"));
        assert_eq!(a.state(), b.state());
    }

    #[test]
    fn different_domains_or_labels_diverge() {
        let mut a = Transcript::new(b"domain-a");
        let mut b = Transcript::new(b"domain-b");
        assert_ne!(a.challenge32(b"c"), b.challenge32(b"c"));
        let mut c = Transcript::new(b"domain-a");
        let mut d = Transcript::new(b"domain-a");
        assert_ne!(c.challenge32(b"c-one"), d.challenge32(b"c-two"));
    }

    #[test]
    fn challenges_advance_the_state() {
        let mut t = Transcript::new(b"domain-a");
        let first = t.challenge32(b"c");
        let second = t.challenge32(b"c");
        assert_ne!(first, second);
    }
}
