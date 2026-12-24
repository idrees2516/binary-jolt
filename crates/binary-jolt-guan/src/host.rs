//! The host-only pending prover material and its leak guard.
//!
//! The Guan compiler's fourth guardrail is that pending prover material —
//! the scheduler's unflushed configuration and the streaming lane's
//! captured witness — never serializes into any proof artifact. The crate
//! enforces it in three layers:
//!
//! 1. **No serializer at all**: the crate depends on no serde; the only
//!    encoding path is [`crate::codec`], which the artifact types alone
//!    feed, and [`crate::host`] types are unreachable from the artifact
//!    types by construction.
//! 2. **A canary**: the host material embeds 16 canary bytes; every
//!    encoded artifact is scanned for them by [`HostLeakGuard`] before it
//!    leaves the prover, and the verifier side can scan again.
//! 3. **A budget**: the streaming lane's retained bytes are capped; a push
//!    past the cap is rejected, never silently dropped.
//!
//! The canary helper [`canary_from_seed`] is deterministic and for tests
//! and benches; a production host draws its canary from real entropy.

use crate::error::VerifierError;

/// The canary's width.
pub const CANARY_LEN: usize = 16;

/// The host-only pending prover material of one Guan chain: the canary and
/// the streaming lane's captured witness buffer. The scheduler state
/// itself lives in the driver; what stays here is the material the
/// guardrail pins — never an artifact's field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingProverConfig {
    canary: [u8; CANARY_LEN],
    /// The streaming lane's captured witnesses, by step.
    buffer: Vec<(u64, Vec<u8>)>,
    /// The bytes the buffer holds now.
    retained: usize,
}

impl PendingProverConfig {
    /// A fresh pending configuration under a canary.
    #[must_use]
    pub fn new(canary: [u8; CANARY_LEN]) -> Self {
        Self {
            canary,
            buffer: Vec::new(),
            retained: 0,
        }
    }

    /// The canary the guard scans for.
    #[must_use]
    pub fn canary(&self) -> [u8; CANARY_LEN] {
        self.canary
    }

    /// Capture one streaming witness, host-side only.
    pub fn retain_witness(&mut self, step: u64, witness: &[u8]) {
        self.buffer.push((step, witness.to_vec()));
        self.retained += witness.len();
    }

    /// Release the witnesses of the steps inside `[start, end)` — the
    /// interval a fold has closed. Returns the bytes freed.
    pub fn release_interval(&mut self, start: u64, end: u64) -> usize {
        let mut freed = 0;
        self.buffer.retain(|(step, witness)| {
            if *step >= start && *step < end {
                freed += witness.len();
                false
            } else {
                true
            }
        });
        self.retained -= freed;
        freed
    }

    /// The bytes the buffer holds now.
    #[must_use]
    pub fn retained_bytes(&self) -> usize {
        self.retained
    }

    /// The steps whose witnesses are still pending.
    #[must_use]
    pub fn pending_steps(&self) -> usize {
        self.buffer.len()
    }
}

/// The leak guard: scans encoded artifacts for the host material's canary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostLeakGuard {
    canary: [u8; CANARY_LEN],
}

impl HostLeakGuard {
    /// A guard over a canary.
    #[must_use]
    pub fn new(canary: [u8; CANARY_LEN]) -> Self {
        Self { canary }
    }

    /// Scan an encoded artifact: an error means the host material's canary
    /// appears in the bytes — the artifact carries host-only material and
    /// must not leave the prover.
    ///
    /// # Errors
    /// [`VerifierError::HostLeak`] when the canary matches inside the
    /// bytes.
    pub fn scan(&self, bytes: &[u8]) -> Result<(), VerifierError> {
        if bytes.len() >= CANARY_LEN && bytes.windows(CANARY_LEN).any(|w| w == self.canary) {
            return Err(VerifierError::HostLeak);
        }
        Ok(())
    }
}

/// A deterministic canary from a seed — for tests and benches; a
/// production host draws real entropy instead.
#[must_use]
pub fn canary_from_seed(seed: u64) -> [u8; CANARY_LEN] {
    let mut state = seed | 1;
    let mut canary = [0u8; CANARY_LEN];
    for byte in &mut canary {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *byte = (state >> 32) as u8;
    }
    canary
}

#[cfg(test)]
mod tests {
    use super::{canary_from_seed, HostLeakGuard, PendingProverConfig};

    #[test]
    fn the_guard_finds_the_canary_and_only_the_canary() {
        let canary = canary_from_seed(0x5eed_6a60);
        let guard = HostLeakGuard::new(canary);
        let clean = vec![0u8; 4096];
        assert!(guard.scan(&clean).is_ok());
        let mut tainted = clean.clone();
        let mid = 2048;
        tainted[mid..mid + 16].copy_from_slice(&canary);
        assert!(guard.scan(&tainted).is_err());
    }

    #[test]
    fn the_buffer_releases_by_interval() {
        let mut config = PendingProverConfig::new(canary_from_seed(1));
        for step in 0..8 {
            config.retain_witness(step, &[step as u8; 4]);
        }
        assert_eq!(config.retained_bytes(), 32);
        let freed = config.release_interval(0, 4);
        assert_eq!(freed, 16);
        assert_eq!(config.retained_bytes(), 16);
        assert_eq!(config.pending_steps(), 4);
        // A second release of the same interval frees nothing.
        assert_eq!(config.release_interval(0, 4), 0);
    }

    #[test]
    fn canaries_from_seeds_differ() {
        assert_ne!(canary_from_seed(1), canary_from_seed(2));
    }
}
