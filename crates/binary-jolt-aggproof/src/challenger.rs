//! The lane's Fiat–Shamir challenger: the twist contract over the real
//! Keccak lane transcript.
//!
//! Every other reduction lane in the fork takes a caller-side challenger
//! (`TestChallenger` under `test-utils`) and defers the transcript. This
//! lane binds its challenges to [`LaneKeccak`] — the stack's Keccak
//! overwrite duplex — behind the twist [`Challenger`] contract, so the
//! aggregate's challenges are a function of the statement alone: the
//! stacked commitment's digest as the session id, the domain label, then
//! every member's point and value (the statement module's binding order),
//! then the twist's own domain and flow.

use binary_jolt_transcript::LaneKeccak;
use binary_jolt_twist::twist::Challenger;
use jolt_field::F128;
use spongefish::{DuplexSpongeInit, DuplexSpongeInterface};

/// The domain label every aggregate transcript absorbs first, after the
/// session id.
pub const AGGPROOF_DOMAIN: &[u8] = b"binary-jolt-aggproof/v1";

/// One field element's canonical transcript bytes: the raw u128,
/// little-endian — the same codec the packing module reads.
fn f128_le_bytes(value: &F128) -> [u8; 16] {
    value.to_raw().to_le_bytes()
}

/// The aggregate lane's challenger: [`LaneKeccak`] beneath the twist
/// contract.
///
/// Both sides construct it identically from the statement — the same
/// session id, the same absorb order — so every challenge below is a
/// function of the public statement alone.
#[derive(Clone, Debug)]
pub struct LaneChallenger {
    sponge: LaneKeccak,
}

impl LaneChallenger {
    /// The challenger of one aggregate session: the 32-byte session id is
    /// the stacked commitment's digest, absorbed by the duplex's init
    /// before the domain label.
    #[must_use]
    pub fn new(session: &[u8; 32]) -> Self {
        let mut sponge = LaneKeccak::init(session);
        let _ = sponge.absorb(AGGPROOF_DOMAIN);
        Self { sponge }
    }
}

impl Challenger for LaneChallenger {
    fn observe(&mut self, value: &F128) {
        let _ = self.sponge.absorb(&f128_le_bytes(value));
    }

    fn observe_bytes(&mut self, bytes: &[u8]) {
        let _ = self.sponge.absorb(bytes);
    }

    fn challenge(&mut self) -> F128 {
        let mut bytes = [0_u8; 16];
        let _ = self.sponge.squeeze(&mut bytes);
        F128::from_raw(u128::from_le_bytes(bytes))
    }
}
