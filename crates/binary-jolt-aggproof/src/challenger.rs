//! The lane's Fiat–Shamir challenger: both walk contracts over the real
//! Keccak lane transcript.
//!
//! Every other reduction lane in the fork takes a caller-side challenger
//! (`TestChallenger` under `test-utils`) and defers the transcript. This
//! lane binds its challenges to [`LaneKeccak`] — the stack's Keccak
//! overwrite duplex — behind both the shout and the twist [`Challenger`]
//! contracts (two traits with one shape; one sponge serves both walks), so
//! every challenge is a function of the statement alone: the stacked
//! commitment's digest as the session id, the domain label, the statement
//! module's binding, then each walk's own domain and flow.

use binary_jolt_transcript::LaneKeccak;
use binary_jolt_twist::shout::Challenger as ShoutChallenger;
use binary_jolt_twist::twist::Challenger as TwistChallenger;
use binary_jolt_twist::F128;
use sha3::{Digest, Keccak256};
use spongefish::{DuplexSpongeInit, DuplexSpongeInterface};

/// The domain label every aggregate transcript absorbs first, after the
/// session id.
pub const AGGPROOF_DOMAIN: &[u8] = b"binary-jolt-aggproof/v2";

/// The sponge beneath a challenger: the stack's Keccak-f duplex, or the
/// Keccak-256 sponge a contract replays at the precompile's price.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transcript {
    /// [`LaneKeccak`]: the default.
    Duplex,
    /// [`KeccakSponge`]: every event one `keccak256`.
    Keccak,
}

/// A Keccak-256 sponge: every transcript event is one `keccak256` — the
/// EVM precompile — over a tag, the state and the event, so a contract
/// replays the transcript at the precompile's price. The state is the last
/// hash; the tags separate the events, and an absorb binds the message's
/// length. The fork's Keccak-256 (`sha3::Keccak256`, the hash suite the
/// bits commitment's `Keccak256` suite uses).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakSponge {
    state: [u8; 32],
}

impl KeccakSponge {
    const INIT: u8 = 0;
    const ABSORB: u8 = 1;
    const SQUEEZE: u8 = 2;

    /// The initial state: the session id behind the lane's domain label.
    #[must_use]
    pub fn init(session: &[u8; 32]) -> Self {
        let mut hasher = Keccak256::new();
        hasher.update([Self::INIT]);
        hasher.update(AGGPROOF_DOMAIN);
        hasher.update(session);
        Self {
            state: hasher.finalize().into(),
        }
    }

    /// The sponge's state, the last hash.
    #[must_use]
    pub fn state(&self) -> &[u8; 32] {
        &self.state
    }

    /// The state after `state = keccak256(1 ‖ state ‖ len ‖ message)`, the
    /// length as eight big-endian bytes.
    pub fn absorb(&mut self, message: &[u8]) {
        let mut hasher = Keccak256::new();
        hasher.update([Self::ABSORB]);
        hasher.update(self.state);
        hasher.update((message.len() as u64).to_be_bytes());
        hasher.update(message);
        self.state = hasher.finalize().into();
    }

    /// One hash per 32 bytes of output, `state = keccak256(2 ‖ state)`.
    pub fn squeeze(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(32) {
            let mut hasher = Keccak256::new();
            hasher.update([Self::SQUEEZE]);
            hasher.update(self.state);
            self.state = hasher.finalize().into();
            chunk.copy_from_slice(&self.state[..chunk.len()]);
        }
    }
}

/// One field element's canonical transcript bytes: the raw u128,
/// little-endian — the same codec the packing module reads.
fn f128_le_bytes(value: &F128) -> [u8; 16] {
    value.to_raw().to_le_bytes()
}

#[derive(Clone, Debug)]
enum Sponge {
    Duplex(LaneKeccak),
    Keccak(KeccakSponge),
}

/// The aggregate lane's challenger: a [`Transcript`] sponge beneath the walk
/// contracts.
///
/// Both sides construct it identically from the statement — the same
/// session id, the same sponge, the same absorb order — so every challenge
/// below is a function of the public statement alone.
#[derive(Clone, Debug)]
pub struct LaneChallenger {
    sponge: Sponge,
}

impl LaneChallenger {
    /// The challenger of one aggregate session under the duplex: the
    /// 32-byte session id is the stacked commitment's digest, absorbed by
    /// the sponge's init before the domain label.
    #[must_use]
    pub fn new(session: &[u8; 32]) -> Self {
        Self::with(Transcript::Duplex, session)
    }

    /// The challenger under `transcript`: the session id and the domain
    /// label are absorbed the same way by both sponges.
    #[must_use]
    pub fn with(transcript: Transcript, session: &[u8; 32]) -> Self {
        let sponge = match transcript {
            Transcript::Duplex => {
                let mut sponge = LaneKeccak::init(session);
                let _ = sponge.absorb(AGGPROOF_DOMAIN);
                Sponge::Duplex(sponge)
            }
            Transcript::Keccak => {
                let mut sponge = KeccakSponge::init(session);
                sponge.absorb(AGGPROOF_DOMAIN);
                Sponge::Keccak(sponge)
            }
        };
        Self { sponge }
    }

    fn observe_field(&mut self, value: &F128) {
        self.observe_raw(&f128_le_bytes(value));
    }

    fn observe_raw(&mut self, bytes: &[u8]) {
        match &mut self.sponge {
            Sponge::Duplex(sponge) => {
                let _ = sponge.absorb(bytes);
            }
            Sponge::Keccak(sponge) => sponge.absorb(bytes),
        }
    }

    fn draw(&mut self) -> F128 {
        let mut bytes = [0_u8; 16];
        match &mut self.sponge {
            Sponge::Duplex(sponge) => {
                let _ = sponge.squeeze(&mut bytes);
            }
            Sponge::Keccak(sponge) => sponge.squeeze(&mut bytes),
        }
        F128::from_raw(u128::from_le_bytes(bytes))
    }
}

impl TwistChallenger for LaneChallenger {
    fn observe(&mut self, value: &F128) {
        self.observe_field(value);
    }

    fn observe_bytes(&mut self, bytes: &[u8]) {
        self.observe_raw(bytes);
    }

    fn challenge(&mut self) -> F128 {
        self.draw()
    }
}

impl ShoutChallenger for LaneChallenger {
    fn observe(&mut self, value: &F128) {
        self.observe_field(value);
    }

    fn observe_bytes(&mut self, bytes: &[u8]) {
        self.observe_raw(bytes);
    }

    fn challenge(&mut self) -> F128 {
        self.draw()
    }
}
