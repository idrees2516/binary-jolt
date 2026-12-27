//! The challenge sampler of a ZK proof's prime-field phase (`specs/zk-bitz.md`,
//! "Prime-field events"): rejection on the raw 320-bit window of the prime
//! challenge codec, then reduction modulo the support size. Clear proofs keep
//! the reducing codec of [`Residue`].

use binary_jolt_integer::{ProofPrime, Residue};
use jolt_transcript::{
    FieldTranscript, RuntimePrimeChallenge, VerificationError, RUNTIME_PRIME_WIDE_BYTES,
};

use super::PiopError;
use crate::bitz::plan::exact_q_grind;

/// One squeezed window: 40 bytes, a little-endian integer below `2^320`.
pub struct Window(pub [u8; RUNTIME_PRIME_WIDE_BYTES]);

/// A transcript's raw window draw, which a ZK proof's draws go through.
pub type WindowDraw<T> = fn(&mut T) -> Result<Window, VerificationError>;

impl RuntimePrimeChallenge for Window {
    /// No modulus: [`sample`] reduces a window, and [`Support::bits`] prices it.
    fn modulus() -> u128 {
        0
    }

    fn from_le_bytes_wide(bytes: &[u8; RUNTIME_PRIME_WIDE_BYTES]) -> Self {
        Self(*bytes)
    }
}

/// A challenge's support: all of `Fq`, or `Fq` without zero and one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Support {
    Field,
    Restricted,
}

impl Support {
    /// The excluded values below the support: none, or zero and one.
    pub const fn excluded(self) -> u128 {
        match self {
            Self::Field => 0,
            Self::Restricted => 2,
        }
    }

    /// `S`, the support's size at modulus `q`.
    pub fn size(self, q: u128) -> Option<u128> {
        q.checked_sub(self.excluded())
    }

    /// Proof-of-work bits for a draw of soundness loss `loss` on the support,
    /// as the planner prices it (`exact_q_grind`).
    pub fn bits(self, fq: &ProofPrime<'_>, loss: u64) -> Result<u32, PiopError> {
        let size = self.size(fq.modulus().value());
        let bits = size.and_then(|size| exact_q_grind(loss, size).ok());
        bits.map(u32::from).ok_or(PiopError::Difficulty)
    }
}

/// A challenge uniform on `support`: the first of at most two windows below
/// `floor(2^320 / S) S`, reduced modulo `S` and placed above the excluded
/// values.
pub fn sample<'q>(
    fq: &ProofPrime<'q>,
    support: Support,
    window: impl FnMut() -> Result<Window, VerificationError>,
) -> Result<Residue<'q>, PiopError> {
    let value = canonical(fq.modulus().value(), support, window)?;
    fq.from_canonical(value).map_err(|_| PiopError::Encoding)
}

fn canonical(
    q: u128,
    support: Support,
    mut window: impl FnMut() -> Result<Window, VerificationError>,
) -> Result<u128, PiopError> {
    let size = support.size(q).filter(|&size| size != 0);
    let size = size.ok_or(PiopError::Difficulty)?;
    let cut = || (remainder(&[u8::MAX; RUNTIME_PRIME_WIDE_BYTES], size) + 1) % size;
    for _ in 0..2 {
        let Window(bytes) = window().map_err(|_| PiopError::Transcript)?;
        if below_cut(&bytes, cut) {
            return Ok(remainder(&bytes, size) + support.excluded());
        }
    }
    Err(PiopError::ChallengeExhausted)
}

/// `len` challenges on all of `Fq`: by [`sample`] through `window` in a ZK
/// proof, else by the clear codec. The test audit classifies a clear draw by
/// its caller.
#[cfg_attr(feature = "test-utils", track_caller)]
pub(super) fn draws<'q, T: FieldTranscript<Residue<'q>>>(
    fq: &ProofPrime<'q>,
    transcript: &mut T,
    window: Option<WindowDraw<T>>,
    len: usize,
) -> Result<Vec<Residue<'q>>, PiopError> {
    let Some(window) = window else {
        return transcript
            .challenge_vector(len)
            .map_err(|_| PiopError::Transcript);
    };
    (0..len)
        .map(|_| sample(fq, Support::Field, || window(transcript)))
        .collect()
}

/// Whether `window < 2^320 - cut`, that is `2^320 - 1 - window >= cut`. The
/// cut `2^320 mod S` is below `2^128`, so only a window whose top 24 bytes are
/// all ff computes it.
fn below_cut(window: &[u8; RUNTIME_PRIME_WIDE_BYTES], cut: impl FnOnce() -> u128) -> bool {
    let Some((low, high)) = window.split_first_chunk::<16>() else {
        return false;
    };
    high.iter().any(|&byte| byte != u8::MAX) || !u128::from_le_bytes(*low) >= cut()
}

/// The little-endian integer `bytes` modulo `size`, one bit at a time from
/// the top.
fn remainder(bytes: &[u8], size: u128) -> u128 {
    bytes.iter().rev().fold(0, |rest, &byte| {
        (0..8).rev().fold(rest, |rest, bit| {
            let (double, carry) = rest.overflowing_add(rest);
            let next = double | u128::from((byte >> bit) & 1);
            if carry || next >= size {
                next.wrapping_sub(size)
            } else {
                next
            }
        })
    })
}

#[cfg(test)]
mod tests {
    use super::{canonical, PiopError, Support, VerificationError, Window};

    // keep: (d) the formats spec's isolated restricted draw at test modulus 17,
    // and the little-endian window 30 at modulus 31 on both supports.
    #[test]
    fn restricted_draw_matches_the_probe() {
        let draw = |bytes: [u8; 2]| {
            let mut windows = bytes.into_iter().map(|byte| Window([byte; 40]));
            canonical(17, Support::Restricted, || {
                windows.next().ok_or(VerificationError)
            })
        };
        assert_eq!(draw([u8::MAX, 0]), Ok(2));
        assert_eq!(draw([u8::MAX; 2]), Err(PiopError::ChallengeExhausted));
        let thirty = |support| {
            let bytes = std::array::from_fn(|i| if i == 0 { 30 } else { 0 });
            canonical(31, support, || Ok(Window(bytes)))
        };
        assert_eq!(
            [Support::Restricted, Support::Field].map(thirty),
            [Ok(3), Ok(30)]
        );
    }
}
