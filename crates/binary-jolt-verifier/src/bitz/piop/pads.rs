//! The prime-field sends of the integer PIOP and the integer pads of a ZK
//! proof (`specs/zk-bitz.md`, "Integer pads"): one pad per padded residue in
//! send order, then the residual's two free cells.

use std::num::NonZeroU32;

use binary_jolt_integer::ProofPrime;

use super::layout::MAX_LOG_BITS;
use super::residual::{RESIDUAL_ROUNDS, RESIDUAL_SLOTS};
use super::{PiopError, PiopSend};

/// Pad bits above `b = 128 - r_max`.
const PAD_MARGIN: u32 = 136;

/// The prime-field sends of `m` zerocheck rounds, `E` triples and `n` bit
/// query rounds, each with its lanes, in transcript order. A clear proof ends
/// at `u`; a ZK proof adds the residual pairs and the endpoint `(a, d)`.
pub(crate) fn prime_sends(
    outer_rounds: usize,
    equation_slots: usize,
    inner_rounds: usize,
    zk: bool,
) -> impl Iterator<Item = (PiopSend, usize)> {
    let pairs = move |inner| {
        let rounds = if inner { inner_rounds } else { outer_rounds };
        (0..rounds).map(move |round| (PiopSend::Round { inner, round }, 2))
    };
    let residual = (0..RESIDUAL_ROUNDS).map(|round| (PiopSend::Residual { round }, 2));
    pairs(false)
        .chain([(PiopSend::Claims, equation_slots.saturating_mul(3))])
        .chain(pairs(true))
        .chain([(PiopSend::Value, 1)])
        .chain(
            zk.then_some(residual.chain([(PiopSend::Endpoint, 2)]))
                .into_iter()
                .flatten(),
        )
}

/// The padded events and pad width `b + 136` of one integer layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntegerPads {
    outer_rounds: usize,
    equation_slots: usize,
    inner_rounds: usize,
    width: NonZeroU32,
}

impl IntegerPads {
    /// The pads of a ZK proof's prime-field sends under a schedule whose
    /// largest row exponent, including the pad reduction and the merged
    /// terminal, is `r_max`. Fails unless both logs are at most
    /// [`MAX_LOG_BITS`], `E` is in `1..=RESIDUAL_SLOTS` and `r_max < 128`, so
    /// every width below is in range.
    pub fn new(
        outer_rounds: usize,
        equation_slots: usize,
        inner_rounds: usize,
        r_max: u8,
    ) -> Result<Self, PiopError> {
        let logs = outer_rounds.max(inner_rounds) <= MAX_LOG_BITS;
        let slots = (1..=RESIDUAL_SLOTS).contains(&equation_slots);
        let b = 128u32
            .checked_sub(r_max.into())
            .filter(|&b| b > 0 && logs && slots);
        let width = b.and_then(|b| NonZeroU32::new(b + PAD_MARGIN));
        Ok(Self {
            outer_rounds,
            equation_slots,
            inner_rounds,
            width: width.ok_or(PiopError::PadShape)?,
        })
    }

    /// Fails unless `q < 2^b`, which every pad draw and read requires first.
    pub fn check_modulus(&self, fq: &ProofPrime<'_>) -> Result<(), PiopError> {
        let b = self.width.get() - PAD_MARGIN;
        let fits = fq.modulus().bits() <= b;
        fits.then_some(()).ok_or(PiopError::PadModulus)
    }

    /// The padded events with their lanes in send order. The endpoint
    /// event's two pads are the free cells `P_a` and `P_b`.
    pub fn events(&self) -> impl Iterator<Item = (PiopSend, usize)> {
        prime_sends(
            self.outer_rounds,
            self.equation_slots,
            self.inner_rounds,
            true,
        )
    }

    /// `L`, the pads of all events.
    pub fn residues(&self) -> usize {
        self.events().map(|(_, lanes)| lanes).sum()
    }

    /// The pad indices of `P_a` and `P_b`.
    pub fn free_cells(&self) -> [usize; 2] {
        let residues = self.residues();
        [residues - 2, residues - 1]
    }

    /// `b + 136`: each pad is uniform below `2^(b+136)`.
    pub fn width(&self) -> NonZeroU32 {
        self.width
    }

    /// `J_bits = L(b+136)`, bit `j` of pad `i` at `i(b+136) + j`. A proof
    /// without arithmetic has no integer pads.
    pub fn bits(&self) -> u64 {
        self.residues() as u64 * u64::from(self.width.get())
    }
}
