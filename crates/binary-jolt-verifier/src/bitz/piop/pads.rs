//! The prime-field sends of the integer PIOP and the integer pads of a ZK
//! proof (`specs/zk-bitz.md`, "Integer pads"): one pad per padded residue in
//! send order, then the residual's two free cells.

use std::num::NonZeroU32;

use binary_jolt_integer::ProofPrime;
use jolt_field::F128;

use crate::bitz::exponent::claims::TensorTerm;
use crate::points::{equality_table, PointsError};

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

    /// The pad block's axes (`specs/zk-bitz.md`, "Reduction to one column"):
    /// `ceil(log2 L)` pad-index and `ceil(log2(b + 136))` bit-position
    /// coordinates.
    pub fn block_logs(&self) -> [u8; 2] {
        let log = |x: usize| x.next_power_of_two().trailing_zeros() as u8;
        [log(self.residues()), log(self.width.get() as usize)]
    }

    /// `J_bits = L(b+136)`, bit `j` of pad `i` at `i(b+136) + j`. A proof
    /// without arithmetic has no integer pads.
    pub fn bits(&self) -> u64 {
        self.residues() as u64 * u64::from(self.width.get())
    }

    /// The weights on `J_bits` of a claim whose `terms` read the pad block's table, where
    /// bit `j` of pad `i` sits at `i + 2^ceil(log2 L) j`. The table's other bits are zero.
    pub fn bit_weights(&self, terms: &[TensorTerm]) -> Result<Vec<F128>, PointsError> {
        let [pad_log, _] = self.block_logs();
        let width = self.width.get() as usize;
        let mut weights = vec![F128::default(); self.residues() * width];
        for term in terms {
            let columns = equality_table(&term.columns)?;
            let row_log = term.rows.len().trailing_zeros();
            for (at, weight) in weights.iter_mut().enumerate() {
                let s = ((at % width) << pad_log) | (at / width);
                let row = s
                    .checked_rem(term.rows.len())
                    .and_then(|i| term.rows.get(i));
                let column = columns.get(s >> row_log);
                let (row, column) = row.zip(column).ok_or(PointsError::Index {
                    index: s,
                    variables: term.columns.len(),
                })?;
                *weight += *row * *column;
            }
        }
        Ok(weights)
    }
}
