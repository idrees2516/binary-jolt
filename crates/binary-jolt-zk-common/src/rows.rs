//! The identities of opening obligations, the typed errors of recording
//! rows, and the affine forms that recording and the residual share.
//!
//! Private coordinates are relative to the start of the binary pad range:
//! the `G` stage sends in event and lane order, then the `I` intermediate
//! slots, then the residual cells. Before the intermediate block arrives, a
//! row names the received value `u_j` of slot `j` as `ResidualVar::Witness(j)`.

use binary_jolt_transcript::event::{Encoding, EventId, Message};
use jolt_field::F128;
use jolt_zk::masking::{AffineRow, ProductOperand, ResidualVar};
use thiserror::Error;

/// An owned [`EventId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
    pub stage: Box<str>,
    pub message: Message,
    pub member: usize,
    pub occurrence: usize,
    pub encoding: Encoding,
    pub width: usize,
}

impl From<&EventId<'_>> for Event {
    fn from(id: &EventId<'_>) -> Self {
        Self {
            stage: id.stage.into(),
            message: id.message,
            member: id.member,
            occurrence: id.occurrence,
            encoding: id.encoding,
            width: id.width,
        }
    }
}

impl Event {
    pub fn id(&self) -> EventId<'_> {
        EventId {
            stage: &self.stage,
            message: self.message,
            member: self.member,
            occurrence: self.occurrence,
            encoding: self.encoding,
            width: self.width,
        }
    }
}

/// A deferred opening claim: the event on the tape that produced it and its
/// ordinal among that producer's obligations in registration order. Only the
/// builder derives one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObligationId {
    producer: Event,
    ordinal: usize,
}

impl ObligationId {
    /// The next obligation of `producer` after `earlier`.
    pub fn next(producer: Event, earlier: &[ObligationId]) -> Self {
        let ordinal = earlier.iter().filter(|id| id.producer == producer).count();
        Self { producer, ordinal }
    }

    pub fn producer(&self) -> &Event {
        &self.producer
    }

    pub fn ordinal(&self) -> usize {
        self.ordinal
    }
}

/// The counter that a [`RowError::Count`] compares with its plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Counter {
    /// Reads of the open event against its width.
    Reads,
    Events,
    Slots,
    Affine,
    Products,
    /// Pairs of one product row.
    Pairs,
    Obligations,
    /// Residual cells against the residual layout.
    Cells,
    /// Coordinates of the row point `τ` against the row count.
    Point,
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RowError {
    #[error("a read names pad {pad} where the open event's next pad is {expected:?}")]
    Range { pad: usize, expected: Option<usize> },
    #[error("{counter:?}: the shape plans {planned} and the record reaches {recorded}")]
    Count {
        counter: Counter,
        planned: usize,
        recorded: usize,
    },
    #[error("tape event {ordinal} repeats an earlier event")]
    Duplicate { ordinal: usize },
    #[error("tape event {ordinal} is not the planned event")]
    Order { ordinal: usize },
    #[error("an operand reads {0:?} before its definition")]
    Dependency(ResidualVar),
    #[error("product row {row} defines a slot in one pass and not in the other")]
    Definition { row: usize },
    #[error("obligation {0:?} is not recorded where the plan registers it")]
    Missing(ObligationId),
    #[error("an obligation names {0:?}, which is not on the tape")]
    Unproduced(Event),
    #[error("a slot request outside a product, which the affine operand rule never needs")]
    Auxiliary,
    #[error("the planned pads overflow an index")]
    Overflow,
}

/// `Σ_x weights(x)·form(x)` as one affine form.
pub fn combine<'f>(
    terms: impl IntoIterator<Item = (F128, &'f AffineRow<F128>)>,
) -> AffineRow<F128> {
    let mut sum = AffineRow::constant(F128::default());
    for (weight, form) in terms {
        sum.constant += weight * form.constant;
        sum.terms
            .extend(form.terms.iter().map(|&(v, c)| (v, weight * c)));
    }
    sum.scale(F128::from_raw(1))
}

/// The affine batch `Σ_i ρ^i row_i`, one equation for the opening.
pub fn affine_batch(rows: &[AffineRow<F128>], rho: F128) -> AffineRow<F128> {
    let powers = std::iter::successors(Some(F128::from_raw(1)), |power| Some(*power * rho));
    combine(powers.zip(rows))
}

/// `form` as a product operand under the affine operand rule.
pub fn operand(form: AffineRow<F128>) -> ProductOperand<F128> {
    form.as_masked_operand()
        .map_or(ProductOperand::Affine(form), ProductOperand::Masked)
}
