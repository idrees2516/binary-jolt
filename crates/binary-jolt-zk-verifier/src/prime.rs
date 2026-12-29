//! The recording domain of the integer PIOP over its prime field
//! (`specs/zk-bitz.md`, "Integer pads"): the sent residue `v_hat_i` is the
//! affine value `v_hat_i - P_i` of pad `i` in send order, and each check is
//! an affine row in the pads. The sends follow the shape's events in order.

use binary_jolt_integer::{ProofPrime, Residue};
use binary_jolt_verifier::bitz::front::FrontError;
use binary_jolt_verifier::bitz::leaves::query_tensor;
use binary_jolt_verifier::bitz::piop::{IntegerLayout, IntegerPads, PiopError, PiopSend};
use binary_jolt_verifier::domain::{BatchedTarget, PrimeDomain, PrimeWork};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::proof::stream::Stream;
use binary_jolt_verifier::transcript::SessionTranscript;
use binary_jolt_verifier::ClaimDomain;
use binary_jolt_zk_common::{AffineRow, PadIndex, ResidualVar};

/// Why a prime-field phase does not record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PrimeError {
    #[error("the prime-field phase of a ZK proof takes no hidden product")]
    Product,
    #[error(transparent)]
    Pads(#[from] PiopError),
    #[error("send {0} of the prime-field phase is not the shape's next event")]
    Order(usize),
    #[error("send {0} of the prime-field phase reads other than its planned lanes")]
    Width(usize),
}

/// Runs `work` over the [`PrimeRecording`] of its schedule's pads, the prime-field phase of a
/// stage domain that hides values. Every check of the phase batches into the bit query, so it
/// records no row (`specs/zk-bitz.md`, "From prime-field checks to the exponent circuit").
pub(crate) fn record<'q, W: PrimeWork<'q>>(work: W) -> Result<W::Output, BinaryJoltVerifierError> {
    let (fq, pads) = work.pads();
    let mut recording = PrimeRecording::new(fq, pads.ok_or(FrontError::Shape)?).map_err(front)?;
    let output = work.run(&mut recording)?;
    let rows = recording.finish().map_err(front)?;
    rows.is_empty()
        .then_some(output)
        .ok_or_else(|| FrontError::Shape.into())
}

/// The [`BatchedTarget`] of the masked PIOP body `body` over `layout` and its
/// pads `shape`, which the verifier records on its replay from `transcript`,
/// the state before the body. The prover's pad block reads its weights.
pub fn batch<'q, T: SessionTranscript>(
    fq: &ProofPrime<'q>,
    (layout, shape): (&IntegerLayout, &IntegerPads),
    body: &[u8],
    transcript: &mut T,
) -> Result<BatchedTarget<'q>, BinaryJoltVerifierError> {
    let mut recording = PrimeRecording::new(*fq, shape).map_err(front)?;
    let mut stream = Stream::new(body, 0);
    let query = transcript.integer_query_stream(fq, layout, &mut stream, &mut recording)?;
    stream.finish()?;
    let tensor = query_tensor(fq, layout, &query).map_err(FrontError::from)?;
    let batched = recording.batched_target(&tensor.target);
    let rows = recording.finish().map_err(front)?;
    batched
        .filter(|_| rows.is_empty())
        .ok_or_else(|| FrontError::Shape.into())
}

fn front(error: PrimeError) -> BinaryJoltVerifierError {
    match error {
        PrimeError::Pads(error) => FrontError::Piop(error),
        PrimeError::Product | PrimeError::Order(_) | PrimeError::Width(_) => FrontError::Shape,
    }
    .into()
}

/// The rows of one prime-field phase over the pads of an [`IntegerPads`].
pub struct PrimeRecording<'q> {
    fq: ProofPrime<'q>,
    free: [usize; 2],
    events: Vec<(PiopSend, usize)>,
    received: usize,
    /// The private reads left to the last received event.
    left: usize,
    next: usize,
    fault: Option<PrimeError>,
    rows: Vec<AffineRow<Residue<'q>>>,
}

impl<'q> PrimeRecording<'q> {
    /// Fails unless the pads fit `fq`'s modulus.
    pub fn new(fq: ProofPrime<'q>, pads: &IntegerPads) -> Result<Self, PrimeError> {
        pads.check_modulus(&fq)?;
        Ok(Self {
            fq,
            free: pads.free_cells(),
            events: pads.events().collect(),
            received: 0,
            left: 0,
            next: 0,
            fault: None,
            rows: Vec::new(),
        })
    }

    /// The recorded rows, once the proof has sent every event of the shape in
    /// order with its planned reads.
    pub fn finish(self) -> Result<Vec<AffineRow<Residue<'q>>>, PrimeError> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        if self.left != 0 {
            return Err(PrimeError::Width(self.received.saturating_sub(1)));
        }
        if self.received != self.events.len() {
            return Err(PrimeError::Order(self.received));
        }
        Ok(self.rows)
    }

    fn fail(&mut self, fault: PrimeError) {
        self.fault = self.fault.or(Some(fault));
    }
}

impl<'q> ClaimDomain<Residue<'q>> for PrimeRecording<'q> {
    type Value = AffineRow<Residue<'q>>;
    type Error = PrimeError;

    fn constant(&self, value: Residue<'q>) -> Self::Value {
        AffineRow::constant(value)
    }

    fn add(&self, lhs: &Self::Value, rhs: &Self::Value) -> Self::Value {
        lhs.add_scaled(rhs, self.fq.one())
    }

    fn scale(&self, value: &Self::Value, scale: Residue<'q>) -> Self::Value {
        value.scale(scale)
    }

    fn define_auxiliary(&mut self, _: Self::Value) -> Result<Self::Value, PrimeError> {
        Err(PrimeError::Product)
    }

    fn product(&mut self, _: Self::Value, _: Self::Value) -> Result<Self::Value, PrimeError> {
        Err(PrimeError::Product)
    }

    fn products_into(
        &mut self,
        _: (Self::Value, Self::Value),
        _: Vec<(Self::Value, Self::Value)>,
        _: Self::Value,
    ) -> Result<(), PrimeError> {
        Err(PrimeError::Product)
    }

    fn check_zero(&mut self, row: Self::Value) -> Result<(), PrimeError> {
        self.rows.push(row);
        Ok(())
    }
}

impl<'q> PrimeDomain<'q> for PrimeRecording<'q> {
    /// The endpoint's two lanes are the free cells, so it takes no private
    /// read.
    fn receive(&mut self, send: PiopSend) {
        if self.left != 0 {
            self.fail(PrimeError::Width(self.received.saturating_sub(1)));
        }
        let planned = self.events.get(self.received).copied();
        if let Some((_, lanes)) = planned.filter(|&(event, _)| event == send) {
            self.left = if send == PiopSend::Endpoint { 0 } else { lanes };
        } else {
            self.fail(PrimeError::Order(self.received));
        }
        self.received += 1;
    }

    fn private(&mut self, wire: Residue<'q>) -> Self::Value {
        if let Some(left) = self.left.checked_sub(1) {
            self.left = left;
        } else {
            self.fail(PrimeError::Width(self.received.saturating_sub(1)));
        }
        let pad = PadIndex(self.next);
        self.next += 1;
        AffineRow::masked(wire, pad)
    }

    fn error(
        _: PrimeError,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }

    /// The constant is `u_*`, and `lambda_i` is minus the coefficient of
    /// pad i; any other variable leaves the value hidden.
    fn batched_target(&self, value: &Self::Value) -> Option<BatchedTarget<'q>> {
        let mut weights = vec![self.fq.zero(); self.free[1] + 1];
        for &(variable, coefficient) in &value.terms {
            let ResidualVar::Pad(PadIndex(pad)) = variable else {
                return None;
            };
            let weight = weights.get_mut(pad)?;
            *weight = self.fq.sub(*weight, coefficient);
        }
        Some(BatchedTarget {
            target: value.constant,
            weights,
        })
    }

    fn free_cells(&self) -> Option<[Self::Value; 2]> {
        Some(
            self.free
                .map(|pad| AffineRow::variable(ResidualVar::Pad(PadIndex(pad)))),
        )
    }
}
