//! `open.columns`, the column continuation of the family member.
//!
//! When a segment lies in a committed growth sheet, the family terminal at `r_6`
//! reads columns outside the trace column vector `C`. With the residual
//! `u = c_F·Σ_z Ω(r_6, z) A(z)`, `A(z) = Bits(r_6, z)`, and fresh `δ_y` for every
//! trace column, the continuation proves `h = Σ_z Ψ(z) A(z)` over the `log W_C`
//! column-and-sheet variables, low first, where
//! `Ψ(z) = c_F Ω(r_6, z) + Σ_y δ_y eq(z_y, z)` and `h = u + Σ_y δ_y C[y]`. Its
//! endpoint is the single trace `BitsClaim`; it replaces `rho`.

use super::family::{Deferred, FamilyMember};
use crate::commitment::{BitsGeometry, BitsOpening};
use crate::domain::{StageDomain, Sum};
use crate::error::BinaryJoltVerifierError;
use crate::field::{add_product, horner_step};
use crate::points::{equality_table, PointsError};
use crate::proof::stream::ProofChannel;
use crate::stages::append_output_values;
use binary_jolt_arith::{LOG_SHEET_COLUMNS, SHEET_COLUMNS};
use jolt_field::{One, Zero, F128};
use binary_jolt_transcript::event::{Action, Encoding, EventId, Message};
use jolt_sumcheck::CompressedSumcheckProof;
use jolt_transcript::{ClaimDomain, ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;
use std::cmp::Ordering;

/// The round degree: `Ψ` and `A` are both multilinear in `z`.
pub const COLUMNS_DEGREE: usize = 2;

/// Partials sent at the endpoint, one per low column half.
pub const PARTIALS: usize = SHEET_COLUMNS / 2;

const STAGE: &str = "open.columns";

pub(crate) fn round_count(log_committed_sheets: usize) -> usize {
    LOG_SHEET_COLUMNS + log_committed_sheets
}

fn failure(reason: impl Into<String>) -> BinaryJoltVerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: STAGE.to_owned(),
        reason: reason.into(),
    }
    .into()
}

/// The continuation's messages: `log W_C` rounds and the 128 endpoint partials.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnsProof {
    pub rounds: CompressedSumcheckProof<F128>,
    pub partials: [F128; PARTIALS],
}

/// The continuation's trace claim at `q = q_column ++ q_sheet`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnsClaim<V = F128> {
    /// `q_column`, eight in-sheet column coordinates, low first.
    pub column_point: Vec<F128>,
    /// `r_6 ++ q_sheet`, low first.
    pub row_point: Vec<F128>,
    pub partials: [V; PARTIALS],
    pub(crate) columns: Vec<V>,
}

impl<V: Clone> ColumnsClaim<V> {
    /// The claim at `column_point = q_column` and `row_point = r_6 ++ q_sheet`.
    pub fn new(column_point: Vec<F128>, row_point: Vec<F128>, partials: [V; PARTIALS]) -> Self {
        Self {
            column_point,
            row_point,
            columns: partials.iter().chain(&partials).cloned().collect(),
            partials,
        }
    }

    /// The claim at the column phase's point `q = q_column ++ q_sheet` from the family
    /// endpoint `r_6`.
    pub fn at(r_6: &[F128], q: &[F128], partials: [V; PARTIALS]) -> Self {
        let (q_column, q_sheet) = q.split_at(q.len().min(LOG_SHEET_COLUMNS));
        Self::new(
            q_column.to_vec(),
            r_6.iter().chain(q_sheet).copied().collect(),
            partials,
        )
    }

}

impl ColumnsClaim {
    /// `column_point_high = q_column[7]`.
    pub fn column_point_high(&self) -> F128 {
        self.column_point.last().copied().unwrap_or_default()
    }

    /// The claim as a commitment opening. Its column vector repeats the partials in both
    /// halves, so the scheme's slice derivation `low + q_column[7]·(low + high)` returns
    /// exactly the partials; schemes read only `column_point[7]`, the row point and the partials.
    pub fn opening(&self) -> BitsOpening<'_> {
        BitsOpening {
            geometry: BitsGeometry {
                log_rows: self.row_point.len(),
            },
            column_point: &self.column_point,
            row_point: &self.row_point,
            columns: &self.columns,
        }
    }
}

/// `Σ_b eq(q_column[0..7), b)·partials[b]`, the claimed `A(q)`.
pub fn bits_at(
    column_point: &[F128],
    partials: &[F128; PARTIALS],
) -> Result<F128, BinaryJoltVerifierError> {
    bits_at_in(&ClearDomain, column_point, partials)
}

pub(crate) fn bits_at_in<D: StageDomain>(
    domain: &D,
    column_point: &[F128],
    partials: &[D::Value; PARTIALS],
) -> Result<D::Value, BinaryJoltVerifierError> {
    let low = column_point
        .get(..LOG_SHEET_COLUMNS - 1)
        .ok_or_else(|| failure("column point is shorter than eight coordinates"))?;
    let mut scratch = partials.clone();
    let mut active = scratch.as_mut_slice();
    for &coordinate in low.iter().rev() {
        let (lo, hi) = active.split_at_mut(active.len() / 2);
        for (a, b) in lo.iter_mut().zip(hi.iter()) {
            *a = domain.add_scaled(a, &domain.add(a, b), coordinate);
        }
        active = lo;
    }
    active
        .first()
        .cloned()
        .ok_or_else(|| failure("missing column partial"))
}

/// Column mixing after the cycle batch has absorbed `C` and fixed the residual.
pub struct ColumnMix<V = F128> {
    pub deltas: Vec<F128>,
    pub input: V,
    pub coefficient: F128,
}

impl<V> ColumnMix<V> {
    pub fn draw<T: FieldTranscript<F128>, D: ClaimDomain<F128, Value = V>>(
        member: &FamilyMember<V>,
        columns: &[V],
        residual: V,
        transcript: &mut T,
        domain: &D,
    ) -> Result<Self, BinaryJoltVerifierError> {
        if columns.len() != member.trace_columns() {
            return Err(failure("the column vector has the wrong length"));
        }
        let mut input = residual;
        let mut deltas = Vec::with_capacity(columns.len());
        for column in columns {
            let delta = transcript.challenge()?;
            input = domain.add(&input, &domain.scale(column, delta));
            deltas.push(delta);
        }
        let coefficient = transcript.challenge()?;
        Ok(Self {
            deltas,
            input,
            coefficient,
        })
    }
}

/// `Ψ(q) = c_F Ω(r_6, q) + Σ_y δ_y eq(z_y, q)` from the Boolean column weights.
pub fn psi_at(
    weights: &[F128],
    deltas: &[F128],
    coefficient: F128,
    q: &[F128],
) -> Result<F128, BinaryJoltVerifierError> {
    let valid = match q.len().cmp(&(usize::BITS as usize)) {
        Ordering::Less => weights.len().min(1 << q.len()),
        Ordering::Equal => weights.len(),
        Ordering::Greater => 0,
    };
    let (weights, excess) = weights.split_at(valid);
    for (index, &weight) in excess.iter().enumerate() {
        let z = valid + index;
        let delta = deltas.get(z).copied().unwrap_or_default();
        if !(coefficient * weight + delta).is_zero() {
            return Err(failure(
                PointsError::Index {
                    index: z,
                    variables: q.len(),
                }
                .to_string(),
            ));
        }
    }
    if weights.is_empty() {
        return Ok(F128::zero());
    }

    let factors = ColumnEquality::new(q, valid)?;
    let deltas = deltas.get(..valid).unwrap_or(deltas);
    Ok(factors.psi(factors.evaluate(weights), deltas, coefficient))
}

struct ColumnEquality {
    columns: Vec<F128>,
    sheets: Vec<F128>,
    zero_bits: F128,
}

impl ColumnEquality {
    fn new(point: &[F128], valid: usize) -> Result<Self, BinaryJoltVerifierError> {
        // Coordinates above the highest index in use always select bit zero.
        let (used, zeros) = point
            .split_at_checked(valid.saturating_sub(1).bit_width() as usize)
            .ok_or_else(|| failure("column equality point is too short"))?;
        let (columns, sheets) = used.split_at(used.len().min(LOG_SHEET_COLUMNS));
        Ok(Self {
            columns: equality_table(columns).map_err(|error| failure(error.to_string()))?,
            sheets: equality_table(sheets).map_err(|error| failure(error.to_string()))?,
            zero_bits: zeros.iter().map(|&x| F128::one() - x).product(),
        })
    }

    fn evaluate(&self, values: &[F128]) -> F128 {
        values.chunks(self.columns.len()).zip(&self.sheets).fold(
            F128::zero(),
            |total, (values, &sheet)| {
                let partial = values
                    .iter()
                    .zip(&self.columns)
                    .filter(|(value, _)| !value.is_zero())
                    .fold(F128::zero(), |sum, (&value, &column)| {
                        add_product(sum, value, column)
                    });
                add_product(total, sheet, partial)
            },
        )
    }

    fn psi(&self, omega: F128, deltas: &[F128], coefficient: F128) -> F128 {
        horner_step(coefficient, omega, self.evaluate(deltas)) * self.zero_bits
    }
}

/// Absorbs the column partials in wire order after the column sumcheck rounds.
pub fn append_partials(transcript: &mut impl FieldTranscript<F128>, partials: &[F128; PARTIALS]) {
    append_output_values(transcript, partials);
}

/// The partials, sent after the column rounds and bound before the final check.
pub fn column_partials_event() -> (Action, EventId<'static>) {
    let event = EventId {
        stage: STAGE,
        message: Message::Output,
        member: 0,
        occurrence: 0,
        encoding: Encoding::Claims,
        width: PARTIALS,
    };
    (Action::Send, event)
}

/// Verifies `open.columns` from the family's deferred terminal, with the trace column
/// vector `C` already absorbed, and returns the column point `q` and the partials.
pub fn verify_stream<T: FieldTranscript<F128>, D: StageDomain>(
    deferred: &Deferred<D::Value>,
    columns: &[D::Value],
    channel: &mut ProofChannel<'_, T>,
    domain: &mut D,
) -> Result<(Vec<F128>, [D::Value; PARTIALS]), BinaryJoltVerifierError> {
    let Deferred {
        member,
        point,
        weight,
        residual,
    } = deferred;
    if !member.defers_columns() {
        return Err(failure("the hosting policy has no column continuation"));
    }
    if point.len() != member.log_t() || columns.len() != member.trace_columns() {
        return Err(failure(
            "the cycle point or the column vector has the wrong length",
        ));
    }
    let variables = round_count(member.log_committed_sheets());
    let schedule = crate::sumcheck::degree_schedule(&vec![COLUMNS_DEGREE; variables])
        .map_err(|error| failure(error.to_string()))?;
    let mix = ColumnMix::draw(
        member,
        columns,
        residual.clone(),
        &mut channel.transcript,
        domain,
    )?;
    let input = domain.scale(&mix.input, mix.coefficient);
    let (q, value) = channel.reduce_rounds_in(STAGE, &schedule, input, domain)?;
    let mut sent = [F128::default(); PARTIALS];
    channel.stream.values_into(&mut sent)?;
    domain.receive(&column_partials_event().1);
    let partials = domain.private_array(sent)?;
    append_partials(&mut channel.transcript, &sent);
    let q_column = q
        .get(..LOG_SHEET_COLUMNS)
        .ok_or_else(|| failure("column point is shorter than eight coordinates"))?;
    let factors = ColumnEquality::new(&q, member.committed_columns())?;
    let omega = member.evaluate_column_weights(point, &factors.columns, &factors.sheets)?;
    let psi = factors.psi(omega, &mix.deltas, *weight);
    let bits = bits_at_in(domain, q_column, &partials)?;
    Sum::new(domain.scale(&bits, mix.coefficient * psi))
        .check(domain, &value)
        .map_err(|error| {
            D::error(error, || {
                failure("the column endpoint disagrees with the partials")
            })
        })?;
    Ok((q, partials))
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "tests evaluate fixed small vectors"
)]
mod tests {
    use super::*;
    use crate::commitment::FaceClaim;
    use crate::whir::bridge::slice_claims;

    // keep: (d) Open derives its input locally and binds the partials after all grinds.
    #[test]
    fn column_stream_derives_input_and_binds_partials() {
        use crate::error::ProofDecodeError;
        use crate::proof::stream::Stream;
        use crate::stages::reduce::cycles::family::{TensorClaim, TensorRead, Window};
        use crate::transcript::recorded_fixture;
        use binary_jolt_arith::family::segments::Rect;
        use binary_jolt_transcript::sumcheck::append_scheduled_round;
        use jolt_sumcheck::grind_round;
        use jolt_transcript::Transcript;

        let zero = F128::zero();
        let claim = TensorClaim {
            reads: vec![TensorRead {
                rect: Rect {
                    column: 0,
                    row: 2,
                    log_columns: 0,
                    log_rows: 1,
                },
                windows: vec![Window::Eq(vec![zero])],
                omitted: Vec::new(),
            }],
            value: zero,
        };
        let member =
            FamilyMember::draw(vec![claim], 1, 1, 0, &mut recorded_fixture(b"family")).unwrap();
        let columns = vec![zero; member.trace_columns()];
        let mut prover = recorded_fixture(b"open-columns");
        let mut bytes = Vec::new();
        let mut point = Vec::new();
        let _mix = ColumnMix::draw(&member, &columns, zero, &mut prover, &ClearDomain).unwrap();
        for round in 0..round_count(1) {
            bytes.extend([0; 16 * COLUMNS_DEGREE]);
            append_scheduled_round(&mut prover, &[zero; COLUMNS_DEGREE]);
            let mut nonces = Vec::new();
            grind_round::<F128, _>(COLUMNS_DEGREE, round, &mut nonces, &mut prover).unwrap();
            for nonce in nonces {
                bytes.extend(nonce.to_le_bytes());
            }
            point.push(prover.challenge().unwrap());
        }
        let at = 72 + bytes.len();
        bytes.extend([0; 16 * PARTIALS]);
        for _ in 0..PARTIALS {
            prover.append(&zero);
        }
        let read = |bytes: &[u8]| {
            let mut channel = ProofChannel {
                stream: Stream::new(bytes, 72),
                transcript: recorded_fixture(b"open-columns"),
            };
            let deferred = Deferred {
                member: member.clone(),
                point: vec![zero],
                weight: F128::one(),
                residual: zero,
            };
            let (q, _) = verify_stream(&deferred, &columns, &mut channel, &mut ClearDomain)?;
            channel.stream.finish()?;
            assert_eq!(channel.transcript.events(), prover.events());
            Ok::<_, BinaryJoltVerifierError>(q)
        };
        assert_eq!(read(&bytes).unwrap(), point);
        let _ = bytes.pop();
        assert!(matches!(read(&bytes), Err(BinaryJoltVerifierError::Wire {
            at: offset, error: ProofDecodeError::Truncated,
        }) if offset == at));
    }

    // keep: (c) the doubled opening slices back to the original partials
    #[test]
    fn the_doubled_opening_yields_exactly_the_partials() {
        let partials: [F128; PARTIALS] =
            std::array::from_fn(|b| F128::from_raw(0x9e37_79b9 * (b as u128 + 3)));
        let claim = ColumnsClaim::new(
            (0..8).map(|i| F128::from_raw(17 + i)).collect(),
            (0..5).map(|i| F128::from_raw(101 + i)).collect(),
            partials,
        );
        let opening = claim.opening();
        let slices = slice_claims(
            &FaceClaim {
                row_point: opening.row_point,
                column_point: opening.column_point,
                columns: opening.columns,
            },
            opening.geometry,
        )
        .unwrap();
        assert_eq!(slices, partials);
        let mut storage = [F128::zero(); PARTIALS];
        let bits = opening.claim(&mut storage).unwrap();
        assert_eq!(bits.column_point_high, claim.column_point_high());
        assert_eq!(bits.row_point, claim.row_point.as_slice());
        assert_eq!(*bits.partials, partials);
    }

    // keep: (c) a Boolean vertex selects its partial using only low coordinates
    #[test]
    fn bits_at_is_the_low_column_tensor() {
        let partials: [F128; PARTIALS] = std::array::from_fn(|b| F128::from_raw(b as u128 * 5 + 1));
        let mut q = vec![F128::zero(); 8];
        q[0] = F128::one();
        q[3] = F128::one();
        q[7] = F128::from_raw(77);
        assert_eq!(bits_at(&q, &partials).unwrap(), partials[9]);
    }

    // keep: (e) column evaluation rejects a point without sheet coordinates
    #[test]
    fn column_evaluation_respects_sheet_bits_and_absent_high_coordinates() {
        let column = SHEET_COLUMNS + 2;
        let coefficient = F128::from_raw(7);
        let delta = F128::from_raw(9);
        let weight = F128::from_raw(13);
        let weights: Vec<_> = (0..=column)
            .map(|index| {
                if index == column {
                    weight
                } else {
                    F128::zero()
                }
            })
            .collect();
        let deltas: Vec<_> = (0..=column)
            .map(|index| if index == column { delta } else { F128::zero() })
            .collect();
        let mut point: Vec<_> = (0..=LOG_SHEET_COLUMNS)
            .map(|bit| {
                if column >> bit & 1 == 1 {
                    F128::one()
                } else {
                    F128::zero()
                }
            })
            .collect();
        let expected = coefficient * weight + delta;
        assert!(psi_at(&weights, &deltas, coefficient, &point).is_ok_and(|value| value == expected));
        let high = F128::from_raw(3);
        point.push(high);
        assert!(psi_at(&weights, &deltas, coefficient, &point)
            .is_ok_and(|value| value == expected * (F128::one() - high)));
        assert!(psi_at(&weights, &deltas, coefficient, &[]).is_err());
    }
}
