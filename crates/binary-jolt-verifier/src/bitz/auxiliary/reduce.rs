//! Auxiliary member of `spartan.outer`: every auxiliary bit claim, batched with its own
//! coefficient, reduced to one claim on the root.
//!
//! With `A` the payload bits and `W = sum_i gamma_i sum_T W_T` the batched claim weight, the
//! reduction proves `sum_i gamma_i v_i = sum_s W(s) A(s)` over all `variables` payload
//! coordinates, low first, in degree-two rounds. Its endpoint `q` closes with the 128 partials
//! `P_b = sum_z eq(q[7..], z) A(b, z)`: the verifier checks
//! `W(q) sum_b eq(q[..7], b) P_b` and passes `(q[..LOG_SHEET_COLUMNS], q[LOG_SHEET_COLUMNS..], P)`
//! to the opening as a
//! [`ColumnsClaim`].
//!
//! The tail after the last table is unconstrained: every `W_T` vanishes outside
//! its table ([`term_table`] admits only layout tables), so the sum ignores the tail bits, and
//! the opening binds the partials to the committed polynomial, tail included. A nonzero tail
//! changes the proof, not what it proves.
//!
use super::{AuxCommitted, AuxError, AuxPending, AuxSource};
use crate::{
    bitz::{
        exponent::claims::TensorTerm,
        leaves::AuxiliaryEndpoint,
        plan::{AuxLayout, AuxTable},
    },
    domain::{StageDomain, Sum},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    points::{eq, fold_high, PointsError},
    stages::{
        engine::Hosted,
        hosted::Fields,
        reduce::cycles::columns::{bits_at_in, ColumnsClaim, PARTIALS},
    },
};
use binary_jolt_arith::LOG_SHEET_COLUMNS;
use jolt_field::{One, Zero, F128};
use jolt_transcript::FieldTranscript;
use jolt_verifier::VerifierError;

/// Both the claim weight and the payload are multilinear in each coordinate.
pub const DEGREE: usize = 2;

/// The table a term reads, after checking that its row and column factors span exactly that
/// table and that the table starts inside `variables` coordinates. A pad-block chain's tables
/// need not be aligned to their size.
pub fn term_table(
    layout: &AuxLayout,
    term: &TensorTerm,
    variables: usize,
) -> Result<AuxTable, AuxError> {
    let table = layout.table(term.table).ok_or(AuxError::Term)?;
    let log_bits = usize::from(table.log_bits());
    let rows = term.rows.len();
    let inside = table.offset().checked_shr(variables as u32) == Some(0);
    if !rows.is_power_of_two()
        || rows.trailing_zeros() as usize + term.columns.len() != log_bits
        || log_bits > variables
        || !inside
    {
        return Err(AuxError::Term);
    }
    Ok(table)
}

/// `W_T(q) = sum_i w(i) eq(q, offset + i)`, the term's weight at a payload point; for a table
/// aligned to its size, `rows~(q[..r]) eq(columns, q[r..L]) prod_{k >= L} eq(q_k, offset_k)`.
pub fn term_weight(table: AuxTable, term: &TensorTerm, q: &[F128]) -> Result<F128, AuxError> {
    term_weight_with_scratch(table, term, q, &mut Vec::new())
}

fn term_weight_with_scratch(
    table: AuxTable,
    term: &TensorTerm,
    q: &[F128],
    scratch: &mut Vec<F128>,
) -> Result<F128, AuxError> {
    if q.len() < usize::from(table.log_bits()) {
        return Err(AuxError::Term);
    }
    if table.offset().trailing_zeros() < u32::from(table.log_bits()) {
        return shifted_weight(table, term, q);
    }
    let row_log = term.rows.len().trailing_zeros() as usize;
    let log_bits = usize::from(table.log_bits());
    let (row_point, rest) = q.split_at_checked(row_log).ok_or(AuxError::Term)?;
    let (column_point, high) = log_bits
        .checked_sub(row_log)
        .and_then(|columns| rest.split_at_checked(columns))
        .ok_or(AuxError::Term)?;
    let maximum = usize::BITS as usize - 1;
    if row_log > maximum {
        return Err(PointsError::Dimension {
            expected: maximum,
            actual: row_log,
        }
        .into());
    }
    let rows = term.rows.get(..1 << row_log).ok_or(AuxError::Term)?;
    scratch.clear();
    scratch
        .try_reserve_exact(rows.len() / 2)
        .map_err(|_| PointsError::Allocation { variables: row_log })?;
    let rows = fold_high(rows, row_point.iter(), scratch)
        .first()
        .copied()
        .ok_or(AuxError::Term)?;
    let position = high
        .iter()
        .enumerate()
        .map(|(k, &coordinate)| {
            let shift = u32::try_from(log_bits + k).unwrap_or(u32::MAX);
            if table.offset().checked_shr(shift).unwrap_or(0) & 1 == 1 {
                coordinate
            } else {
                F128::one() + coordinate
            }
        })
        .product::<F128>();
    Ok(rows * eq(&term.columns, column_point)? * position)
}

/// `W_T(q) = sum_i w(i) eq(q, offset + i)` for a table not aligned to its size, with the carry
/// of `offset + i` as a two-state automaton over the coordinates, low first.
fn shifted_weight(table: AuxTable, term: &TensorTerm, q: &[F128]) -> Result<F128, AuxError> {
    let zero = F128::zero();
    let bit = |k: usize| {
        let shifted = u32::try_from(k)
            .ok()
            .and_then(|k| table.offset().checked_shr(k));
        shifted.is_some_and(|offset| offset & 1 == 1)
    };
    let row_log = term.rows.len().trailing_zeros() as usize;
    let (row_point, rest) = q.split_at_checked(row_log).ok_or(AuxError::Term)?;
    let mut carries = [term.rows.clone(), vec![zero; term.rows.len()]];
    for (k, &t) in row_point.iter().enumerate() {
        let [low, high] = &carries;
        let (low, high) = (low.as_chunks::<2>().0.iter().zip(high.as_chunks::<2>().0))
            .map(|(&low, &high)| {
                let [low, high] = carry_step([low, high], bit(k), t);
                (low, high)
            })
            .unzip();
        carries = [low, high];
    }
    let [low, high] = carries.map(|carry| carry.first().copied());
    let mut state = [low.ok_or(AuxError::Term)?, high.ok_or(AuxError::Term)?];
    for (k, &t) in rest.iter().enumerate() {
        let one = F128::one();
        let [w0, w1] = (term.columns.get(k)).map_or([one, zero], |&column| [column + one, column]);
        let [s0, s1] = state;
        state = carry_step(
            [[s0 * w0, s0 * w1], [s1 * w0, s1 * w1]],
            bit(row_log + k),
            t,
        );
    }
    Ok(state[0])
}

/// One coordinate `t` of `offset + i` at offset bit `b`: `a[c][x]` weighs bit `x` of `i` under
/// carry `c`, and the result weighs each carry out by `eq(t, b + x + c)`.
fn carry_step(a: [[F128; 2]; 2], b: bool, t: F128) -> [F128; 2] {
    let [[a00, a01], [a10, a11]] = a;
    let zero = t + F128::one();
    if b {
        [a00 * t, (a01 + a10) * zero + a11 * t]
    } else {
        [a00 * zero + (a01 + a10) * t, a11 * zero]
    }
}

pub struct AuxDraw<'a, V = F128> {
    claims: &'a [AuxiliaryEndpoint<V>],
    degrees: Vec<usize>,
    tables: Vec<Vec<AuxTable>>,
    gammas: Vec<F128>,
}

/// The auxiliary member hosted at `index` among its batch's hosted members.
pub struct AuxHost<'a, V> {
    pub draw: &'a AuxDraw<'a, V>,
    pub index: usize,
}

impl<V: Clone, D: StageDomain<Value = V>, I, O: Fields<V>> Hosted<D, I, O> for AuxHost<'_, V> {
    fn degrees(&self) -> &[usize] {
        self.draw.degrees()
    }

    fn input(&self, _: &I, domain: &mut D) -> Result<V, BinaryJoltVerifierError> {
        Ok(self.draw.input_in(domain))
    }

    fn terminal(
        &self,
        outputs: &O,
        point: &[F128],
        domain: &mut D,
    ) -> Result<Option<Sum<V>>, BinaryJoltVerifierError> {
        let fields = outputs
            .fields(self.index)
            .and_then(|fields| fields.try_into().ok());
        let terminal =
            self.draw
                .terminal_in(domain, point, fields.ok_or(ProofDecodeError::ProofShape)?);
        terminal
            .map(|value| Some(Sum::new(value)))
            .map_err(|error| {
                VerifierError::StageClaimSumcheckFailed {
                    stage: "spartan.outer".to_owned(),
                    reason: error.to_string(),
                }
                .into()
            })
    }
}

impl<'a, V: Clone> AuxDraw<'a, V> {
    pub fn new<T: FieldTranscript<F128>>(
        source: &AuxSource,
        claims: &'a [AuxiliaryEndpoint<V>],
        transcript: &mut T,
    ) -> Result<Self, AuxError> {
        let variables = source.variables();
        let tables = claims
            .iter()
            .map(|claim| {
                claim
                    .terms
                    .iter()
                    .map(|term| term_table(&source.layout, term, variables))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        let gammas = transcript.challenge_vector(claims.len())?;
        Ok(Self {
            claims,
            degrees: vec![DEGREE; variables],
            tables,
            gammas,
        })
    }

    pub(crate) fn terminal_in(
        &self,
        domain: &impl StageDomain<Value = V>,
        point: &[F128],
        partials: &[V; PARTIALS],
    ) -> Result<V, AuxError> {
        let mut weight = F128::zero();
        let mut scratch = Vec::new();
        for ((&gamma, claim), tables) in self.gammas.iter().zip(self.claims).zip(&self.tables) {
            for (term, &table) in claim.terms.iter().zip(tables) {
                weight += gamma * term_weight_with_scratch(table, term, point, &mut scratch)?;
            }
        }
        let bits = bits_at_in(domain, point, partials).map_err(|_| AuxError::Term)?;
        Ok(domain.scale(&bits, weight))
    }
    pub fn degrees(&self) -> &[usize] {
        &self.degrees
    }

    pub fn input_in(&self, domain: &impl StageDomain<Value = V>) -> V {
        self.gammas
            .iter()
            .zip(self.claims)
            .fold(domain.constant(F128::zero()), |sum, (&gamma, claim)| {
                domain.add(&sum, &domain.scale(&claim.value, gamma))
            })
    }
}

impl AuxCommitted {
    pub fn into_pending<V: Clone>(
        self,
        point: &[F128],
        partials: [V; PARTIALS],
    ) -> Result<AuxPending<V>, AuxError> {
        let (column, row) = point
            .split_at_checked(LOG_SHEET_COLUMNS)
            .ok_or(AuxError::Term)?;
        let claim = ColumnsClaim::new(column.to_vec(), row.to_vec(), partials);
        Ok(AuxPending {
            state: self.state,
            claim,
        })
    }
}
