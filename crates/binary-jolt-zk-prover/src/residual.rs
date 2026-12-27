//! The prover of the residual zero-check: the intermediate block, the mask
//! sum, the rounds of the sum-check on `U + εG` and the endpoint, in the
//! order of `binary_jolt_zk_verifier::residual::bind`.

use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::transcript::PreparedTranscript;
use binary_jolt_zk_common::residual::{mask_term, Cells, Tables, DEGREE};
use binary_jolt_zk_common::rows::{Counter, RowError};
use binary_jolt_zk_common::{AffineRow, Encoding, EventId, Message, PadIndex, Sends, F128};
use binary_jolt_zk_verifier::residual::{bind, conclude, cover, Grinds, Side};
use binary_jolt_zk_verifier::rows::{Plan, Recorded, Resolved};
use binary_jolt_zk_verifier::{Opening, ResidualError, ResidualProof};

use crate::seed::{Session, StreamError};

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]
mod tests;

const ZERO: F128 = F128::from_raw(0);

/// The residual cells in [`Cells`] order from the session's residual streams,
/// sized by the counting plan so that they are committed before the first
/// challenge. Each of the four streams starts at slot zero.
pub fn cells(plan: &Plan, session: &Session<'_>) -> Result<Vec<F128>, StreamError> {
    let masks = Cells {
        base: 0,
        k: plan.rounds(),
    }
    .masks() as u64;
    let mut cells = session.binary_mask(0..masks)?;
    cells.extend(session.cover_a(0..1)?);
    cells.extend(session.cover_b(0..1)?);
    cells.extend(session.target_pad(0..1)?);
    Ok(cells)
}

/// The intermediate block `u_j = L_j R_j + p_{G+j}` in slot order, where
/// `pads` holds the private coordinates of the stage sends and the slots.
pub fn intermediates(recorded: &Recorded, pads: &[F128]) -> Result<Vec<F128>, ResidualError> {
    check_pads(recorded, pads)?;
    let relation = recorded.relation();
    let layout = &relation.layout;
    let mut block = Vec::with_capacity(relation.num_witness);
    for (slot, &row) in recorded.definitions().iter().enumerate() {
        let row = relation.products.get(row).ok_or(RowError::Overflow)?;
        let pad = AffineRow::masked(ZERO, PadIndex(layout.auxiliary.start + slot));
        let mut sum = value(&pad, pads, &[])?;
        for pair in row.pairs() {
            sum += value(&pair.x.form(), pads, &block)? * value(&pair.y, pads, &block)?;
        }
        block.push(sum);
    }
    Ok(block)
}

/// Sends, binds and returns the residual's fields, grinding at each positive
/// site of `grinds`, with the equations that the opening must prove. `cells`
/// comes from [`cells`]. The fields are already hidden, so `sends` adds no
/// pad, and the proof carries what it returns.
pub fn prove<T: PreparedTranscript, S: Sends<F128>>(
    recorded: &Recorded,
    pads: &[F128],
    cells: &[F128],
    grinds: &Grinds,
    transcript: &mut T,
    sends: &mut S,
) -> Result<(ResidualProof, Opening), ResidualError> {
    let planned = recorded.cells().count();
    let Some((masks, &[xi_a, xi_b, pi_c])) = cells.split_last_chunk::<3>() else {
        return Err(cell_count(planned, cells.len()));
    };
    if cells.len() != planned {
        return Err(cell_count(planned, cells.len()));
    }
    check_pads(recorded, pads)?;
    let mut prover = Prover {
        recorded,
        pads,
        masks,
        covers: [xi_a, xi_b],
        pi_c,
        tables: None,
        sends,
    };
    conclude(bind(recorded, grinds, &mut prover, transcript)?)
}

struct Prover<'a, S> {
    recorded: &'a Recorded,
    pads: &'a [F128],
    masks: &'a [F128],
    covers: [F128; 2],
    pi_c: F128,
    tables: Option<Tables<F128>>,
    sends: &'a mut S,
}

impl<S: Sends<F128>> Prover<'_, S> {
    /// The sink's copy of `fields`.
    fn send<const N: usize>(
        &mut self,
        message: Message,
        occurrence: usize,
        fields: [F128; N],
    ) -> Result<[F128; N], ResidualError> {
        let sent = self.sent("binary-residual", message, occurrence, &fields);
        let got = sent.len();
        sent.try_into()
            .map_err(|_| ResidualError::Width { expected: N, got })
    }

    fn sent(
        &mut self,
        stage: &str,
        message: Message,
        occurrence: usize,
        fields: &[F128],
    ) -> Vec<F128> {
        let event = EventId {
            stage,
            message,
            member: 0,
            occurrence,
            encoding: Encoding::Vector,
            width: fields.len(),
        };
        self.sends.send(&event, fields).into_owned()
    }

    /// The mask polynomial of the next round after the challenges `prefix`.
    fn mask(&self, prefix: &[F128]) -> [F128; DEGREE + 1] {
        let k = self.recorded.cells().k;
        let mut sum = [ZERO; DEGREE + 1];
        for (index, &sigma) in self.masks.iter().enumerate() {
            let term = mask_term(index / DEGREE, index % DEGREE, k, prefix);
            for (slot, coefficient) in sum.iter_mut().zip(term) {
                *slot += sigma * coefficient;
            }
        }
        sum
    }

    #[expect(
        clippy::expect_used,
        reason = "bind asks for the mask sum, which builds the tables, before any round"
    )]
    fn tables(&mut self) -> &mut Tables<F128> {
        self.tables
            .as_mut()
            .expect("the mask sum builds the tables")
    }
}

impl<T: PreparedTranscript, S: Sends<F128>> Side<T> for Prover<'_, S> {
    fn intermediates(&mut self) -> Result<Vec<F128>, ResidualError> {
        let block = intermediates(self.recorded, self.pads)?;
        if block.is_empty() {
            return Ok(block);
        }
        Ok(self.sent("intermediates", Message::Input, 0, &block))
    }

    fn mask_sum(&mut self, resolved: &Resolved, tau: &[F128]) -> Result<F128, ResidualError> {
        let products = &resolved.relation.products;
        let pads = self.pads;
        self.tables = Some(Tables::new(products, tau, ZERO, |row| {
            value(row, pads, &[])
        })?);
        let sum = self.mask(&[]).iter().skip(1).copied().sum();
        let [sum] = self.send(Message::Input, 0, [sum])?;
        Ok(sum)
    }

    fn round(
        &mut self,
        round: usize,
        epsilon: F128,
        alpha: &[F128],
    ) -> Result<[F128; DEGREE], ResidualError> {
        let mut poly = self.mask(alpha);
        let covers = self.covers;
        let residual = round_poly(self.tables(), round, covers);
        for (slot, coefficient) in poly.iter_mut().zip(residual) {
            *slot += epsilon * coefficient;
        }
        let [c0, _, c2, c3, c4] = poly;
        self.send(Message::Round, round, [c0, c2, c3, c4])
    }

    fn challenge(&mut self, round: usize, challenge: F128) {
        let [xi_a, xi_b] = self.covers;
        let tables = self.tables();
        for table in [&mut tables.w, &mut tables.a, &mut tables.b, &mut tables.c] {
            fold(table, challenge);
        }
        let covered = match round {
            0 => Some((&mut tables.a, xi_a)),
            1 => Some((&mut tables.b, xi_b)),
            _ => None,
        };
        if let Some((table, xi)) = covered {
            for entry in table.iter_mut() {
                *entry += xi * cover(challenge);
            }
        }
    }

    fn endpoint(&mut self) -> Result<[F128; 3], ResidualError> {
        let pi_c = self.pi_c;
        let tables = self.tables();
        let first = |table: &[F128]| table.first().copied().unwrap_or_default();
        let endpoint = [first(&tables.a), first(&tables.b), first(&tables.c) + pi_c];
        self.send(Message::Output, 0, endpoint)
    }

    fn nonce(&mut self, transcript: &T, bits: GrindBits) -> Result<Option<u64>, ResidualError> {
        let search = transcript
            .prepare_pow()
            .and_then(|pow| pow.search(bits.get().into()));
        Ok(search.map_err(BinaryJoltVerifierError::from)?)
    }
}

fn check_pads(recorded: &Recorded, pads: &[F128]) -> Result<(), ResidualError> {
    let planned = recorded.relation().layout.num_pads;
    if pads.len() != planned {
        return Err(cell_count(planned, pads.len()));
    }
    Ok(())
}

fn cell_count(planned: usize, recorded: usize) -> ResidualError {
    RowError::Count {
        counter: Counter::Cells,
        planned,
        recorded,
    }
    .into()
}

fn value(form: &AffineRow<F128>, pads: &[F128], block: &[F128]) -> Result<F128, RowError> {
    form.terms
        .iter()
        .try_fold(form.constant, |sum, &(variable, coefficient)| {
            let value = variable.value(pads, block);
            Ok(sum + coefficient * value.map_err(|_| RowError::Dependency(variable))?)
        })
}

/// `Σ_x W(X, x) (A'(X, x) B'(X, x) − C(X, x))` over the tables bound so far,
/// with `covers` the multipliers of the cover on coordinates zero and one.
fn round_poly(tables: &Tables<F128>, round: usize, covers: [F128; 2]) -> [F128; DEGREE + 1] {
    let lines = |table: &[F128]| {
        let (pairs, _) = table.as_chunks::<2>();
        pairs
            .iter()
            .map(|&[lo, hi]| [lo, lo + hi])
            .collect::<Vec<_>>()
    };
    let [w, a, b, c] = [&tables.w, &tables.a, &tables.b, &tables.c].map(|t| lines(t));
    let covered = |[lo, linear]: [F128; 2], xi: F128, at: usize| {
        let xi = if round == at { xi } else { ZERO };
        [lo, linear + xi, xi]
    };
    let mut sum = [ZERO; DEGREE + 1];
    for (((w, a), b), c) in w.into_iter().zip(a).zip(b).zip(c) {
        let mut product = mul(&covered(a, covers[0], 0), &covered(b, covers[1], 1));
        for (slot, c) in product.iter_mut().zip(c) {
            *slot += c;
        }
        for (slot, term) in sum.iter_mut().zip(mul(&w, &product)) {
            *slot += term;
        }
    }
    sum
}

fn mul(x: &[F128], y: &[F128]) -> [F128; DEGREE + 1] {
    let mut out = [ZERO; DEGREE + 1];
    for (shift, &coefficient) in x.iter().enumerate() {
        for (slot, &term) in out.iter_mut().skip(shift).zip(y) {
            *slot += coefficient * term;
        }
    }
    out
}

fn fold(table: &mut Vec<F128>, challenge: F128) {
    let (pairs, _) = table.as_chunks::<2>();
    *table = pairs
        .iter()
        .map(|&[lo, hi]| lo + challenge * (lo + hi))
        .collect();
}
