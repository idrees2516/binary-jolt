//! The counting and recording domains of the generic stage verifier
//! (S2, One verifier and three domains, and Intermediate products).
//!
//! The counting pass walks the checks of a public shape and fixes a [`Plan`].
//! The recording pass walks them again on padded sends, checks every index
//! against the plan and writes each comparison as a row. A private read is
//! the affine form `s_i + p_i`, and both operands of a product may be affine.
//! A product that a later operation needs as a value takes the next slot `j`,
//! with pad `G + j`, and the next product row `L_j·R_j = u_j + p_{G+j}`. An
//! equality of products takes one product row for all its pairs; an equality
//! without products takes an affine row. Neither domain reveals a value.
//! A failed read still returns a value, so both domains keep their first
//! error, and `finish` reports it.

use crate::residual::Shape;
use binary_jolt_verifier::domain::{PrimeWork, StageDomain, TraceRead};
use binary_jolt_verifier::{error::BinaryJoltVerifierError, ClaimDomain};
use binary_jolt_zk_common::residual::{variables, Cells};
use binary_jolt_zk_common::rows::{operand, Counter, Event, ObligationId, RowError};
use binary_jolt_zk_common::{
    Action, AffineRow, EventId, PadIndex, PadLayout, ProductPair, ProductRow, ResidualRelation,
    ResidualVar, F128,
};
use std::iter::Enumerate;
use std::ops::Range;
use std::slice::Iter;

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]
mod tests;

type Read<T> = Result<T, BinaryJoltVerifierError>;
type Pair = (AffineRow<F128>, AffineRow<F128>);

/// A deferred opening claim: its identity, its value and the trace read it names.
pub type Obligation = (ObligationId, AffineRow<F128>, TraceRead);

/// What the counting pass fixes before the first challenge: the tape of
/// events with their actions, the product row that defines each slot, the
/// affine row count, the pair count of each product row and the obligations
/// in registration order. Only [`Counting::finish`] builds a nonempty plan.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan {
    tape: Vec<(Event, Action)>,
    definitions: Vec<usize>,
    affine: usize,
    products: Vec<usize>,
    pairs: usize,
    obligations: Vec<ObligationId>,
}

impl Plan {
    /// The rounds `k` of the residual sum-check, which fix the residual cells
    /// before the first challenge.
    pub fn rounds(&self) -> usize {
        variables(self.pairs)
    }

    /// The tape's steps, which alone number the send pads `[0, G)`.
    pub fn steps(&self) -> Steps<'_> {
        Steps {
            tape: self.tape.iter().enumerate(),
            next: 0,
        }
    }

    /// `G` sends followed by `I` intermediate slots.
    pub fn layout(&self) -> Result<PadLayout, RowError> {
        let sends = (self.steps()).try_fold(0, |_, step| step.map(|step| step.pads.end))?;
        PadLayout::new(sends, self.definitions.len()).map_err(|_| RowError::Overflow)
    }

    /// The `G + I` pads and the residual cells, which level 0 carries after
    /// the shape cells.
    pub fn private(&self) -> Result<usize, RowError> {
        let cells = Cells {
            base: 0,
            k: self.rounds(),
        };
        Ok(self.layout()?.num_pads + cells.count())
    }

    /// The stage obligations, in list order.
    pub fn obligations(&self) -> &[ObligationId] {
        &self.obligations
    }

    /// The counts that size the residual segment before any proof value is
    /// decoded.
    pub fn shape(&self) -> Shape {
        Shape {
            slots: self.definitions.len(),
            affine: self.affine,
            products: self.products.len(),
            k: self.rounds(),
        }
    }
}

/// One tape event with its ordinal and its pads: a send takes one per lane
/// after the previous send's, and an absorb or a skip takes none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step<'p> {
    pub ordinal: usize,
    pub event: &'p Event,
    pub action: Action,
    pub pads: Range<usize>,
}

/// The steps of a [`Plan`] in tape order.
#[derive(Clone, Debug)]
pub struct Steps<'p> {
    tape: Enumerate<Iter<'p, (Event, Action)>>,
    next: usize,
}

impl<'p> Iterator for Steps<'p> {
    type Item = Result<Step<'p>, RowError>;

    fn next(&mut self) -> Option<Self::Item> {
        let (ordinal, (event, action)) = self.tape.next()?;
        let width = if *action == Action::Send {
            event.width
        } else {
            0
        };
        let Some(end) = self.next.checked_add(width) else {
            return Some(Err(RowError::Overflow));
        };
        let pads = std::mem::replace(&mut self.next, end)..end;
        Some(Ok(Step {
            ordinal,
            event,
            action: *action,
            pads,
        }))
    }
}

/// The next obligation of `producer`, which must be on `tape`.
fn obligation(
    tape: &[(Event, Action)],
    earlier: &[ObligationId],
    producer: &EventId<'_>,
) -> Result<ObligationId, RowError> {
    let producer = Event::from(producer);
    if tape.iter().any(|(event, _)| *event == producer) {
        Ok(ObligationId::next(producer, earlier))
    } else {
        Err(RowError::Unproduced(producer))
    }
}

/// The counting domain: values carry no data, and every allocation follows
/// the shape alone.
#[derive(Debug, Default)]
pub struct Counting {
    plan: Plan,
    next: usize,
    reads: usize,
    error: Option<RowError>,
}

impl Counting {
    /// Appends `event` to the tape. A sent event takes the next pads.
    pub fn event(&mut self, event: &EventId<'_>, action: Action) {
        self.close();
        let event = Event::from(event);
        if self.plan.tape.iter().any(|(seen, _)| *seen == event) {
            let ordinal = self.plan.tape.len();
            self.keep(RowError::Duplicate { ordinal });
        }
        self.plan.tape.push((event, action));
        self.reads = 0;
    }

    /// Registers the next deferred opening claim of `producer`.
    pub fn oblige(&mut self, producer: &EventId<'_>) {
        match obligation(&self.plan.tape, &self.plan.obligations, producer) {
            Ok(id) => self.plan.obligations.push(id),
            Err(error) => self.keep(error),
        }
    }

    pub fn finish(mut self) -> Result<Plan, RowError> {
        self.close();
        self.error.map_or(Ok(self.plan), Err)
    }

    fn keep(&mut self, error: RowError) {
        self.error = self.error.take().or(Some(error));
    }

    /// Counts the next product row with `pairs` pairs.
    fn pairs(&mut self, pairs: Option<usize>) {
        let total = pairs.and_then(|pairs| self.plan.pairs.checked_add(pairs));
        match (pairs, total) {
            (Some(pairs), Some(total)) => {
                self.plan.products.push(pairs);
                self.plan.pairs = total;
            }
            _ => self.keep(RowError::Overflow),
        }
    }

    fn sending(&self) -> Option<&Event> {
        let last = self.plan.tape.last();
        last.and_then(|(event, action)| (*action == Action::Send).then_some(event))
    }

    fn close(&mut self) {
        if let Some(event) = self.sending().filter(|e| e.width != self.reads) {
            let error = count(Counter::Reads, event.width, self.reads);
            self.keep(error);
        }
    }
}

impl ClaimDomain<F128> for Counting {
    type Value = ();
    type Error = RowError;

    fn constant(&self, _: F128) {}

    fn add(&self, (): &(), (): &()) {}

    fn scale(&self, (): &(), _: F128) {}

    fn define_auxiliary(&mut self, (): ()) -> Result<(), RowError> {
        self.keep(RowError::Auxiliary);
        Err(RowError::Auxiliary)
    }

    fn product(&mut self, (): (), (): ()) -> Result<(), RowError> {
        self.plan.definitions.push(self.plan.products.len());
        self.pairs(Some(1));
        Ok(())
    }

    fn products_into(&mut self, _: ((), ()), rest: Vec<((), ())>, (): ()) -> Result<(), RowError> {
        self.pairs(rest.len().checked_add(1));
        Ok(())
    }

    fn check_zero(&mut self, (): ()) -> Result<(), RowError> {
        self.plan.affine += 1;
        Ok(())
    }
}

impl StageDomain for Counting {
    fn private(&mut self, _: F128) -> Read<()> {
        match self.sending().map(|event| event.width) {
            Some(width) if self.reads < width => self.reads += 1,
            _ => self.keep(RowError::Range {
                pad: self.next,
                expected: None,
            }),
        }
        self.next += 1;
        Ok(())
    }

    fn error(
        _: RowError,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }

    fn receive(&mut self, event: &EventId<'_>) {
        self.event(event, Action::Send);
    }

    fn oblige_trace(&mut self, _: impl FnOnce(&Self) -> ((), TraceRead)) {
        let last = self.plan.tape.last().map(|(event, _)| event.clone());
        if let Some(event) = last {
            self.oblige(&event.id());
        }
    }

    fn step(&mut self, event: &EventId<'_>, action: Action) {
        self.event(event, action);
    }

    fn prime<'q, W: PrimeWork<'q>>(&mut self, work: W) -> Read<W::Output> {
        crate::prime::record(work)
    }
}

/// The recording domain over a counted [`Plan`].
#[derive(Debug)]
pub struct Recording<'p> {
    plan: &'p Plan,
    sends: usize,
    steps: Steps<'p>,
    tape: usize,
    open: Option<Range<usize>>,
    next: usize,
    affine: Vec<AffineRow<F128>>,
    products: Vec<ProductRow<F128>>,
    definitions: Vec<usize>,
    obligations: Vec<Obligation>,
    error: Option<RowError>,
}

impl<'p> Recording<'p> {
    pub fn new(plan: &'p Plan) -> Result<Self, RowError> {
        Ok(Self {
            plan,
            sends: plan.layout()?.auxiliary.start,
            steps: plan.steps(),
            tape: 0,
            open: None,
            next: 0,
            affine: Vec::new(),
            products: Vec::new(),
            definitions: Vec::new(),
            obligations: Vec::new(),
            error: None,
        })
    }

    /// Takes the next event of the tape, after the open send is fully read.
    pub fn open(&mut self, event: &EventId<'_>, action: Action) -> Result<(), RowError> {
        self.close()?;
        let event = Event::from(event);
        let mut steps = self.steps.clone();
        if let Some(step) = steps.next().transpose()? {
            if *step.event == event && step.action == action {
                self.open = Some(step.pads);
                self.steps = steps;
                self.tape += 1;
                return Ok(());
            }
        }
        let ordinal = self.tape;
        let earlier = self.plan.tape.get(..ordinal).unwrap_or_default();
        if earlier.iter().any(|(seen, _)| *seen == event) {
            return Err(RowError::Duplicate { ordinal });
        }
        Err(RowError::Order { ordinal })
    }

    /// The send `sent` of pad `pad`, which must be the open event's next pad.
    pub fn read(&mut self, pad: PadIndex, sent: F128) -> Result<AffineRow<F128>, RowError> {
        let next = self.next;
        let expected = self.open.as_ref().filter(|open| open.contains(&next));
        if expected.is_none() || pad.0 != next {
            return Err(RowError::Range {
                pad: pad.0,
                expected: expected.map(|_| next),
            });
        }
        self.next += 1;
        Ok(AffineRow::masked(sent, pad))
    }

    /// Registers `value`, which `read` names, as the next deferred opening
    /// claim of `producer`.
    pub fn oblige(
        &mut self,
        producer: &EventId<'_>,
        value: AffineRow<F128>,
        read: TraceRead,
    ) -> Result<ObligationId, RowError> {
        self.defined(&value)?;
        let tape = self.plan.tape.get(..self.tape).unwrap_or_default();
        let matched = self.obligations.len();
        let earlier = self.plan.obligations.get(..matched).unwrap_or_default();
        let id = obligation(tape, earlier, producer)?;
        match self.plan.obligations.get(matched) {
            Some(planned) if *planned == id => {}
            Some(planned) => return Err(RowError::Missing(planned.clone())),
            None => {
                let planned = self.plan.obligations.len();
                return Err(count(Counter::Obligations, planned, planned + 1));
            }
        }
        self.obligations.push((id.clone(), value, read));
        Ok(id)
    }

    /// The rows, once every counter reaches its plan.
    pub fn finish(self) -> Result<Recorded, RowError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        self.close()?;
        let plan = self.plan;
        if let Some(missing) = plan.obligations.get(self.obligations.len()) {
            return Err(RowError::Missing(missing.clone()));
        }
        for (counter, planned, recorded) in [
            (Counter::Events, plan.tape.len(), self.tape),
            (
                Counter::Slots,
                plan.definitions.len(),
                self.definitions.len(),
            ),
            (Counter::Affine, plan.affine, self.affine.len()),
            (Counter::Products, plan.products.len(), self.products.len()),
        ] {
            if planned != recorded {
                return Err(count(counter, planned, recorded));
            }
        }
        let layout = plan.layout()?;
        let cells = Cells {
            base: layout.num_pads,
            k: plan.rounds(),
        };
        Ok(Recorded {
            relation: ResidualRelation {
                affine: self.affine,
                products: self.products,
                layout,
                num_witness: plan.definitions.len(),
            },
            definitions: self.definitions,
            obligations: self.obligations,
            cells,
            shape: plan.shape(),
        })
    }

    fn close(&self) -> Result<(), RowError> {
        match &self.open {
            Some(open) if self.next != open.end => {
                Err(count(Counter::Reads, open.len(), self.next - open.start))
            }
            _ => Ok(()),
        }
    }

    /// Every variable of `value` is a read pad or a defined slot.
    fn defined(&self, value: &AffineRow<F128>) -> Result<(), RowError> {
        let slots = self.definitions.len();
        let undefined = value.terms.iter().find(|(variable, _)| match *variable {
            ResidualVar::Pad(PadIndex(pad)) => {
                pad >= self.next && !(self.sends..self.sends + slots).contains(&pad)
            }
            ResidualVar::Witness(slot) => slot >= slots,
        });
        undefined.map_or(Ok(()), |&(variable, _)| Err(RowError::Dependency(variable)))
    }

    /// Checks the next product row against the plan: its operands, its pair
    /// count and whether it defines the next slot.
    fn row(&self, first: &Pair, rest: &[Pair], defines: bool) -> Result<(), RowError> {
        for (x, y) in std::iter::once(first).chain(rest) {
            self.defined(x)?;
            self.defined(y)?;
        }
        let row = self.products.len();
        let defining = self.plan.definitions.get(self.definitions.len()) == Some(&row);
        match self.plan.products.get(row) {
            None => Err(count(Counter::Products, row, row + 1)),
            Some(_) if defining != defines => Err(RowError::Definition { row }),
            Some(&planned) if planned.checked_sub(1) != Some(rest.len()) => {
                Err(count(Counter::Pairs, planned, rest.len() + 1))
            }
            Some(_) => Ok(()),
        }
    }

    fn keep<T>(&mut self, result: Result<T, RowError>) -> Result<T, RowError> {
        if let Err(error) = &result {
            self.error = self.error.take().or_else(|| Some(error.clone()));
        }
        result
    }
}

impl ClaimDomain<F128> for Recording<'_> {
    type Value = AffineRow<F128>;
    type Error = RowError;

    fn constant(&self, value: F128) -> AffineRow<F128> {
        AffineRow::constant(value)
    }

    fn add(&self, lhs: &AffineRow<F128>, rhs: &AffineRow<F128>) -> AffineRow<F128> {
        lhs.add_scaled(rhs, F128::from_raw(1))
    }

    fn scale(&self, value: &AffineRow<F128>, scale: F128) -> AffineRow<F128> {
        value.scale(scale)
    }

    fn define_auxiliary(&mut self, _: AffineRow<F128>) -> Result<AffineRow<F128>, RowError> {
        self.keep(Err(RowError::Auxiliary))
    }

    fn product(
        &mut self,
        x: AffineRow<F128>,
        y: AffineRow<F128>,
    ) -> Result<AffineRow<F128>, RowError> {
        let pair = (x, y);
        let checked = self.row(&pair, &[], true);
        self.keep(checked)?;
        let slot = self.definitions.len();
        let pad = AffineRow::masked(F128::default(), PadIndex(self.sends + slot));
        let z = pad.add_scaled(
            &AffineRow::variable(ResidualVar::Witness(slot)),
            F128::from_raw(1),
        );
        self.definitions.push(self.products.len());
        let (x, y) = pair;
        self.products.push(ProductRow {
            first: ProductPair { x: operand(x), y },
            rest: Vec::new(),
            z: z.clone(),
        });
        Ok(z)
    }

    fn products_into(
        &mut self,
        first: Pair,
        rest: Vec<Pair>,
        target: AffineRow<F128>,
    ) -> Result<(), RowError> {
        let checked = self
            .row(&first, &rest, false)
            .and_then(|()| self.defined(&target));
        self.keep(checked)?;
        let pair = |(x, y)| ProductPair { x: operand(x), y };
        self.products.push(ProductRow {
            first: pair(first),
            rest: rest.into_iter().map(pair).collect(),
            z: target,
        });
        Ok(())
    }

    fn check_zero(&mut self, value: AffineRow<F128>) -> Result<(), RowError> {
        let row = self.affine.len();
        let checked = self.defined(&value).and_then(|()| {
            (row < self.plan.affine).then_some(()).ok_or(count(
                Counter::Affine,
                self.plan.affine,
                row + 1,
            ))
        });
        self.keep(checked)?;
        self.affine.push(value);
        Ok(())
    }
}

impl StageDomain for Recording<'_> {
    fn private(&mut self, wire: F128) -> Read<AffineRow<F128>> {
        let read = self.read(PadIndex(self.next), wire);
        Ok(self
            .keep(read)
            .unwrap_or_else(|_| AffineRow::constant(wire)))
    }

    fn oblige_trace(&mut self, obligation: impl FnOnce(&Self) -> (AffineRow<F128>, TraceRead)) {
        let (claim, read) = obligation(self);
        let last = self.tape.checked_sub(1).and_then(|i| self.plan.tape.get(i));
        if let Some((event, _)) = last.cloned() {
            if let Err(error) = self.oblige(&event.id(), claim, read) {
                self.error = self.error.take().or(Some(error));
            }
        }
    }

    fn error(
        _: RowError,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }

    fn receive(&mut self, event: &EventId<'_>) {
        self.step(event, Action::Send);
    }

    fn step(&mut self, event: &EventId<'_>, action: Action) {
        if let Err(error) = self.open(event, action) {
            self.error = self.error.take().or(Some(error));
        }
    }

    fn prime<'q, W: PrimeWork<'q>>(&mut self, work: W) -> Read<W::Output> {
        crate::prime::record(work)
    }
}

/// The rows of one recording pass, built only by [`Recording::finish`]. Its
/// rows read pads below `G + I` alone, `relation.num_witness` is the slot
/// count, and `definitions[j]` is the product row that defines slot `j`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recorded {
    relation: ResidualRelation<F128>,
    definitions: Vec<usize>,
    obligations: Vec<Obligation>,
    cells: Cells,
    shape: Shape,
}

impl Recorded {
    /// The plan's [`Plan::shape`], whose counts [`Recording::finish`] checks
    /// exactly.
    pub fn shape(&self) -> Shape {
        self.shape
    }

    pub fn relation(&self) -> &ResidualRelation<F128> {
        &self.relation
    }

    pub fn definitions(&self) -> &[usize] {
        &self.definitions
    }

    /// The residual cells after the `G + I` stage pads and slots.
    pub fn cells(&self) -> Cells {
        self.cells
    }

    /// Rejects a block that does not hold one field per slot.
    pub fn check_slots(&self, block: &[F128]) -> Result<(), RowError> {
        let slots = self.relation.num_witness;
        if block.len() != slots {
            return Err(count(Counter::Slots, slots, block.len()));
        }
        Ok(())
    }

    /// The relation over pads alone, with the received block in place of
    /// each slot's value.
    pub fn resolve(&self, block: &[F128]) -> Result<Resolved, RowError> {
        self.check_slots(block)?;
        let relation = &self.relation;
        let form = |row: &AffineRow<F128>| substitute(row, block);
        let pair = |pair: &ProductPair<F128>| {
            Ok(ProductPair {
                x: operand(form(&pair.x.form())?),
                y: form(&pair.y)?,
            })
        };
        let products = relation
            .products
            .iter()
            .map(|row| {
                Ok(ProductRow {
                    first: pair(&row.first)?,
                    rest: row.rest.iter().map(pair).collect::<Result<_, RowError>>()?,
                    z: form(&row.z)?,
                })
            })
            .collect::<Result<_, RowError>>()?;
        Ok(Resolved {
            relation: ResidualRelation {
                affine: relation.affine.iter().map(form).collect::<Result<_, _>>()?,
                products,
                layout: relation.layout.clone(),
                num_witness: 0,
            },
            obligations: self
                .obligations
                .iter()
                .map(|(id, value, read)| Ok((id.clone(), form(value)?, read.clone())))
                .collect::<Result<_, RowError>>()?,
        })
    }
}

/// A [`Recorded`] after the intermediate block: every row reads pads only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolved {
    pub relation: ResidualRelation<F128>,
    pub obligations: Vec<Obligation>,
}

fn count(counter: Counter, planned: usize, recorded: usize) -> RowError {
    RowError::Count {
        counter,
        planned,
        recorded,
    }
}

fn substitute(row: &AffineRow<F128>, block: &[F128]) -> Result<AffineRow<F128>, RowError> {
    let mut resolved = AffineRow::constant(row.constant);
    for &(variable, coefficient) in &row.terms {
        match variable {
            ResidualVar::Pad(_) => resolved.terms.push((variable, coefficient)),
            ResidualVar::Witness(slot) => {
                let value = block.get(slot).ok_or(RowError::Dependency(variable))?;
                resolved.constant += coefficient * *value;
            }
        }
    }
    Ok(resolved)
}
