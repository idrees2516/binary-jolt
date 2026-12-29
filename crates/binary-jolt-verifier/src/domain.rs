//! Private stage values and their original transcript messages.

mod prime;

pub use prime::{BatchedTarget, PrimeDomain, PrimeWork};

use crate::bitz::front::BITZ;
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::field::add_product;
use crate::ids::{ChallengeId, DerivedId, FamilyExpr, OpeningId};
use crate::statement::PointerCells;
use binary_jolt_transcript::event::{Action, EventId};
use jolt_field::F128;
use jolt_protocol_traits::claims::{MapCells, SumcheckChallenges};
use jolt_protocol_traits::expr::Source;
use jolt_transcript::{ClaimDomain, ClearDomain};
use jolt_verifier::VerifierError;
use std::any::{Any, TypeId};
use std::borrow::Cow;
use std::convert::Infallible;
use std::sync::Arc;

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// The private trace read that a deferred opening claim names
/// (`specs/zk-hidden-shape.md`, "Shape columns and check order", rule 4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TraceRead {
    /// The trace's tensor evaluation at `row_point` and `column_point`.
    Columns {
        row_point: Vec<F128>,
        column_point: Vec<F128>,
    },
    /// Cycle column `column` of the role's shape columns at `point`, or with
    /// `shift` its successor with value 1 at row `T`.
    Cycle {
        column: usize,
        point: Vec<F128>,
        shift: bool,
    },
    /// The packed increment word `Inc` at `point`.
    Increment { point: Vec<F128> },
    /// `Σ_i eq(point, i) v_(i + shift)` over the `len` bits `v` of the shape
    /// stream's Classes range from its bit `start`, zero from `v_len` on and,
    /// when shifted, at each class start in `breaks`.
    Classes {
        start: u64,
        len: u64,
        point: Vec<F128>,
        shift: bool,
        breaks: Vec<u64>,
    },
    /// `Σ_k scale_k Σ_i eq(point_k, i) a_(start_k + i)` over the runs
    /// `(start_k, point_k, scale_k)` of `2^|point_k|` bits of the activity `a`,
    /// the first column of the Classes range.
    Activity { runs: ActivityRuns },
    /// `Σ_i eq(point, i) v_(i + shift)` over the global ranks `v_r` of `len`
    /// crossing records, zero from `v_len` on: pointer bit `bit` of rank `r`,
    /// the sum of the trace bits of `r`'s indicators in `cells` whose digit
    /// value sets it.
    Pointer {
        cells: Arc<PointerCells>,
        len: u64,
        point: Vec<F128>,
        bit: usize,
        shift: bool,
    },
    /// `Σ_j weights[j] v_j` over the bits `v` of the integer pad region
    /// `J_bits` that follows the shape stream.
    Integer { weights: Vec<F128> },
    /// `Σ_c weights[c]·T(row_point, c)` over the columns `c` of the static
    /// face whose first row is `start` in a committed program's static table.
    Face {
        start: usize,
        row_point: Vec<F128>,
        weights: Vec<F128>,
    },
    /// An advised genesis's prefix column `z` of the shape stream at `point`, or with
    /// `shift` its successor with value 0 past the capacity.
    Prefix { point: Vec<F128>, shift: bool },
    /// The advice source's tensor evaluation at `row_point` and `column_point`.
    Advice {
        row_point: Vec<F128>,
        column_point: Vec<F128>,
    },
    /// The advice source's bytes `Σ_x eq(point, x)·byte_x`, each byte packed on the raw basis.
    AdviceBytes { point: Vec<F128> },
}

/// Runs of the records host's activity: first rank, point and scale.
pub type ActivityRuns = Vec<(u64, Vec<F128>, F128)>;

/// A vector whose original wire message is absorbed after the terminal check.
pub struct Bound<V> {
    pub values: Vec<V>,
    wire: Vec<F128>,
}

/// A private read consumes one sent field, including scheduled zeros. Aliases
/// clone a value instead. Only the original message may enter the transcript.
pub trait StageDomain: ClaimDomain<F128, Value: 'static> {
    /// The values are the wire's field elements, with reads and arithmetic unchanged.
    const WIRE_VALUES: bool = false;

    /// Reads a public value as its field element. Only a domain with it opens the combined
    /// Bigint read, which weights each mirror by its digit. Any other opens S4's split reads.
    const PUBLIC_DIGIT: Option<fn(&Self::Value) -> F128> = None;

    fn private(&mut self, wire: F128) -> Read<Self::Value>;

    /// Preserve the stage's mismatch error for clear comparisons.
    fn error(
        error: Self::Error,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError;

    fn private_array<const N: usize>(&mut self, wire: [F128; N]) -> Read<[Self::Value; N]> {
        let mut values = std::array::from_fn(|_| self.constant(F128::default()));
        for (slot, lane) in values.iter_mut().zip(wire) {
            *slot = self.private(lane)?;
        }
        Ok(values)
    }

    fn coefficients<'a>(&mut self, wire: &'a [F128]) -> Read<Cow<'a, [Self::Value]>> {
        let mut values = Vec::new();
        values
            .try_reserve_exact(wire.len())
            .map_err(|_| ProofDecodeError::Length)?;
        for &lane in wire {
            values.push(self.private(lane)?);
        }
        Ok(Cow::Owned(values))
    }

    fn private_vector(&mut self, wire: Vec<F128>) -> Read<Bound<Self::Value>> {
        let values = self.coefficients(&wire)?.into_owned();
        Ok(Bound { values, wire })
    }

    fn public_vector(&self, wire: Vec<F128>) -> Bound<Self::Value> {
        Bound {
            values: wire.iter().map(|&v| self.constant(v)).collect(),
            wire,
        }
    }

    fn wire<'a>(&self, bound: &'a Bound<Self::Value>) -> &'a [F128] {
        &bound.wire
    }

    fn add_scaled(&self, base: &Self::Value, value: &Self::Value, weight: F128) -> Self::Value {
        self.add(base, &self.scale(value, weight))
    }

    /// Leave final products pending until the weighted batch equality.
    fn accumulate(
        &mut self,
        sum: &mut Sum<Self::Value>,
        x: Self::Value,
        y: Self::Value,
    ) -> Read<()> {
        sum.pairs.push((x, y));
        Ok(())
    }

    /// Names the sent vector that the next private reads decode. A domain
    /// that undoes per-element transformations keys them by this identity.
    fn receive(&mut self, _event: &EventId<'_>) {}

    /// Registers the value and trace read that `obligation` gives as the next
    /// deferred opening claim, produced by the last event on the tape. The
    /// clear verifier opens its claims itself and never calls `obligation`.
    fn oblige_trace(&mut self, _obligation: impl FnOnce(&Self) -> (Self::Value, TraceRead)) {}

    /// Notes a planned skip or absorb in tape order; it takes no read.
    fn step(&mut self, _event: &EventId<'_>, _action: Action) {}

    /// Runs `work` over the prime-field domain that replays the BitZ front
    /// beside this one. By default, a domain whose values are `F128` runs it
    /// over [`ClearDomain`], and any other stops with `HiddenValue`.
    fn prime<'q, W: PrimeWork<'q>>(&mut self, work: W) -> Read<W::Output> {
        require_clear::<Self::Value>(BITZ)?;
        work.run(&mut ClearDomain)
    }

    fn record_scalar(&self, _label: &'static str, _value: &Self::Value) {}
    fn record_fields(&self, _label: &'static str, _values: &[Self::Value]) {}
    fn record_reduction(&self, _value: &Self::Value, _point: &[F128]) {}
    fn record_image(&self, _value: &Self::Value, _point: &[F128]) {}
}

impl StageDomain for ClearDomain {
    const WIRE_VALUES: bool = true;
    const PUBLIC_DIGIT: Option<fn(&F128) -> F128> = Some(|&digit| digit);

    fn private(&mut self, wire: F128) -> Read<F128> {
        Ok(wire)
    }

    fn error(
        _: Self::Error,
        mismatch: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        mismatch()
    }

    fn private_array<const N: usize>(&mut self, wire: [F128; N]) -> Read<[F128; N]> {
        Ok(wire)
    }

    fn coefficients<'a>(&mut self, wire: &'a [F128]) -> Read<Cow<'a, [F128]>> {
        Ok(Cow::Borrowed(wire))
    }

    fn private_vector(&mut self, wire: Vec<F128>) -> Read<Bound<F128>> {
        Ok(self.public_vector(wire))
    }

    fn public_vector(&self, values: Vec<F128>) -> Bound<F128> {
        Bound {
            values,
            wire: Vec::new(),
        }
    }

    fn wire<'a>(&self, bound: &'a Bound<F128>) -> &'a [F128] {
        &bound.values
    }

    fn add_scaled(&self, base: &F128, value: &F128, weight: F128) -> F128 {
        add_product(*base, weight, *value)
    }

    fn accumulate(&mut self, sum: &mut Sum<F128>, x: F128, y: F128) -> Read<()> {
        sum.affine += x * y;
        Ok(())
    }

    #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
    fn record_scalar(&self, label: &'static str, value: &F128) {
        record!(scalar(label, *value));
    }
    #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
    fn record_fields(&self, label: &'static str, values: &[F128]) {
        record!(fields(label, values));
    }
    #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
    fn record_reduction(&self, value: &F128, point: &[F128]) {
        record!(reduction(*value, point));
    }
    #[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
    fn record_image(&self, value: &F128, point: &[F128]) {
        record!(image(*value, point));
    }
}

/// Rejects a `check` that only a domain whose values are field elements runs,
/// before any of its work.
pub(crate) fn require_clear<V: Any>(check: &'static str) -> Read<()> {
    if TypeId::of::<V>() == TypeId::of::<F128>() {
        Ok(())
    } else {
        Err(BinaryJoltVerifierError::HiddenValue { check })
    }
}

/// `value` as the carrier `U` of field elements, for a `check` that only a
/// domain whose values are field elements runs; any other domain rejects it.
pub(crate) fn clear<T: Any, U: Any>(value: T, check: &'static str) -> Read<U> {
    let value: Box<dyn Any> = Box::new(value);
    let value = value
        .downcast()
        .map_err(|_| BinaryJoltVerifierError::HiddenValue { check })?;
    Ok(*value)
}

/// [`clear`] on a borrowed carrier.
pub(crate) fn clear_ref<'a, T: Any, U: Any>(value: &'a T, check: &'static str) -> Read<&'a U> {
    let value: &dyn Any = value;
    value
        .downcast_ref()
        .ok_or(BinaryJoltVerifierError::HiddenValue { check })
}

/// [`clear`] on each value of a run; an empty run needs no clear values.
pub(crate) fn clear_all<V: Any>(values: Vec<V>, check: &'static str) -> Read<Vec<F128>> {
    if values.is_empty() {
        Ok(Vec::new())
    } else {
        clear(values, check)
    }
}

/// The affine remainder and the ordered final pairs of one terminal equation.
pub struct Sum<V> {
    pub affine: V,
    pub(crate) pairs: Vec<(V, V)>,
}

impl<V: Clone> Sum<V> {
    pub fn new(affine: V) -> Self {
        Self {
            affine,
            pairs: Vec::new(),
        }
    }

    pub fn add_scaled(&mut self, domain: &impl StageDomain<Value = V>, value: &V, weight: F128) {
        self.affine = domain.add_scaled(&self.affine, value, weight);
    }

    pub fn add_product(
        &mut self,
        domain: &mut impl StageDomain<Value = V>,
        x: V,
        y: V,
    ) -> Read<()> {
        domain.accumulate(self, x, y)
    }

    /// Adds `weight` times the product of `factors`, folded from the left with
    /// the scale on the last factor (`specs/zk-pads-and-residual.md`,
    /// "Intermediate products").
    pub fn add_chain<D: StageDomain<Value = V>>(
        &mut self,
        domain: &mut D,
        mut factors: impl DoubleEndedIterator<Item = V>,
        weight: F128,
    ) -> Read<()> {
        let Some(last) = factors.next_back() else {
            self.affine = domain.add(&self.affine, &domain.constant(weight));
            return Ok(());
        };
        let Some(mut left) = factors.next() else {
            self.add_scaled(domain, &last, weight);
            return Ok(());
        };
        for factor in factors {
            left = domain.product(left, factor).map_err(|error| {
                D::error(error, || {
                    VerifierError::StageClaimSumcheckFailed {
                        stage: "terminal".to_owned(),
                        reason: "invalid intermediate product".to_owned(),
                    }
                    .into()
                })
            })?;
        }
        let right = domain.scale(&last, weight);
        self.add_product(domain, left, right)
    }

    pub fn scale(mut self, domain: &impl StageDomain<Value = V>, weight: F128) -> Self {
        self.affine = domain.scale(&self.affine, weight);
        for (_, right) in &mut self.pairs {
            *right = domain.scale(right, weight);
        }
        self
    }

    pub(crate) fn include(
        &mut self,
        domain: &impl StageDomain<Value = V>,
        term: &Self,
        weight: F128,
    ) {
        self.add_scaled(domain, &term.affine, weight);
        self.pairs.extend(
            term.pairs
                .iter()
                .map(|(x, y)| (x.clone(), domain.scale(y, weight))),
        );
    }

    /// The residual `target + Σ terms` that a deferring member's weighted
    /// final claim must equal; pending products fold through `product`.
    pub(crate) fn close<D: StageDomain<Value = V>>(
        self,
        domain: &mut D,
        target: &V,
    ) -> Result<V, D::Error> {
        let mut residual = domain.add(target, &self.affine);
        for (x, y) in self.pairs {
            let product = domain.product(x, y)?;
            residual = domain.add(&residual, &product);
        }
        Ok(residual)
    }

    pub(crate) fn check<D: StageDomain<Value = V>>(
        self,
        domain: &mut D,
        target: &V,
    ) -> Result<(), D::Error> {
        let target = domain.add(target, &self.affine);
        let mut pairs = self.pairs.into_iter();
        match pairs.next() {
            Some(first) => domain.products_into(first, pairs.collect(), target),
            None => domain.check_zero(target),
        }
    }
}

/// Product pairs whose sum is a member's terminal.
pub type Pairs<V> = Vec<(V, V)>;

/// A derived leaf may include a private claim from an earlier stage.
pub(crate) enum Factor<V> {
    Public(F128),
    Private(V),
}

pub(crate) fn affine<D: StageDomain>(
    domain: &D,
    expression: &FamilyExpr<F128>,
    opening: impl FnMut(&OpeningId) -> Option<D::Value>,
    challenges: &impl SumcheckChallenges<F128, ChallengeId>,
    mut derive: impl FnMut(&DerivedId) -> Result<F128, VerifierError>,
) -> Result<D::Value, VerifierError> {
    affine_with(domain, expression, opening, challenges, |id| {
        derive(id).map(Factor::Public)
    })
}

pub(crate) fn affine_with<D: StageDomain>(
    domain: &D,
    expression: &FamilyExpr<F128>,
    mut opening: impl FnMut(&OpeningId) -> Option<D::Value>,
    challenges: &impl SumcheckChallenges<F128, ChallengeId>,
    mut derive: impl FnMut(&DerivedId) -> Result<Factor<D::Value>, VerifierError>,
) -> Result<D::Value, VerifierError> {
    let mut sum = domain.constant(F128::default());
    for term in &expression.terms {
        let mut weight = term.coefficient;
        let mut private = None;
        for source in &term.factors {
            let factor = match source {
                Source::Opening(id) => Factor::Private(
                    opening(id).ok_or(VerifierError::MissingOpeningClaim { id: (*id).into() })?,
                ),
                Source::Challenge(id) => Factor::Public(
                    challenges
                        .resolve_challenge(id)
                        .ok_or(VerifierError::MissingStageClaimChallenge { id: (*id).into() })?,
                ),
                Source::Derived(id) => derive(id)?,
            };
            match factor {
                Factor::Public(value) => weight *= value,
                Factor::Private(value) => {
                    if private.replace(value).is_some() {
                        return Err(VerifierError::StageClaimSumcheckFailed {
                            stage: "affine".to_owned(),
                            reason: "a term contains two private factors".to_owned(),
                        });
                    }
                }
            }
        }
        let value = private.map_or_else(|| domain.constant(weight), |v| domain.scale(&v, weight));
        sum = domain.add(&sum, &value);
    }
    Ok(sum)
}

/// The cell `id` names in a cell-generic claims carrier.
pub(crate) fn cell<V: Clone>(
    claims: &impl MapCells<V, (), OpeningId>,
    id: &OpeningId,
) -> Option<V> {
    let mut found = None;
    let _ = claims.try_map_cells(&mut |cell, value: &V| {
        if cell == id {
            found = Some(value.clone());
        }
        Ok::<_, Infallible>(())
    });
    found
}

/// The final claim of `expression`, whose terms may multiply several private
/// openings: all but the last fold through `ClaimDomain::product`, and the
/// last pair stays pending in the sum. Each derived leaf is computed once.
pub(crate) fn terminal<D: StageDomain>(
    domain: &mut D,
    expression: &FamilyExpr<F128>,
    opening: impl Fn(&OpeningId) -> Option<D::Value>,
    challenges: &impl SumcheckChallenges<F128, ChallengeId>,
    mut derive: impl FnMut(&DerivedId) -> Result<F128, VerifierError>,
) -> Read<Sum<D::Value>> {
    terminal_with(domain, expression, opening, challenges, |id| {
        derive(id).map(Factor::Public)
    })
}

/// [`terminal`] where a derived leaf may be a private value, a factor like an opening.
pub(crate) fn terminal_with<D: StageDomain>(
    domain: &mut D,
    expression: &FamilyExpr<F128>,
    opening: impl Fn(&OpeningId) -> Option<D::Value>,
    challenges: &impl SumcheckChallenges<F128, ChallengeId>,
    mut derive: impl FnMut(&DerivedId) -> Result<Factor<D::Value>, VerifierError>,
) -> Read<Sum<D::Value>> {
    let mut derived: Vec<(DerivedId, F128)> = Vec::new();
    let mut sum = Sum::new(domain.constant(F128::default()));
    for term in &expression.terms {
        let mut weight = term.coefficient;
        let mut private = Vec::new();
        for source in &term.factors {
            match source {
                Source::Opening(id) => private.push(
                    opening(id).ok_or(VerifierError::MissingOpeningClaim { id: (*id).into() })?,
                ),
                Source::Challenge(id) => {
                    weight *= challenges
                        .resolve_challenge(id)
                        .ok_or(VerifierError::MissingStageClaimChallenge { id: (*id).into() })?;
                }
                Source::Derived(id) => {
                    if let Some(&(_, value)) = derived.iter().find(|(leaf, _)| leaf == id) {
                        weight *= value;
                    } else {
                        match derive(id)? {
                            Factor::Public(value) => {
                                derived.push((*id, value));
                                weight *= value;
                            }
                            Factor::Private(value) => private.push(value),
                        }
                    }
                }
            }
        }
        sum.add_chain(domain, private.into_iter(), weight)?;
    }
    Ok(sum)
}

/// Counts the products a terminal defines; its values carry no data.
pub(crate) struct Tally(pub(crate) usize);

impl ClaimDomain<F128> for Tally {
    type Value = ();
    type Error = Infallible;

    fn constant(&self, _: F128) {}

    fn add(&self, (): &(), (): &()) {}

    fn scale(&self, (): &(), _: F128) {}

    fn define_auxiliary(&mut self, (): ()) -> Result<(), Infallible> {
        Ok(())
    }

    fn product(&mut self, (): (), (): ()) -> Result<(), Infallible> {
        self.0 += 1;
        Ok(())
    }

    fn products_into(&mut self, _: ((), ()), _: Vec<((), ())>, (): ()) -> Result<(), Infallible> {
        Ok(())
    }

    fn check_zero(&mut self, (): ()) -> Result<(), Infallible> {
        Ok(())
    }
}

impl StageDomain for Tally {
    fn private(&mut self, _: F128) -> Read<()> {
        Ok(())
    }

    fn error(
        error: Infallible,
        _: impl FnOnce() -> BinaryJoltVerifierError,
    ) -> BinaryJoltVerifierError {
        match error {}
    }
}
