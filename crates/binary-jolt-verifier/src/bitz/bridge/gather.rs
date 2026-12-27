//! The pending gather claim hosted in batch `router.cycles`:
//!
//! `c_gather = α Σ_t Σ_j W_j(t, r_bit) S_j(t, r_bit)`,
//!
//! of cycle degree two, below the native maximum of five. It ends at the
//! native `r_3`, where `S_j(r_3, r_bit)` is the batch's own output for source
//! `j`, or its formula over column reads the prover sends
//! ([`super::reads`]), and the prover supplies each pushed weight
//! `W_j(r_3, r_bit)`. The member's outputs are the weights, then the reads.

use super::claims::{MixedClaim, PendingCycleClaim, SourceGather, SourceId, SourceShape};
use super::failure;
use super::reads::ReadPlan;
use super::verify::register_claim;
use super::weights::{Omega, SourceBudgets, TableBits, TermBudget};
use crate::domain::{Pairs, StageDomain};
use crate::proof::RouterCycleValues;
use crate::stages::reduce::cycles::family::TensorClaim;
use jolt_field::F128;
use jolt_transcript::{ClearDomain, FieldTranscript};
use jolt_verifier::VerifierError;

pub(super) const SOURCE_COUNT: usize = SourceId::RdPreHi.code() as usize + 1;

/// Map stable source codes to positions in a possibly sparse wire or column list.
#[derive(Default)]
pub struct SourceIndex([Option<usize>; SOURCE_COUNT]);

impl SourceIndex {
    pub fn new(sources: impl IntoIterator<Item = SourceId>) -> Result<Self, VerifierError> {
        let mut index = Self::default();
        for (position, source) in sources.into_iter().enumerate() {
            if index.intern(source, position)? != position {
                return Err(failure("duplicate bridge source"));
            }
        }
        Ok(index)
    }

    /// Remember the first position even when a later wire repeats a source.
    pub fn intern(&mut self, source: SourceId, position: usize) -> Result<usize, VerifierError> {
        let slot = self
            .0
            .get_mut(source.code() as usize)
            .ok_or_else(|| failure("unknown bridge source"))?;
        Ok(*slot.get_or_insert(position))
    }

    pub fn lookup(&self, source: SourceId) -> Option<usize> {
        self.0.get(source.code() as usize).copied().flatten()
    }

    pub fn slot(&self, source: SourceId) -> Result<usize, VerifierError> {
        self.lookup(source)
            .ok_or_else(|| failure("missing bridge source"))
    }
}

impl<V> SourceGather<V> {
    pub(super) fn allocate<D: StageDomain<Value = V>>(
        domain: &D,
        budgets: &[(SourceId, TermBudget)],
    ) -> Result<Vec<Self>, VerifierError> {
        let mut gathers = Vec::with_capacity(budgets.len());
        for &(source, budget) in budgets {
            let terms = budget
                .total()
                .ok_or_else(|| failure("gather size overflow"))?;
            gathers.push(Self {
                source,
                omega: Omega::with_capacity(terms),
                value: domain.constant(F128::default()),
            });
        }
        Ok(gathers)
    }
}

impl MixedClaim {
    /// Batch a family's fixed trace parts on one record domain. Send the
    /// returned tensor claims to the family's reduction in the same order.
    pub fn register(
        claims: Vec<Self>,
        log_records: usize,
        transcript: &mut impl FieldTranscript<F128>,
    ) -> Result<(Vec<SourceGather>, Vec<TensorClaim>), VerifierError> {
        Self::register_with(&ClearDomain, claims, log_records, || {
            super::draw(transcript)
        })
    }
}

/// A family's gathers and the tensor claims it sends to its reduction.
type Registered<V> = (Vec<SourceGather<V>>, Vec<TensorClaim<V>>);

impl<V> MixedClaim<V> {
    pub(super) fn register_with<D: StageDomain<Value = V>>(
        domain: &D,
        claims: Vec<Self>,
        log_records: usize,
        mut coefficient: impl FnMut() -> Result<F128, VerifierError>,
    ) -> Result<Registered<V>, VerifierError> {
        let mut budgets = SourceBudgets::default();
        for claim in &claims {
            if claim.trace.is_empty() {
                return Err(failure("mixed claim has no trace term"));
            }
            for (source, omega) in &claim.trace {
                let bits = match source.shape() {
                    SourceShape::Word => TableBits::Word,
                    SourceShape::Scalar => TableBits::Scalar,
                };
                if omega
                    .table_tensors()
                    .iter()
                    .any(|tensor| tensor.bits() != bits || !tensor.fits(log_records))
                {
                    return Err(failure(
                        "mixed claim weight disagrees with its source or domain",
                    ));
                }
                budgets.charge(*source, omega.term_count())?;
            }
        }
        let mut gathers = SourceGather::allocate(domain, &budgets.entries())?;
        let index = SourceIndex::new(gathers.iter().map(|g| g.source))?;
        let mut committed = Vec::new();
        for claim in claims {
            register_claim(
                domain,
                &mut gathers,
                &index,
                claim.trace.iter().map(|(source, omega)| (*source, omega)),
                &claim.trace_value,
                None,
                coefficient()?,
            )?;
            committed.extend(claim.committed);
        }
        Ok((gathers, committed))
    }
}

/// A weight times a source, both multilinear in each cycle coordinate.
pub const CYCLE_DEGREE: usize = 2;

/// The `router.cycles` gather terminal `α Σ_j W_j(r_3, r_bit) S_j(r_3, r_bit)`
/// as the pairs `(W_j, α_j S_j)`. Each registered source is paired with its
/// native value, by source identity, and with the proof's pushed weight;
/// `reads` are the proof's column reads in `plan` order. The caller checks
/// that the member's endpoint is the native `r_3` its sources were read at.
pub(crate) fn cycle_pairs<D: StageDomain>(
    domain: &D,
    (pending, gathers): (&PendingCycleClaim<impl Sized>, &[SourceGather<impl Sized>]),
    values: &RouterCycleValues<D::Value>,
    (weights, reads, plan): (&[D::Value], &[D::Value], &ReadPlan),
    high: Option<&[D::Value; 3]>,
) -> Result<Pairs<D::Value>, VerifierError> {
    if weights.len() != gathers.len() || pending.alphas.len() != gathers.len() {
        return Err(failure("one pushed weight per registered source"));
    }
    if reads.len() != plan.len() {
        return Err(failure("one value per column read"));
    }
    (gathers.iter().zip(weights).zip(&pending.alphas).enumerate())
        .map(|(index, ((gather, weight), &alpha))| {
            let source = gather.source.native_value(
                domain,
                values,
                plan.of(index, reads)?,
                &pending.r_bit,
                high,
            )?;
            Ok((weight.clone(), domain.scale(&source, alpha)))
        })
        .collect()
}
