//! The unified M bridge and its contribution to advice coverage.

use super::certificate::PointerCertificate;
use super::claims::SourceGather;
use super::claims::VirtualBitClaim;
use super::classes::{draw_membership, MEMBERSHIP_SOURCES};
use super::failure;
use super::records::{RecordRelation, RecordShape};
use super::verify::combine_gathers;
use super::weights::{prefix_mass, Omega, SourceBudgets};
use crate::bitz::leaves::PrimitiveEndpoint;
use crate::domain::{StageDomain, Sum};
use crate::error::BinaryJoltVerifierError;
use crate::grinding::{GrindingError, GroupKind, PhaseGroups, PhaseSite, VectorChallenges};
use crate::points::eq;
use crate::proof::stream::{Channel, Source};
use crate::proof::RouterCycleValues;
#[cfg(any(test, feature = "test-utils"))]
use crate::stages::engine::Hosted;
use crate::stages::link::binary::gf::{term_sum, RecordReduction as ProductReduction};
use crate::stages::link::pointer::MirrorCoefficients;
use crate::stages::link::record::ProductTerm;
use crate::stages::reduce::cycles::family::TensorClaim;
use crate::stages::router::cycles::ports::{check_port_advice_coverage, PortClasses};
use crate::transcript::Fields128;
use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_transcript::event::{Encoding, EventId, Message};
use jolt_field::{Zero, F128};
#[cfg(any(test, feature = "prover"))]
use jolt_transcript::ClearDomain;
use jolt_transcript::{ClaimDomain, FieldTranscript};
use jolt_verifier::VerifierError;
use std::convert::identity;

pub fn membership_phase(placement: &RecordPlacement) -> Option<PhaseGroups> {
    Some(membership_groups(placement.log_records()? as usize))
}

pub(crate) fn membership_groups(len: usize) -> PhaseGroups {
    let mut phase = PhaseGroups::new(PhaseSite::Membership);
    phase.push(GroupKind::Point { len }, 0);
    phase
}

pub fn pointer_phase(placement: &RecordPlacement, gathers: usize) -> Option<PhaseGroups> {
    let (pointer, log_records) = placement.pointer().zip(placement.log_records())?;
    Some(pointer_groups(
        log_records as usize,
        pointer.widths(),
        gathers,
    ))
}

pub(crate) fn pointer_groups(log_records: usize, widths: &[u32], gathers: usize) -> PhaseGroups {
    let mut phase = PhaseGroups::new(PhaseSite::PointerCertificate);
    phase.push(GroupKind::Linear { len: gathers }, 0);
    phase.push(GroupKind::Linear { len: 1 }, 0);
    phase.push(GroupKind::Point { len: log_records }, 0);
    phase.push(
        GroupKind::Linear {
            len: MirrorCoefficients::affine_draws(widths),
        },
        0,
    );
    phase
}

/// The coverage equation must be checked and absorbed before drawing pointer weights.
pub struct BoundCoverage<V = F128>(V);

pub struct RegisteredCoverage<V = F128> {
    placement: RecordPlacement,
    gathers: Vec<SourceGather<V>>,
    terms: usize,
}

impl<V> RegisteredCoverage<V> {
    pub fn gathers(&self) -> &[SourceGather<V>] {
        &self.gathers
    }
}

impl<V: Clone> RegisteredCoverage<V> {
    /// Combines `endpoints` and the public membership claims into one gather
    /// per source over `domain`.
    pub fn register<D: StageDomain<Value = V>, T: FieldTranscript<F128>>(
        domain: &D,
        placement: &RecordPlacement,
        endpoints: &[PrimitiveEndpoint<V>],
        (transcript, vectors): (&mut T, &mut impl VectorChallenges<T>),
    ) -> Result<Self, BinaryJoltVerifierError> {
        let (gathers, terms) = if let Some(log_records) = placement.log_records() {
            // Leaf splits and hosted endpoints are fixed before registration.
            let mut budgets = SourceBudgets::default();
            for endpoint in endpoints {
                let count = endpoint
                    .claim
                    .omega
                    .translated_len(endpoint.opcode, placement)?;
                budgets.charge(endpoint.claim.source, count)?;
            }
            for source in MEMBERSHIP_SOURCES {
                budgets.charge(source, placement.live().count_ones() as usize)?;
            }
            let budgets = budgets.entries();
            let terms = budgets
                .iter()
                .try_fold(0usize, |total, (_, budget)| {
                    total.checked_add(budget.total()?)
                })
                .ok_or_else(|| failure("M gather size overflow"))?;
            let membership = draw_membership(placement, log_records, (transcript, vectors))?;
            let lift = |claim: VirtualBitClaim| {
                claim.try_map(|v| Ok::<_, BinaryJoltVerifierError>(domain.constant(v)))
            };
            let [advice, imm] = membership.map(lift);
            let membership: [_; 2] = [advice?, imm?];
            let claims = endpoints
                .iter()
                .map(|endpoint| (Some(endpoint.opcode), &endpoint.claim))
                .chain(membership.iter().map(|claim| (None, claim)));
            let gathers = combine_gathers(domain, claims, placement, &budgets, transcript)?;
            (gathers, terms)
        } else if endpoints.is_empty() {
            (Vec::new(), 0)
        } else {
            return Err(failure("native endpoints require a live M table").into());
        };
        Ok(Self {
            placement: placement.clone(),
            gathers,
            terms,
        })
    }

    pub fn read_coverage<'a, S: Source<'a>, T: FieldTranscript<F128>, D: StageDomain<Value = V>>(
        &self,
        channel: &mut Channel<'a, S, T>,
        values: (&RouterCycleValues<V>, PortClasses<'_, V>),
        domain: &mut D,
    ) -> Result<BoundCoverage<V>, BinaryJoltVerifierError> {
        let count = usize::from(self.placement.pointer().is_some());
        let wire = channel.stream.vector(count)?;
        if count > 0 {
            domain.receive(&integer_coverage_event());
        }
        let contributions = domain.coefficients(&wire)?;
        let sent = (&contributions[..], &wire[..]);
        check_coverage(
            domain,
            &self.placement,
            sent,
            values,
            &mut channel.transcript,
        )
    }

    /// The record reduction, whose input claim stays a domain value.
    pub fn prepare<D: StageDomain<Value = V>, T: FieldTranscript<F128>>(
        &self,
        domain: &D,
        pushed: &[V],
        coverage: BoundCoverage<V>,
        r_bit: &[F128],
        r_3: &[F128],
        (transcript, vectors): (&mut T, &mut impl VectorChallenges<T>),
    ) -> Result<Vec<RecordReduction<V>>, BinaryJoltVerifierError> {
        let placement = &self.placement;
        if pushed.len() != self.gathers.len() || r_3.len() != placement.log_t() as usize {
            return Err(failure("integer cycle outputs disagree with public placement").into());
        }
        let Some((pointer, log_records)) = placement.pointer().zip(placement.log_records()) else {
            return Ok(Vec::new());
        };
        let (omega, input, beta, tau, mirror) =
            vectors.phase(transcript, PhaseSite::PointerCertificate, |draws| {
                let mut omega = Omega::with_capacity(self.terms);
                let mut input = domain.constant(F128::default());
                let coefficients = draws.linear_scalars(self.gathers.len())?;
                for ((gather, value), coefficient) in
                    self.gathers.iter().zip(pushed).zip(coefficients)
                {
                    omega.add_scaled(coefficient, &gather.omega);
                    input = domain.add_scaled(&input, value, coefficient);
                }
                let beta = draws.scalar()?;
                input = domain.add_scaled(&input, &coverage.0, beta);
                let tau = draws.point_scalars(log_records as usize)?;
                let mirror =
                    draws.linear_scalars(MirrorCoefficients::affine_draws(pointer.widths()))?;
                Ok::<_, GrindingError>((omega, input, beta, tau, mirror))
            })?;
        let certificate = PointerCertificate::new(placement, r_3, tau, &mirror)?;
        let shape = RecordShape::new(
            log_records as usize,
            placement.live() as usize,
            pointer
                .widths()
                .iter()
                .map(|&width| width as usize)
                .collect(),
            r_3.len(),
        )?;
        let start = ProductReduction::PUBLIC;
        let mut terms = certificate.relation().terms(start, 1);
        // The terminal scales their sum by the common equality factor once.
        for term in &mut terms {
            term.factors.retain(|&column| column != 0);
        }
        Ok(vec![RecordReduction {
            degrees: RecordReduction::planned_degrees(placement)?,
            shape,
            certificate,
            input,
            omega,
            coverage: beta,
            r_bit: r_bit.to_vec(),
            terms,
        }])
    }
}

/// The identity of product `index`'s coverage count, bound after `router.cycles`.
pub fn binary_coverage_event(index: usize) -> EventId<'static> {
    coverage_event("cycles.binary_coverage", index)
}

/// The identity of the M table's coverage contribution, sent only when a pointer is placed.
pub fn integer_coverage_event() -> EventId<'static> {
    coverage_event("cycles.integer_coverage", 0)
}

fn coverage_event(stage: &'static str, occurrence: usize) -> EventId<'static> {
    EventId {
        stage,
        message: Message::Output,
        member: 0,
        occurrence,
        encoding: Encoding::Vector,
        width: 1,
    }
}

#[cfg(feature = "prover")]
impl RegisteredCoverage {
    pub fn write_coverage<T: FieldTranscript<F128>>(
        &self,
        send: impl FnOnce(&[F128]) -> Vec<F128>,
        contributions: &[F128],
        values: (&RouterCycleValues, PortClasses<'_>),
        transcript: &mut T,
    ) -> Result<BoundCoverage, BinaryJoltVerifierError> {
        let sent = send(contributions);
        let sent = (contributions, &sent[..]);
        check_coverage(&mut ClearDomain, &self.placement, sent, values, transcript)
    }
}

/// Absorbs the `sent` M table's coverage contribution after checking the
/// advice coverage equation over `domain` with its value and the port-mode
/// classes' counts.
pub fn check_coverage<D: StageDomain, T: FieldTranscript<F128>>(
    domain: &mut D,
    placement: &RecordPlacement,
    (contributions, sent): (&[D::Value], &[F128]),
    (values, classes): (&RouterCycleValues<D::Value>, PortClasses<'_, D::Value>),
    transcript: &mut T,
) -> Result<BoundCoverage<D::Value>, BinaryJoltVerifierError> {
    if contributions.len() != usize::from(placement.pointer().is_some()) {
        return Err(failure("one coverage contribution for a live M table").into());
    }
    let count_m = (contributions.first().cloned()).unwrap_or_else(|| domain.constant(F128::zero()));
    check_port_advice_coverage(domain, (values, count_m.clone()), classes, identity)?;
    if !contributions.is_empty() {
        transcript.append(
            &Fields128::new(sent, contributions.len()).map_err(|e| failure(e.to_string()))?,
        );
    }
    Ok(BoundCoverage(count_m))
}

/// The canonical record relation plus MirrorCertificate in the same member.
/// The first d certificate outputs are the record relation's primitive digits.
/// Its stored terms keep the live mask as their only public factor; the
/// terminal scales their sum once by the equality factor.
#[derive(Clone, Debug)]
pub struct RecordReduction<V = F128> {
    shape: RecordShape,
    certificate: PointerCertificate,
    input: V,
    omega: Omega,
    coverage: F128,
    r_bit: Vec<F128>,
    degrees: Vec<usize>,
    terms: Vec<ProductTerm>,
}

impl RecordReduction {
    pub(crate) fn planned_degrees(
        placement: &RecordPlacement,
    ) -> Result<Vec<usize>, VerifierError> {
        let Some((pointer, log_records)) = placement.pointer().zip(placement.log_records()) else {
            return Ok(Vec::new());
        };
        let relation = RecordRelation::new(pointer.widths().len())?;
        Ok(vec![relation.masked_degree(); log_records as usize])
    }

    pub fn claims(
        &self,
        point: &[F128],
        values: &[F128],
    ) -> Result<Vec<TensorClaim>, VerifierError> {
        self.certificate.claims(point, values)
    }
}

impl<V: Clone> RecordReduction<V> {
    pub fn certificate(&self) -> &PointerCertificate {
        &self.certificate
    }
    pub fn shape(&self) -> &RecordShape {
        &self.shape
    }
    pub fn input_claim(&self) -> V {
        self.input.clone()
    }
    pub fn degrees(&self) -> &[usize] {
        &self.degrees
    }
    pub fn weight(&self, point: &[F128]) -> Result<F128, VerifierError> {
        Ok(self.omega.evaluate(point, &self.r_bit)?
            + self.coverage * prefix_mass(point, self.shape.live())?)
    }
    pub fn record_weight(&self) -> &Omega {
        &self.omega
    }
    pub fn r_bit(&self) -> &[F128] {
        &self.r_bit
    }
    pub fn coverage_coefficient(&self) -> F128 {
        self.coverage
    }

    /// `weight·Π_u D_u + eq(τ, point)·OneHot_P` at `point` over the sent `values`.
    pub fn terminal<D: StageDomain<Value = V>>(
        &self,
        values: &[V],
        domain: &mut D,
        point: &[F128],
    ) -> Result<Sum<V>, BinaryJoltVerifierError> {
        if values.len() != self.certificate.read_count() {
            return Err(failure("record reduction output count").into());
        }
        let weight = self.weight(point)?;
        let tau = self.certificate.tau();
        if point.len() != tau.len() {
            return Err(failure("pointer certificate endpoint has the wrong dimension").into());
        }
        let equality = eq(tau, point).map_err(|error| failure(error.to_string()))?;
        let public = [equality, prefix_mass(point, self.shape.live())?, weight];
        let mut sum = term_sum(&self.terms, &public, values, domain)?.scale(domain, equality);
        let digits = values.iter().take(self.shape.digits().len()).cloned();
        sum.add_chain(domain, digits, weight)?;
        Ok(sum)
    }

    pub(crate) fn verifier_claims<D: ClaimDomain<F128, Value = V>>(
        &self,
        domain: &D,
        point: &[F128],
        values: &[V],
    ) -> Result<Vec<TensorClaim<V>>, VerifierError> {
        self.certificate.claims_with(domain, point, values, true)
    }
}

#[cfg(any(test, feature = "test-utils"))]
impl Hosted<ClearDomain, F128, Vec<F128>> for RecordReduction {
    fn degrees(&self) -> &[usize] {
        &self.degrees
    }
    fn input(&self, &claim: &F128, _: &mut ClearDomain) -> Result<F128, BinaryJoltVerifierError> {
        Ok(claim)
    }
    fn terminal(
        &self,
        outputs: &Vec<F128>,
        point: &[F128],
        domain: &mut ClearDomain,
    ) -> Result<Option<Sum<F128>>, BinaryJoltVerifierError> {
        RecordReduction::terminal(self, outputs, domain, point).map(Some)
    }
}

#[cfg(all(test, feature = "test-utils"))]
#[path = "coverage_tests.rs"]
mod tests;

#[cfg(test)]
mod rebind;

mod gf;
pub(crate) use gf::gf_record_phase;
pub use gf::{ProductClaims, RegisteredProduct};
