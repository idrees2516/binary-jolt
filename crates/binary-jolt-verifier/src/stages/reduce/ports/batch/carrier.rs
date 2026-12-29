//! Hosted port members share one endpoint per family.

use super::super::builder::{MemberPlan, Shared};
use super::super::check::MemberEnds;
use super::super::endpoint::{Constants, DeferredEnd, EndpointField, EndpointPlan};
use super::super::family::{PortError, PortFamily, PortPoints, Selector};
use super::super::members::{missing, MemberValues};
use super::super::reads::PortTables;
use super::draws::FamilyDraws;
use super::geometry::{FamilyPlan, PortFamilies, PortGeometry};
use super::links::{link_coefficient, FamilyLink, FamilyLinks};
use super::members::{
    member_point, member_target, reads_pushed, validate_values, FamilyBound,
};
use crate::bitz::bridge::ports::PortView;
use crate::domain::{StageDomain, Sum, TraceRead};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::stages::memory::bytecode::verify::Sender;
use crate::stages::link::record::RecordRelation;
use crate::stages::memory::read::ports::RamPortFields;
#[cfg(any(test, feature = "test-utils"))]
use crate::{
    proof::StandalonePortProof,
    stages::engine::{Hosted, HostedOnly, Member},
    stages::hosted::HostSchedule,
};
use jolt_field::{Zero, F128};
#[cfg(any(test, feature = "test-utils"))]
use jolt_transcript::FieldTranscript;
use jolt_transcript::ClearDomain;
use jolt_verifier::VerifierError;
use std::cell::{OnceCell, RefCell};
use std::ops::Range;
use std::ptr;
use std::rc::Rc;
use std::sync::Arc;

/// A family's sent fields at its endpoint `(ℓ*, g*)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortEndpoint<V = F128> {
    pub fields: Vec<EndpointField>,
    /// The sent value of each field, its linear part.
    pub values: Vec<V>,
    /// `g*`, the record suffix of the batch point.
    pub record: Vec<F128>,
}

pub(super) struct FamilyEnd<'a, V = F128> {
    family: &'a PortFamily,
    points: &'a PortPoints,
    sent: &'a OnceCell<Vec<V>>,
    groups: &'a Arc<EndpointPlan>,
    tables: Rc<RefCell<PortTables>>,
    endpoint: OnceCell<CompiledEnd>,
    /// Each endpoint value over the domain, and the products the family's
    /// terminals share.
    values: OnceCell<Vec<V>>,
    shared: RefCell<Shared<V>>,
    record_equalities: OnceCell<Vec<OnceCell<F128>>>,
    link: Option<&'a FamilyLink<'a, V>>,
    keep_functionals: bool,
}

struct CompiledEnd {
    fields: Vec<EndpointField>,
    deferred: Option<DeferredEnd>,
    record: Vec<F128>,
    constants: Constants,
    width: usize,
    codes: Option<F128>,
    coefficients: Vec<F128>,
    lane_prefixes: Vec<F128>,
}

impl<V: Clone> FamilyEnd<'_, V> {
    fn at(&self, check: &FamilyCheck<'_, V>, point: &[F128]) -> Result<&CompiledEnd, PortError> {
        let (lane, record) =
            point
                .split_at_checked(check.member.slots)
                .ok_or(PortError::Geometry(
                    "a member endpoint shorter than its lanes",
                ))?;
        if let Some(endpoint) = self.endpoint.get() {
            return if endpoint.record.as_slice() == record {
                Ok(endpoint)
            } else {
                Err(PortError::Geometry(
                    "a family's members end at one record point",
                ))
            };
        }
        if check.member.slots != self.family.lane_bits() {
            return Err(PortError::Geometry(
                "a family's first member spans its lanes",
            ));
        }
        let plan = check.plan;
        let draws = check.input.draws;
        let reads = plan.reads.bind(
            self.family,
            self.points,
            lane,
            Some(&draws.mirror),
            (&mut self.tables.borrow_mut(), point.len()),
        )?;
        let bound = &check.input.bound;
        let mut bindings = MemberValues::new(&reads).with_draws(draws);
        bindings.virtual_fold = bound.virtual_view.map_or(F128::zero(), |view| view.fold);
        let mut coefficients = Vec::with_capacity(
            plan.members
                .iter()
                .chain(&plan.link_members)
                .map(MemberPlan::compact_term_count)
                .sum(),
        );
        for recipe in plan
            .members
            .iter()
            .flat_map(MemberPlan::compact_coefficients)
        {
            coefficients.push(bindings.coefficient(recipe)?);
        }
        if let Some(link) = self.link {
            let lift = reads.lift.as_ref().ok_or_else(missing)?;
            for member in &plan.link_members {
                for recipe in member.compact_coefficients() {
                    let value = if member.relation == RecordRelation::LinkAddr {
                        link_coefficient(recipe, link.link, lift)?
                    } else {
                        bindings.coefficient(recipe)?
                    };
                    coefficients.push(value);
                }
            }
        }
        let mut lane_prefixes = Vec::with_capacity(reads.lanes.len() + 1);
        lane_prefixes.push(F128::zero());
        let mut mass = F128::zero();
        for &weight in reads.lanes.iter() {
            mass += weight;
            lane_prefixes.push(mass);
        }
        let activity = matches!(&self.family.selector, Selector::Tiles(tiles) if tiles.activity());
        let codes = activity.then(|| reads.straddle()?.codes_at(record)).transpose()?;
        let (fields, deferred, mut constants, mut width) = if self.keep_functionals {
            let fields = self
                .family
                .endpoint_with_groups(&reads, Some(self.groups.as_ref()))?;
            let constants = (fields.iter().enumerate())
                .flat_map(|(index, field)| {
                    field.functionals.iter().map(move |&(_, constant)| (index, constant))
                })
                .collect();
            let width = fields.len();
            (fields, None, constants, width)
        } else {
            let (deferred, constants, width) =
                self.family.endpoint_values_for_verifier(reads, self.groups)?;
            (Vec::new(), Some(deferred), constants, width)
        };
        // The activity follows the endpoint fields; it is obliged to the trace.
        if activity {
            constants.push((width, F128::zero()));
            width += 1;
        }
        Ok(self.endpoint.get_or_init(|| CompiledEnd {
            fields,
            deferred,
            record: record.to_vec(),
            constants,
            width,
            codes,
            coefficients,
            lane_prefixes,
        }))
    }
}

/// One member's check over its family's endpoint.
pub struct FamilyCheck<'a, V = F128> {
    member: &'a MemberPlan,
    degrees: &'a [usize],
    plan: &'a FamilyPlan,
    coefficients: Range<usize>,
    record_equality: usize,
    target: V,
    point: &'a [F128],
    end: &'a FamilyEnd<'a, V>,
    input: &'a FamilyInput<'a, V>,
}

impl<V: Clone + 'static> FamilyCheck<'_, V> {
    pub fn degrees(&self) -> &[usize] {
        self.degrees
    }

    /// The member's final claim at its own endpoint over `domain`, from the
    /// family's sent fields `span`.
    fn terminal<D: StageDomain<Value = V>>(
        &self,
        span: &[V],
        point: &[F128],
        domain: &mut D,
    ) -> Result<Sum<V>, BinaryJoltVerifierError> {
        let endpoint = self.end.at(self, point)?;
        if span.len() != endpoint.width {
            return Err(PortError::Geometry("one sent value per endpoint field").into());
        }
        let values = if let Some(values) = self.end.values.get() {
            values
        } else {
            let values = (endpoint.constants.iter())
                .map(|&(field, constant)| {
                    let sent = span.get(field).ok_or_else(missing)?;
                    Ok(domain.add(sent, &domain.constant(constant)))
                })
                .collect::<Result<_, PortError>>()?;
            self.end.values.get_or_init(|| values)
        };
        let ends = MemberEnds {
            slots: self.member.slots,
            selector: &self.end.family.selector,
            trace: self.end.family.lowering.straddle_family().and_then(|kind| {
                let points = self.end.points;
                Some((
                    points.straddle.as_ref()?.trace_weight(kind)?,
                    points.r_bit.as_slice(),
                ))
            }),
            codes: endpoint.codes,
            member: self.point,
            point,
        };
        let view = self.input.bound.virtual_view;
        let pushed = |port: usize, direction: PortView, x: &[F128]| {
            view.map_or(Err(missing()), |v| v.pushed.evaluate(port, direction, x))
        };
        let equality = self
            .end
            .record_equalities
            .get()
            .and_then(|entries| entries.get(self.record_equality))
            .ok_or_else(missing)?;
        let lane_prefixes = (self.member.slots == self.end.family.lane_bits())
            .then_some(endpoint.lane_prefixes.as_slice());
        // A read's value is private; the evaluator reads it from `values`.
        let public = ends.column_values(
            &self.member.columns,
            |_| Ok(F128::zero()),
            &pushed,
            (equality, lane_prefixes),
        )?;
        let coefficients = endpoint
            .coefficients
            .get(self.coefficients.clone())
            .ok_or_else(missing)?;
        let mut shared = self.end.shared.borrow_mut();
        self.member
            .evaluate_in((&public, values), coefficients, &mut shared, domain)
    }
}

impl FamilyCheck<'_, F128> {
    /// The unweighted final claim at the member's own endpoint, once the
    /// family's sent fields are held.
    pub fn expected_final_claim(&self, point: &[F128]) -> Result<F128, BinaryJoltVerifierError> {
        let sent = self.end.sent.get().ok_or_else(missing)?;
        Ok(self.terminal(sent, point, &mut ClearDomain)?.affine)
    }
}

/// One family's draws and bound values, beside its admitted geometry.
pub struct FamilyInput<'a, V = F128> {
    pub draws: &'a FamilyDraws,
    pub bound: FamilyBound<'a, V>,
}

pub(super) fn family_ends<'a, V>(
    geometries: &'a [PortGeometry],
    points: &'a PortPoints,
    fields: &'a [OnceCell<Vec<V>>],
    groups: &'a [Arc<EndpointPlan>],
    keep_functionals: bool,
) -> Vec<FamilyEnd<'a, V>> {
    let tables = Rc::new(RefCell::new(PortTables::default()));
    geometries
        .iter()
        .zip(fields)
        .zip(groups)
        .map(|((geometry, sent), groups)| FamilyEnd {
            family: &geometry.family,
            points,
            sent,
            groups,
            tables: Rc::clone(&tables),
            endpoint: OnceCell::new(),
            values: OnceCell::new(),
            shared: RefCell::default(),
            record_equalities: OnceCell::new(),
            link: None,
            keep_functionals,
        })
        .collect()
}

fn link_target<V: Clone>(member: &MemberPlan, link: &FamilyLink<'_, V>) -> Result<V, PortError> {
    if member.relation == RecordRelation::LinkAddr {
        Ok(link.target.clone())
    } else {
        link.weight.clone().ok_or_else(missing)
    }
}

pub(super) fn family_checks<'a, D: StageDomain>(
    families: &'a [FamilyInput<'a, D::Value>],
    fields: RamPortFields,
    ends: &'a [FamilyEnd<'a, D::Value>],
    plans: &'a [Arc<FamilyPlan>],
    member_degrees: Option<&'a [Arc<[usize]>]>,
    domain: &D,
) -> Result<Vec<FamilyCheck<'a, D::Value>>, VerifierError> {
    if families.len() != ends.len() || plans.len() != ends.len() {
        return Err(PortError::Geometry("one input and online plan per family").into());
    }
    let mut degrees_iter = member_degrees.into_iter().flatten();
    let mut checks = Vec::with_capacity(
        plans
            .iter()
            .map(|plan| plan.members.len() + plan.link_members.len())
            .sum(),
    );
    for ((input, end), plan) in families.iter().zip(ends).zip(plans) {
        let FamilyInput { draws, bound } = input;
        let family = end.family;
        validate_values(family, draws, fields)?;
        if draws.mu.is_some() != plan.protected {
            return Err(PortError::Geometry("μ and μ′ follow protection and the residual").into());
        }
        if !plan
            .members
            .iter()
            .map(|member| member.relation)
            .eq(family.member_relations())
        {
            return Err(PortError::Geometry("one planned member per replayed member").into());
        }
        if bound.virtual_view.is_none()
            && plan
                .members
                .iter()
                .any(|member| reads_pushed(&member.columns))
        {
            return Err(missing().into());
        }
        let straddle = || {
            family
                .lowering
                .straddle_family()
                .and_then(|kind| end.points.straddle.as_ref()?.link(kind))
                .map(|draw| draw.u.as_slice())
                .ok_or_else(missing)
        };
        let mut offset = 0;
        let mut record_points: Vec<&[F128]> = Vec::new();
        let mut push =
            |member: &'a MemberPlan, target, point: &'a [F128]| -> Result<(), PortError> {
                let degrees = match member_degrees {
                    Some(_) => degrees_iter.next().ok_or_else(missing)?.as_ref(),
                    None => &member.degrees,
                };
                let record_equality = record_points
                    .iter()
                    .position(|&known| ptr::eq(known, point))
                    .unwrap_or_else(|| {
                        let index = record_points.len();
                        record_points.push(point);
                        index
                    });
                let next = offset + member.compact_term_count();
                checks.push(FamilyCheck {
                    member,
                    degrees,
                    plan,
                    coefficients: offset..next,
                    record_equality,
                    target,
                    point,
                    end,
                    input,
                });
                offset = next;
                Ok(())
            };
        for member in &plan.members {
            push(
                member,
                member_target(member.relation, draws, bound, domain)?,
                member_point(member.relation, draws, straddle)?,
            )?;
        }
        match (&plan.link, end.link) {
            (None, None) => {}
            (Some(shape), Some(link)) => {
                family.check_link_point(&link.link.record)?;
                if shape.weights != link.weight.is_some()
                    || !shape.terms.iter().copied().eq(link
                        .link
                        .terms
                        .iter()
                        .map(|term| (term.port, term.selector)))
                {
                    return Err(PortError::Geometry(
                        "the admitted port links disagree with their families",
                    )
                    .into());
                }
                for member in &plan.link_members {
                    let target = link_target(member, link)?;
                    push(member, target, &link.link.record)?;
                }
            }
            _ => {
                return Err(PortError::Geometry(
                    "the admitted port links disagree with their families",
                )
                .into());
            }
        }
        let _ = end
            .record_equalities
            .get_or_init(|| record_points.into_iter().map(|_| OnceCell::new()).collect());
    }
    Ok(checks)
}

/// Appends the port checks in their admitted member and field order.
#[expect(clippy::type_complexity, reason = "the sent cells, the checks and the endpoints over one domain")]
pub(super) fn with_port_members<D: StageDomain, R>(
    ports: &PortFamilies,
    families: &[FamilyInput<'_, D::Value>],
    links: &FamilyLinks<'_, D::Value>,
    points: &PortPoints,
    fields: RamPortFields,
    (sent, keep_functionals, domain): (&[OnceCell<Vec<D::Value>>], bool, &mut D),
    run: impl FnOnce(&[Held<'_, D::Value>], &mut D) -> Result<R, BinaryJoltVerifierError>,
) -> Result<(R, Vec<PortEndpoint<D::Value>>), BinaryJoltVerifierError> {
    let geometries = ports.families();
    let groups = ports.endpoint_plans();
    let plans = ports.plans();
    if fields != ports.fields()
        || [
            families.len(),
            links.len(),
            sent.len(),
            groups.len(),
            plans.len(),
        ] != [geometries.len(); 5]
    {
        let error = PortError::Geometry("one input, link and field list per family");
        return Err(VerifierError::from(error).into());
    }
    if groups
        .iter()
        .any(|group| group.linked() != points.r_3.is_some())
    {
        let error = PortError::Geometry("the admitted port links disagree with their families");
        return Err(VerifierError::from(error).into());
    }
    let mut ends = family_ends(geometries, points, sent, groups, keep_functionals);
    for (end, link) in ends.iter_mut().zip(links) {
        end.link = link.as_ref();
    }
    let checks = family_checks(
        families,
        fields,
        &ends,
        plans,
        Some(&ports.schedule().members),
        domain,
    )?;
    let result = run(&held(&checks, plans, sent, &ports.schedule().fields)?, domain)?;
    let endpoints = ends
        .into_iter()
        .map(|end| {
            let mut values = end.sent.get().ok_or_else(missing)?.clone();
            let endpoint = end.endpoint.into_inner().ok_or_else(missing)?;
            if let Selector::Tiles(tiles) = &end.family.selector {
                if let Some(runs) = tiles.activity_runs(&endpoint.record)? {
                    let activity = values.pop().ok_or_else(missing)?;
                    domain.oblige_trace(|_| (activity, TraceRead::Activity { runs }));
                }
            }
            let fields = match endpoint.deferred {
                Some(deferred) => vec![EndpointField::deferred(deferred)],
                None => endpoint.fields,
            };
            Ok(PortEndpoint {
                fields,
                values,
                record: endpoint.record,
            })
        })
        .collect::<Result<_, PortError>>()
        .map_err(VerifierError::from)?;
    Ok((result, endpoints))
}

/// One port family's checks in member order and the cell its sent fields
/// fill. A structured proof fills the cell first, and the batch compares.
pub struct Held<'a, V = F128> {
    checks: &'a [FamilyCheck<'a, V>],
    sent: &'a OnceCell<Vec<V>>,
    filled: bool,
    width: usize,
}

impl<'a, V> Held<'a, V> {
    pub fn checks(&self) -> &'a [FamilyCheck<'a, V>] {
        self.checks
    }

    /// Each check with the fields it binds alone: the family's sent fields
    /// on its first ordinary member, none on the others.
    #[cfg(any(test, feature = "test-utils"))]
    pub(super) fn bound(&self) -> impl Iterator<Item = (&'a FamilyCheck<'a, V>, &'a [V])> {
        let sent = self.sent.get().map_or(&[][..], Vec::as_slice);
        let ordinary = (self.checks.first()).is_some_and(|check| !check.plan.members.is_empty());
        let fields = move |index| if index == 0 && ordinary { sent } else { &[] };
        (self.checks.iter().enumerate()).map(move |(index, check)| (check, fields(index)))
    }
}

/// Splits `checks` into their families' groups, in family order.
pub(super) fn held<'a, V>(
    mut rest: &'a [FamilyCheck<'a, V>],
    plans: &[Arc<FamilyPlan>],
    sent: &'a [OnceCell<Vec<V>>],
    widths: &[usize],
) -> Result<Vec<Held<'a, V>>, PortError> {
    let mut held = Vec::with_capacity(plans.len());
    for ((plan, sent), &width) in plans.iter().zip(sent).zip(widths) {
        let count = plan.members.len() + plan.link_members.len();
        let (checks, tail) = rest.split_at_checked(count).ok_or_else(missing)?;
        held.push(Held {
            checks,
            sent,
            filled: sent.get().is_some(),
            width,
        });
        rest = tail;
    }
    Ok(held)
}

impl<D: StageDomain> Sender<D> for Held<'_, D::Value> {
    fn width(&self) -> usize {
        self.width
    }
    fn degrees(&self) -> Vec<&[usize]> {
        self.checks.iter().map(|check| check.degrees).collect()
    }
    fn input(&self, member: usize, _: &mut D) -> Result<D::Value, BinaryJoltVerifierError> {
        let check = self.checks.get(member).ok_or(ProofDecodeError::ProofShape)?;
        Ok(check.target.clone())
    }
    fn terminal(
        &self,
        member: usize,
        span: &[D::Value],
        point: &[F128],
        domain: &mut D,
    ) -> Result<Sum<D::Value>, BinaryJoltVerifierError> {
        let check = self.checks.get(member).ok_or(ProofDecodeError::ProofShape)?;
        let sent = self.sent.get_or_init(|| span.to_vec());
        if self.filled {
            let mismatch = || ProofDecodeError::ProofShape.into();
            if sent.len() != span.len() {
                return Err(mismatch());
            }
            for (sent, span) in sent.iter().zip(span) {
                let difference = domain.add(sent, span);
                domain.check_zero(difference).map_err(|e| D::error(e, mismatch))?;
            }
        }
        check.terminal(span, point, domain)
    }
}

/// Sent fields that a structured proof holds from the start.
pub(super) fn cells<V: Clone>(fields: &[Vec<V>]) -> Vec<OnceCell<Vec<V>>> {
    fields.iter().cloned().map(OnceCell::from).collect()
}

/// Verifies a standalone port batch in a component fixture.
#[cfg(any(test, feature = "test-utils"))]
pub fn verify_linked_batch<T: FieldTranscript<F128>>(
    ports: &PortFamilies,
    families: &[FamilyInput<'_>],
    links: &FamilyLinks<'_>,
    points: &PortPoints,
    fields: RamPortFields,
    proof: &StandalonePortProof,
    transcript: &mut T,
) -> Result<Vec<PortEndpoint>, BinaryJoltVerifierError> {
    let (_, endpoints) = with_port_members(
        ports,
        families,
        links,
        points,
        fields,
        (&cells(&proof.body.fields), true, &mut ClearDomain),
        |held, _| {
            let checks: Vec<_> = held.iter().flat_map(Held::bound).collect();
            let degrees: Vec<_> = checks.iter().map(|(check, _)| check.degrees).collect();
            let rounds = HostSchedule::standalone(&degrees)?.into_schedule();
            let fields = checks.iter().flat_map(|(_, fields)| *fields).copied().collect();
            let members = checks.iter().map(|&(check, fields)| {
                let member: Member<'_, ClearDomain> = check;
                (member, check.target, fields.len())
            });
            HostedOnly::new("reduce.ports", &rounds, members.collect()).verify(
                transcript,
                &proof.rounds,
                fields,
            )
        },
    )?;
    Ok(endpoints)
}

/// A port check alone reads the sent fields its family holds.
#[cfg(any(test, feature = "test-utils"))]
impl Hosted<ClearDomain, F128, Vec<F128>> for FamilyCheck<'_, F128> {
    fn degrees(&self) -> &[usize] {
        self.degrees
    }

    fn input(&self, &claim: &F128, _: &mut ClearDomain) -> Result<F128, BinaryJoltVerifierError> {
        Ok(claim)
    }

    fn terminal(
        &self,
        _: &Vec<F128>,
        point: &[F128],
        _: &mut ClearDomain,
    ) -> Result<Option<Sum<F128>>, BinaryJoltVerifierError> {
        Ok(Some(Sum::new(self.expected_final_claim(point)?)))
    }
}
