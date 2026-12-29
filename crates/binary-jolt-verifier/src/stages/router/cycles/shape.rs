//! The public shape of batch `router.cycles` and the parts of its plan.

use super::ports::{ClassLinkValues, FlagLinkValues, IncOwner, PortLinkValues, PortLinks};
use super::straddle::{LinkDraws, StraddleFamilyValues, StraddleValues};
use super::verify::CycleClaims;
use super::{
    RouterCyclesBatchChallenges, RouterCyclesBatchInputPoints, RouterCyclesBatchOutputClaims,
    RouterCyclesBatchOutputPoints, RouterCyclesBatchSumchecks,
};
use crate::bitz::bridge::bigint::BigintCycleValues;
use crate::bitz::bridge::coverage::{RegisteredCoverage, RegisteredProduct};
use crate::bitz::bridge::gf::sources;
use crate::bitz::bridge::slots::SlotsShape;
use crate::commitment::BitsCommitmentScheme;
use crate::bitz::bridge::gather::CYCLE_DEGREE;
use crate::bitz::bridge::reads::ReadPlan;
use crate::bitz::bridge::straddle::Straddles;
use crate::claims::router_cycle::ports::LinkOutput;
use crate::claims::router_short::RouterShortOutputClaims;
use crate::domain::{affine, cell, terminal, StageDomain, Sum};
use crate::error::{BinaryJoltVerifierError, ProofDecodeError};
use crate::ids::OpeningId;
use crate::proof::{LinkPresence, RouterCycleValues};
use crate::stages::engine;
use crate::stages::hosted::gf::rounds;
use crate::stages::wire::{Part, Plan};
use crate::statement::{CheckedInputs, FamilyDescriptor};
use binary_jolt_arith::straddle::Family;
use binary_jolt_arith::{Configuration, FamilyKind};
use binary_jolt_transcript::event::Action;
use jolt_field::{Zero, F128};
use jolt_protocol_traits::claims::{MapCells, OutputClaims};
use jolt_protocol_traits::expr::SymbolicSumcheck;
use jolt_verifier::stages::relations::{ConcreteSumcheck, SumcheckOutputClaims};
use jolt_verifier::VerifierError;
use std::fmt::Debug;
use std::slice::Iter;

const STAGE: &str = "router.cycles";

/// A hosted member of `router.cycles`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CycleMember {
    /// The flag family's port link, by key order.
    Flag(usize),
    /// The Xbigint class's port link, by class order.
    Class(usize),
    /// The joined gather.
    Gather,
    /// The occupied straddle family's link.
    Straddle(Family),
}

/// Which hosted groups `router.cycles` carries, and their widths, from the
/// admitted families, the port links and the configuration.
pub struct CyclesShape<'a> {
    pub links: &'a PortLinks,
    pub presence: LinkPresence,
    native: Vec<Action>,
    pub exit: bool,
    gather: Option<Vec<usize>>,
}

impl<'a> CyclesShape<'a> {
    /// `gather` lists the joined gather's reads, from [`GatherReads::widths`].
    pub fn new(
        batch: &RouterCyclesBatchSumchecks<F128>,
        families: &FamilyDescriptor,
        links: &'a PortLinks,
        configuration: Configuration,
        gather: Option<Vec<usize>>,
    ) -> Read<Self> {
        let presence = (LinkPresence::of_families(families), configuration.ap());
        Self::with_presence(batch, links, presence, gather)
    }

    /// [`Self::new`] from the link presence and whether the exit cell is sent.
    pub fn with_presence(
        batch: &RouterCyclesBatchSumchecks<F128>,
        links: &'a PortLinks,
        (presence, exit): (LinkPresence, bool),
        gather: Option<Vec<usize>>,
    ) -> Read<Self> {
        let mut native = Vec::new();
        walk(batch, &mut |_, canonical| {
            native.push(if canonical.is_some() { Action::Skip } else { Action::Send });
            Ok(())
        })?;
        Ok(Self {
            links,
            presence,
            native,
            exit,
            gather,
        })
    }

    /// The one link that sends `Inc(r_bit, r_3)`; every other link reuses it.
    pub fn inc_owner(&self) -> Option<IncOwner> {
        self.links.inc_owner(self.presence)
    }

    pub fn has_gather(&self) -> bool {
        self.gather.is_some()
    }

    pub(crate) fn gather(&self) -> &[usize] {
        self.gather.as_deref().unwrap_or_default()
    }

    pub fn straddles(&self) -> usize {
        Self::straddle_members(self.presence)
    }

    /// One straddle member per occupied straddle family; `Hosting` counts them.
    pub(crate) fn straddle_members(presence: LinkPresence) -> usize {
        presence.straddle.iter().filter(|&&present| present).count()
    }

    /// Each native cell's action in canonical member order: an alias of an
    /// earlier member's opening is skipped, and the rest are sent.
    pub fn native(&self) -> &[Action] {
        &self.native
    }

    /// The sent native cells of `claims`, in wire order.
    pub fn sent(&self, claims: &RouterCyclesBatchOutputClaims<F128>) -> Vec<F128> {
        (cells(claims).into_iter().zip(&self.native))
            .filter_map(|(cell, &action)| (action == Action::Send).then_some(cell))
            .collect()
    }

    /// The sent native cells.
    pub fn native_sent(&self) -> usize {
        self.native.iter().filter(|&&a| a == Action::Send).count()
    }

    /// The hosted members in hosting order: flag links, class links, the
    /// joined gather, then each occupied straddle family in [`Family::ALL`] order.
    pub fn members(&self) -> impl Iterator<Item = CycleMember> + '_ {
        let flags = (0..self.links.flags.len()).map(CycleMember::Flag);
        let classes = (0..self.links.classes.len()).map(CycleMember::Class);
        let gather = self.has_gather().then_some(CycleMember::Gather);
        let straddles = (Family::ALL.into_iter().zip(self.presence.straddle))
            .filter_map(|(family, present)| present.then_some(CycleMember::Straddle(family)));
        flags.chain(classes).chain(gather).chain(straddles)
    }

    /// Each hosted member's output cells, in [`Self::members`] order.
    pub fn widths(&self) -> impl Iterator<Item = usize> + '_ {
        let flags = self.links.flags.iter().map(|link| link.output_slots().len());
        let classes = self.links.classes.iter().map(|link| link.output_slots().len());
        let gather = self.has_gather().then(|| self.gather().iter().sum());
        let straddles = (0..self.straddles()).map(|at| LinkDraws::output_slots(at == 0).len());
        flags.chain(classes).chain(gather).chain(straddles)
    }

    /// The batch's plan, each hosted member over the `log_T` cycle rounds.
    pub fn plan(&self, batch: &RouterCyclesBatchSumchecks<F128>, log_T: usize) -> Read<Plan> {
        let degrees = vec![CYCLE_DEGREE; log_T];
        let hosted = vec![degrees.as_slice(); self.members().count()];
        engine::plan(STAGE, &batch.geometry()?, &hosted, self.parts())
    }

    /// The reads of the sent native cells, in [`read_links`]'s order.
    pub(crate) fn native_reads(&self) -> Vec<usize> {
        let present = |on: bool| usize::from(on);
        let [load, store] = self.presence.straddle;
        let advice = present(self.presence.advice());
        let inc = present(self.presence.zicclsm);
        vec![10, advice, present(load), present(store), 5, inc, 3, present(self.exit)]
    }

    /// The input part: the five derived native folds, then the link vector,
    /// the joined gather's derived claim and one scalar per straddle family.
    /// The output part: the native cells in canonical member order, then each
    /// link's slots, the joined gather and the straddle cells.
    pub fn parts(&self) -> (Part, Part) {
        let ports = self.links.flags.len() + self.links.classes.len();
        let straddles = self.straddles();
        let mut inputs = Part {
            reads: [ports].into_iter().chain(vec![1; straddles]).collect(),
            events: Vec::new(),
        };
        push(&mut inputs.events, Action::Send, ports);
        push(&mut inputs.events, Action::Skip, usize::from(self.has_gather()));
        push(&mut inputs.events, Action::Send, straddles);
        inputs.events.insert(0, (Action::Skip, 5));
        inputs.reads.retain(|&w| w != 0);
        let owner = self.inc_owner();
        let present = |on: bool| usize::from(on);
        let mut reads = self.native_reads();
        for (first, link) in self.links.flags.iter().enumerate() {
            let inc = first == 0 && owner == Some(IncOwner::Flag);
            reads.extend([link.flavours.len(), present(inc), 1]);
        }
        for (first, _) in self.links.classes.iter().enumerate() {
            reads.extend([1, present(first == 0 && owner == Some(IncOwner::Class))]);
        }
        reads.extend(self.gather());
        for first in (0..straddles).map(|family| family == 0) {
            let family = LinkDraws::output_slots(first);
            let pair = family.iter().filter(|slot| matches!(slot, LinkOutput::Source(_)));
            let pair = pair.count();
            reads.extend([pair, family.len() - pair]);
        }
        let hosted = self.widths().skip(ports).sum();
        reads.retain(|&w| w != 0);
        let mut events = Vec::new();
        for &action in &self.native {
            push(&mut events, action, 1);
        }
        let owns_inc = matches!(owner, Some(IncOwner::Flag | IncOwner::Class));
        for action in self.links.actions(owns_inc).into_iter().flatten() {
            push(&mut events, action, 1);
        }
        push(&mut events, Action::Send, hosted);
        (inputs, Part { reads, events })
    }
}

/// The joined gather's read widths by source, in proof order: M's weights
/// and reads, each product's weights and reads (and three reflected values for
/// GF), the Xbigint vector, then the straddle-scalar weights and reads.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GatherReads {
    integer: Vec<usize>,
    bigint: usize,
    scalar: usize,
}

impl GatherReads {
    pub fn coverage<V>(m: &RegisteredCoverage<V>, plan: Option<&ReadPlan>) -> Self {
        Self::integer(vec![m.gathers().len(), plan.map_or(0, ReadPlan::len)])
    }

    pub fn product<V>(product: &RegisteredProduct<V>, plan: &ReadPlan) -> Self {
        Self::product_reads(product.family(), product.gathers().len(), plan)
    }

    /// One product round's weights and reads, and three reflected values for GF.
    fn product_reads(family: FamilyKind, weights: usize, plan: &ReadPlan) -> Self {
        let gf = 3 * usize::from(family == FamilyKind::GfMultiply);
        Self::integer(vec![weights, plan.len(), gf])
    }

    /// The weight and reads of each of `families` straddle families.
    fn straddle_reads(families: usize) -> Self {
        Self {
            scalar: families + ReadPlan::straddle(families).len(),
            ..Self::default()
        }
    }

    fn integer(integer: Vec<usize>) -> Self {
        Self {
            integer,
            ..Self::default()
        }
    }

    /// The reads the statement registers, as `router.slots` registers its
    /// gathers: M when it has records, each product round, the Xbigint vector
    /// and one scalar pair per straddle family.
    pub fn registered<S: BitsCommitmentScheme>(checked: &CheckedInputs<'_, S>) -> Read<Self> {
        let families = checked.families();
        let integer = families.has_integer_records().then(|| {
            let integer = checked.prepared_integer()?;
            let sources = integer.composition().sources().len();
            Ok::<_, BinaryJoltVerifierError>(Self::integer(vec![
                sources,
                integer.read_plan().len(),
            ]))
        });
        let capacities = checked.declared_capacities()?;
        let products = rounds(capacities.as_ref()).map(|(family, _)| {
            let plan = ReadPlan::new(sources(family).iter().copied(), checked.layout())?;
            Ok(Self::product_reads(family, sources(family).len(), &plan))
        });
        let bigint = (families.has_bigint_records())
            .then(|| Ok(Self::bigint(BigintCycleValues::field_count(families)?)));
        let scalar = Self::straddle_reads(SlotsShape::new(checked)?.straddles);
        let sources = integer.into_iter().chain(products).chain(bigint);
        let joined = sources.collect::<Read<Vec<_>>>()?.into_iter();
        Ok(joined.fold(Self::default(), Self::join).join(scalar))
    }

    /// The Xbigint vector of [`field_count`](crate::bitz::bridge::bigint::BigintCycleValues::field_count) fields.
    pub fn bigint(bigint: usize) -> Self {
        Self {
            bigint,
            ..Self::default()
        }
    }

    pub fn scalar<V>(straddles: &Straddles<V>) -> Self {
        Self::straddle_reads(straddles.0.len())
    }

    /// `self`'s sources, then `other`'s.
    #[must_use]
    pub fn join(mut self, other: Self) -> Self {
        self.integer.extend(other.integer);
        self.bigint += other.bigint;
        self.scalar += other.scalar;
        self
    }

    /// The nonzero widths, or `None` when no source is present.
    pub fn widths(&self) -> Option<Vec<usize>> {
        let mut reads = self.integer.clone();
        reads.extend([self.bigint, self.scalar]);
        reads.retain(|&w| w != 0);
        (!reads.is_empty()).then_some(reads)
    }

    /// Splits the gather's fields into its M and product, Xbigint and
    /// straddle-scalar pieces, or `None` when the count differs.
    pub fn split<V>(&self, mut fields: Vec<V>) -> Option<[Vec<V>; 3]> {
        let integer = self.integer.iter().sum::<usize>();
        if fields.len() != integer + self.bigint + self.scalar {
            return None;
        }
        let scalar = fields.split_off(integer + self.bigint);
        let bigint = fields.split_off(integer);
        Some([fields, bigint, scalar])
    }
}

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// A reader of sent cells: the batch's wire, or a raw stream in tests.
pub trait Cells<V> {
    /// Reads `width` cells; a width of zero reads nothing.
    fn take(&mut self, width: usize) -> Read<Vec<V>>;

    fn take_array<const N: usize>(&mut self) -> Read<[V; N]> {
        (self.take(N)?.try_into()).map_err(|_| ProofDecodeError::ProofShape.into())
    }

    fn optional(&mut self, present: bool) -> Read<Option<V>> {
        present.then(|| self.take_array().map(|[value]| value)).transpose()
    }
}

/// Reads the native cells, then each port link's slots, with `z_links` from
/// the input part. Returns the straddle counts for [`read_straddle`], which
/// follows the joined gather.
pub fn read_links<V: Clone>(
    cells: &mut impl Cells<V>,
    (links, presence, exit): (&PortLinks, LinkPresence, bool),
    (z_links, [load, store]): (&[V], [Option<V>; 2]),
) -> Read<(RouterCycleValues<V>, [Option<V>; 2])> {
    let [rs1_value, rs2_value, rd_pre_value, imm, fall_through_pc, pc_plus_imm, pc, next_pc, variant_bits, variant] =
        cells.take_array()?;
    let advice = cells.optional(presence.advice())?;
    let counts = [cells.optional(load.is_some())?, cells.optional(store.is_some())?];
    let [shift_kind, pos_ra_0, pos_ra_1, ram_read_value, access_kind] = cells.take_array()?;
    let inc = cells.optional(presence.zicclsm)?;
    let [key_kind, branch, should_branch] = cells.take_array()?;
    let exit = cells.optional(exit)?;
    let owner = links.inc_owner(presence);
    let (flags, classes) = (z_links.split_at_checked(links.flags.len()))
        .filter(|(_, classes)| classes.len() == links.classes.len())
        .ok_or(ProofDecodeError::ProofShape)?;
    let mut ports = PortLinkValues {
        flags: Vec::new(),
        classes: Vec::new(),
        inc_link: None,
    };
    for (i, (link, z_link)) in links.flags.iter().zip(flags).enumerate() {
        let weights = cells.take(link.flavours.len())?;
        if i == 0 && owner == Some(IncOwner::Flag) {
            ports.inc_link = cells.optional(true)?;
        }
        let [count] = cells.take_array()?;
        let z_link = z_link.clone();
        ports.flags.push(FlagLinkValues { z_link, weights, count });
    }
    for (i, z_link) in classes.iter().enumerate() {
        let [weight] = cells.take_array()?;
        if i == 0 && owner == Some(IncOwner::Class) {
            ports.inc_link = cells.optional(true)?;
        }
        let z_link = z_link.clone();
        ports.classes.push(ClassLinkValues { z_link, weight });
    }
    let values = RouterCycleValues {
        rs1_value,
        rs2_value,
        rd_pre_value,
        imm,
        fall_through_pc,
        pc_plus_imm,
        pc,
        next_pc,
        variant_bits,
        variant,
        advice,
        shift_kind,
        pos_ra_0,
        pos_ra_1,
        ram_read_value,
        access_kind,
        inc,
        key_kind,
        branch,
        should_branch,
        exit,
        ports,
        straddle: None,
    };
    Ok((values, counts))
}

/// Reads the shared straddle pair, then one weight per present family.
pub fn read_straddle<V>(
    cells: &mut impl Cells<V>,
    links: [Option<V>; 2],
    counts: [Option<V>; 2],
) -> Read<Option<StraddleValues<V>>> {
    if counts.iter().all(Option::is_none) {
        return Ok(None);
    }
    let cells_pair = Some(cells.take_array()?);
    let mut families = [None, None];
    for (slot, (link, count)) in families.iter_mut().zip(links.into_iter().zip(counts)) {
        if let (Some(link), Some(count)) = (link, count) {
            let [weight] = cells.take_array()?;
            *slot = Some(StraddleFamilyValues { count, link, weight });
        }
    }
    Ok(Some(StraddleValues { cells: cells_pair, families }))
}

fn push(events: &mut Vec<(Action, usize)>, action: Action, width: usize) {
    match events.last_mut() {
        _ if width == 0 => {}
        Some((last, run)) if *last == action => *run += width,
        _ => events.push((action, width)),
    }
}

/// The batch's output claims from its sent native cells in canonical member
/// order, each alias copied from the earlier opening it reuses.
pub fn output_claims(
    batch: &RouterCyclesBatchSumchecks<F128>,
    sent: &[F128],
) -> Read<RouterCyclesBatchOutputClaims<F128>> {
    claims(&openings(batch, sent)?).map(Into::into)
}

/// Every opening of `batch` from its sent native cells, in canonical member
/// order, each alias cloned from the earlier opening it reuses.
pub(crate) fn openings<V: Clone>(
    batch: &RouterCyclesBatchSumchecks<F128>,
    sent: &[V],
) -> Read<Vec<(OpeningId, V)>> {
    let (mut cells, mut known) = (sent.iter(), Vec::<(OpeningId, V)>::new());
    walk(batch, &mut |id, canonical| {
        let value = match canonical {
            Some(canonical) => opening(&known, &canonical),
            None => cells.next().cloned(),
        }
        .ok_or(ProofDecodeError::ProofShape)?;
        known.push((id, value));
        Ok(())
    })?;
    if cells.next().is_some() {
        return Err(ProofDecodeError::ProofShape.into());
    }
    Ok(known)
}

fn opening<V: Clone>(openings: &[(OpeningId, V)], id: &OpeningId) -> Option<V> {
    openings.iter().find(|(other, _)| other == id).map(|(_, value)| value.clone())
}

fn error(error: impl Debug) -> VerifierError {
    VerifierError::StageClaimSumcheckFailed {
        stage: STAGE.to_owned(),
        reason: format!("{error:?}"),
    }
}

/// Calls `cell` with each opening of `member` in canonical order and, for an
/// alias, the opening it reuses.
fn member_walk<S>(
    member: &S,
    cell: &mut impl FnMut(OpeningId, Option<OpeningId>) -> Read<()>,
) -> Read<()>
where
    S: ConcreteSumcheck<F128>,
    S::Symbolic: SymbolicSumcheck<OpeningId = OpeningId>,
    SumcheckOutputClaims<F128, S>: OutputClaims<F128, OpeningId>,
{
    let aliased = S::aliased_output_openings();
    let canonical = |id| aliased.iter().find(|(alias, _)| *alias == id).map(|&(_, c)| c);
    let wire = member.wire_output_openings();
    let present = |id: &OpeningId| (wire.contains(id) || canonical(*id).is_some()).then(F128::zero);
    let skeleton = SumcheckOutputClaims::<F128, S>::from_opening_values(present).map_err(error)?;
    for id in skeleton.canonical_order() {
        cell(id, canonical(id))?;
    }
    Ok(())
}

macro_rules! cycle_members {
    (
        batch = $batch:ident,
        label = $label:literal,
        aggregates = $aggregates:tt,
        shape = $shape:ident,
        members = [$({ name: $member:ident, relation: $relation:path, presence: required },)+]
    ) => {
        /// Walks every opening of `batch` in canonical member order.
        fn walk(
            batch: &RouterCyclesBatchSumchecks<F128>,
            cell: &mut impl FnMut(OpeningId, Option<OpeningId>) -> Read<()>,
        ) -> Read<()> {
            $(member_walk(&batch.$member, cell)?;)+
            Ok(())
        }

        /// Every native cell of `claims` in canonical member order, aliases included.
        fn cells(claims: &RouterCyclesBatchOutputClaims<F128>) -> Vec<F128> {
            [$(claims.$member.opening_values(),)+].concat()
        }

        /// The typed output claims of every opening of the batch.
        pub(crate) fn claims<V: Clone>(openings: &[(OpeningId, V)]) -> Read<CycleClaims<V>> {
            let present = |id: &OpeningId| opening(openings, id).map(|_| F128::zero());
            let mut value = |id: &OpeningId, _: &F128| opening(openings, id).ok_or_else(|| error(id));
            let shape = RouterCyclesBatchOutputClaims::<F128> {
                $($member: OutputClaims::from_opening_values(present).map_err(error)?,)+
            };
            Ok(CycleClaims {
                $($member: shape.$member.try_map_cells(&mut value)?,)+
            })
        }

        /// The native members' input claims in member order over the domain.
        pub(crate) fn native_inputs<D: StageDomain>(
            batch: &RouterCyclesBatchSumchecks<F128>,
            folds: &RouterShortOutputClaims<D::Value>,
            challenges: &RouterCyclesBatchChallenges<F128>,
            domain: &D,
        ) -> Read<Vec<D::Value>> {
            Ok(vec![$({
                let (member, c) = (&batch.$member, &challenges.$member);
                let expression = member.symbolic().input_expression();
                affine(domain, &expression, |id| cell(folds, id), c, |id| {
                    member.derive_input_term(id, c)
                })?
            },)+])
        }

        /// The native members' final claims in member order over the domain.
        pub(crate) fn native_terms<D: StageDomain>(
            batch: &RouterCyclesBatchSumchecks<F128>,
            (inputs, challenges): (
                &RouterCyclesBatchInputPoints<F128>,
                &RouterCyclesBatchChallenges<F128>,
            ),
            (openings, points): (&[(OpeningId, D::Value)], &RouterCyclesBatchOutputPoints<F128>),
            domain: &mut D,
        ) -> Read<Vec<Sum<D::Value>>> {
            let value = |id: &OpeningId| opening(openings, id);
            Ok(vec![$({
                let (member, c) = (&batch.$member, &challenges.$member);
                let expression = member
                    .cached_output_expression()
                    .ok_or_else(|| error("missing output expression"))?;
                terminal(domain, expression, value, c, |id| {
                    member.derive_output_term(id, &inputs.$member, &points.$member, c)
                })?
            },)+])
        }
    };
}
router_cycles_batch_sumchecks_members!(cycle_members);

impl<V: Clone> Cells<V> for Iter<'_, V> {
    fn take(&mut self, width: usize) -> Read<Vec<V>> {
        let cells: Vec<_> = Iterator::take(self.by_ref(), width).cloned().collect();
        (cells.len() == width).then_some(cells).ok_or_else(|| ProofDecodeError::ProofShape.into())
    }

    fn take_array<const N: usize>(&mut self) -> Read<[V; N]> {
        let (head, rest) = (self.as_slice().split_at_checked(N)).ok_or(ProofDecodeError::ProofShape)?;
        let cells = <&[V; N]>::try_from(head).map_err(|_| ProofDecodeError::ProofShape)?;
        *self = rest.iter();
        Ok(cells.clone())
    }
}

/// Cells already read, then the rest of a reader.
impl<V: Clone, C: Cells<V>> Cells<V> for (Iter<'_, V>, &mut C) {
    fn take(&mut self, width: usize) -> Read<Vec<V>> {
        match self.0.len() {
            0 => self.1.take(width),
            _ => Cells::take(&mut self.0, width),
        }
    }

    fn take_array<const N: usize>(&mut self) -> Read<[V; N]> {
        match self.0.len() {
            0 => self.1.take_array(),
            _ => self.0.take_array(),
        }
    }
}
