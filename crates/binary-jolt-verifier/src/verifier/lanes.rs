//! Cycle links and the single gather share the native cycle point.

#[cfg(any(test, feature = "test-utils"))]
use crate::stages::router::cycles::{verify::Inputs, RouterCyclesBatchInputClaims};
use crate::{
    bitz::bridge::{
        bigint::{increment_claim, BigintCycleValues, RegisteredBigint},
        bigint_record::BigintRecordReduction,
        claims::{PendingCycleClaim, SourceGather},
        coverage::{binary_coverage_event, RecordReduction, RegisteredCoverage, RegisteredProduct},
        gather::{cycle_pairs, CYCLE_DEGREE},
        ports::prefix::PortExit,
        ports::{OffsetGather, PortPrefix},
        reads::ReadPlan,
        slots::SlotsShape,
        straddle::{Bound, Straddles},
    },
    claims::router_short::RouterShortOutputClaims,
    commitment::BitsCommitmentScheme,
    domain::{Pairs, StageDomain, Sum},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    ids::OpeningId,
    proof::RouterCycleValues,
    stages::{
        engine::{self, Batch, Checked, Evidence, Hosted, Instance, Members, PrefixResult, Wire},
        reduce::cycles::bits_reduction::BitsColumnClaim,
        router::cycles::{
            claims, native_inputs, native_terms, openings, output_claims,
            ports::{check_port_advice_coverage, PortLinkDraws},
            read_links, read_straddle,
            straddle::StraddleDraws,
            verify::{self, Output},
            Cells, CycleMember, CyclesShape, GatherReads, RouterCyclesBatchChallenges,
            RouterCyclesBatchInputPoints, RouterCyclesBatchOutputClaims,
            RouterCyclesBatchOutputPoints, RouterCyclesBatchSumchecks,
        },
        wire::Part,
    },
    statement::{CheckedInputs, FamilyDescriptor},
    transcript::SessionTranscript,
    verifier::{bigint::merge_columns, reduce::in_batch, RouterSession},
};
use binary_jolt_arith::FamilyKind;
use jolt_field::F128;
use jolt_sumcheck::BatchPrelude;
use jolt_verifier::VerifierError;
use std::borrow::Cow;

const STAGE: &str = "router.cycles";
type Read<T> = Result<T, BinaryJoltVerifierError>;

pub struct CycleSession<V = F128> {
    pub output: Output<V>,
    pub values: RouterCycleValues<V>,
    pub integer: Vec<RecordReduction<V>>,
    pub(super) products: Vec<(Vec<V>, V)>,
    pub bigint: Vec<BigintRecordReduction<V>>,
    pub bigint_values: Option<BigintCycleValues<V>>,
    pub columns: Option<BitsColumnClaim<F128, V>>,
    pending: PrefixContinuation<V>,
    bound: Bound<V>,
}

/// The prefix of `router.slots` split into the cycle gathers' α shares. The
/// trace share of the residual goes to one group at the start of
/// `router.cycles`; the hash share is zero.
#[derive(Clone, Default)]
pub struct PrefixContinuation<V = F128> {
    pub(crate) integer: Option<PendingCycleClaim<V>>,
    pub(crate) products: Vec<PendingCycleClaim<V>>,
    pub(crate) bigint: Option<PendingCycleClaim<V>>,
    pub(crate) hash: Option<PendingCycleClaim<V>>,
    /// The trace entry of each straddle family's trace and RAM pair.
    pub(crate) scalar: Option<PendingCycleClaim<V>>,
    pub(crate) residual: V,
    pub(crate) port_exit: PortExit<V>,
}

impl<V: Clone> PrefixContinuation<V> {
    pub(crate) fn new(
        shape: &SlotsShape,
        r_bit: Vec<F128>,
        prefix: PrefixResult<V>,
        zero: V,
    ) -> Self {
        let part = |count: usize| {
            (count != 0).then(|| PendingCycleClaim {
                r_bit: r_bit.clone(),
                alphas: vec![prefix.alpha; count],
                residual: zero.clone(),
            })
        };
        Self {
            integer: part(shape.integer),
            products: shape
                .products
                .iter()
                .filter_map(|&count| part(count))
                .collect(),
            bigint: part(shape.bigint),
            hash: part(shape.hash),
            scalar: part(shape.straddles),
            residual: prefix.residual,
            port_exit: prefix.port_exit,
        }
    }

    /// No prefix: no gather shares and a zero residual.
    fn none(zero: V) -> Self {
        Self {
            integer: None,
            products: Vec::new(),
            bigint: None,
            hash: None,
            scalar: None,
            residual: zero,
            port_exit: PortExit {
                memory: None,
                deltas: Vec::new(),
            },
        }
    }

    /// Puts the trace share `residual + c_mem + Σ deltas` on Xbigint, else
    /// the last binary product, else M, else the straddle scalar. Without
    /// any of them the share must be zero.
    fn traced<D: StageDomain<Value = V>>(&self, domain: &mut D) -> Read<Self> {
        let mut traced = self.clone();
        let share = self.port_exit.trace(domain, self.residual.clone());
        let target = (traced.bigint.as_mut())
            .or(traced.products.last_mut())
            .or(traced.integer.as_mut())
            .or(traced.scalar.as_mut());
        match target {
            Some(claim) => claim.residual = share,
            None => domain
                .check_zero(share)
                .map_err(|error| D::error(error, || ProofDecodeError::ProofShape.into()))?,
        }
        Ok(traced)
    }

    fn check_gathers(&self, integer: bool, bigint: bool) -> Result<(), ProofDecodeError> {
        if (integer && self.integer.is_none()) || (bigint && self.bigint.is_none()) {
            return Err(ProofDecodeError::ProofShape);
        }
        Ok(())
    }

    fn claim(&self) -> Option<V> {
        self.bigint
            .as_ref()
            .or(self.products.last())
            .or(self.integer.as_ref())
            .or(self.scalar.as_ref())
            .map(|p| p.residual.clone())
    }
}

impl<V: Clone + 'static> CycleSession<V> {
    pub(crate) fn port_prefix<'a, G>(
        &'a self,
        domain: &impl StageDomain<Value = V>,
        bigint: Option<&'a RegisteredBigint<V>>,
        hash: Option<&'a [OffsetGather<G>; 2]>,
        straddles: &'a Straddles<V>,
        deltas: &[V],
        families: &FamilyDescriptor,
    ) -> Read<Option<PortPrefix<'a, V>>> {
        let placement = families.bigint_placement();
        let providers = placement.map_or(0, |p| p.ported().count());
        let (bigint_deltas, hash_deltas) = deltas
            .split_at_checked(providers)
            .ok_or(ProofDecodeError::ProofShape)?;
        let bigint = placement
            .zip(bigint)
            .zip(self.pending.bigint.as_ref())
            .map(|((placement, registered), pending)| {
                registered.port_prefix(placement, pending, bigint_deltas)
            })
            .transpose()?
            .flatten();
        let hash = hash
            .zip(self.pending.hash.as_ref())
            .map(|(hash, pending)| {
                PortPrefix::new(
                    families
                        .keccak_ports()
                        .iter()
                        .map(|table| table.shape.gather_geometry()),
                    hash.iter().zip(pending.alphas.iter().copied()),
                    &pending.r_bit,
                    hash_deltas,
                )
            })
            .transpose()?
            .flatten();
        let scalar = self
            .pending
            .scalar
            .as_ref()
            .map(|p| {
                straddles.prefix(
                    domain,
                    &p.r_bit,
                    *p.alphas.first().ok_or(ProofDecodeError::ProofShape)?,
                    &self.bound,
                )
            })
            .transpose()?
            .flatten();
        Ok(PortPrefix::join(PortPrefix::join(bigint, hash), scalar))
    }
}

/// The prepared `router.cycles` batch: its upstream inputs, its draws, its
/// shape and the registrations its joined gather reads. A structured caller
/// keeps the original output claims, whose aliases are checked after the rounds.
struct Cycles<'s, V> {
    batch: RouterCyclesBatchSumchecks<F128>,
    points: RouterCyclesBatchInputPoints<F128>,
    folds: RouterShortOutputClaims<V>,
    challenges: RouterCyclesBatchChallenges<F128>,
    ports: PortLinkDraws,
    straddle: Option<StraddleDraws>,
    shape: CyclesShape<'s>,
    originals: Option<&'s RouterCyclesBatchOutputClaims<F128>>,
    degrees: Vec<usize>,
    r_bit: &'s [F128],
    families: &'s FamilyDescriptor,
    gather: Gather<'s, V>,
}

/// The sources of the joined gather: M, products, Xbigint, straddle scalar.
struct Gather<'s, V> {
    claim: Option<V>,
    integer: Option<(
        &'s RegisteredCoverage<V>,
        &'s PendingCycleClaim<V>,
        &'s ReadPlan,
    )>,
    products: Vec<(&'s RegisteredProduct<V>, &'s PendingCycleClaim<V>, ReadPlan)>,
    bigint: Option<(&'s RegisteredBigint<V>, &'s PendingCycleClaim<V>, usize)>,
    scalar: (
        Option<&'s PendingCycleClaim<V>>,
        Vec<SourceGather<V>>,
        ReadPlan,
    ),
}

impl<V: Clone> Gather<'_, V> {
    fn reads(&self, scalar: GatherReads) -> Option<Vec<usize>> {
        let integer = self
            .integer
            .map(|(m, _, plan)| GatherReads::coverage(m, Some(plan)));
        let products = self
            .products
            .iter()
            .map(|(p, _, plan)| GatherReads::product(p, plan));
        let bigint = self.bigint.map(|(.., fields)| GatherReads::bigint(fields));
        let sources = integer.into_iter().chain(products).chain(bigint);
        sources
            .fold(GatherReads::default(), GatherReads::join)
            .join(scalar)
            .widths()
    }

    /// The gather terminal's pairs over the decoded cells.
    fn pairs<D: StageDomain<Value = V>>(
        &self,
        domain: &D,
        families: &FamilyDescriptor,
        outputs: &CycleOutputs<D::Value>,
    ) -> Read<Pairs<D::Value>> {
        let values = &outputs.values;
        let mut pairs = Vec::new();
        if let Some((m, pending, plan)) = self.integer {
            let fields = (outputs.weights.as_slice(), outputs.reads.as_slice(), plan);
            pairs.extend(cycle_pairs(
                domain,
                (pending, m.gathers()),
                values,
                fields,
                None,
            )?);
        }
        for ((product, pending, _), (w, r, plan)) in self.products.iter().zip(&outputs.products) {
            let gf = product.family() == FamilyKind::GfMultiply;
            let high = outputs.reflected.as_ref().filter(|_| gf);
            let gathers = (*pending, product.gathers());
            pairs.extend(cycle_pairs(domain, gathers, values, (w, r, plan), high)?);
        }
        if let Some(((b, pending, _), fields)) = self.bigint.zip(outputs.bigint.as_ref()) {
            let (pushed, inc, _) = BigintCycleValues::split(fields, families)?;
            pairs.extend(b.cycle_pairs(domain, pending, (pushed, Some(inc)), values)?);
        }
        let (scalar, traces, plan) = &self.scalar;
        if let Some(pending) = scalar {
            let (w, r) = outputs.scalar_fields.split_at(traces.len());
            pairs.extend(cycle_pairs(
                domain,
                (pending, traces),
                values,
                (w, r, plan),
                None,
            )?);
        }
        Ok(pairs)
    }
}

/// The link and straddle inputs, and every hosted input claim in member order.
struct Links<V> {
    ports: Vec<V>,
    straddle: [Option<V>; 2],
    hosted: Vec<V>,
}

struct CycleOutputs<V> {
    claims: RouterCyclesBatchOutputClaims<F128>,
    openings: Vec<(OpeningId, V)>,
    values: RouterCycleValues<V>,
    /// Each hosted member's terminal pairs, in member order.
    hosted: Vec<Pairs<V>>,
    bigint: Option<Vec<V>>,
    weights: Vec<V>,
    reads: Vec<V>,
    products: Vec<(Vec<V>, Vec<V>, ReadPlan)>,
    scalar_fields: Vec<V>,
    reflected: Option<[V; 3]>,
}

struct Member<'s> {
    degrees: &'s [usize],
    index: usize,
}

impl<D: StageDomain> Hosted<D, Links<D::Value>, CycleOutputs<D::Value>> for Member<'_> {
    fn degrees(&self) -> &[usize] {
        self.degrees
    }

    fn input(&self, links: &Links<D::Value>, _: &mut D) -> Read<D::Value> {
        Ok((links.hosted.get(self.index).cloned()).ok_or(ProofDecodeError::ProofShape)?)
    }

    fn terminal(
        &self,
        outputs: &CycleOutputs<D::Value>,
        _: &[F128],
        domain: &mut D,
    ) -> Read<Option<Sum<D::Value>>> {
        let pairs = outputs
            .hosted
            .get(self.index)
            .ok_or(ProofDecodeError::ProofShape)?;
        let mut sum = Sum::new(domain.constant(F128::default()));
        for (x, y) in pairs {
            sum.add_product(domain, x.clone(), y.clone())?;
        }
        Ok(Some(sum))
    }
}

/// Reads and decodes the next `width` fields; an empty run is no read.
impl<D: StageDomain, E: Evidence<D>> Cells<D::Value> for Wire<'_, D, E> {
    fn take(&mut self, width: usize) -> Read<Vec<D::Value>> {
        if width == 0 {
            return Ok(Vec::new());
        }
        let _ = self.read(width)?;
        self.decode(width)
    }

    fn take_array<const N: usize>(&mut self) -> Read<[D::Value; N]> {
        let _ = self.read(N)?;
        self.decode_array()
    }
}

impl<D: StageDomain> Batch<D> for Cycles<'_, D::Value> {
    const STAGE: &'static str = STAGE;
    type Inputs = Links<D::Value>;
    type Points = RouterCyclesBatchOutputPoints<F128>;
    type Outputs = CycleOutputs<D::Value>;

    fn prelude(&self) -> Read<BatchPrelude<F128>> {
        Ok(self.batch.geometry()?)
    }

    fn parts(&self) -> Read<(Part, Part)> {
        Ok(self.shape.parts())
    }

    fn hosted(&self) -> Read<Members<'_, Self, D>> {
        let degrees = &self.degrees;
        Ok((self.shape.members().enumerate())
            .map(|(index, _)| Box::new(Member { degrees, index }) as _)
            .collect())
    }

    /// The link vector and each straddle scalar, bound only after all are read.
    fn inputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
    ) -> Read<(Links<D::Value>, Vec<D::Value>)> {
        let links = self.shape.links;
        let ports = wire.take(links.flags.len() + links.classes.len())?;
        let [load, store] = self.shape.presence.straddle;
        let straddle = [wire.optional(load)?, wire.optional(store)?];
        let domain = wire.domain();
        let hosted = (ports.iter().cloned())
            .chain(self.gather.claim.clone())
            .chain(straddle.iter().flatten().cloned())
            .collect();
        let native = native_inputs(&self.batch, &self.folds, &self.challenges, domain)?;
        let links = Links {
            ports,
            straddle,
            hosted,
        };
        Ok((links, native))
    }

    fn points(&self, native_point: &[F128]) -> Read<RouterCyclesBatchOutputPoints<F128>> {
        Ok(self
            .batch
            .derive_opening_points(native_point, &self.points)?)
    }

    /// The native cells, then the link, gather and straddle cells; native shape
    /// and the originals' aliases are checked after the hosted pairs are built.
    fn outputs<E: Evidence<D>>(
        &self,
        wire: &mut Wire<'_, D, E>,
        links: &Links<D::Value>,
        _: &RouterCyclesBatchOutputPoints<F128>,
    ) -> Read<CycleOutputs<D::Value>> {
        let batch = &self.batch;
        let port_links = self.shape.links;
        let link_shape = (port_links, self.shape.presence, self.shape.exit);
        let (mut sent, mut native) = (Vec::new(), Vec::new());
        for width in self.shape.native_reads().into_iter().filter(|&w| w != 0) {
            sent.extend_from_slice(wire.read(width)?);
            native.append(&mut wire.decode(width)?);
        }
        let cells = &mut (native.iter(), &mut *wire);
        let ports = (links.ports.as_slice(), links.straddle.clone());
        let (mut values, counts) = read_links(cells, link_shape, ports)?;
        let gather = &self.gather;
        let [weights, reads] = gather
            .integer
            .map_or([0; 2], |(m, _, plan)| [m.gathers().len(), plan.len()]);
        let (weights, reads) = (wire.take(weights)?, wire.take(reads)?);
        let mut reflected = None;
        let mut products = Vec::with_capacity(gather.products.len());
        for (product, _, plan) in &gather.products {
            let weights = wire.take(product.gathers().len())?;
            let reads = wire.take(plan.len())?;
            if product.family() == FamilyKind::GfMultiply {
                reflected = Some(wire.take_array::<3>()?);
            }
            products.push((weights, reads, plan.clone()));
        }
        let bigint = (gather.bigint)
            .map(|(.., fields)| wire.take(fields))
            .transpose()?;
        let (_, traces, scalar_plan) = &gather.scalar;
        let scalar_fields = wire.take(traces.len() + scalar_plan.len())?;
        values.straddle = read_straddle(wire, links.straddle.clone(), counts)?;
        let domain = wire.domain();
        let r_bit = self.r_bit;
        let hosted = port_links.pairs(domain, &self.ports, &values.ports, &values, r_bit)?;
        let mut outputs = CycleOutputs {
            claims: output_claims(batch, &sent)?,
            openings: openings(batch, &native)?,
            values,
            hosted,
            bigint,
            weights,
            reads,
            products,
            scalar_fields,
            reflected,
        };
        let joined = gather.pairs(domain, self.families, &outputs)?;
        if self.shape.has_gather() {
            outputs.hosted.push(joined);
        }
        match (&outputs.values.straddle, &self.straddle) {
            (Some(cells), Some(draws)) => outputs.hosted.extend(cells.pairs(domain, draws)?),
            (Some(_), None) => return Err(ProofDecodeError::ProofShape.into()),
            (None, _) => {}
        }
        batch.validate_output_claims(&outputs.claims)?;
        if let Some(originals) = self.originals {
            batch.validate_aliases(originals)?;
        }
        Ok(outputs)
    }

    fn native_terminal(
        &self,
        outputs: &CycleOutputs<D::Value>,
        points: &RouterCyclesBatchOutputPoints<F128>,
        domain: &mut D,
    ) -> Read<Vec<Sum<D::Value>>> {
        record!(openings(&outputs.claims, points));
        let inputs = (&self.points, &self.challenges);
        let openings = (outputs.openings.as_slice(), points);
        let terms = native_terms(&self.batch, inputs, openings, domain)?;
        for term in &terms {
            domain.record_scalar("claim.output", &term.affine);
        }
        Ok(terms)
    }
}

/// Verifies `router.cycles` over the engine without the joined gather, for a
/// structured caller hosting the port and straddle links of `shape`. The
/// structured `values` must match the presence and port links of `shape`
/// before `draw`; `originals` must have the batch's shape after it, and their
/// aliases are checked after the rounds.
#[cfg(any(test, feature = "test-utils"))]
pub fn verify_cycles<D: StageDomain<Value = F128>, E: Evidence<D>>(
    (inputs, shape, (originals, values)): (
        Inputs,
        CyclesShape<'_>,
        (&RouterCyclesBatchOutputClaims<F128>, &RouterCycleValues),
    ),
    draw: impl FnOnce(
        &mut E::Transcript,
    ) -> Read<(
        RouterCyclesBatchChallenges<F128>,
        PortLinkDraws,
        Option<StraddleDraws>,
    )>,
    (families, r_bit): (&FamilyDescriptor, &[F128]),
    evidence: &mut E,
    domain: &mut D,
) -> Read<(
    RouterCyclesBatchOutputPoints<F128>,
    RouterCycleValues<D::Value>,
)> {
    if !values.matches_presence(shape.presence) {
        return Err(ProofDecodeError::ProofShape.into());
    }
    if !(values.ports).matches(shape.links, shape.links.inc_owner(shape.presence)) {
        let reason = "port link values do not match the key's links";
        return Err(crate::claims::router_cycle::ports::shape(reason).into());
    }
    let (challenges, ports, straddle) = draw(evidence.transcript())?;
    inputs.batch.validate_output_claims(originals)?;
    let gather = Gather {
        claim: None,
        integer: None,
        products: Vec::new(),
        bigint: None,
        scalar: (None, Vec::new(), ReadPlan::straddle(0)),
    };
    let cycles = Cycles {
        folds: folds(&inputs.claims),
        batch: inputs.batch,
        points: inputs.points,
        challenges,
        ports,
        straddle,
        shape,
        originals: Some(originals),
        degrees: vec![CYCLE_DEGREE; families.log_T()],
        r_bit,
        families,
        gather,
    };
    let checked = engine::verify(Instance::new(&cycles)?, evidence, domain)?;
    Ok((checked.points, checked.outputs.values))
}

/// The five router folds that `claims` consume.
#[cfg(any(test, feature = "test-utils"))]
fn folds(claims: &RouterCyclesBatchInputClaims<F128>) -> RouterShortOutputClaims<F128> {
    RouterShortOutputClaims {
        variant: claims.variant.fold,
        shift: claims.shift.fold,
        memory: claims.memory.fold,
        compare: claims.compare.fold,
        branch: claims.branch.fold,
    }
}

impl<T: SessionTranscript, St, V: Clone + 'static> RouterSession<'_, '_, T, St, V> {
    #[expect(clippy::type_complexity, reason = "the batch's checked parts")]
    fn cycle_batch<S: BitsCommitmentScheme, D: StageDomain<Value = V>>(
        &mut self,
        checked: &CheckedInputs<'_, S>,
        pending: &PrefixContinuation<V>,
        plan: Option<&ReadPlan>,
        domain: &mut D,
    ) -> Read<(
        CycleOutputs<D::Value>,
        RouterCyclesBatchOutputPoints<F128>,
        PortLinkDraws,
        Option<StraddleDraws>,
    )> {
        pending.check_gathers(
            self.coverage.is_some() || plan.is_some(),
            self.bigint.is_some(),
        )?;
        let (batch, points) =
            verify::batch(checked, &self.outer, &self.slots).map_err(|error| {
                VerifierError::StageClaimSumcheckFailed {
                    stage: STAGE.to_owned(),
                    reason: error.to_string(),
                }
            })?;
        let families = checked.families();
        let r_bit = self.slots.x.get(..6).ok_or(ProofDecodeError::ProofShape)?;
        let channel = &mut self.channel;
        let (challenges, ports, straddle) =
            self.phases
                .with(&mut channel.stream, &mut channel.transcript, |t, v| {
                    verify::draw_links(checked, &batch, t, v)
                })?;
        if self.products.len() != pending.products.len() {
            return Err(ProofDecodeError::ProofShape.into());
        }
        let products = (self.products.iter().zip(&pending.products))
            .map(|(product, pending)| {
                let sources = product.gathers().iter().map(|g| g.source);
                Ok((product, pending, ReadPlan::new(sources, checked.layout())?))
            })
            .collect::<Read<_>>()?;
        let bigint = (self.bigint.as_ref().zip(pending.bigint.as_ref()))
            .map(|(b, p)| {
                Ok::<_, ProofDecodeError>((b, p, BigintCycleValues::field_count(families)?))
            })
            .transpose()?;
        let gather = Gather {
            claim: pending.claim(),
            integer: (self
                .coverage
                .as_ref()
                .zip(pending.integer.as_ref())
                .zip(plan))
            .map(|((m, p), plan)| (m, p, plan)),
            products,
            bigint,
            scalar: (
                pending.scalar.as_ref(),
                self.straddles.traces(),
                self.straddles.plan(),
            ),
        };
        let reads = gather.reads(GatherReads::scalar(&self.straddles));
        if reads.is_some() != gather.claim.is_some() {
            return Err(ProofDecodeError::ProofShape.into());
        }
        let configuration = checked.layout().configuration();
        let port_links = checked.port_links();
        let cycles = Cycles {
            shape: CyclesShape::new(&batch, families, port_links, configuration, reads)?,
            batch,
            points,
            folds: self.slots.claims.router_short.clone(),
            challenges,
            ports,
            straddle,
            originals: None,
            degrees: vec![CYCLE_DEGREE; checked.log_T()],
            r_bit,
            families,
            gather,
        };
        let Checked {
            outputs,
            points,
            endpoints,
            ..
        } = engine::verify(Instance::new(&cycles)?, channel, domain)?;
        let gather = cycles
            .shape
            .members()
            .position(|m| m == CycleMember::Gather);
        if gather.is_some_and(|index| {
            (endpoints.get(index)).is_none_or(|e| e.point != points.branch.branch)
        }) {
            return Err(ProofDecodeError::ProofShape.into());
        }
        Ok((outputs, points, cycles.ports, cycles.straddle))
    }

    pub fn read_cycles<S: BitsCommitmentScheme, D: StageDomain<Value = V>>(
        &mut self,
        checked: &CheckedInputs<'_, S>,
        domain: &mut D,
    ) -> Read<CycleSession<V>> {
        let pending = match &self.prefix {
            Some(prefix) => prefix.traced(domain)?,
            None => PrefixContinuation::none(domain.constant(F128::default())),
        };
        let plan = self
            .coverage
            .as_ref()
            .map(|_| checked.prepared_integer().map(|i| i.read_plan()))
            .transpose()?;
        let (outputs, points, ports, straddle) = self
            .cycle_batch(checked, &pending, plan, domain)
            .map_err(|error| in_batch(error, STAGE))?;
        let CycleOutputs {
            openings,
            values,
            bigint: bigint_fields,
            weights,
            reads,
            products: product_reads,
            scalar_fields,
            reflected,
            ..
        } = outputs;
        let output = Output {
            claims: claims(&openings)?,
            points,
            straddle: straddle.zip(values.straddle.clone()),
            ports,
            port_inc_link: values.ports.inc_link.clone(),
            reflected,
        };
        let families = checked.families();
        let bigint_values = bigint_fields
            .map(|fields| BigintCycleValues::from_fields(&fields, families))
            .transpose()?;
        let r_bit = self.slots.x.get(..6).ok_or(ProofDecodeError::ProofShape)?;
        let r_3 = output.r_3();
        let channel = &mut self.channel;
        let bound = (self.straddles).bind(domain, &scalar_fields, &mut channel.transcript)?;
        let mut columns = None;
        let mut bigint = Vec::new();
        let classes = families.bigint_placement().zip(bigint_values.as_ref());
        if let Some(((placement, cycle), registered)) = classes.zip(self.bigint.as_ref()) {
            bigint = self
                .phases
                .with(&mut channel.stream, &mut channel.transcript, |t, v| {
                    registered.prepare(&*domain, placement, cycle, r_bit, r_3, (t, v))
                })?;
            let inc = cycle.inc.clone();
            let claim = increment_claim(&*domain, inc, families, r_bit, &mut channel.transcript)?;
            columns = merge_columns(domain, columns, claim);
        }
        let mut residual = None;
        let mut products = Vec::with_capacity(product_reads.len());
        for (index, (weights, reads, plan)) in product_reads.into_iter().enumerate() {
            let [wire] = channel.stream.values()?;
            domain.receive(&binary_coverage_event(index));
            let count = domain.private(wire)?;
            let previous = residual.as_ref().unwrap_or(&values);
            let transcript = &mut channel.transcript;
            residual = Some(RegisteredProduct::residual(
                domain,
                previous,
                (&count, &[wire]),
                transcript,
            )?);
            let claim = plan.column_claim(domain, &reads, r_bit, transcript)?;
            columns = merge_columns(domain, columns, claim);
            products.push((weights, count));
        }
        let remaining = residual.map_or(Cow::Borrowed(&values), Cow::Owned);
        let integer = if let Some((m, plan)) = self.coverage.as_ref().zip(plan) {
            let coverage = m.read_coverage(channel, (&remaining, classes), domain)?;
            let reductions =
                self.phases
                    .with(&mut channel.stream, &mut channel.transcript, |t, v| {
                        m.prepare(&*domain, &weights, coverage, r_bit, r_3, (t, v))
                    })?;
            let claim = plan.column_claim(domain, &reads, r_bit, &mut channel.transcript)?;
            columns = merge_columns(domain, columns, claim);
            reductions
        } else {
            let count_m = domain.constant(F128::default());
            let wrap = |error| in_batch(error, STAGE);
            check_port_advice_coverage(domain, (&remaining, count_m), classes, wrap)?;
            Vec::new()
        };
        Ok(CycleSession {
            output,
            values,
            integer,
            products,
            bigint,
            bigint_values,
            columns,
            pending,
            bound,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::key::FamilyEntry;
    use crate::proof::RouterFoldValues;
    use crate::stages::router::cycles::{ports::PortLinks, RouterCyclesBatchSumchecks};
    use crate::transcript::recorded_fixture;
    use binary_jolt_arith::{Addon, Configuration, Layout};
    use binary_jolt_transcript::ScriptedLaneInspection;
    use jolt_transcript::ClearDomain;

    mod preflight;

    // keep: (e) A hash-only prefix must not silently remove a required cycle gather.
    #[test]
    fn missing_cycle_gather_claim_fails_closed() {
        let shape = SlotsShape {
            hash: 2,
            ..SlotsShape::default()
        };
        let prefix = PrefixResult {
            alpha: F128::from_raw(3),
            exit: F128::default(),
            port_exit: PortExit::default(),
            residual: F128::default(),
        };
        let pending =
            PrefixContinuation::new(&shape, vec![F128::default(); 6], prefix, F128::default());
        for (integer, bigint) in [(true, false), (false, true), (true, true)] {
            assert!(matches!(
                pending.check_gathers(integer, bigint),
                Err(ProofDecodeError::ProofShape)
            ));
        }
        assert!(pending.check_gathers(false, false).is_ok());
    }

    /// A cycle batch over `configuration` at `log_T = 6`, its families with
    /// each straddle family at exponent 3, and its upstream inputs.
    #[expect(clippy::unwrap_used, reason = "fixed eight-word layout")]
    fn cycle_inputs(configuration: Configuration) -> (FamilyDescriptor, Inputs) {
        let layout = Layout::new_with_configuration(8, 8, 0, configuration).unwrap();
        let entries = FamilyEntry::of(configuration);
        let exponents: Vec<u8> = FamilyEntry::exponent_entries(&entries)
            .map(|entry| match FamilyKind::from_code(entry.kind) {
                Some(FamilyKind::StraddleLoad | FamilyKind::StraddleStore) => 3,
                _ => 0,
            })
            .collect();
        let families = FamilyDescriptor::new(&layout, 6, &entries, &exponents).unwrap();
        let (r_1, x) = (vec![F128::from_raw(5); 6], vec![F128::from_raw(7); 17]);
        let batch = RouterCyclesBatchSumchecks::with_families(&layout, r_1, x, &families);
        let batch = batch.unwrap();
        let fold = F128::from_raw(9);
        let claims = verify::input_values(&RouterFoldValues {
            variant: fold,
            shift: fold,
            memory: fold,
            compare: fold,
            branch: fold,
        });
        let points = batch.input_points().unwrap();
        let inputs = Inputs {
            batch,
            claims,
            points,
        };
        (families, inputs)
    }

    // keep: (e) a cut inside the store input binds neither straddle input
    #[test]
    #[expect(clippy::unwrap_used, reason = "fixed Zicclsm fixture")]
    fn cut_store_input_binds_no_straddle_input() {
        use crate::proof::stream::{Channel, Stream};

        let zicclsm = Configuration::RV64I.with(Addon::Zicclsm);
        let (families, inputs) = cycle_inputs(zicclsm);
        let links = PortLinks::default();
        let shape = CyclesShape::new(&inputs.batch, &families, &links, zicclsm, None).unwrap();
        assert_eq!(shape.parts().0.reads, [1, 1]);
        let mut transcript = recorded_fixture(b"straddle-cut");
        let challenges = inputs.batch.draw_challenges(&mut transcript).unwrap();
        let straddle = StraddleDraws::draw([Some(3); 2], &mut transcript).unwrap();
        let (before, events) = (transcript.state(), transcript.events().len());
        let cycles = Cycles {
            folds: folds(&inputs.claims),
            batch: inputs.batch,
            points: inputs.points,
            challenges,
            ports: PortLinkDraws::default(),
            straddle: Some(straddle),
            shape,
            originals: None,
            degrees: vec![CYCLE_DEGREE; 6],
            r_bit: &[],
            families: &families,
            gather: Gather {
                claim: None,
                integer: None,
                products: Vec::new(),
                bigint: None,
                scalar: (None, Vec::new(), ReadPlan::straddle(0)),
            },
        };
        let bytes = [&[1_u8; 16][..], &[2; 8]].concat();
        let stream = Stream::new(&bytes, 0);
        let mut channel = Channel { stream, transcript };
        let instance = Instance::new(&cycles).unwrap();
        let refused = engine::verify(instance, &mut channel, &mut ClearDomain).err();
        let truncated = ProofDecodeError::Truncated;
        assert!(
            matches!(&refused, Some(BinaryJoltVerifierError::Wire { at: 16, error }) if *error == truncated),
            "{refused:?}"
        );
        assert_eq!(channel.transcript.events().len(), events);
        assert_eq!(channel.transcript.state(), before);
    }
}
