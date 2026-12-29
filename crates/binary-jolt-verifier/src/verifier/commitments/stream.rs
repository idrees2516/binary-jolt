//! The trace, arithmetic fronts and two initial batches share one verifier cursor.

use super::{bind_trace, commitment_geometry, TraceCommitment};
use crate::{
    advice::CheckedAdvisedExecution,
    bitz::{
        auxiliary::reduce::AuxDraw,
        auxiliary::AuxPending,
        bigint::reads::advice_claims_with_plan,
        bridge::{
            bigint::RegisteredBigint,
            coverage::{RegisteredCoverage, RegisteredProduct},
            ports::OffsetGather,
            slots::{self, SlotsShape},
            straddle::{straddle_value_event, Straddles, ValuePoint},
        },
        front::{self, FrontError, IntegerFront},
        leaves::{NormalizedLeaves, SparseEndpoints},
        plan::BitzVersion,
        prepared::ArithmeticShape,
        sparse::SparsePrologue,
    },
    commitment::{BitsCommitmentScheme, BitsGeometry},
    domain::{StageDomain, TraceRead},
    error::{BinaryJoltVerifierError, ProofDecodeError},
    grinding::{GrindBits, StreamPhases},
    proof::{
        stream::{Channel, ProofChannel, Source, Stream},
        ExecutionStream, Header,
    },
    stages::{
        hosted::gf::{self, ProductEndpoint},
        link::keccak::framework::KeccakChain,
        link::keccak_port::link::LinkGeometry,
        reduce::cycles::family::TensorClaim,
        router::slots::Output as RouterOutput,
        spartan::lane::{verify::OutputClaims, Output as SpartanOutput},
    },
    statement::{records::Entries, CheckedInputs},
    transcript::SessionTranscript,
    verifier::{
        outer::{verify_outer_stream, OuterShape},
        reduce::in_batch,
        PrefixContinuation,
    },
    whir::WhirVerifierState,
};
use binary_jolt_arith::family::capacity::Reservations;
use jolt_field::F128;
use jolt_transcript::{ClearDomain, FieldTranscript};

type Read<T> = Result<T, BinaryJoltVerifierError>;

/// Intermediate obligations of the running verifier. The cycle and opening
/// stages still have to discharge them before a receipt can be issued.
pub struct RouterSession<'a, 'wire, T, St, V = F128> {
    pub channel: ProofChannel<'wire, T>,
    pub phases: StreamPhases,
    pub trace: St,
    pub log_rows: usize,
    pub genesis: Option<WhirVerifierState>,
    pub auxiliary: Option<AuxPending<V>>,
    pub arithmetic_claims: Option<Vec<TensorClaim<V>>>,
    pub bigint_claims: Option<Vec<TensorClaim<V>>>,
    pub bigint: Option<RegisteredBigint<V>>,
    pub coverage: Option<RegisteredCoverage<V>>,
    pub products: Vec<RegisteredProduct<V>>,
    pub keccak: Option<KeccakChain<'a, V>>,
    pub hash: Option<[OffsetGather<V>; 2]>,
    pub straddles: Straddles<V>,
    pub outer: SpartanOutput<V>,
    pub slots: RouterOutput<V>,
    pub prefix: Option<PrefixContinuation<V>>,
}

pub fn read_router<'a, 'wire, S: BitsCommitmentScheme, T: SessionTranscript>(
    checked: &'a CheckedInputs<'_, S>,
    header: &Header<'wire>,
    common: Option<&CheckedAdvisedExecution>,
    geometry: &'a [LinkGeometry],
) -> Read<RouterSession<'a, 'wire, T, S::VerifierState>> {
    read_execution(
        checked,
        header.execution_stream(),
        common,
        geometry,
        &mut ClearDomain,
    )
}

/// `domain` reads the sent elements of the stages that take one.
pub(in crate::verifier) fn read_body<
    'a,
    'wire,
    S: BitsCommitmentScheme,
    T: SessionTranscript,
    D: StageDomain,
>(
    checked: &'a CheckedInputs<'_, S>,
    trace: TraceCommitment<T, S::VerifierState>,
    stream: Stream<'wire>,
    log_rows: usize,
    geometry: &'a [LinkGeometry],
    domain: &mut D,
) -> Read<RouterSession<'a, 'wire, T, S::VerifierState, D::Value>> {
    let TraceCommitment {
        transcript,
        state,
        advice_state,
    } = trace;
    let mut channel = Channel { stream, transcript };
    let mut phases = StreamPhases::new(checked.phase_plan()?);
    let families = checked.families();
    let tables = families.keccak_ports();
    let mut keccak = if tables.is_empty() {
        None
    } else {
        Some(KeccakChain::from_layout(tables, geometry)?)
    };
    let plan = checked.chains()?;
    let chains = keccak
        .as_mut()
        .filter(|_| plan.has_shared_ticks())
        .map(|chain| (plan, chain, &mut phases));
    let config = checked.layout().configuration();
    let (mut front, shape) = if config.xbigint() {
        let shape = checked.bigint_arithmetic();
        let front = shape
            .map(|shape| {
                front::verify_arithmetic_stream(
                    shape,
                    &BitzVersion::XBIGINT,
                    (&mut channel.stream, &mut *domain),
                    &mut channel.transcript,
                    chains,
                )
            })
            .transpose()?;
        (front, shape)
    } else if config.m() {
        let prepared = checked.prepared_integer()?;
        let front = front::verify_prepared_stream(
            families,
            prepared,
            (&mut channel.stream, &mut *domain),
            &mut channel.transcript,
            chains,
        )?;
        (Some(front), prepared.arithmetic())
    } else {
        (None, None)
    };
    let (bigint, bigint_claims) = if families.has_bigint_records() {
        let normalized = &front.as_ref().ok_or(FrontError::Shape)?.normalized;
        let placement = families.bigint_placement().ok_or(FrontError::Shape)?;
        let claims = advice_claims_with_plan(
            &mut *domain,
            checked.bigint_layout().ok_or(FrontError::Shape)?,
            normalized,
            placement,
            checked.bigint_advice.as_deref(),
        )
        .map_err(FrontError::from)?;
        let endpoints = &normalized.bigint_native;
        let registered = phases.with(&mut channel.stream, &mut channel.transcript, |t, v| {
            RegisteredBigint::register(&*domain, placement, endpoints, (t, v))
        })?;
        (Some(registered), Some(claims))
    } else {
        (None, None)
    };
    let hash = if let Some(chain) = &mut keccak {
        chain
            .verify_native_stream(
                &mut channel.transcript,
                &mut phases,
                &mut channel.stream,
                domain,
            )
            .map_err(|error| in_batch(error, "prepare_hosts"))?;
        Some(chain.register_ram(&*domain, &mut channel.transcript)?)
    } else {
        None
    };
    record!(stage("spartan.outer"));
    let (outer, auxiliary, product, sparse) = outer_stream(
        checked.log_T(),
        front.as_mut().zip(shape),
        checked.declared_capacities()?.as_ref(),
        &mut channel,
        &mut phases,
        domain,
    )
    .map_err(|error| {
        record!(sync(&channel.transcript));
        // The arithmetic prologue and auxiliary endpoint share the outer stream.
        if matches!(error, BinaryJoltVerifierError::Integer(_)) {
            error
        } else {
            in_batch(error, "spartan.outer")
        }
    })?;
    let leaves = front.map(|front| (front.normalized, sparse));
    let (coverage, arithmetic_claims) =
        register_integer(checked, leaves, &mut channel, &mut phases, domain)?;
    let mut gathers = Vec::new();
    if let Some(coverage) = &coverage {
        gathers.extend_from_slice(coverage.gathers());
    }
    let products = product
        .iter()
        .map(|endpoint| {
            phases.with(
                &mut channel.stream,
                &mut channel.transcript,
                |t, v| match checked.entries()? {
                    Entries::Clear(records) => {
                        RegisteredProduct::register(domain, records, endpoint, (t, v))
                    }
                    #[cfg(any(test, feature = "shape-replay"))]
                    Entries::Reserved(records) => {
                        RegisteredProduct::register(domain, records, endpoint, (t, v))
                    }
                },
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    for registered in &products {
        gathers.extend_from_slice(registered.gathers());
    }
    if let Some(registered) = &bigint {
        gathers.extend(registered.gathers().iter().map(OffsetGather::prefix_claim));
    }
    if let Some(hash) = &hash {
        gathers.extend(hash.iter().map(OffsetGather::prefix_claim));
    }
    let mut straddles = Straddles(Vec::new());
    for geometry in checked
        .port_families()
        .families()
        .iter()
        .filter(|g| g.family.lowering.straddle_family().is_some())
    {
        let point = phases.with(&mut channel.stream, &mut channel.transcript, |t, v| {
            ValuePoint::draw(geometry, checked, t, v)
        })?;
        let (_, id) = straddle_value_event(point.slot);
        domain.receive(&id);
        let sent = channel.stream.vector(id.width)?;
        let values = domain.coefficients(&sent)?;
        let registration = phases.with(&mut channel.stream, &mut channel.transcript, |t, v| {
            point.register(domain, geometry, &values, &sent, (t, v))
        })?;
        gathers.push(registration.trace.clone());
        gathers.push(registration.ram.prefix_claim());
        straddles.0.push(registration);
    }
    record!(stage("router.slots"));
    let shape = SlotsShape::new(checked)?;
    let zero = domain.constant(F128::default());
    let (slots, prefix) = slots::verify_stream(
        checked,
        &mut channel,
        &outer.claims.spartan_outer,
        &outer.points,
        &shape,
        &gathers,
        domain,
    )
    .map(|verified| slots::output(verified, zero))
    .map_err(|error| {
        record!(sync(&channel.transcript));
        in_batch(error, "router.slots")
    })?;
    Ok(RouterSession {
        channel,
        phases,
        trace: state,
        log_rows,
        genesis: advice_state,
        auxiliary,
        arithmetic_claims,
        bigint_claims,
        bigint,
        coverage,
        products,
        keccak,
        hash,
        straddles,
        outer,
        slots,
        prefix,
    })
}

/// Binds the clear trace commitment at the front of `body`, then reads the
/// stages after it ([`read_body`]).
pub(in crate::verifier) fn read_execution<
    'a,
    'wire,
    S: BitsCommitmentScheme,
    T: SessionTranscript,
    D: StageDomain,
>(
    checked: &'a CheckedInputs<'_, S>,
    body: ExecutionStream<'_, 'wire>,
    common: Option<&CheckedAdvisedExecution>,
    geometry: &'a [LinkGeometry],
    domain: &mut D,
) -> Read<RouterSession<'a, 'wire, T, S::VerifierState, D::Value>> {
    let log_rows = commitment_geometry(checked)?;
    let set = body.parameter_set;
    let mut stream = body.stream;
    let trace = bind_trace(checked, set, body.advice, common, log_rows, || {
        #[cfg(any(test, feature = "test-utils"))]
        crate::proof::header_probe::record_scheme_read();
        S::read_stream_commitment(
            &mut stream,
            BitsGeometry { log_rows },
            checked.trace_opening(),
            set,
        )
    })?;
    read_body(checked, trace, stream, log_rows, geometry, domain)
}

/// Registers the M coverage over `domain` from the front's endpoints, followed
/// by the sparse members'.
#[expect(clippy::type_complexity, reason = "the coverage and the advice claims")]
fn register_integer<S: BitsCommitmentScheme, T: SessionTranscript, D: StageDomain>(
    checked: &CheckedInputs<'_, S>,
    leaves: Option<(
        NormalizedLeaves<D::Value>,
        Option<SparseEndpoints<D::Value>>,
    )>,
    channel: &mut ProofChannel<'_, T>,
    phases: &mut StreamPhases,
    domain: &mut D,
) -> Read<(
    Option<RegisteredCoverage<D::Value>>,
    Option<Vec<TensorClaim<D::Value>>>,
)> {
    if !checked.layout().configuration().m() {
        return Ok((None, None));
    }
    let placement = checked
        .families()
        .integer_placement()
        .ok_or(FrontError::Shape)?;
    let leaves = leaves
        .map(|(mut leaves, sparse)| {
            if let Some(sparse) = sparse {
                leaves.append_sparse(sparse).map_err(FrontError::from)?;
            }
            Ok::<_, BinaryJoltVerifierError>(leaves)
        })
        .transpose()?;
    let claims = (leaves.as_ref())
        .map(|leaves| front::advice_claims(placement, leaves))
        .transpose()?;
    let endpoints = leaves
        .as_ref()
        .map_or(&[][..], |leaves| leaves.native.as_slice());
    let registered = phases.with(
        &mut channel.stream,
        &mut channel.transcript,
        |t, vectors| RegisteredCoverage::register(&*domain, placement, endpoints, (t, vectors)),
    )?;
    let sources = checked.prepared_integer()?.composition().sources();
    if !registered
        .gathers()
        .iter()
        .map(|gather| gather.source)
        .eq(sources.iter().copied())
    {
        return Err(ProofDecodeError::ProofShape.into());
    }
    // An enabled but empty M table has no cycle gather. The router still
    // checks the advice coverage equation with a zero M contribution.
    let coverage = checked
        .families()
        .has_integer_records()
        .then_some(registered);
    Ok((coverage, claims))
}

/// `spartan.outer` with its stage steps: the sparse prologue and the
/// auxiliary draw before the batch, the endpoint registrations after it.
#[expect(
    clippy::type_complexity,
    reason = "the stage output and its three steps"
)]
fn outer_stream<'a, S: Source<'a>, T: FieldTranscript<F128>, D: StageDomain>(
    log_T: usize,
    arithmetic: Option<(&mut IntegerFront<D::Value>, &ArithmeticShape)>,
    records: &Reservations,
    channel: &mut Channel<'a, S, T>,
    phases: &mut StreamPhases,
    domain: &mut D,
) -> Read<(
    SpartanOutput<D::Value>,
    Option<AuxPending<D::Value>>,
    Vec<ProductEndpoint<D::Value>>,
    Option<SparseEndpoints<D::Value>>,
)> {
    let pad_bits = arithmetic
        .as_ref()
        .and_then(|&(_, shape)| shape.plan.schedule.levels.pads());
    let (mut front, prologue) = if let Some((front, shape)) = arithmetic {
        let bits = shape.sparse.prologue_bits()?;
        let grind = (bits != 0).then(|| GrindBits::new(bits));
        let grind = grind.map(|grind| grind.ok_or(ProofDecodeError::GrindingDifficulty { bits }));
        let nonce = channel.stream.nonce(grind.transpose()?)?.map(u64::from);
        let decoder = std::mem::take(&mut front.decoder);
        let prologue = SparsePrologue::verify_in(
            &shape.layout,
            &shape.sparse,
            decoder.iter(),
            nonce,
            &mut channel.transcript,
            &*domain,
        );
        (Some(front), Some(prologue.map_err(FrontError::from)?))
    } else {
        (None, None)
    };
    let pads = front
        .as_deref_mut()
        .map(|front| std::mem::take(&mut front.normalized.pads));
    for pad in pads.unwrap_or_default() {
        let (_, shape) = pad_bits.ok_or(FrontError::Shape)?;
        let weights = shape
            .bit_weights(&pad.terms)
            .map_err(|_| FrontError::Shape)?;
        domain.oblige_trace(|_| (pad.value, TraceRead::Integer { weights }));
    }
    let claims;
    let auxiliary = match front.as_deref_mut() {
        Some(front) => match &front.auxiliary {
            Some(committed) => {
                claims = std::mem::take(&mut front.normalized.auxiliary);
                let draw = AuxDraw::new(committed.source(), &claims, &mut channel.transcript);
                Some(draw.map_err(FrontError::from)?)
            }
            None if front.normalized.auxiliary.is_empty() => None,
            None => return Err(FrontError::Shape.into()),
        },
        None => None,
    };
    let shape = OuterShape {
        sparse: prologue.as_ref().map_or(&[], SparsePrologue::members),
        auxiliary: auxiliary.as_ref(),
        records,
    };
    let checked = verify_outer_stream(log_T, shape, channel, phases, domain)?;
    // The engine checked one endpoint and one field span per member, in
    // shape order: sparse, auxiliary, then products.
    let mut hosted = checked.endpoints.iter().zip(&checked.outputs.hosted);
    let mut sparse = None;
    if let Some(prologue) = &prologue {
        let mut points = Vec::new();
        let mut values = Vec::new();
        for (member, (endpoint, fields)) in prologue.members().iter().zip(hosted.by_ref()) {
            points.push(endpoint.point.as_slice());
            values.push(member.endpoint_shape().from_values(fields)?);
        }
        let registered = prologue.register(points.into_iter(), &values, &*domain);
        sparse = Some(registered.map_err(FrontError::from)?);
    }
    let pending = match front.and_then(|front| front.auxiliary.take()) {
        Some(committed) => {
            let (endpoint, partials) = hosted.next().ok_or(FrontError::Shape)?;
            let partials = partials.clone().try_into();
            let partials = partials.map_err(|_| FrontError::Shape)?;
            let pending = committed.into_pending(&endpoint.point, partials);
            Some(pending.map_err(FrontError::from)?)
        }
        None => None,
    };
    let products = gf::rounds(records)
        .zip(hosted)
        .map(|((family, _), (endpoint, values))| {
            Ok(ProductEndpoint {
                family,
                point: endpoint.point.clone(),
                values: (values.clone().try_into()).map_err(|_| FrontError::Shape)?,
            })
        })
        .collect::<Read<Vec<_>>>()?;
    let outer = SpartanOutput {
        claims: OutputClaims {
            spartan_outer: checked.outputs.claims,
        },
        points: checked.points,
    };
    Ok((outer, pending, products, sparse))
}
