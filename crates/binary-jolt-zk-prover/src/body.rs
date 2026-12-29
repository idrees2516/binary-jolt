//! The front of a kind-8 bare Single: its header and session, the private
//! trace commitment in its standalone frame, and the stages through the
//! hiding sink up to the residual, then the opening of the private trace.

#![expect(
    non_snake_case,
    reason = "protocol dimensions retain their mathematical names"
)]

use crate::hiding::{take, Claims, Hiding, HidingError, RecordError};
use crate::pads::{integer_pads, pads, Masks, PadError};
use crate::residual::cells;
use crate::seed::{Seed, Session, StreamError, Streams, TreeLevel};
use binary_jolt_arith::family::capacity::RecordEntry;
use binary_jolt_arith::FamilyKind;
use binary_jolt_pcs::commit::{commit_private_lanes, commit_static_on, PrivateTree, ProverState};
use binary_jolt_pcs::open::{open_private, packed_rows, FreshLevel};
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::bitz::piop::IntegerMask;
use binary_jolt_prover::commitment::driver::{BitsCommitmentDriver, Commitment, StaticKey};
use binary_jolt_prover::commitment::PcsDispatchError;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::prover::backend::Output;
use binary_jolt_prover::prover::{
    crossing_records, prove_with_front, stall_column, CrossingRecords, HiddenAdvice,
    ProverPreprocessing, TraceCommit, TraceOpeningRequest, WitnessAdmission,
};
use binary_jolt_verifier::admission::descriptor::{DomainError, RegistrationDescriptor};
use binary_jolt_verifier::advice::AdvicePolicy;
use binary_jolt_verifier::bitz::piop::IntegerPads;
use binary_jolt_verifier::commitment::{StaticGeometry, StaticWire};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::transcript::{
    BinaryJoltTranscript, PreparedTranscript, SessionTranscript,
};
use binary_jolt_verifier::whir::error::WhirError;
use binary_jolt_verifier::whir::lanes::{single_shape_bits, LaneRows, PrivateJoin};
use binary_jolt_verifier::whir::params::Schedule;
use binary_jolt_verifier::whir::verify::PrivateTrace;
use binary_jolt_verifier::whir::WhirBits;
use binary_jolt_zk_common::rows::ObligationId;
use binary_jolt_zk_common::{ClearSends, Object, Profile, Role, Sends, CATALOGUE, F128};
use binary_jolt_zk_verifier::opening::{shape_cells, submit, Coordinates, OpeningError};
use binary_jolt_zk_verifier::rows::{Plan, Recorded};
use binary_jolt_zk_verifier::{
    advice_session, execution_digest, session, write_header, Context, EntryError, Front,
    ResidualError, StaticSlot, ZkBits, COMMITMENT_MARKER,
};
use std::sync::Arc;

/// The prover side of [`ZkBits`]. A private trace commits only through
/// [`prove`], which draws its lanes from the seed.
pub struct ZkDriver;

/// Why the front of a kind-8 proof failed.
#[derive(Debug, thiserror::Error)]
pub enum BodyError {
    #[error(transparent)]
    Prover(#[from] BinaryJoltProverError),
    #[error(transparent)]
    Verifier(#[from] BinaryJoltVerifierError),
    #[error(transparent)]
    Entry(#[from] EntryError),
    #[error(transparent)]
    Residual(#[from] ResidualError),
    #[error(transparent)]
    Pad(#[from] PadError),
    #[error(transparent)]
    Stream(#[from] StreamError),
    #[error(transparent)]
    Hiding(#[from] HidingError),
    #[error(transparent)]
    Whir(#[from] WhirError),
    #[error(transparent)]
    Opening(#[from] OpeningError),
    /// The private cells or trace rows overrun the row's trace schedule.
    #[error("the private layout overruns the trace schedule")]
    Layout,
    /// An Xgf128 or Zbc class holds fewer live records than its capacity;
    /// its family stages read capacity tiles, and no neutral record fills the
    /// rest yet.
    #[error("class {class} holds {live} live records under capacity {capacity}")]
    DeadRecords { class: u8, live: u32, capacity: u32 },
    /// The public fields that level 0 carries outnumber the schedule's carry.
    #[error("level 0 carries {needed} fields, and the trace schedule carries {scheduled}")]
    Carry { needed: usize, scheduled: usize },
}

impl BitsCommitmentDriver for ZkDriver {
    type Scheme = ZkBits;
    type ProverSetup = ();
    type TraceParameters = u8;
    type StaticProverState = <WhirBits as BitsCommitmentDriver>::StaticProverState;
    type TraceState = TraceState;

    fn verifier_setup(setup: &()) -> &() {
        setup
    }

    fn registered_parameters(id: u8) -> Option<u8> {
        let mut sets = CATALOGUE.iter();
        sets.any(|set| set.id == id && set.profile == Profile::Single)
            .then_some(id)
    }

    fn transcript_parameter_set(id: &u8) -> u8 {
        *id
    }

    /// Commits the static table at the private trace's width.
    fn commit_static<T: PreparedTranscript>(
        (): &(),
        suite: HashSuite,
        geometry: StaticGeometry,
        rows: &Arc<Vec<[u64; 4]>>,
        transcript: &mut T,
    ) -> Result<(StaticKey<Self>, Self::StaticProverState), WhirError> {
        let schedule = Schedule::private_static(geometry)?;
        transcript.append(&u64::from(StaticSlot::SET));
        let (key, state) = commit_static_on(suite, (geometry, schedule), rows, transcript)?;
        let slot = StaticSlot {
            convention: None,
            root: key.root,
        };
        Ok((slot, state))
    }

    /// Refuses: the trace commits privately in [`prove`].
    fn commit_trace<T: PreparedTranscript>(
        _: TraceCommit<'_, Self>,
        _: &Arc<[[u64; 4]]>,
        _: &mut T,
    ) -> Result<(Commitment<Self>, TraceState), PcsDispatchError> {
        Err(PcsDispatchError::UnsupportedScheme)
    }

    fn open_trace<T: PreparedTranscript>(
        (): &(),
        state: TraceState,
        request: TraceOpeningRequest<'_, '_, Self>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), PcsDispatchError> {
        let opened = state.open(request, transcript, wire);
        opened.map_err(|error| PcsDispatchError::Scheme(Box::new(error)))
    }
}

type MainRows = Arc<[[u64; 4]]>;

/// A committed private source of the joint opening: its state and main rows.
type Source = (ProverState, MainRows);

/// A committed private trace and what its opening needs: level 0's main rows
/// and carried fields, a committed program's join with the static table, the
/// later levels of the trace or the join's tail, an advised genesis's advice
/// source, the schedule and coordinates of the private fields, the plan's obligations and
/// the residual's claims, which the hiding sink sets. Only tests set `pack`,
/// which changes the packing messages; it is the identity otherwise.
pub struct TraceState {
    state: ProverState,
    values: (MainRows, Vec<F128>),
    join: Option<PrivateJoin>,
    later: Vec<FreshLevel>,
    advice: Option<Source>,
    at: (Schedule, Coordinates),
    claims: (Vec<ObligationId>, Claims),
    #[cfg(feature = "test-utils")]
    pack: fn(&mut [F128]),
}

impl TraceState {
    /// Runs the finalizer and the packing reduction on the recorded
    /// obligations, opens the trace from the packing claim, and sends the
    /// opening section (`specs/zk-whir.md`, "Opening event order"). A
    /// committed program's request gives the static table that the trace
    /// joins.
    fn open<T: PreparedTranscript>(
        self,
        request: TraceOpeningRequest<'_, '_, ZkDriver>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), BodyError> {
        let statics = match request {
            TraceOpeningRequest::Public(_) => None,
            TraceOpeningRequest::Committed {
                static_state,
                statics,
                ..
            } => Some((static_state, statics.geometry)),
        };
        let (obligations, claims) = self.claims;
        let (schedule, at) = self.at;
        let (main, carried) = self.values;
        let mut values = packed_rows(&main);
        values.extend(carried);
        let at = match statics {
            Some((state, geometry)) => {
                values.resize(at.prefix(), F128::from_raw(0));
                values.extend(packed_rows(state.rows()));
                at.with_statics(1 << geometry.packed_variables())
            }
            None => at,
        };
        let mut sources = vec![self.state];
        if let Some((state, main)) = self.advice {
            values.extend(packed_rows(&main));
            sources.push(state);
        }
        let mut bytes = Vec::new();
        let joint = submit(
            take(&claims)?,
            &obligations,
            at,
            transcript,
            grind(&mut bytes),
        )?;
        #[cfg_attr(
            not(feature = "test-utils"),
            expect(unused_mut, reason = "only tests change u")
        )]
        let mut u = joint.messages(&values);
        #[cfg(feature = "test-utils")]
        (self.pack)(&mut u);
        bytes.extend(u.iter().flat_map(|f| f.to_raw().to_le_bytes()));
        let packing = joint.pack(u, transcript, grind(&mut bytes))?;
        let a = at.response(&values, packing.delta());
        bytes.extend(a.to_raw().to_le_bytes());
        let packed = packing.bind(a, transcript);
        let claim = |eta| Ok(packed.claim(eta).1);
        let mut later = self.later.into_iter();
        if let Some(join) = &self.join {
            let entrance = later.next().ok_or(BodyError::Layout)?;
            let join_in = Some((join, entrance, statics.map(|(state, _)| state)));
            let opened = open_private(sources, join_in, later.collect(), claim, transcript)?;
            let (entrance, proof) = opened;
            entrance
                .ok_or(BodyError::Layout)?
                .write_ordered(&mut bytes, join, &proof)?;
        } else {
            let (_, proof) = open_private(sources, None, later.collect(), claim, transcript)?;
            proof.write_ordered(&mut bytes, &schedule)?;
        }
        wire.send("opening", &bytes);
        Ok(())
    }
}

/// Grinds a positive finalizer site on its transcript and appends the nonce
/// to `bytes`.
fn grind<T: PreparedTranscript>(
    bytes: &mut Vec<u8>,
) -> impl FnMut(&T, GrindBits) -> Result<Option<u64>, BodyError> + '_ {
    |transcript, bits| {
        let pow = transcript.prepare_pow();
        let nonce = pow.and_then(|pow| pow.search(bits.get().into()));
        let nonce = nonce.map_err(BinaryJoltVerifierError::from)?;
        bytes.extend(nonce.into_iter().flat_map(u64::to_le_bytes));
        Ok(nonce)
    }
}

/// The kind-8 proof of `witness` under the row that `preprocessing` admitted,
/// with every private value drawn from `seed`.
pub fn prove(
    preprocessing: &ProverPreprocessing<ZkDriver>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend,
    seed: Seed,
) -> Result<Vec<u8>, BodyError> {
    let identity: (_, fn(&mut [F128])) = (ClearSends, |_| {});
    prove_changed(
        preprocessing,
        statement,
        witness,
        backend,
        (seed, None),
        identity,
    )
}

/// [`prove`] on an advised row, with the genesis's private `advice` bytes.
pub fn prove_advised(
    preprocessing: &ProverPreprocessing<ZkDriver>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend,
    (seed, advice): (Seed, &[u8]),
) -> Result<Vec<u8>, BodyError> {
    let identity: (_, fn(&mut [F128])) = (ClearSends, |_| {});
    let secret = (seed, Some(advice));
    prove_changed(preprocessing, statement, witness, backend, secret, identity)
}

/// [`prove`], or [`prove_advised`] with `advice`, under `changes`: the sink
/// changes each padded send, and under `test-utils` the function changes the
/// packing messages, before the proof writes and binds them. Rejection tests
/// send a wrong field this way and finish the proof honestly, with every later
/// grind and opening on the changed transcript.
pub fn prove_changed<S: Sends<F128>>(
    preprocessing: &ProverPreprocessing<ZkDriver>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend,
    secret: (Seed, Option<&[u8]>),
    changes: (S, fn(&mut [F128])),
) -> Result<Vec<u8>, BodyError> {
    let (seed, advice) = secret;
    let verifier = preprocessing.verifier();
    let row = verifier.admission().selected_row();
    let digest = row.digest();
    let policy = advice.map_or(AdvicePolicy::Forbid, |_| AdvicePolicy::Require);
    let context = Context::new(
        verifier,
        &digest,
        statement,
        policy,
        advice.map_or(0, |_| 1),
    );
    let context = context.map_err(EntryError::from)?;
    let layout = &statement.device.memory_layout;
    let hidden = advice.map(|bytes| HiddenAdvice::new(layout, bytes));
    let hidden = hidden.transpose().map_err(BinaryJoltVerifierError::from)?;
    let (checked, admission) = match &hidden {
        Some(hidden) => {
            WitnessAdmission::new_hidden(preprocessing, statement, witness, hidden.clone())?
        }
        None => WitnessAdmission::new(preprocessing, statement, witness)?,
    };
    let log_K_ram = checked.log_K_ram();
    let ram = u8::try_from(log_K_ram);
    let shape = (
        checked.trace_exponent(),
        ram.map_err(|_| BodyError::Layout)?,
    );
    let records = checked.records().map_err(BinaryJoltVerifierError::from)?;
    let binary = |e: &&RecordEntry| {
        matches!(
            e.ty().family(),
            FamilyKind::GfMultiply | FamilyKind::CarrylessMultiply
        )
    };
    if let Some(e) = records
        .iter()
        .filter(binary)
        .find(|e| e.count() != Some(e.capacity()))
    {
        let (class, live, capacity) = (e.ty().id(), e.count().unwrap_or(0), e.capacity());
        return Err(BodyError::DeadRecords {
            class,
            live,
            capacity,
        });
    }
    let reservations = records.reservations();
    let front = Front::new(verifier, statement, shape, reservations.clone())?;
    let plan = front.plan()?;
    let streams = Streams::new(seed, digest);
    let mut stream = streams.session(Role::Single, 0)?;
    let nonce = stream.proof_nonce();
    let schedule = front.advice_schedule();
    let committed = hidden
        .as_ref()
        .zip(schedule)
        .map(|(hidden, schedule)| commit_advice(row, schedule, (&context, &streams), hidden));
    let committed = committed.transpose()?;
    let header = |e| {
        let advised = committed.as_ref().zip(hidden.as_ref());
        let advised =
            advised.map(|((nonce, frame, _), hidden)| (e, hidden.capacity(), nonce, &frame[..]));
        write_header(row, shape, &reservations, &nonce, advised)
    };
    let header = if committed.is_some() {
        header(&execution_digest(&header(&[0; 32]), &context)?)
    } else {
        header(&[0; 32])
    };
    let transcript = BinaryJoltTranscript::from_session(&session(&header, &context)?.1);
    let n_bc = verifier.program().metadata().geometry.log_K_bytecode();
    let code = (witness.layout(), witness.bytecode().as_ref());
    let classes = crossing_records(&checked, code, witness.bits())?;
    let layout = (shape.0.get().into(), n_bc, front.integer_bits());
    let Secrets {
        pads,
        cells,
        tree,
        carry,
        integer,
    } = secrets(
        layout,
        (
            &stall_column(&checked, witness.layout(), witness.bits())?,
            &classes,
            hidden.as_ref().map(|h| (h.capacity(), h.length())),
        ),
        (&plan, front.integer_pads()),
        &mut stream,
    )?;
    let masks = integer.zip(front.arithmetic());
    let masks = masks.map(|(pads, arithmetic)| Masks(pads, arithmetic.clone()));
    let advice = committed.map(|(_, _, source)| source);
    let join = front.join().cloned();
    let opened = join.as_ref().map_or(front.schedule(), PrivateJoin::tail);
    let later = later(opened, join.is_some(), &tree, &mut stream, &nonce)?;
    let record =
        |bytes: &[u8]| -> Result<Recorded, RecordError> { Ok(front.rows(&plan, bytes, &context)?) };
    let mut hiding = Hiding::with(record, &plan, (&pads, &cells), changes.0);
    let at = front.coordinates(pads.len() + cells.len())?;
    let claims = hiding.claims();
    let obligations = plan.obligations().to_vec();
    let commit = |rows: &[[u64; 4]], transcript: &mut BinaryJoltTranscript| {
        let schedule = front.schedule().clone();
        let committed = commit_trace(
            row,
            schedule.clone(),
            rows,
            &carry,
            (&tree, &nonce),
            transcript,
        );
        let (frame, state, main) =
            committed.map_err(|e| BinaryJoltProverError::Scheme(Box::new(e)))?;
        let state = TraceState {
            state,
            values: (main, carry),
            join,
            later,
            advice,
            at: (schedule, at),
            claims: (obligations, claims),
            #[cfg(feature = "test-utils")]
            pack: changes.1,
        };
        Ok((frame, state))
    };
    let front = (header, classes, transcript);
    let admitted = (statement, &admission);
    let proof = prove_with_front(
        preprocessing,
        admitted,
        witness,
        backend,
        (&mut hiding, masks.as_ref().map(|m| m as &dyn IntegerMask)),
        front,
        commit,
    )?;
    let _unopened = hiding.finish()?;
    Ok(proof)
}

/// The secrets of a front that its session draws for `plan`.
struct Secrets<'s> {
    pads: Vec<F128>,
    cells: Vec<F128>,
    tree: TreeLevel<'s>,
    /// The fields that level 0 carries: the shape cells, the pads, the cells
    /// and the bridge.
    carry: Vec<F128>,
    integer: Option<Vec<Vec<u8>>>,
}

/// The [`Secrets`] of a front at `log_T` with bytecode exponent `n_bc` and
/// `integer` pad bits from its session `stream`. The shape stream holds the
/// `stall` column after the endpoint bits `f, h`, which stay zero because no
/// check opens them, then the Classes range of the crossing records, and on an
/// advised genesis of `A` bytes with `length` of them the prefix column
/// `z_x = [x < length]`. The bits of the integer pads of `shape` follow, bit
/// `j` of pad `i` at `i (b+136) + j`.
fn secrets<'s>(
    (log_T, n_bc, integer): (u32, usize, u64),
    (stall, classes, prefix): (&[bool], &CrossingRecords, Option<(u64, u64)>),
    (plan, shape): (&Plan, Option<&IntegerPads>),
    stream: &mut Session<'s>,
) -> Result<Secrets<'s>, BodyError> {
    let pads = pads(plan, stream)?;
    let cells = cells(plan, stream)?;
    let masks = shape.map(|shape| integer_pads(shape, plan, stream));
    let masks = masks.transpose()?;
    let tree = stream.standalone(Object::Trace)?;
    let (A, length) = prefix.unwrap_or_default();
    let W = shape_cells(log_T, n_bc, A, integer).ok_or(BodyError::Layout)?;
    let z = single_shape_bits(log_T, n_bc).and_then(|z| usize::try_from(z).ok());
    let z = z.ok_or(BodyError::Layout)?;
    let mut carry = vec![F128::from_raw(0); W];
    let bits = stall.iter().chain(&classes.block).copied().enumerate();
    let on = bits.filter(|&(_, on)| on).map(|(i, _)| 64 + n_bc + i);
    let masked = shape.zip(masks.as_deref()).map(|(s, p)| s.set_bits(p));
    let at = |[bit, _]: [usize; 2]| z + A as usize + bit;
    let integer = masked.into_iter().flatten().map(at);
    for bit in on.chain((0..length as usize).map(|x| z + x)).chain(integer) {
        *carry.get_mut(bit / 128).ok_or(BodyError::Layout)? += F128::from_raw(1 << (bit % 128));
    }
    carry.extend([&pads[..], &cells, &tree.bridge()?].concat());
    Ok(Secrets {
        pads,
        cells,
        tree,
        carry,
        integer: masks,
    })
}

/// Commits `advice` privately on its advice `schedule` in the advice session of
/// `streams` under `context`, with a fresh advice nonce. Returns the nonce, the
/// frame and the source.
fn commit_advice(
    row: &RegistrationDescriptor,
    schedule: &Schedule,
    (context, streams): (&Context<'_>, &Streams),
    advice: &HiddenAdvice,
) -> Result<([u8; 16], Vec<u8>, Source), BodyError> {
    let mut stream = streams.session(Role::AdviceCommit, 0)?;
    let nonce = stream.proof_nonce();
    let tree = stream.standalone(Object::Advice)?;
    let session = advice_session(context, &nonce)?;
    let mut transcript = BinaryJoltTranscript::from_session(&session);
    let committed = commit_trace(
        row,
        schedule.clone(),
        advice.rows(),
        &[],
        (&tree, &nonce),
        &mut transcript,
    );
    let (frame, state, main) = committed?;
    Ok((nonce, frame, (state, main)))
}

/// Commits `rows` privately on `transcript` under the row's trace `schedule`:
/// the rows zero-extended to the main block, then `carry`, the
/// sample pads and each lane's opening masks and seeds from `tree`, all else
/// zero. Returns the frame `ff || byte(set) || root || answers`, the state
/// and the main rows.
fn commit_trace<T: PreparedTranscript>(
    row: &RegistrationDescriptor,
    schedule: Schedule,
    rows: &[[u64; 4]],
    carry: &[F128],
    (tree, nonce): (&TreeLevel<'_>, &[u8; 16]),
    transcript: &mut T,
) -> Result<(Vec<u8>, ProverState, MainRows), BodyError> {
    let set = u8::try_from(row.fields().parameter_set);
    let set = set.map_err(|_| EntryError::from(DomainError::Unknown("parameter set")))?;
    let geometry = PrivateTrace::geometry(&schedule);
    let invalid = WhirError::InvalidSchedule { level: 0 };
    let lanes = schedule.private_level(0)?.ok_or(invalid.clone())?;
    let level = schedule.levels().first().ok_or(invalid)?;
    let (l, K) = (1 << level.k, 1 << level.c);
    let LaneRows {
        m,
        p,
        b,
        coefficients: D,
        ..
    } = lanes.rows();
    let mut extras = vec![F128::from_raw(0); (D - K) * l];
    let (carried, rest) = extras
        .split_at_mut_checked(lanes.carry())
        .ok_or(BodyError::Layout)?;
    let carried = carried.get_mut(..carry.len()).ok_or(BodyError::Carry {
        needed: carry.len(),
        scheduled: lanes.carry(),
    })?;
    carried.copy_from_slice(carry);
    let samples = tree.sample_mask(0..2)?;
    rest.get_mut(..2)
        .ok_or(BodyError::Layout)?
        .copy_from_slice(&samples);
    for u in 0..l {
        let masks = tree.opening_mask(u as u64, 0..p as u64)?;
        let seeds = tree.lane_seed(u as u64, 0..(D - b) as u64)?;
        for (s, value) in (m..m + p).zip(masks).chain((b..D).zip(seeds)) {
            let t = s.checked_sub(K).map(|s| l * s + u);
            *t.and_then(|t| extras.get_mut(t)).ok_or(BodyError::Layout)? = value;
        }
    }
    let main_rows = 1 << geometry.log_rows;
    if rows.len() > main_rows {
        return Err(BodyError::Layout);
    }
    let mut main = rows.to_vec();
    main.resize(main_rows, [0; 4]);
    let last = schedule.levels().len() == 1;
    let base_mask = last.then(|| tree.base_mask(0..D as u64)).transpose()?;
    let tree = PrivateTree {
        tag: tree.tag(nonce),
        base_mask,
    };
    transcript.append(&u64::from(set));
    let (main, extras) = (Arc::<[_]>::from(main), Arc::from(extras));
    let schedule = (schedule, row.hash_suite());
    let commit = commit_private_lanes(geometry, schedule, &main, extras, tree, transcript);
    let (commitment, state) = commit?;
    let mut frame = vec![COMMITMENT_MARKER, set];
    commitment.write(&mut frame);
    Ok((frame, state, main))
}

/// The levels after level 0 of the trace `tree` on `schedule`, or every level
/// of a join's tail on `schedule` when `joined`, each a transition, or the
/// tail's level 0 a join, in the session `stream` with proof nonce `nonce`:
/// its tag, its sample pads, each lane's opening masks and seeds, and on the
/// last level the base mask.
fn later(
    schedule: &Schedule,
    joined: bool,
    tree: &TreeLevel<'_>,
    stream: &mut Session<'_>,
    nonce: &[u8; 16],
) -> Result<Vec<FreshLevel>, BodyError> {
    let count = schedule.levels().len();
    let mut previous = None;
    let mut levels = Vec::new();
    for i in usize::from(!joined)..count {
        let level = match &previous {
            Some(previous) => stream.transition(previous),
            None if joined => stream.join(tree),
            None => stream.transition(tree),
        };
        let invalid = WhirError::InvalidSchedule { level: i };
        let lanes = schedule.private_level(i)?.ok_or(invalid)?;
        let LaneRows {
            p,
            r,
            coefficients: D,
            ..
        } = lanes.rows();
        let (mut masks, mut seeds) = (Vec::new(), Vec::new());
        for u in 0..(lanes.values() / D) as u64 {
            masks.extend(level.opening_mask(u, 0..p as u64)?);
            seeds.extend(level.lane_seed(u, 0..r as u64)?);
        }
        let pads = level.sample_mask(0..2)?.try_into();
        let base_mask = (i + 1 == count).then(|| level.base_mask(0..D as u64));
        levels.push(FreshLevel {
            tree: PrivateTree {
                tag: level.tag(nonce),
                base_mask: base_mask.transpose()?,
            },
            pads: pads.map_err(|_| BodyError::Layout)?,
            masks,
            seeds,
        });
        previous = Some(level);
    }
    Ok(levels)
}
