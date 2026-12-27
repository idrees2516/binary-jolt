//! The front of a kind-8 bare Single: its header and session, the private
//! trace commitment in its standalone frame, and the stages through the
//! hiding sink up to the residual, then the opening of the private trace.

#![expect(
    non_snake_case,
    reason = "protocol dimensions retain their mathematical names"
)]

use crate::hiding::{take, Claims, Hiding, HidingError, RecordError};
use crate::pads::{pads, PadError};
use crate::residual::cells;
use crate::seed::{Seed, Session, StreamError, Streams, TreeLevel};
use binary_jolt_pcs::commit::{commit_private_lanes, PrivateTree, ProverState};
use binary_jolt_pcs::open::{open_private, packed_rows, FreshLevel};
use binary_jolt_prover::backend::BinaryJoltBackend;
use binary_jolt_prover::commitment::driver::{BitsCommitmentDriver, Commitment, StaticKey};
use binary_jolt_prover::commitment::PcsDispatchError;
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::BinaryJoltWitness;
use binary_jolt_prover::prover::backend::Output;
use binary_jolt_prover::prover::{
    prove_with_front, ProverPreprocessing, TraceCommit, TraceOpeningRequest, WitnessAdmission,
};
use binary_jolt_verifier::admission::descriptor::{DomainError, RegistrationDescriptor};
use binary_jolt_verifier::advice::AdvicePolicy;
use binary_jolt_verifier::commitment::{StaticGeometry, StaticWire};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::grinding::GrindBits;
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::transcript::{
    BinaryJoltTranscript, PreparedTranscript, SessionTranscript,
};
use binary_jolt_verifier::whir::error::WhirError;
use binary_jolt_verifier::whir::lanes::LaneRows;
use binary_jolt_verifier::whir::params::Schedule;
use binary_jolt_verifier::whir::verify::PrivateTrace;
use binary_jolt_verifier::whir::WhirBits;
use binary_jolt_zk_common::rows::ObligationId;
use binary_jolt_zk_common::{Object, Profile, Role, CATALOGUE, F128};
use binary_jolt_zk_verifier::opening::{shape_cells, submit, Coordinates, OpeningError, TraceRead};
use binary_jolt_zk_verifier::rows::{Plan, Recorded};
use binary_jolt_zk_verifier::{
    session, write_header, Context, EntryError, Front, ResidualError, ZkBits, COMMITMENT_MARKER,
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

    fn commit_static<T: PreparedTranscript>(
        setup: &(),
        suite: HashSuite,
        geometry: StaticGeometry,
        rows: &Arc<Vec<[u64; 4]>>,
        transcript: &mut T,
    ) -> Result<(StaticKey<Self>, Self::StaticProverState), WhirError> {
        WhirBits::commit_static(setup, suite, geometry, rows, transcript)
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

/// A committed private trace and what its opening needs: level 0's main rows
/// and carried fields, the later levels, the shape that places the private
/// fields, the plan's obligations and the residual's claims, which the
/// hiding sink sets.
pub struct TraceState {
    state: ProverState,
    values: (MainRows, Vec<F128>),
    later: Vec<FreshLevel>,
    shape: (Schedule, (u32, usize), usize),
    claims: (Vec<ObligationId>, Claims),
}

impl TraceState {
    /// Runs the finalizer and the packing reduction on the trace claim of
    /// `request`, opens the trace from the packing claim, and sends the
    /// opening section (`specs/zk-whir.md`, "Opening event order").
    fn open<T: PreparedTranscript>(
        self,
        request: TraceOpeningRequest<'_, '_, ZkDriver>,
        transcript: &mut T,
        wire: &mut Output,
    ) -> Result<(), BodyError> {
        let TraceOpeningRequest::Public(trace) = request else {
            return Err(BodyError::Layout);
        };
        let (obligations, claims) = self.claims;
        let (schedule, shape, private) = self.shape;
        let at = Coordinates::new(&schedule, shape, private)?;
        let (main, carried) = self.values;
        let mut values = packed_rows(&main);
        values.extend(carried);
        let reads = [TraceRead {
            row_point: trace.row_point,
            column_point: trace.column_point,
        }];
        let mut bytes = Vec::new();
        let joint = submit(
            take(&claims)?,
            &obligations,
            &reads,
            at,
            transcript,
            grind(&mut bytes),
        )?;
        let u = joint.messages(&values);
        bytes.extend(u.iter().flat_map(|f| f.to_raw().to_le_bytes()));
        let packing = joint.pack(u, transcript, grind(&mut bytes))?;
        let a = at.response(&values, packing.delta());
        bytes.extend(a.to_raw().to_le_bytes());
        let packed = packing.bind(a, transcript);
        let claim = |eta| Ok(packed.claim(eta).1);
        let proof = open_private(self.state, self.later, claim, transcript)?;
        proof.write_ordered(&mut bytes, &schedule)?;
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
    let verifier = preprocessing.verifier();
    let row = verifier.admission().selected_row();
    let digest = row.digest();
    let context = Context::new(verifier, &digest, statement, AdvicePolicy::Forbid, 0);
    let context = context.map_err(EntryError::from)?;
    let (checked, admission) = WitnessAdmission::new(preprocessing, statement, witness)?;
    let log_K_ram = checked.log_K_ram();
    let ram = u8::try_from(log_K_ram);
    let shape = (
        checked.trace_exponent(),
        ram.map_err(|_| BodyError::Layout)?,
    );
    let records = checked.records().map_err(BinaryJoltVerifierError::from)?;
    let reservations = records.reservations();
    let front = Front::new(verifier, statement, shape, reservations.clone())?;
    let plan = front.plan()?;
    let streams = Streams::new(seed, digest);
    let mut stream = streams.session(Role::Single, 0)?;
    let nonce = stream.proof_nonce();
    let header = write_header(row, shape, &reservations, &nonce);
    let transcript = BinaryJoltTranscript::from_session(&session(&header, &context)?.1);
    let n_bc = verifier.program().metadata().geometry.log_K_bytecode();
    let Secrets {
        pads,
        cells,
        tree,
        carry,
    } = secrets((n_bc, shape.0.get()), &plan, &mut stream)?;
    let later = later(front.schedule(), &tree, &mut stream, &nonce)?;
    let record =
        |bytes: &[u8]| -> Result<Recorded, RecordError> { Ok(front.rows(&plan, bytes, &context)?) };
    let mut hiding = Hiding::new(record, &plan, (&pads, &cells));
    let private = (pads.len() + cells.len(), hiding.claims());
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
        let (private, claims) = private;
        let state = TraceState {
            state,
            values: (main, carry),
            later,
            shape: (schedule, (shape.0.get().into(), n_bc), private),
            claims: (obligations, claims),
        };
        Ok((frame, state))
    };
    let front = (header, transcript);
    let admitted = (statement, &admission);
    let proof = prove_with_front(
        preprocessing,
        admitted,
        witness,
        backend,
        &mut hiding,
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
}

/// The [`Secrets`] of a front with bytecode exponent `n_bc` at `log_T` from
/// its session `stream`.
fn secrets<'s>(
    (n_bc, log_T): (usize, u8),
    plan: &Plan,
    stream: &mut Session<'s>,
) -> Result<Secrets<'s>, BodyError> {
    let pads = pads(plan, stream)?;
    let cells = cells(plan, stream)?;
    let tree = stream.standalone(Object::Trace)?;
    // S4's shape columns do not exist yet, so the shape stream is zero.
    let W = shape_cells(log_T.into(), n_bc).ok_or(BodyError::Layout)?;
    let mut carry = vec![F128::from_raw(0); W];
    carry.extend([&pads[..], &cells, &tree.bridge()?].concat());
    Ok(Secrets {
        pads,
        cells,
        tree,
        carry,
    })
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

/// The levels after level 0 of the trace `tree` on `schedule`, each a
/// transition in the session `stream` with proof nonce `nonce`: its tag, its
/// sample pads, each lane's opening masks and seeds, and on the last level
/// the base mask.
fn later(
    schedule: &Schedule,
    tree: &TreeLevel<'_>,
    stream: &mut Session<'_>,
    nonce: &[u8; 16],
) -> Result<Vec<FreshLevel>, BodyError> {
    let count = schedule.levels().len();
    let mut previous = None;
    let mut levels = Vec::new();
    for i in 1..count {
        let level = stream.transition(previous.as_ref().unwrap_or(tree));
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
