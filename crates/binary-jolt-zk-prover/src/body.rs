//! The front of a kind-8 bare Single: its header and session, the private
//! trace commitment in its standalone frame, and the stages through the
//! hiding sink up to the residual. No opening follows yet.

#![expect(
    non_snake_case,
    reason = "protocol dimensions retain their mathematical names"
)]

use crate::hiding::{Hiding, HidingError, RecordError};
use crate::pads::{pads, PadError};
use crate::residual::cells;
use crate::seed::{Seed, Session, StreamError, Streams, TreeLevel};
use binary_jolt_pcs::commit::{commit_private_lanes, PrivateTree, ProverState};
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
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::statement::Statement;
use binary_jolt_verifier::transcript::{
    BinaryJoltTranscript, PreparedTranscript, SessionTranscript,
};
use binary_jolt_verifier::whir::error::WhirError;
use binary_jolt_verifier::whir::lanes::{single_shape_bits, LaneRows};
use binary_jolt_verifier::whir::params::Schedule;
use binary_jolt_verifier::whir::verify::PrivateTrace;
use binary_jolt_verifier::whir::WhirBits;
use binary_jolt_zk_common::{Object, Profile, Role, CATALOGUE, F128};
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
    type TraceState = ProverState;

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
    ) -> Result<(Commitment<Self>, ProverState), PcsDispatchError> {
        Err(PcsDispatchError::UnsupportedScheme)
    }

    /// Writes nothing: no opening of a private trace exists yet, and the
    /// verifier refuses the proof where its openings start.
    fn open_trace<T: PreparedTranscript>(
        (): &(),
        _: ProverState,
        _: TraceOpeningRequest<'_, '_, Self>,
        _: &mut T,
        _: &mut Output,
    ) -> Result<(), PcsDispatchError> {
        Ok(())
    }
}

/// The kind-8 proof of `witness` under the row that `preprocessing` admitted,
/// with every private value drawn from `seed`, through the binary residual.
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
    let record = |bytes: &[u8]| -> Result<Recorded, RecordError> {
        Ok(front.record(&plan, bytes, &context)?.0)
    };
    let mut hiding = Hiding::new(record, &plan, (&pads, &cells));
    let commit = |rows: &[[u64; 4]], transcript: &mut BinaryJoltTranscript| {
        let schedule = front.schedule().clone();
        let committed = commit_trace(row, schedule, rows, &carry, (&tree, &nonce), transcript);
        committed.map_err(|error| BinaryJoltProverError::Scheme(Box::new(error)))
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
    let _claims = hiding.finish()?;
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
    let W = single_shape_bits(log_T.into(), n_bc).map(|W| W.div_ceil(128));
    let W = W.and_then(|cells| usize::try_from(cells).ok());
    let mut carry = vec![F128::from_raw(0); W.ok_or(BodyError::Layout)?];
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
/// zero. Returns the frame `ff || byte(set) || root || answers` and the state.
fn commit_trace<T: PreparedTranscript>(
    row: &RegistrationDescriptor,
    schedule: Schedule,
    rows: &[[u64; 4]],
    carry: &[F128],
    (tree, nonce): (&TreeLevel<'_>, &[u8; 16]),
    transcript: &mut T,
) -> Result<(Vec<u8>, ProverState), BodyError> {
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
    let (main, extras) = (Arc::from(main), Arc::from(extras));
    let schedule = (schedule, row.hash_suite());
    let commit = commit_private_lanes(geometry, schedule, &main, extras, tree, transcript);
    let (commitment, state) = commit?;
    let mut frame = vec![COMMITMENT_MARKER, set];
    commitment.write(&mut frame);
    Ok((frame, state))
}
