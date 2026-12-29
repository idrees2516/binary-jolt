//! Commit-time encoding, authentication and the commit samples of
//! `docs/book/src/02-commitment.md`.

use crate::backend::{
    BackendCommitCommands, CheckedCommit, CommitBackend, CommitCommands, CommitPlan, CommitRows,
    CommitSampleRequest, EncodeCommitRequest, HostOracle, OracleBinding, OwnedCommitInput,
    PcsExecutionError,
};
use crate::measure::{self, Event, Phase, Spans};
use crate::{
    merkle::{MerkleBuilder, MerkleTree},
    ntt::{Encoder, EncoderGeometry},
    sample::{padded_answers, row_answers},
};
use binary_jolt_transcript::schedule::{
    run_host_field, Channel, Failure, FieldSource, Op, OpSink, ProducerInputs, RoundMessage,
    Schedule as TranscriptSchedule, ValueRange, Values,
};
#[cfg(any(test, feature = "test-utils"))]
use binary_jolt_verifier::whir::merkle::{DigestLanes, Leaves};
use binary_jolt_verifier::{
    commitment::{
        linear::{EquationError, LinearEquations},
        BitsGeometry, StaticGeometry,
    },
    hash_suite::HashSuite,
    whir::{
        challenge::append_elements,
        code::{Domain, DomainTable},
        error::{checked_product, WhirError, WhirPart},
        join_schedule::Selection,
        lanes::Lanes,
        merkle::{hash_tagged_leaf, Digest, TreeTag},
        params::{OracleContext, ParameterSet, Schedule, TraceOpening},
        sample::PaddedSamples,
        wire::WhirCommitment,
    },
};
use jolt_field::F128;
use jolt_transcript::FieldTranscript;
use std::{cell::RefCell, convert::Infallible, sync::Arc, vec::IntoIter};

/// What an opening needs of its commit besides the level-zero oracle: the rows,
/// which share the caller's allocation, the commit samples and the context.
pub(crate) struct CommitCore<R> {
    pub(crate) rows: R,
    /// The suite of the commitment's Merkle tree and of every later oracle its opening builds.
    pub(crate) suite: HashSuite,
    /// The commit sample points `z_1, z_2`; empty when level zero is exact.
    pub(crate) sample_points: Vec<F128>,
    /// The points and pad matrix of private commit samples.
    pub(crate) pads: Option<Box<PaddedSamples>>,
    pub(crate) geometry: BitsGeometry,
    pub(crate) context: OracleContext,
}

/// Commit state consumed by one opening; rows share the caller's allocation.
pub struct ProverState<R = Arc<[[u64; 4]]>> {
    pub(crate) core: CommitCore<R>,
    pub(crate) codeword: Option<Vec<F128>>,
    pub(crate) tree: MerkleTree,
    /// A private commit's tree and the lanes' coefficients past their
    /// messages, in the encoder's position-major order.
    pub(crate) private: Option<Box<(PrivateTree, Arc<[F128]>)>>,
}

impl ProverState {
    /// Releases level-zero symbols of a clear commitment. The opening reencodes the committed rows
    /// when it queries them. A private commitment keeps its symbols, which its opening reads.
    pub fn defer_codeword(&mut self) {
        if self.private.is_none() {
            self.codeword = None;
        }
    }

    /// [`Schedule::clear_equations`] for this public trace commitment.
    pub fn clear_equations(&self, equations: LinearEquations<'_>) -> Result<(), EquationError> {
        self.core
            .context
            .schedule()
            .clear_equations(equations, *self.tree.root(), false)
    }
}

/// Minimum level-zero codeword byte size at which host commits stream
/// tree-only without retaining the full level-zero codeword in RAM.
const STREAMING_COMMIT_MIN_CODEWORD_BYTES: usize = 16 << 20;

/// Bottom Merkle layers pruned on large deferred trees, reconstructed on demand
/// during level-zero queries from the retained rows.
const PRUNED_SKIP_LAYERS: usize = 4;

fn should_stream_commit(plan: &CommitPlan) -> bool {
    plan.encoding().is_ok_and(|geometry| {
        geometry.code_len() >= STREAMING_COMMIT_MIN_CODEWORD_BYTES / size_of::<F128>()
    })
}

pub(crate) fn pruned_skip_layers(encoder: &Encoder<'_, F128>) -> usize {
    if encoder.code_positions() < (1usize << 18) || encoder.message_log() < 12 {
        return 0;
    }
    // At four million leaves a 64-leaf group still leaves at least 64K
    // roots. Smaller trees keep narrower groups for sparse openings.
    if encoder.code_positions() >= 1 << 22 {
        6
    } else {
        PRUNED_SKIP_LAYERS
    }
}

pub(crate) struct RetainedStaticOracle {
    pub(crate) core: CommitCore<Arc<Vec<[u64; 4]>>>,
    pub(crate) codeword: Option<Vec<F128>>,
    pub(crate) tree: MerkleTree,
}

/// Commit state whose level-zero codeword and tree a backend retains; consumed
/// by [`crate::open::open_backend_oracle`]. Only PCS constructs it.
pub struct BackendProverState<O> {
    pub(crate) core: CommitCore<CommitRows>,
    pub(crate) oracle: O,
    pub(crate) oracle_binding: OracleBinding,
}

impl<O> BackendProverState<O> {
    /// The opening context bound by this trace commitment: its parameter
    /// set and the selected trace schedule.
    pub fn context(&self) -> &OracleContext {
        &self.core.context
    }
}

/// The retained oracle, for conformance tests of a commit backend.
#[cfg(any(test, feature = "test-utils"))]
impl<R> ProverState<R> {
    /// Level-zero symbols currently retained by this state.
    #[cfg(feature = "test-utils")]
    pub fn codeword(&self) -> &[F128] {
        self.codeword.as_deref().unwrap_or_default()
    }

    pub fn tree(&self) -> &MerkleTree {
        &self.tree
    }

    /// Evaluates level-zero leaves and bottom-up sibling digests for
    /// `positions`, reconstructing omitted bottom layers from the retained
    /// rows when the commitment tree is pruned.
    pub fn multiproof(
        &self,
        positions: &[usize],
        level: usize,
    ) -> Result<(Leaves, Vec<DigestLanes>), WhirError>
    where
        R: AsRef<[[u64; 4]]>,
    {
        let plan = CommitPlan::new(self.core.geometry, self.core.context.clone())?
            .with_hash_suite(self.core.suite);
        crate::open::query_committed_rows(
            plan,
            self.core.rows.as_ref(),
            self.codeword.as_deref(),
            &self.tree,
            positions,
            level,
        )
    }
}

/// The retained oracle and its identity, for lifecycle tests of a backend
/// retaining the oracle that query it without an opening.
#[cfg(feature = "test-utils")]
impl<O> BackendProverState<O> {
    pub fn into_oracle(self) -> (O, OracleBinding) {
        (self.oracle, self.oracle_binding)
    }
}

/// Immutable program preprocessing shared by every static opening.
pub struct StaticProverState {
    pub(crate) geometry: StaticGeometry,
    pub(crate) shared: Arc<RetainedStaticOracle>,
}

impl StaticProverState {
    pub fn geometry(&self) -> StaticGeometry {
        self.geometry
    }
    pub fn hash_suite(&self) -> HashSuite {
        self.shared.core.suite
    }
    pub fn root(&self) -> Digest {
        *self.shared.tree.root()
    }
    pub fn rows(&self) -> &[[u64; 4]] {
        &self.shared.core.rows
    }
}

/// Logical coefficients in position-major order, with lane varying fastest.
#[derive(Clone, Copy)]
pub enum CommitMessage<'a> {
    /// Each row supplies two consecutive coefficients, low word first.
    Packed(&'a [[u64; 4]]),
    Native(&'a [F128]),
}

/// Commits one host oracle on the domain of `lanes`, without transcript
/// operations or opening state. Clear lanes hold no extras, and private lanes
/// commit only through their schedule's [`CommitPlan`], which derives their
/// dimensions.
/// Packed input requires an even total number of logical field elements across all lanes.
/// `extras` follows the logical prefix in the same position-major order and
/// includes any caller-defined gaps. Only the transform tail is implicit.
/// The ordinary leaf hash accepts up to 512 bytes (32 lanes) per position.
/// Use [`CommitPlan::encoding`], the plan's suite, [`Lanes::Clear`] and empty
/// extras to reproduce a clear commitment.
pub fn commit_with_extras(
    geometry: EncoderGeometry,
    lanes: Lanes,
    suite: HashSuite,
    message: CommitMessage<'_>,
    extras: &[F128],
) -> Result<(Vec<F128>, MerkleTree), WhirError> {
    if let Lanes::Private { .. } = lanes {
        return Err(WhirError::InvalidSchedule { level: 0 });
    }
    if lanes == Lanes::Clear && geometry.extra_positions() != 0 {
        return Err(WhirError::Shape {
            part: WhirPart::LaneValues,
            expected: 0,
            actual: geometry.extra_positions(),
        });
    }
    let _bytes = checked_product(WhirPart::Leaves, &[geometry.code_len(), size_of::<F128>()])?;
    let table = DomainTable::for_domain(
        lanes.domain(),
        geometry.transform_log(),
        geometry.code_log(),
    )?;
    let encoder = Encoder::for_geometry(&table, geometry, suite)?;
    encode_on_host(&encoder, message, extras, &mut |_| {})
}

/// The transcript must bind the geometry before this call.
pub fn commit<T: FieldTranscript<F128>>(
    geometry: BitsGeometry,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    commit_with_parameters(
        geometry,
        ParameterSet::default(),
        TraceOpening::Public,
        rows,
        transcript,
    )
}

/// Commits using the selected public trace code parameters; the retained
/// state serves `opening`.
pub fn commit_with_parameters<T: FieldTranscript<F128>>(
    geometry: BitsGeometry,
    parameters: ParameterSet,
    opening: TraceOpening,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    commit_with_plan(
        CommitPlan::trace(geometry, parameters, opening)?,
        rows,
        transcript,
    )
}

/// Commits `rows` on the host under `plan`, such as a trace plan with a
/// selected hash suite ([`CommitPlan::with_hash_suite`]). Large codewords
/// stream tree-only without retaining the level-zero codeword in RAM.
pub fn commit_with_plan<T: FieldTranscript<F128>>(
    plan: CommitPlan,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    if should_stream_commit(&plan) {
        return commit_with_plan_deferred(plan, rows, transcript);
    }
    let input = OwnedCommitInput::new(plan, rows)?;
    let mut spans = Spans::default();
    commit_on_host(input, None, transcript, &mut |event| spans.observe(event))
}

/// Commits `rows` on the host under `plan` without retaining the level-zero
/// codeword, streaming cosets through a single reusable buffer. The opening
/// evaluates queried level-zero leaves directly from `rows`.
pub fn commit_with_plan_deferred<T: FieldTranscript<F128>>(
    plan: CommitPlan,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    commit_with_plan_deferred_skip(plan, rows, None, transcript)
}

pub(crate) fn commit_with_plan_deferred_skip<T: FieldTranscript<F128>>(
    plan: CommitPlan,
    rows: &Arc<[[u64; 4]]>,
    skip_override: Option<usize>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    plan.check_rows(rows.len())?;
    let domain = plan.domain()?;
    let encoder = plan.encoder(&domain)?;
    let skip_layers = skip_override.unwrap_or_else(|| pruned_skip_layers(&encoder));
    let mut spans = Spans::default();
    let mut observer = |event| spans.observe(event);
    let (commitment, core, tree) = finish(
        &plan,
        Arc::clone(rows),
        &[],
        transcript,
        &mut observer,
        &mut (),
        |(), rows| {
            let mut encode_spans = Spans::default();
            let tree = encode_tree_only_on_host(&encoder, rows, skip_layers, &mut |event| {
                encode_spans.observe(event);
            })?;
            Ok((*tree.root(), tree))
        },
        |(), rows, points| row_answers(rows, points),
    )?;
    Ok((
        commitment,
        ProverState {
            core,
            codeword: None,
            tree,
            private: None,
        },
    ))
}

/// Commits the trace rows through `backend` for a public opening;
/// PCS validates the request before the backend sees it and owns result
/// assembly and transcript order.
pub fn commit_with_backend<B: CommitBackend, T: FieldTranscript<F128>>(
    backend: &mut B,
    geometry: BitsGeometry,
    parameters: ParameterSet,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), PcsExecutionError<B::Error>> {
    let input = OwnedCommitInput::trace(geometry, parameters, TraceOpening::Public, rows)?;
    commit_with_input(backend, input, transcript)
}

/// [`commit_with_backend`] of an input its caller already checked, by
/// [`OwnedCommitInput::trace`].
pub fn commit_with_input<B: CommitBackend, T: FieldTranscript<F128>>(
    backend: &mut B,
    input: OwnedCommitInput,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), PcsExecutionError<B::Error>> {
    commit_host_through(backend, input, transcript, &RefCell::new(|_| {}))
}

/// [`commit_with_backend`] for a backend that keeps the level-zero codeword and
/// tree: only the root returns, and the opening queries the retained oracle.
#[expect(
    clippy::type_complexity,
    reason = "the commitment and the state holding the backend's oracle"
)]
pub fn commit_backend_oracle_with_backend<B, T>(
    backend: &mut B,
    geometry: BitsGeometry,
    parameters: ParameterSet,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<
    (
        WhirCommitment,
        BackendProverState<<B::Commands as BackendCommitCommands>::Oracle>,
    ),
    PcsExecutionError<B::Error>,
>
where
    B: CommitBackend,
    B::Commands: BackendCommitCommands,
    T: FieldTranscript<F128>,
{
    let input = OwnedCommitInput::trace(geometry, parameters, TraceOpening::Public, rows)?;
    commit_backend_oracle_with_input(backend, input, transcript)
}

/// [`commit_backend_oracle_with_backend`] of an input its caller already checked, by
/// [`OwnedCommitInput::trace`].
#[expect(
    clippy::type_complexity,
    reason = "the commitment and the state holding the backend's oracle"
)]
pub fn commit_backend_oracle_with_input<B, T>(
    backend: &mut B,
    input: OwnedCommitInput,
    transcript: &mut T,
) -> Result<
    (
        WhirCommitment,
        BackendProverState<<B::Commands as BackendCommitCommands>::Oracle>,
    ),
    PcsExecutionError<B::Error>,
>
where
    B: CommitBackend,
    B::Commands: BackendCommitCommands,
    T: FieldTranscript<F128>,
{
    let (commitment, core, (oracle, oracle_binding)) = commit_through(
        backend,
        input,
        transcript,
        &RefCell::new(|_| {}),
        |commands, request, checked| {
            Ok(commands
                .encode_commit_backend_oracle(request)?
                .checked(checked)?)
        },
    )?;
    Ok((
        commitment,
        BackendProverState {
            core,
            oracle,
            oracle_binding,
        },
    ))
}

/// Commits the static rows with the trace packing and encoder at the static
/// level-zero parameters. The caller must first bind the static transcript metadata.
/// The shared immutable state is retained for the per-proof openings.
pub fn commit_static<T: FieldTranscript<F128>>(
    geometry: StaticGeometry,
    rows: &Arc<Vec<[u64; 4]>>,
    transcript: &mut T,
) -> Result<(WhirCommitment, StaticProverState), WhirError> {
    commit_static_with_suite(HashSuite::default(), geometry, rows, transcript)
}

/// [`commit_static`] with its trees hashed under `suite`.
pub fn commit_static_with_suite<T: FieldTranscript<F128>>(
    suite: HashSuite,
    geometry: StaticGeometry,
    rows: &Arc<Vec<[u64; 4]>>,
    transcript: &mut T,
) -> Result<(WhirCommitment, StaticProverState), WhirError> {
    let schedule = Schedule::static_table(geometry)?;
    commit_static_on(suite, (geometry, schedule), rows, transcript)
}

/// [`commit_static_with_suite`] on `schedule`.
pub fn commit_static_on<T: FieldTranscript<F128>>(
    suite: HashSuite,
    (geometry, schedule): (StaticGeometry, Schedule),
    rows: &Arc<Vec<[u64; 4]>>,
    transcript: &mut T,
) -> Result<(WhirCommitment, StaticProverState), WhirError> {
    let plan = CommitPlan::new(geometry.table(), OracleContext::Geometry(schedule))?
        .with_hash_suite(suite);
    plan.check_rows(rows.len())?;
    let stream = should_stream_commit(&plan);
    let (key, core, (codeword, tree)) = finish(
        &plan,
        Arc::clone(rows),
        &[],
        transcript,
        &mut |_| {},
        &mut (),
        |(), rows| {
            let domain = plan.domain()?;
            let encoder = plan.encoder(&domain)?;
            if stream {
                let skip = pruned_skip_layers(&encoder);
                let tree = encode_tree_only_on_host(&encoder, rows, skip, &mut |_| {})?;
                Ok((*tree.root(), (None, tree)))
            } else {
                let (codeword, tree) =
                    encode_on_host(&encoder, CommitMessage::Packed(rows), &[], &mut |_| {})?;
                Ok((*tree.root(), (Some(codeword), tree)))
            }
        },
        |(), rows, points| row_answers(rows, points),
    )?;
    Ok((
        key,
        StaticProverState {
            geometry,
            shared: Arc::new(RetainedStaticOracle {
                core,
                codeword,
                tree,
            }),
        },
    ))
}

/// Explicit test schedule with at most 32 initial lanes; no soundness claim is
/// made for its parameters.
#[cfg(any(test, feature = "test-utils"))]
pub fn commit_with_schedule<T: FieldTranscript<F128>>(
    geometry: BitsGeometry,
    schedule: Schedule,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    let suite = HashSuite::default();
    commit_lanes(
        geometry,
        (schedule, suite),
        rows,
        Arc::from([]),
        None,
        transcript,
    )
}

/// `commit_with_schedule` for a schedule whose lanes are private:
/// `extras` holds each lane's coefficients past its message, in the
/// encoder's position-major order after the rows, and `tree` tags the leaves,
/// which `suite` hashes.
pub fn commit_private_lanes<T: FieldTranscript<F128>>(
    geometry: BitsGeometry,
    schedule: (Schedule, HashSuite),
    rows: &Arc<[[u64; 4]]>,
    extras: Arc<[F128]>,
    tree: PrivateTree,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    commit_lanes(geometry, schedule, rows, extras, Some(tree), transcript)
}

fn commit_lanes<T: FieldTranscript<F128>>(
    geometry: BitsGeometry,
    (schedule, suite): (Schedule, HashSuite),
    rows: &Arc<[[u64; 4]]>,
    extras: Arc<[F128]>,
    tree: Option<PrivateTree>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    let last = schedule.levels().len() == 1;
    let masked = schedule.masked();
    let input = OwnedCommitInput::with_extras(
        CommitPlan::new(geometry, OracleContext::Geometry(schedule))?.with_hash_suite(suite),
        rows,
        Arc::clone(&extras),
    )?;
    let mask = tree.as_ref().is_some_and(|tree| tree.base_mask.is_some());
    if (tree.is_some(), mask) != (masked, masked && last) {
        return Err(WhirError::UnsupportedExtras { level: 0 });
    }
    let mut spans = Spans::default();
    let observer = &mut |event| spans.observe(event);
    let (commitment, mut state) = commit_on_host(input, tree.as_ref(), transcript, observer)?;
    state.private = tree.map(|tree| Box::new((tree, extras)));
    Ok((commitment, state))
}

/// The codeword and tagged tree of private level `i` of `schedule` over its
/// flat `values` (`t = l·s + u`), after checking their length and that the
/// tree carries a base mask of `D` coefficients exactly when it is the last.
pub(crate) fn commit_private_level(
    (schedule, i): (&Schedule, usize),
    suite: HashSuite,
    values: &[F128],
    tree: &PrivateTree,
) -> Result<(Vec<F128>, MerkleTree), WhirError> {
    let invalid = WhirError::InvalidSchedule { level: i };
    let lanes = schedule.private_level(i)?.ok_or(invalid.clone())?;
    let d = schedule.levels().get(i).ok_or(invalid)?.d;
    let last = i + 1 == schedule.levels().len();
    if values.len() != lanes.values() {
        return Err(WhirError::Shape {
            part: WhirPart::LaneValues,
            expected: lanes.values(),
            actual: values.len(),
        });
    }
    if tree.base_mask.as_ref().map(Vec::len) != last.then_some(lanes.coefficients()) {
        return Err(WhirError::UnsupportedExtras { level: i });
    }
    let width = lanes.values() / lanes.coefficients();
    let main = lanes.coefficients() - lanes.extra();
    let geometry = EncoderGeometry::new(main, lanes.extra(), width, 1 << d)?;
    let (log, code) = (geometry.transform_log(), geometry.code_log());
    let table = DomainTable::for_domain(Domain::Shifted, log, code)?;
    let encoder = Encoder::for_geometry(&table, geometry, suite)?;
    let (message, extras) = values.split_at(main * width);
    encode_private_on_host(
        &encoder,
        CommitMessage::Native(message),
        extras,
        tree,
        &mut |_| {},
    )
}

/// The leaf identity of a private tree and, when that tree is its
/// schedule's last, the base mask `m_star`: one lane's coefficients, whose
/// encoding every leaf appends after its lanes.
pub struct PrivateTree {
    pub tag: TreeTag,
    pub base_mask: Option<Vec<F128>>,
}

/// [`commit_with_backend`] for an explicit test schedule, which carries no
/// trace parameter set.
#[cfg(any(test, feature = "test-utils"))]
pub fn commit_with_backend_schedule<B: CommitBackend, T: FieldTranscript<F128>>(
    backend: &mut B,
    geometry: BitsGeometry,
    schedule: Schedule,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), PcsExecutionError<B::Error>> {
    let input = OwnedCommitInput::new(CommitPlan::with_schedule(geometry, schedule)?, rows)?;
    commit_host_through(backend, input, transcript, &RefCell::new(|_| {}))
}

fn commit_on_host<T: FieldTranscript<F128>>(
    input: OwnedCommitInput,
    tree: Option<&PrivateTree>,
    transcript: &mut T,
    observer: &mut impl FnMut(Event),
) -> Result<(WhirCommitment, ProverState), WhirError> {
    let observer = RefCell::new(observer);
    Ok(commit_host_through(
        &mut HostBackend {
            observer: &observer,
            tree,
        },
        input,
        transcript,
        &observer,
    )?)
}

fn commit_host_through<B: CommitBackend, T: FieldTranscript<F128>, O: FnMut(Event)>(
    backend: &mut B,
    input: OwnedCommitInput,
    transcript: &mut T,
    observer: &RefCell<O>,
) -> Result<(WhirCommitment, ProverState), PcsExecutionError<B::Error>> {
    let (commitment, core, (codeword, tree)) = commit_through(
        backend,
        input,
        transcript,
        observer,
        |commands, request, checked| {
            let (codeword, tree) = commands.encode_commit(request)?.checked(checked)?;
            Ok((*tree.root(), (codeword, tree)))
        },
    )?;
    Ok((
        commitment,
        ProverState {
            core: core.into_host()?,
            codeword: Some(codeword),
            tree,
            private: None,
        },
    ))
}

type Assembled<R, H> = (WhirCommitment, CommitCore<R>, H);

/// Issues the one encode request inside the backend's scope; `encode` returns
/// the root and whatever holds the oracle, checked against the input, before
/// the root is absorbed.
fn commit_through<B, T, O, H>(
    backend: &mut B,
    input: OwnedCommitInput,
    transcript: &mut T,
    observer: &RefCell<O>,
    encode: impl FnOnce(
        &mut B::Commands,
        EncodeCommitRequest,
        &CheckedCommit,
    ) -> Result<(Digest, H), PcsExecutionError<B::Error>>,
) -> Result<Assembled<CommitRows, H>, PcsExecutionError<B::Error>>
where
    B: CommitBackend,
    T: FieldTranscript<F128>,
    O: FnMut(Event),
{
    backend.with_commit(input, |commands, input| {
        let (request, checked) = input.issue();
        finish(
            &checked.plan,
            checked.rows.clone(),
            &checked.extras,
            transcript,
            &mut |event| observer.borrow_mut()(event),
            commands,
            |commands, _| encode(commands, request, &checked),
            |commands, rows, points| match rows {
                CommitRows::Host(rows) => Ok(row_answers(rows, points)?),
                CommitRows::BackendOracle { rows, .. } => commands.commit_samples(
                    CommitSampleRequest::new(checked.oracle.clone(), points, *rows)?,
                ),
            },
        )
    })
}

/// The CPU backend: the existing encoder and Merkle builder, which tags
/// the leaves of a private tree.
struct HostBackend<'a, O> {
    observer: &'a RefCell<O>,
    tree: Option<&'a PrivateTree>,
}

impl<O: FnMut(Event)> CommitBackend for HostBackend<'_, O> {
    type Error = Infallible;
    type Commands = Self;

    fn with_commit<R>(
        &mut self,
        input: OwnedCommitInput,
        finish: impl FnOnce(&mut Self, OwnedCommitInput) -> Result<R, PcsExecutionError<Infallible>>,
    ) -> Result<R, PcsExecutionError<Infallible>> {
        finish(self, input)
    }
}

impl<O: FnMut(Event)> CommitCommands for HostBackend<'_, O> {
    type Error = Infallible;

    fn encode_commit(
        &mut self,
        request: EncodeCommitRequest,
    ) -> Result<HostOracle, PcsExecutionError<Infallible>> {
        let (encoder, message) = (request.encoder()?, CommitMessage::Packed(request.rows()?));
        let observer = &mut *self.observer.borrow_mut();
        let (codeword, tree) = match self.tree {
            Some(tree) => {
                encode_private_on_host(&encoder, message, request.extras(), tree, observer)
            }
            None => encode_on_host(&encoder, message, request.extras(), observer),
        }?;
        Ok(HostOracle::new(codeword, tree.into_nodes()))
    }
}

fn encode_private_on_host(
    encoder: &Encoder<'_, F128>,
    message: CommitMessage<'_>,
    extras: &[F128],
    tree: &PrivateTree,
    observer: &mut impl FnMut(Event),
) -> Result<(Vec<F128>, MerkleTree), WhirError> {
    let (codeword, appended) = measure::run(observer, Phase::LevelZeroEncode, || {
        let appended = tree.base_mask.as_deref().map(|mask| {
            let single = encoder.single_lane()?;
            let (head, tail) = mask.split_at(single.message_len().min(mask.len()));
            single.encode_padded(CommitMessage::Native(head), tail)
        });
        let appended = appended.transpose()?;
        Ok::<_, WhirError>((encoder.encode_padded(message, extras)?, appended))
    })?;
    let (lanes, suite) = (encoder.lanes(), encoder.hash_suite());
    let tree = measure::run(observer, Phase::LevelZeroTree, || {
        MerkleTree::from_leaves(suite, encoder.code_positions(), |position| {
            let leaf = codeword[position * lanes..(position + 1) * lanes].iter();
            let leaf = leaf.chain(appended.as_ref().map(|values| &values[position]));
            let lanes = leaf.flat_map(|value| {
                let raw = value.to_raw();
                [raw as u64, (raw >> 64) as u64]
            });
            hash_tagged_leaf(suite, &tree.tag, position, lanes)
        })
    })?;
    Ok((codeword, tree))
}

fn encode_on_host(
    encoder: &Encoder<'_, F128>,
    message: CommitMessage<'_>,
    extras: &[F128],
    observer: &mut impl FnMut(Event),
) -> Result<(Vec<F128>, MerkleTree), WhirError> {
    let (codeword, builder) = measure::run(observer, Phase::LevelZeroEncode, || {
        encoder.encode_with_tree(message, extras)
    })?;
    let tree = measure::run(observer, Phase::LevelZeroTree, || {
        builder.finish(encoder.hash_suite())
    })?;
    Ok((codeword, tree))
}

fn encode_tree_only_on_host(
    encoder: &Encoder<'_, F128>,
    rows: &[[u64; 4]],
    skip_layers: usize,
    observer: &mut impl FnMut(Event),
) -> Result<MerkleTree, WhirError> {
    let builder = measure::run(observer, Phase::LevelZeroEncode, || {
        let mut builder = MerkleBuilder::new_pruned(encoder.code_positions(), skip_layers)?;
        encoder.encode_rows_tree_only(rows, &mut builder)?;
        Ok::<_, WhirError>(builder)
    })?;
    measure::run(observer, Phase::LevelZeroTree, || {
        builder.finish(encoder.hash_suite())
    })
}

impl<R> CommitCore<R> {
    /// The same commitment, opened in committed mode on the source
    /// its selection fixes. Only a commitment made for that opening
    /// ([`TraceOpening::Committed`]) qualifies, and it carries exactly the
    /// commit samples of that schedule's level 0.
    pub(crate) fn into_committed(self) -> Result<Self, WhirError> {
        if let OracleContext::Trace(context) = &self.context {
            context.check_committed(self.geometry)?;
        }
        let expected = self.context.schedule().commit_samples();
        if self.sample_points.len() != expected {
            return Err(WhirError::Shape {
                part: WhirPart::CommitSamples,
                expected,
                actual: self.sample_points.len(),
            });
        }
        Ok(self)
    }

    /// The committed selection this commitment opens at the claimed
    /// `geometry` beside a `static_geometry` table ([`Selection::committed`]);
    /// at the commitment's geometry its trace schedule is this commitment's
    /// schedule, and the opening rejects any other geometry.
    pub(crate) fn committed_selection(
        &self,
        geometry: BitsGeometry,
        static_geometry: StaticGeometry,
    ) -> Result<Selection, WhirError> {
        Selection::committed(self.context.committed(geometry, static_geometry)?)
            .map(|(selection, _)| selection)
    }
}

impl CommitCore<CommitRows> {
    pub(crate) fn into_host(self) -> Result<CommitCore<Arc<[[u64; 4]]>>, WhirError> {
        Ok(CommitCore {
            rows: Arc::clone(self.rows.host()?),
            suite: self.suite,
            sample_points: self.sample_points,
            pads: self.pads,
            geometry: self.geometry,
            context: self.context,
        })
    }
}

/// Builds the commit's transcript schedule for the given number of OOD samples.
pub fn commit_schedule(commit_samples: usize) -> Result<TranscriptSchedule, WhirError> {
    let count = u32::try_from(commit_samples).map_err(|_| WhirError::LengthOverflow {
        part: WhirPart::CommitSamples,
    })?;
    let mut builder = TranscriptSchedule::builder(count, 1, 0);
    let mut push = |op| builder.push(op).map_err(|_| WhirError::Transcript);
    push(Op::AbsorbDigest { digest: 0 })?;
    if count != 0 {
        let samples = ValueRange {
            start: 0,
            len: count,
        };
        push(Op::Compute { task: 0 })?;
        push(Op::Squeeze { into: samples })?;
        push(Op::Absorb {
            channel: Channel::Public,
            values: samples,
            source: FieldSource::Computed,
        })?;
    }
    builder.build(None).map_err(|_| WhirError::Transcript)
}

struct CommitProducer<'a, C, R, H, E, D, F, O> {
    commands: &'a mut C,
    rows: &'a R,
    observer: &'a mut O,
    encode: Option<D>,
    evaluate: Option<F>,
    samples: IntoIter<F128>,
    oracle: Option<H>,
    error: Option<E>,
}

impl<C, R, H, E, D, F, O> OpSink for CommitProducer<'_, C, R, H, E, D, F, O>
where
    E: From<WhirError>,
    D: FnOnce(&mut C, &R) -> Result<(Digest, H), E>,
    F: FnOnce(&mut C, &R, &[F128]) -> Result<Vec<F128>, E>,
    O: FnMut(Event),
{
    fn computed_digest(&mut self, _: u32, _: ProducerInputs<'_>) -> Result<Digest, Failure> {
        let encode = self.encode.take().ok_or(Failure::Sink)?;
        let (root, oracle) = encode(self.commands, self.rows).map_err(|error| {
            self.error = Some(error);
            Failure::Sink
        })?;
        self.oracle = Some(oracle);
        Ok(root)
    }

    fn compute(&mut self, _: u32, _: ProducerInputs<'_>) -> Result<(), Failure> {
        (self.observer)(Event::Start(Phase::CommitSample));
        Ok(())
    }

    fn computed_field(&mut self, _: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
        if let Some(evaluate) = self.evaluate.take() {
            let points = inputs.recorded.squeezed;
            let samples = evaluate(self.commands, self.rows, points).map_err(|error| {
                self.error = Some(error);
                Failure::Sink
            })?;
            if samples.len() != points.len() {
                self.error = Some(
                    WhirError::Shape {
                        part: WhirPart::CommitSamples,
                        expected: points.len(),
                        actual: samples.len(),
                    }
                    .into(),
                );
                return Err(Failure::Sink);
            }
            self.samples = samples.into_iter();
        }
        self.samples.next().ok_or(Failure::UnsetValue)
    }

    fn round_message(&mut self, _: u32, _: ProducerInputs<'_>) -> Result<RoundMessage, Failure> {
        Err(Failure::Sink)
    }
}

/// Encodes, absorbs the root and answers the commit samples. A private root
/// absorbs its root alone, then draws [`PaddedSamples`] and adds the weights
/// of `extras`, the coefficients after the main block, to `evaluate`'s
/// answers on the main block.
#[expect(
    clippy::too_many_arguments,
    reason = "the commit's inputs and producers"
)]
fn finish<T: FieldTranscript<F128>, C, R, H, E: From<WhirError>>(
    plan: &CommitPlan,
    rows: R,
    extras: &[F128],
    transcript: &mut T,
    observer: &mut impl FnMut(Event),
    commands: &mut C,
    encode: impl FnOnce(&mut C, &R) -> Result<(Digest, H), E>,
    evaluate: impl FnOnce(&mut C, &R, &[F128]) -> Result<Vec<F128>, E>,
) -> Result<Assembled<R, H>, E> {
    let context = plan.context();
    let prefix = plan.sample_prefix();
    let clear_samples = if prefix.is_some() {
        0
    } else {
        plan.commit_samples()
    };
    let schedule = commit_schedule(clear_samples)?;
    let mut values =
        Values::with_digest_slots((0..schedule.slot_counts().0).map(|_| None), vec![None]);
    let mut producer = CommitProducer {
        commands,
        rows: &rows,
        observer,
        encode: Some(encode),
        evaluate: Some(evaluate),
        samples: IntoIter::default(),
        oracle: None,
        error: None,
    };
    let (records, _) =
        run_host_field(&schedule, transcript, &mut values, &mut producer).map_err(|_| {
            producer
                .error
                .take()
                .unwrap_or_else(|| WhirError::Transcript.into())
        })?;
    let CommitProducer {
        oracle, evaluate, ..
    } = producer;
    let oracle = oracle.ok_or(WhirError::Transcript)?;
    let root = values.read_digest(0).map_err(|_| WhirError::Transcript)?;
    let (points, samples, pads) = match (prefix, evaluate) {
        (Some(prefix), Some(evaluate)) => {
            observer(Event::Start(Phase::CommitSample));
            let pads = PaddedSamples::draw(transcript, prefix)?;
            let points = pads.points();
            let main = evaluate(commands, &rows, &points)?;
            let samples = padded_answers(main, extras, plan.message_len()?, &pads);
            append_elements(transcript, &samples)?;
            (points.to_vec(), samples, Some(Box::new(pads)))
        }
        (None, _) => (records.squeezed, records.computed, None),
        (Some(_), None) => return Err(WhirError::Transcript.into()),
    };
    if plan.commit_samples() != 0 {
        observer(Event::End(Phase::CommitSample));
    }
    Ok((
        WhirCommitment {
            parameters: context.parameters(),
            root,
            samples,
        },
        CommitCore {
            rows,
            suite: plan.hash_suite(),
            sample_points: points,
            pads,
            geometry: plan.geometry(),
            context: context.clone(),
        },
        oracle,
    ))
}

pub(crate) fn power(part: WhirPart, exponent: usize) -> Result<usize, WhirError> {
    let exponent = u32::try_from(exponent).map_err(|_| WhirError::LengthOverflow { part })?;
    1usize
        .checked_shl(exponent)
        .ok_or(WhirError::LengthOverflow { part })
}

/// Snapshot commitment at its size-only rate-1/2 geometry, on its own session.
pub(crate) fn commit_snapshot<T: FieldTranscript<F128>>(
    geometry: BitsGeometry,
    rows: &Arc<[[u64; 4]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, ProverState), WhirError> {
    let plan = CommitPlan::snapshot(geometry)?;
    if should_stream_commit(&plan) {
        return commit_with_plan_deferred(plan, rows, transcript);
    }
    let input = OwnedCommitInput::new(plan, rows)?;
    let mut spans = Spans::default();
    commit_on_host(input, None, transcript, &mut |event| spans.observe(event))
}

#[cfg(test)]
#[path = "commit_tests.rs"]
mod tests;
