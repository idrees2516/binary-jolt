//! The checked entry of a zero-knowledge execution proof. It reads the kind-8
//! header in wire order, checks each field against the trusted row and
//! schedule as it reads it, derives the session identifiers, then reads the
//! body: the stages, the residual and the opening of the private trace.

#![expect(
    non_snake_case,
    reason = "protocol dimensions retain their mathematical names"
)]

use crate::opening::{self, Coordinates, OpeningError};
use crate::residual::{self, Grinds, ResidualError, ResidualProof};
use crate::rows::{Counting, Plan, Recorded, Recording};
use crate::scheme::{bind_trace, join_tags, ZkBits};
use binary_jolt_arith::{
    family::capacity::{RecordType, Reservations},
    TraceExponent,
};
use binary_jolt_verifier::{
    admission::descriptor::{
        contains, envelope, ContinuationScope, DescriptorDigest, DomainError,
        RegistrationDescriptor,
    },
    admission::wire_bound::BackendWireBound,
    advice::{AdviceError, AdvicePolicy, AdviceRegion},
    commitment::{BitsCommitmentScheme, StaticGeometry},
    domain::StageDomain,
    error::{BinaryJoltVerifierError, ProofDecodeError},
    format::{read_reservations, FormatError, ProofKind, RecordBlock},
    key::ProgramMetadata,
    preprocessing::VerifierPreprocessing,
    proof::{
        admit_declarations, at_field, check_length, format_error, padded, read_advice_binding,
        read_ram_exponent, read_trace_exponent, shape_header, stream::Stream,
    },
    stages::memory::bytecode::lookup::wire_allowance,
    statement::CheckedInputs,
    statement::Statement,
    transcript::{
        BinaryJoltVerifierTranscript, Identity, ProgramMode, Session, SessionTranscript,
        ShapeReplayTranscript,
    },
    verifier::{replay_bound_stages_in, TraceCommitment},
    whir::{
        error::WhirError,
        lanes::PrivateJoin,
        params::Schedule,
        verify::{JointClaim, PrivateTrace},
        WhirStaticState,
    },
};
use binary_jolt_zk_common::{domain, Profile, Role, CATALOGUE, F128, ZK_BACKEND};
use instance::Inputs;
use thiserror::Error;

mod instance;

/// Runs `read` on a stream over `bytes` from offset `at`. The guest's stream
/// reads whole words and S7's gapless frames leave the stages and the residual
/// off the word grid, so the guest reads an aligned copy of the bytes.
pub(crate) fn with_stream<R>(bytes: &[u8], at: usize, read: impl FnOnce(Stream<'_>) -> R) -> R {
    #[cfg(target_os = "zkvm")]
    {
        let mut words = vec![0_u64; bytes.len().div_ceil(8)];
        let copy: &mut [u8] = bytemuck::cast_slice_mut(&mut words);
        copy.iter_mut()
            .zip(bytes)
            .for_each(|(word, byte)| *word = *byte);
        let copy: &[u8] = bytemuck::cast_slice(&words);
        read(Stream::new(copy.get(..bytes.len()).unwrap_or(copy), at))
    }
    #[cfg(not(target_os = "zkvm"))]
    read(Stream::new(bytes, at))
}

/// The marker byte that opens a standalone commitment frame.
pub const COMMITMENT_MARKER: u8 = 0xff;
const NONCE_BYTES: usize = 16;
const FIELD_BYTES: usize = 16;

#[derive(Debug, Error)]
pub enum EntryError {
    #[error(transparent)]
    Verifier(#[from] BinaryJoltVerifierError),
    #[error(transparent)]
    Residual(#[from] ResidualError),
    #[error(transparent)]
    Opening(#[from] OpeningError),
}

impl From<DomainError> for EntryError {
    fn from(error: DomainError) -> Self {
        BinaryJoltVerifierError::from(error).into()
    }
}

/// A commitment frame that the row's schedule fixes: its set and answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frame {
    component_set: u8,
    answers: usize,
}

/// The trusted inputs of one entry: the admitted row, the program's metadata and
/// digest, the statement, the caller's advice policy and horizon limit and, on an
/// advised row, the schedule's frame. Only [`Context::new`] builds one, so the
/// row's restrictions have accepted the program.
pub struct Context<'a> {
    row: &'a RegistrationDescriptor,
    metadata: &'a ProgramMetadata,
    program: &'a [u8; 32],
    statement: &'a Statement,
    policy: AdvicePolicy,
    horizon_max: u32,
    advice: Option<Frame>,
}

impl<'a> Context<'a> {
    /// The context of the row `digest` that `preprocessing` admitted. The row and the
    /// scheme `S` must both name the ZK backend, and the row's restrictions must accept
    /// the program. No schedule has an advice role yet, so no row has a frame.
    pub fn new<S: BitsCommitmentScheme>(
        preprocessing: &'a VerifierPreprocessing<S>,
        digest: &DescriptorDigest,
        statement: &'a Statement,
        policy: AdvicePolicy,
        horizon_max: u32,
    ) -> Result<Self, DomainError> {
        let row = preprocessing.admission().resolve_row(digest)?;
        if preprocessing
            .descriptor_digest()
            .is_some_and(|selected| selected != *digest)
        {
            return Err(DomainError::Context("key registration"));
        }
        if S::BACKEND_ID != Some(ZK_BACKEND) {
            return Err(DomainError::Context("commitment backend"));
        }
        let program = preprocessing.program();
        let metadata = program.metadata();
        row.validate_metadata::<S>(metadata, program.mode())?;
        Ok(Self {
            row,
            metadata,
            program: program.binding_digest(),
            statement,
            policy,
            horizon_max,
            advice: None,
        })
    }
}

/// The advised fields: the horizon, the carried execution digest, the advice
/// region of the layout's capacity, and the advice identity `I(advice)`.
pub struct AdvisedHeader<'a> {
    pub horizon: u32,
    pub execution_digest: &'a [u8; 32],
    pub region: AdviceRegion,
    pub nonce: &'a [u8; NONCE_BYTES],
    pub root: &'a [u8; 32],
    pub answers: &'a [u8],
}

/// The session identifiers of a Single execution and of its advice commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sessions {
    pub execution: [u8; 32],
    pub advice: Option<[u8; 32]>,
}

/// A checked header, which authenticates nothing until the body binds it.
pub struct Header<'a> {
    pub log_T: TraceExponent,
    pub log_K_ram: u8,
    pub reservations: Reservations,
    pub advice: Option<AdvisedHeader<'a>>,
    pub nonce: &'a [u8; NONCE_BYTES],
    pub sessions: Sessions,
    pub body_offset: usize,
}

/// The session ID of `role` under `row`: the first 32 bytes of SHAKE128 over
/// `D(role) || LE32(1) || W(suite, profile, mode, trace set)`.
pub fn session_id(row: &RegistrationDescriptor, role: Role) -> Result<[u8; 32], DomainError> {
    let fields = row.fields();
    let mode = match fields.program_modes {
        1 => ProgramMode::Public,
        2 => ProgramMode::Committed,
        _ => return Err(DomainError::Unknown("program modes")),
    };
    let set =
        u8::try_from(fields.parameter_set).map_err(|_| DomainError::Unknown("parameter set"))?;
    let identity = Identity::new(fields.configuration, mode, set).with_hash_suite(row.hash_suite());
    Ok(identity.id_for_domain(&domain(role.suffix())))
}

/// Whether the row is a ZK Single whose scope carries advice. A clear row
/// admits no kind-8 proof.
fn single_scope(row: &RegistrationDescriptor, total: usize) -> Result<bool, EntryError> {
    let fields = row.fields();
    if fields.commitment_backend != ZK_BACKEND {
        let kind = FormatError::DisallowedKind(ProofKind::ZkExecution as u8);
        return Err(format_error(total, kind).into());
    }
    if !CATALOGUE
        .iter()
        .any(|set| u16::from(set.id) == fields.parameter_set && set.profile == Profile::Single)
    {
        return Err(DomainError::Context("parameter set").into());
    }
    if fields.continuation_scope == ContinuationScope::SingleOnly {
        Ok(false)
    } else if fields.continuation_scope == ContinuationScope::SingleAdvised {
        Ok(true)
    } else {
        Err(DomainError::Context("continuation scope").into())
    }
}

fn truncated(at: usize) -> EntryError {
    at_field(at, ProofDecodeError::Truncated).into()
}

fn invalid(error: DomainError) -> EntryError {
    BinaryJoltVerifierError::InvalidHeader(error).into()
}

fn split<const N: usize>(bytes: &[u8], total: usize) -> Result<(&[u8; N], &[u8]), EntryError> {
    bytes
        .split_first_chunk()
        .ok_or_else(|| truncated(total - bytes.len()))
}

/// Reads and checks the header of `bytes` up to the body.
pub fn inspect<'a>(bytes: &'a [u8], context: &Context<'_>) -> Result<Header<'a>, EntryError> {
    let total = bytes.len();
    let at = |rest: &[u8]| total - rest.len();
    let row = context.row;
    let payload = ProofKind::ZkExecution
        .read(bytes)
        .map_err(|error| format_error(total, error))?;
    let advised = single_scope(row, total)?;
    if context.statement.continuation.is_some() {
        return Err(DomainError::Context("continuation scope").into());
    }
    context
        .policy
        .check(advised)
        .map_err(BinaryJoltVerifierError::from)?;
    let body =
        envelope::read_digest(payload, row.digest()).map_err(|e| at_field(at(payload), e))?;
    let (log_T, rest) = read_trace_exponent(body, Some(row)).map_err(|e| at_field(at(body), e))?;
    let (log_K_ram, mut rest) = read_ram_exponent(rest).map_err(|e| at_field(at(rest), e))?;
    if !contains(row.fields().sizes.ram_bits, usize::from(log_K_ram)) {
        return Err(invalid(DomainError::Dimension("RAM")));
    }
    let statement = context.statement;
    statement.check_memory(context.metadata, log_K_ram)?;
    row.validate_statement_caps(statement, None, None)
        .map_err(invalid)?;
    let configuration = row.fields().configuration;
    let enabled = |ty: RecordType| ty.enabled_in(configuration);
    let reservations = read_reservations(&mut rest, enabled).map_err(|error| {
        if let ProofDecodeError::Truncated = error {
            truncated(at(rest))
        } else {
            invalid(DomainError::Declarations)
        }
    })?;
    admit_declarations(row, log_T, &context.metadata.families, &reservations)?;
    let advice = if advised {
        let (fields, tail) = read_advised(rest, total, context)?;
        rest = tail;
        Some(fields)
    } else {
        None
    };
    let (nonce, tail) = split::<NONCE_BYTES>(rest, total)?;
    let body = padded(tail, total)?;
    let sessions = Sessions {
        execution: session_id(row, Role::Single)?,
        advice: advised
            .then(|| session_id(row, Role::AdviceCommit))
            .transpose()?,
    };
    Ok(Header {
        log_T,
        log_K_ram,
        reservations,
        advice,
        nonce,
        sessions,
        body_offset: at(body),
    })
}

/// Reads `LE32(n_max) || E || LE64(A) || advice_nonce || ff || byte(set) ||
/// root || answers`. The fixed-width block `n_max || E || A` is read whole
/// before its fields are checked, and `A` must be the layout's advice capacity.
fn read_advised<'a>(
    bytes: &'a [u8],
    total: usize,
    context: &Context<'_>,
) -> Result<(AdvisedHeader<'a>, &'a [u8]), EntryError> {
    let layout = &context.statement.device.memory_layout;
    let mut start = 0;
    let widths = [size_of::<u32>(), size_of::<[u8; 32]>(), size_of::<u64>()];
    for width in widths {
        if bytes.len() < start + width {
            return Err(truncated(total - bytes.len() + start));
        }
        start += width;
    }
    let (horizon, execution_digest, rest) = read_advice_binding(bytes, total, 0)?;
    context.row.validate_horizon(horizon).map_err(invalid)?;
    if horizon > context.horizon_max {
        return Err(invalid(DomainError::Resource("execution horizon")));
    }
    let (capacity, rest) = split::<{ size_of::<u64>() }>(rest, total)?;
    let capacity = u64::from_le_bytes(*capacity);
    if capacity != layout.max_untrusted_advice_size {
        return Err(BinaryJoltVerifierError::from(AdviceError::Region).into());
    }
    let region = AdviceRegion::new(layout, capacity).map_err(BinaryJoltVerifierError::from)?;
    let (nonce, rest) = split::<NONCE_BYTES>(rest, total)?;
    let (root, answers, rest) = read_frame(rest, total, context.advice)?;
    let fields = AdvisedHeader {
        horizon,
        execution_digest,
        region,
        nonce,
        root,
        answers,
    };
    Ok((fields, rest))
}

/// A frame's root and answers, and the bytes after it.
type Framed<'a> = (&'a [u8; 32], &'a [u8], &'a [u8]);

/// Reads the commitment frame `ff || byte(set) || root || answers` that
/// `frame` plans: the marker first, then, once a schedule plans the frame,
/// the set, the root and each answer, reporting a cut at the field it cuts.
fn read_frame(bytes: &[u8], total: usize, frame: Option<Frame>) -> Result<Framed<'_>, EntryError> {
    let ([marker, set], rest) = split::<2>(bytes, total)?;
    if *marker != COMMITMENT_MARKER {
        return Err(BinaryJoltVerifierError::from(ProofDecodeError::Scheme).into());
    }
    let frame = frame.ok_or(DomainError::Context("advice frame"))?;
    if *set != frame.component_set {
        return Err(DomainError::Context("parameter set").into());
    }
    let (root, rest) = split::<32>(rest, total)?;
    let (answers, rest) = rest
        .split_at_checked(frame.answers.saturating_mul(FIELD_BYTES))
        .ok_or_else(|| truncated(total - rest.len() + rest.len() / FIELD_BYTES * FIELD_BYTES))?;
    Ok((root, answers, rest))
}

/// The header of a bare Single that [`inspect`] reads: `magic || LE32(epoch)
/// || byte(8) || R || byte(log_T) || byte(log_K_ram) || reservations ||
/// proof_nonce`, padded to eight bytes.
pub fn write_header(
    row: &RegistrationDescriptor,
    (log_T, log_K_ram): (TraceExponent, u8),
    reservations: &Reservations,
    nonce: &[u8; NONCE_BYTES],
) -> Vec<u8> {
    let mut out = Vec::new();
    ProofKind::ZkExecution.write(&mut out);
    out.extend(row.digest().0);
    out.extend([log_T.get(), log_K_ram]);
    RecordBlock::All.write(reservations, &mut out);
    out.extend(nonce);
    out.resize(out.len().next_multiple_of(8), 0);
    out
}

/// Checks every field before the body, and returns the header with the
/// execution session that it opens.
pub fn session<'a>(
    bytes: &'a [u8],
    context: &Context<'_>,
) -> Result<(Header<'a>, Session), EntryError> {
    let header = inspect(bytes, context)?;
    let session = execution(&header, context)?;
    Ok((header, session))
}

fn execution(header: &Header<'_>, context: &Context<'_>) -> Result<Session, EntryError> {
    let instance = Inputs::single(context, header).instance()?;
    Ok(Session::zk(header.sessions.execution, instance))
}

/// Checks `context` against `preprocessing`, the one it came from, [`inspect`]s
/// the header, checks the length against the front's ceiling before it plans
/// the front, then verifies the body: records the stages, verifies the binary
/// residual against their rows, then reads the opening section, runs the
/// finalizer and the packing reduction and opens the private trace from the
/// packing claim. The proof ends where the opening ends.
pub fn verify(
    bytes: &[u8],
    context: &Context<'_>,
    preprocessing: &VerifierPreprocessing<ZkBits>,
) -> Result<(), EntryError> {
    if preprocessing.program().binding_digest() != context.program {
        return Err(DomainError::Context("program").into());
    }
    let row = context.row.digest();
    preprocessing.admission().resolve_row(&row).map(drop)?;
    let header = inspect(bytes, context)?;
    let shape = (header.log_T, header.log_K_ram);
    let reservations = header.reservations.clone();
    let front = Front::new(preprocessing, context.statement, shape, reservations)?;
    check_length(bytes.len(), front.ceiling(header.body_offset)?)?;
    let plan = front.plan()?;
    let statics = preprocessing.key().map(|key| key.static_state());
    front.finish(&plan, bytes, context, header, statics)
}

/// The admitted front of a kind-8 bare Single at one shape: its program, row,
/// checked inputs, stage allowance, private trace schedule and, for a
/// committed program, the join of the trace with the key's static table.
pub struct Front<'s> {
    program: &'s [u8; 32],
    row: &'s RegistrationDescriptor,
    checked: CheckedInputs<'s, ZkBits>,
    stage_allowance: usize,
    schedule: Schedule,
    join: Option<PrivateJoin>,
}

impl<'s> Front<'s> {
    /// The front that `preprocessing` admits at `shape` with `reservations`.
    /// The version-1 trace schedule prices a front without reserved classes,
    /// so any reservation is refused (`specs/zk-whir.md`, "Ordinary layout").
    pub fn new(
        preprocessing: &'s VerifierPreprocessing<ZkBits>,
        statement: &'s Statement,
        shape: (TraceExponent, u8),
        reservations: Reservations,
    ) -> Result<Self, EntryError> {
        if reservations.iter().next().is_some() {
            return Err(DomainError::Context("reserved classes").into());
        }
        let (header, checked) = shape_header(preprocessing, statement, shape, reservations, None)?;
        let row = checked.families().registration_digest();
        let row = row.ok_or(DomainError::NotAdmitted)?;
        let row = preprocessing.admission().resolve_row(&row)?;
        let schedule = row.private_trace_schedule(checked.trace_exponent().get().into());
        let schedule = schedule.map_err(opening_error)?;
        let join = checked.static_geometry();
        let join = join.map(|geometry| committed_join(&schedule, geometry));
        let join = join.transpose()?;
        let clear = usize::try_from(header.byte_bound()).ok();
        let allowance = wire_allowance(&checked)?
            .zip(clear)
            .and_then(|(zk, clear)| zk.checked_add(clear));
        Ok(Self {
            program: preprocessing.program().binding_digest(),
            row,
            stage_allowance: allowance.ok_or_else(length)?,
            checked,
            schedule,
            join,
        })
    }

    /// A ceiling on the length of a proof whose body starts at `body`, before
    /// the plan is counted: the stages' allowance, the residual of any shape
    /// that fits the scheduled carry, and the opening section, the last part
    /// of the body.
    pub fn ceiling(&self, body: usize) -> Result<u64, EntryError> {
        let lanes = self.schedule.private_level(0).ok().flatten();
        let residual = lanes.and_then(|lanes| ResidualProof::ceiling(lanes.carry()));
        self.total(body, self.stage_allowance, residual.ok_or_else(length)?)
    }

    /// The private trace schedule.
    pub fn schedule(&self) -> &Schedule {
        &self.schedule
    }

    /// The join of a committed program's trace with the key's static table.
    pub fn join(&self) -> Option<&PrivateJoin> {
        self.join.as_ref()
    }

    /// The cells of a committed program's static table, which a joined claim
    /// weighs after the trace's.
    pub fn static_cells(&self) -> usize {
        let geometry = self
            .checked
            .static_geometry()
            .filter(|_| self.join.is_some());
        geometry.map_or(0, |geometry| 1 << geometry.packed_variables())
    }

    /// The counting pass over zero stages after a private trace commitment
    /// with zero root and answers.
    pub fn plan(&self) -> Result<Plan, EntryError> {
        let samples = self.schedule.commit_samples();
        let commitment = ([0; 32], vec![F128::default(); samples]);
        let transcript = ShapeReplayTranscript::new();
        let mut counting = Counting::default();
        let zeros = (&vec![0; self.stage_allowance][..], 0);
        // The replay transcript prices no grind, so this pass skips the
        // round nonces and its end is not the end of the stages.
        let nonce = [0; NONCE_BYTES];
        let _ = self.read(&nonce, commitment, zeros, transcript, &mut counting)?;
        Ok(counting.finish().map_err(ResidualError::from)?)
    }

    /// The rows that the stages of `bytes` record against `plan`, this front's
    /// plan, for a proof within [`Self::ceiling`] whose header and `context`
    /// declare this front's program, row, statement and shape.
    pub fn rows(
        &self,
        plan: &Plan,
        bytes: &[u8],
        context: &Context<'_>,
    ) -> Result<Recorded, EntryError> {
        let header = inspect(bytes, context)?;
        Ok(self.record_header(plan, bytes, context, header)?.0)
    }

    /// Verifies the body of a proof within [`Self::ceiling`] whose `header`
    /// and `context` declare this front's program, row, statement and shape,
    /// against `plan`, this front's plan, and a committed program's static
    /// table `statics`, the key's in [`verify`].
    pub fn finish(
        &self,
        plan: &Plan,
        bytes: &[u8],
        context: &Context<'_>,
        header: Header<'_>,
        statics: Option<&WhirStaticState>,
    ) -> Result<(), EntryError> {
        let nonce = *header.nonce;
        let (recorded, at, read) = self.record_header(plan, bytes, context, header)?;
        let Read {
            mut transcript,
            trace,
            ..
        } = read;
        let grinds = Grinds::of(recorded.shape())?;
        let rest = bytes.get(at..).unwrap_or_default();
        let len = ResidualProof::len(recorded.shape(), &grinds);
        let segment = rest.get(..len).unwrap_or(rest);
        let proof = ResidualProof::read(segment, at, &recorded, &grinds)?;
        let claims = residual::verify(&recorded, &proof, &grinds, &mut transcript)?;
        let private = recorded.relation().layout.num_pads + recorded.cells().count();
        let shape = (
            self.checked.trace_exponent().get().into(),
            context.metadata.geometry.log_K_bytecode(),
        );
        let coordinates = Coordinates::new(&self.schedule, shape, private)?;
        let coordinates = coordinates.with_statics(self.static_cells());
        let start = at + len;
        let opening = rest.get(len..).unwrap_or_default();
        with_stream(opening, start, |mut stream| -> Result<(), EntryError> {
            let obligations = plan.obligations();
            let joint = opening::submit(
                claims,
                obligations,
                coordinates,
                &mut transcript,
                |_: &_, bits| Ok::<_, EntryError>(stream.nonce(Some(bits))?.map(u64::from)),
            )?;
            let u = stream.values()?;
            let packing = joint.pack(u, &mut transcript, |_: &_, bits| {
                Ok::<_, EntryError>(stream.nonce(Some(bits))?.map(u64::from))
            })?;
            let [a] = stream.values()?;
            let packed = packing.bind(a, &mut transcript);
            let claim = |eta| {
                let (sigma, weights) = packed.claim(eta);
                JointClaim { sigma, weights }
            };
            let tail = self
                .join
                .as_ref()
                .map_or(0, |join| join.tail().levels().len());
            let tags = join_tags(&nonce, tail);
            let join = self.join.as_ref().map(|join| (join, &tags[..], statics));
            let opened = PrivateTrace::open(vec![trace], join, &mut stream, claim, &mut transcript);
            opened.map_err(WhirError::into_verifier)?;
            Ok(stream.finish()?)
        })
    }

    /// The rows that the stages record against `plan`, the residual's offset
    /// and the read stages.
    fn record_header(
        &self,
        plan: &Plan,
        bytes: &[u8],
        context: &Context<'_>,
        header: Header<'_>,
    ) -> Result<(Recorded, usize, Read<BinaryJoltVerifierTranscript<'static>>), EntryError> {
        let checked = &self.checked;
        if self.row.digest() != context.row.digest() || self.program != context.program {
            return Err(DomainError::Context("registration").into());
        }
        let records = checked.records().map_err(BinaryJoltVerifierError::from)?;
        let shape = (checked.trace_exponent(), checked.log_K_ram());
        if (header.log_T, usize::from(header.log_K_ram)) != shape
            || header.reservations != records.reservations()
            || context.statement != checked.statement()
        {
            return Err(DomainError::Context("shape").into());
        }
        check_length(bytes.len(), self.ceiling(header.body_offset)?)?;
        let transcript = SessionTranscript::from_session(&execution(&header, context)?);
        let set = u8::try_from(self.row.fields().parameter_set);
        let frame = Frame {
            component_set: set.map_err(|_| invalid(DomainError::Context("parameter set")))?,
            answers: self.schedule.commit_samples(),
        };
        let body = bytes.get(header.body_offset..).unwrap_or_default();
        let (root, answers, stages) = read_frame(body, bytes.len(), Some(frame))?;
        let (answers, _) = answers.as_chunks::<FIELD_BYTES>();
        let field = |a: &[u8; FIELD_BYTES]| F128::from_raw(u128::from_le_bytes(*a));
        let trace = (*root, answers.iter().map(field).collect());
        let at = bytes.len() - stages.len();
        let stages = (stages.get(..self.stage_allowance).unwrap_or(stages), at);
        let mut rows = Recording::new(plan).map_err(ResidualError::from)?;
        let read = self.read(header.nonce, trace, stages, transcript, &mut rows)?;
        let residual = ResidualProof::len(plan.shape(), &Grinds::of(plan.shape())?);
        let total = self.total(header.body_offset, read.end, residual)?;
        check_length(bytes.len(), total)?;
        let recorded = rows.finish().map_err(ResidualError::from)?;
        Ok((recorded, at + read.end, read))
    }

    /// The bytes of a proof whose body starts at `body`, given those of its
    /// stages and its residual: the aligned header, the frame of `C(trace)`,
    /// the stages, the residual and the opening section.
    fn total(&self, body: usize, stages: usize, residual: usize) -> Result<u64, EntryError> {
        let trace = BackendWireBound::private(&self.schedule, self.join.as_ref());
        let trace = trace.map_err(|_| length())?;
        let parts = [
            u64::try_from(body).ok(),
            Some(2),
            Some(trace.framed_commitment_bytes),
            u64::try_from(stages).ok(),
            u64::try_from(residual).ok(),
            Some(trace.framed_opening_bytes),
        ];
        let sum = parts.into_iter().try_fold(0u64, |s, p| s.checked_add(p?));
        Ok(sum.ok_or_else(length)?)
    }

    /// Binds the private trace commitment, then reads the stages that start
    /// at `at` over `domain`, through the last draw before the openings, with
    /// `end` the bytes of the stages.
    fn read<T: SessionTranscript, D: StageDomain>(
        &self,
        nonce: &[u8; NONCE_BYTES],
        commitment: ([u8; 32], Vec<F128>),
        (stages, at): (&[u8], usize),
        mut transcript: T,
        domain: &mut D,
    ) -> Result<Read<T>, EntryError> {
        let (row, schedule) = (self.row, self.schedule.clone());
        let state = bind_trace(row, schedule, nonce, commitment, &mut transcript)
            .map_err(|error| BinaryJoltVerifierError::CommitPhase(Box::new(error)))?;
        let trace = TraceCommitment::new(transcript, state);
        let checked = &self.checked;
        let read = with_stream(stages, at, |stream| {
            let replayed = replay_bound_stages_in(checked, trace, stream, domain);
            replayed.map(|r| Read {
                end: r.stream.position() - at,
                transcript: r.transcript,
                trace: r.trace,
            })
        })?;
        Ok(read)
    }
}

/// The stages read by [`Front::read`]: the transcript after them, their
/// bytes and the trace commitment's state.
struct Read<T> {
    transcript: T,
    end: usize,
    trace: PrivateTrace,
}

/// The join of the trace on `schedule` with a committed key's static table of
/// `geometry`, which needs at least 5 variables and a trace that folds the
/// static table's 3 at level 0.
fn committed_join(
    schedule: &Schedule,
    geometry: StaticGeometry,
) -> Result<PrivateJoin, EntryError> {
    let (mu_s, first) = (geometry.packed_variables(), schedule.levels().first());
    let k = first.map_or(0, |level| level.k);
    if mu_s < 5 {
        return Err(OpeningError::StaticWidth(mu_s).into());
    }
    if k != 3 {
        return Err(OpeningError::TraceWidth(k).into());
    }
    Ok(schedule.committed_join(mu_s).map_err(opening_error)?)
}

fn opening_error(error: WhirError) -> BinaryJoltVerifierError {
    BinaryJoltVerifierError::Opening(Box::new(error))
}

fn length() -> BinaryJoltVerifierError {
    ProofDecodeError::Length.into()
}

#[cfg(test)]
mod tests;
