use super::ProvingBackend;
use crate::error::BinaryJoltProverError;
use crate::stages::memory::advice;
use binary_jolt_arith::ROW_WORDS;
use binary_jolt_pcs::{
    commit::{commit_with_parameters, ProverState},
    open::{open, open_stream},
};
use binary_jolt_transcript::{event::Sends, schedule::Output};
use binary_jolt_verifier::{
    advice::{
        reduction::AdviceReductionProof, AdviceError, AdviceIdentity, AdviceRegion,
        AdvisedExecutionBinding, CheckedAdvisedExecution,
    },
    commitment::{BitsCommitmentScheme, BitsOpening},
    error::BinaryJoltVerifierError,
    proof::write_staged_header,
    stages::{memory::prefix::host, reduce::cycles::columns::ColumnsClaim},
    statement::CheckedInputs,
    transcript::PreparedTranscript,
    whir::wire::{WhirCommitment, WhirOpeningProof},
};
use common::jolt_device::MemoryLayout;
use jolt_field::F128;
use std::{any::Any, iter, sync::Arc};

pub(super) enum ProofHeader<'a> {
    Execution(Option<AdvisedExecutionBinding<'a>>),
    Staged(&'a [u8]),
}

/// Ordinary proofs use a unit carrier, so no advice state crosses commitment.
pub(super) trait ProverAdvice {
    fn header(&self) -> ProofHeader<'_>;
    fn bind_identity<S: BitsCommitmentScheme, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        set: u8,
        transcript: &mut T,
    ) -> Result<(), BinaryJoltVerifierError>;
    fn into_committed(self) -> AdviceSource;
}

impl ProverAdvice for () {
    fn header(&self) -> ProofHeader<'_> {
        ProofHeader::Execution(None)
    }

    fn bind_identity<S: BitsCommitmentScheme, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        _: u8,
        _: &mut T,
    ) -> Result<(), BinaryJoltVerifierError> {
        Ok(checked.preprocessing().check_advice_profile(false)?)
    }

    fn into_committed(self) -> AdviceSource {
        AdviceSource::Absent
    }
}

/// Validate the standalone context before committing or opening any rows.
pub(super) struct StagedHeader(Vec<u8>);

impl StagedHeader {
    pub(super) fn new<S: BitsCommitmentScheme>(
        checked: &CheckedInputs<'_, S>,
    ) -> Result<Self, BinaryJoltProverError> {
        let mut bytes = Vec::new();
        write_staged_header(checked, &mut bytes)?;
        Ok(Self(bytes))
    }
}

impl ProverAdvice for StagedHeader {
    fn header(&self) -> ProofHeader<'_> {
        ProofHeader::Staged(&self.0)
    }

    fn bind_identity<S: BitsCommitmentScheme, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        set: u8,
        transcript: &mut T,
    ) -> Result<(), BinaryJoltVerifierError> {
        ().bind_identity(checked, set, transcript)
    }

    fn into_committed(self) -> AdviceSource {
        AdviceSource::Absent
    }
}

/// The advice of a zero-knowledge genesis: its rows over the layout's whole capacity, whose
/// region every proof shares, and its actual length, which only the prefix column `z` holds.
#[derive(Clone)]
pub struct HiddenAdvice {
    region: AdviceRegion,
    rows: Arc<[[u64; ROW_WORDS]]>,
    length: u64,
}

impl HiddenAdvice {
    /// The advice `bytes` within `layout`'s capacity.
    pub fn new(layout: &MemoryLayout, bytes: &[u8]) -> Result<Self, AdviceError> {
        let region = AdviceRegion::new(layout, layout.max_untrusted_advice_size)?;
        if bytes.is_empty() || bytes.len() as u64 > region.capacity_bytes() {
            return Err(AdviceError::Region);
        }
        let length = bytes.len() as u64;
        let mut rows = vec![[0_u64; ROW_WORDS]; 1 << region.geometry().log_rows];
        let bytes = bytes.iter().copied().chain(iter::repeat(0));
        let mut bytes = bytes.take(rows.len() * ROW_WORDS * 8);
        for word in rows.as_flattened_mut() {
            *word = u64::from_le_bytes(std::array::from_fn(|_| bytes.next().unwrap_or(0)));
        }
        Ok(Self {
            region,
            rows: Arc::from(rows),
            length,
        })
    }

    /// Whether `layout` gives this advice its region.
    pub(crate) fn fits(&self, layout: &MemoryLayout) -> bool {
        let region = AdviceRegion::new(layout, layout.max_untrusted_advice_size);
        region.is_ok_and(|region| region == self.region)
    }

    pub fn rows(&self) -> &[[u64; ROW_WORDS]] {
        &self.rows
    }

    /// The region's capacity in bytes.
    pub fn capacity(&self) -> u64 {
        self.region.capacity_bytes()
    }

    /// The advice's length in bytes.
    pub fn length(&self) -> u64 {
        self.length
    }

    /// The nonzero words with their addresses.
    pub(crate) fn words(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        let start = self.region.start_word();
        let words = self.rows.as_flattened().iter().copied().enumerate();
        words
            .filter(|&(_, word)| word != 0)
            .map(move |(offset, word)| (start + offset as u64, word))
    }
}

impl ProverAdvice for Option<HiddenAdvice> {
    fn header(&self) -> ProofHeader<'_> {
        ProofHeader::Execution(None)
    }

    /// The kind-8 instance binds a zero-knowledge genesis's identity.
    fn bind_identity<S: BitsCommitmentScheme, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        set: u8,
        transcript: &mut T,
    ) -> Result<(), BinaryJoltVerifierError> {
        match self {
            Some(_) => Ok(()),
            None => ().bind_identity(checked, set, transcript),
        }
    }

    fn into_committed(self) -> AdviceSource {
        self.map_or(AdviceSource::Absent, AdviceSource::Hidden)
    }
}

/// Shared genesis replay data. Imported chunks retain only their checked public context.
#[derive(Clone)]
pub(crate) struct AdviceReplay {
    identity: AdviceIdentity,
    rows: Arc<[[u64; ROW_WORDS]]>,
}

enum CommittedSource {
    Host(AdviceReplay),
    Resident {
        identity: AdviceIdentity,
        generation: u64,
    },
}

impl CommittedSource {
    fn identity(&self) -> &AdviceIdentity {
        match self {
            Self::Host(replay) => replay.identity(),
            Self::Resident { identity, .. } => identity,
        }
    }

    fn into_identity(self) -> AdviceIdentity {
        match self {
            Self::Host(replay) => replay.identity,
            Self::Resident { identity, .. } => identity,
        }
    }

    fn replay(&self) -> Option<&AdviceReplay> {
        match self {
            Self::Host(replay) => Some(replay),
            Self::Resident { .. } => None,
        }
    }

    fn rows(&self) -> &[[u64; ROW_WORDS]] {
        match self {
            Self::Host(replay) => &replay.rows,
            Self::Resident { .. } => &[],
        }
    }

    fn generation(&self) -> Option<u64> {
        match self {
            Self::Host(_) => None,
            Self::Resident { generation, .. } => Some(*generation),
        }
    }
}

pub(crate) struct CommittedAdvice {
    source: CommittedSource,
    state: AdviceCommitmentState,
}

/// Device-resident genesis advice binding its canonical identity, non-zero
/// generation, and opaque device oracle together without host replay rows.
pub struct ResidentAdviceCommitment {
    identity: AdviceIdentity,
    generation: u64,
    state: AdviceCommitmentState,
}

impl ResidentAdviceCommitment {
    pub fn new(
        identity: AdviceIdentity,
        generation: u64,
        state: AdviceCommitmentState,
    ) -> Result<Self, AdviceError> {
        if generation == 0 || !matches!(state, AdviceCommitmentState::Device(_)) {
            return Err(AdviceError::Identity);
        }
        Ok(Self {
            identity,
            generation,
            state,
        })
    }

    pub fn identity(&self) -> &AdviceIdentity {
        &self.identity
    }

    pub fn generation(&self) -> u64 {
        self.generation
    }

    pub fn state(&self) -> &AdviceCommitmentState {
        &self.state
    }

    pub fn into_parts(self) -> (AdviceIdentity, u64, AdviceCommitmentState) {
        (self.identity, self.generation, self.state)
    }
}

/// The genesis oracle retained from the advice commitment to its opening.
pub enum AdviceCommitmentState {
    Host(Box<ProverState>),
    Device(Box<dyn Any + Send + Sync>),
}

/// The checked region and local points of the genesis RAM reduction.
pub struct AdviceReductionRequest<'a> {
    pub region: AdviceRegion,
    pub rows: &'a [[u64; ROW_WORDS]],
    pub address: &'a [F128],
    pub bit: &'a [F128],
}

pub(super) fn commit<T: PreparedTranscript>(
    region: AdviceRegion,
    rows: &Arc<[[u64; ROW_WORDS]]>,
    transcript: &mut T,
) -> Result<(WhirCommitment, AdviceCommitmentState), AdviceError> {
    let (commitment, state) = commit_with_parameters(
        region.geometry(),
        region.parameters()?,
        AdviceRegion::OPENING,
        rows,
        transcript,
    )?;
    Ok((commitment, AdviceCommitmentState::Host(Box::new(state))))
}

pub(super) fn reduce<T: PreparedTranscript>(
    state: &AdviceCommitmentState,
    request: AdviceReductionRequest<'_>,
    transcript: &mut T,
) -> Result<(AdviceReductionProof, ColumnsClaim), AdviceError> {
    match state {
        AdviceCommitmentState::Host(_) => Ok(advice::prove(
            &request.region,
            request.rows,
            request.address,
            request.bit,
            transcript,
        )?),
        AdviceCommitmentState::Device(_) => Err(AdviceError::Identity),
    }
}

pub(super) fn reduce_stream<T: PreparedTranscript, E: Sends<F128>>(
    state: &AdviceCommitmentState,
    request: AdviceReductionRequest<'_>,
    sink: (&mut T, &mut Output, &mut E),
) -> Result<(F128, ColumnsClaim), AdviceError> {
    match state {
        AdviceCommitmentState::Host(_) => Ok(advice::prove_stream(
            &request.region,
            request.rows,
            request.address,
            request.bit,
            sink,
        )?),
        AdviceCommitmentState::Device(_) => Err(AdviceError::Identity),
    }
}

pub(super) fn open_committed_stream<T: PreparedTranscript>(
    state: AdviceCommitmentState,
    opening: &BitsOpening<'_>,
    transcript: &mut T,
    wire: &mut Output,
) -> Result<(), AdviceError> {
    match state {
        AdviceCommitmentState::Host(state) => Ok(open_stream(*state, opening, transcript, wire)?),
        AdviceCommitmentState::Device(_) => Err(AdviceError::Identity),
    }
}

pub(super) fn open_committed<T: PreparedTranscript>(
    state: AdviceCommitmentState,
    opening: &BitsOpening<'_>,
    transcript: &mut T,
) -> Result<WhirOpeningProof, AdviceError> {
    match state {
        AdviceCommitmentState::Host(state) => Ok(open(*state, opening, transcript)?),
        AdviceCommitmentState::Device(_) => Err(AdviceError::Identity),
    }
}

pub(crate) struct GenesisAdvice {
    source: CommittedAdvice,
    context: Arc<CheckedAdvisedExecution>,
}

impl ProverAdvice for GenesisAdvice {
    fn header(&self) -> ProofHeader<'_> {
        ProofHeader::Execution(Some(self.context.binding()))
    }

    fn bind_identity<S: BitsCommitmentScheme, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        set: u8,
        transcript: &mut T,
    ) -> Result<(), BinaryJoltVerifierError> {
        Ok(self
            .context
            .bind_chunk(checked, set, self.context.binding(), transcript)?)
    }

    fn into_committed(self) -> AdviceSource {
        AdviceSource::Genesis(Box::new(self))
    }
}

impl CommittedAdvice {
    pub(crate) fn new<T: PreparedTranscript>(
        layout: &MemoryLayout,
        bytes: &[u8],
    ) -> Result<Self, AdviceError> {
        Self::new_using::<T, _>(layout, bytes, |region, rows, transcript| {
            commit(region, rows, transcript)
        })
    }

    pub(crate) fn new_with_backend<T: PreparedTranscript>(
        layout: &MemoryLayout,
        bytes: &[u8],
        backend: &impl ProvingBackend,
    ) -> Result<Self, BinaryJoltProverError> {
        Self::new_using::<T, _>(layout, bytes, |region, rows, transcript| {
            backend.commit_advice(region, rows, transcript)
        })
    }

    fn new_using<T: PreparedTranscript, E: From<AdviceError>>(
        layout: &MemoryLayout,
        bytes: &[u8],
        commit: impl FnOnce(
            AdviceRegion,
            &Arc<[[u64; ROW_WORDS]]>,
            &mut T,
        ) -> Result<(WhirCommitment, AdviceCommitmentState), E>,
    ) -> Result<Self, E> {
        let _span = tracing::info_span!("rv64i.advice.commit").entered();
        let region = AdviceRegion::new(layout, bytes.len() as u64)?;
        let mut rows = vec![[0_u64; ROW_WORDS]; 1 << region.geometry().log_rows];
        let words = rows.as_flattened_mut();
        let (chunks, tail) = bytes.as_chunks::<8>();
        for (word, &chunk) in words.iter_mut().zip(chunks) {
            *word = u64::from_le_bytes(chunk);
        }
        if !tail.is_empty() {
            let mut packed = [0; 8];
            packed[..tail.len()].copy_from_slice(tail);
            *words.get_mut(chunks.len()).ok_or(AdviceError::Region)? = u64::from_le_bytes(packed);
        }
        let rows = Arc::from(rows);
        let mut transcript: T = region.commit_session()?;
        let (commitment, state) = commit(region, &rows, &mut transcript)?;
        let identity = AdviceIdentity::new(region, commitment)?;
        Ok(Self {
            source: CommittedSource::Host(AdviceReplay { identity, rows }),
            state,
        })
    }

    pub(crate) fn from_resident(resident: ResidentAdviceCommitment) -> Result<Self, AdviceError> {
        let (identity, generation, state) = resident.into_parts();
        if generation == 0 || !matches!(state, AdviceCommitmentState::Device(_)) {
            return Err(AdviceError::Identity);
        }
        Ok(Self {
            source: CommittedSource::Resident {
                identity,
                generation,
            },
            state,
        })
    }

    pub(crate) fn replay(&self) -> Option<AdviceReplay> {
        self.source.replay().cloned()
    }

    pub(crate) fn genesis(
        self,
        context: Arc<CheckedAdvisedExecution>,
    ) -> Result<GenesisAdvice, AdviceError> {
        if context.identity() != self.source.identity()
            || matches!(self.source, CommittedSource::Resident { generation: 0, .. })
        {
            return Err(AdviceError::Identity);
        }
        Ok(GenesisAdvice {
            source: self,
            context,
        })
    }

    pub(super) fn single<S: BitsCommitmentScheme>(
        self,
        checked: &CheckedInputs<'_, S>,
        set: u8,
        cap: u32,
    ) -> Result<GenesisAdvice, BinaryJoltVerifierError> {
        let context =
            CheckedAdvisedExecution::single(checked, cap, set, self.source.identity().clone())?;
        Ok(self.genesis(Arc::new(context))?)
    }
}

/// Computes the protected advice identity committed by the genesis transcript.
pub fn advice_identity(layout: &MemoryLayout, bytes: &[u8]) -> Result<AdviceIdentity, AdviceError> {
    use super::BinaryJoltTranscript;

    Ok(CommittedAdvice::new::<BinaryJoltTranscript>(layout, bytes)?
        .source
        .into_identity())
}

impl AdviceReplay {
    pub(crate) fn identity(&self) -> &AdviceIdentity {
        &self.identity
    }

    pub(crate) fn words(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        let region = self.identity.region();
        self.rows
            .as_flattened()
            .iter()
            .copied()
            .take(region.byte_length().div_ceil(8) as usize)
            .enumerate()
            .filter(|&(_, word)| word != 0)
            .map(move |(offset, word)| (region.start_word() + offset as u64, word))
    }
}

impl GenesisAdvice {
    pub(super) fn context(&self) -> &CheckedAdvisedExecution {
        &self.context
    }

    pub(super) fn replay(&self) -> Option<&AdviceReplay> {
        self.source.source.replay()
    }
}

/// Imported chunks carry only the common public statement.
pub(crate) struct ImportedAdvice {
    context: Arc<CheckedAdvisedExecution>,
}

impl ImportedAdvice {
    pub(crate) fn new(context: Arc<CheckedAdvisedExecution>) -> Self {
        Self { context }
    }
}

impl ProverAdvice for ImportedAdvice {
    fn header(&self) -> ProofHeader<'_> {
        ProofHeader::Execution(Some(self.context.binding()))
    }

    fn bind_identity<S: BitsCommitmentScheme, T: PreparedTranscript>(
        &self,
        checked: &CheckedInputs<'_, S>,
        set: u8,
        transcript: &mut T,
    ) -> Result<(), BinaryJoltVerifierError> {
        if !checked.role().has_input() {
            return Err(AdviceError::Admission.into());
        }
        Ok(self
            .context
            .bind_chunk(checked, set, self.context.binding(), transcript)?)
    }

    fn into_committed(self) -> AdviceSource {
        AdviceSource::Imported
    }
}

pub(super) enum AdviceSource {
    Absent,
    Genesis(Box<GenesisAdvice>),
    Imported,
    Hidden(HiddenAdvice),
}

impl AdviceSource {
    /// The bit `z` and the packed byte of each of the `A` bytes of a genesis
    /// whose row runs the advice host: `z` marks the region's bytes. A resident
    /// source, whose bytes stay on the device, is refused.
    pub(super) fn prefix<S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
    ) -> Result<Option<Vec<[F128; 2]>>, AdviceError> {
        let (region, rows, length) = match self {
            Self::Genesis(source) => {
                let region = source.context().identity().region();
                let replay = source.replay().ok_or(AdviceError::Identity);
                (
                    region,
                    replay.map(|replay| &replay.rows),
                    region.byte_length(),
                )
            }
            Self::Hidden(advice) => (advice.region, Ok(&advice.rows), advice.length),
            Self::Absent | Self::Imported => return Ok(None),
        };
        let Some(region) = host(checked, Some(region)) else {
            return Ok(None);
        };
        let bytes = (rows?.as_flattened().iter()).flat_map(|w| w.to_le_bytes());
        let length = length as usize;
        let pack =
            |(i, byte): (usize, u8)| [u128::from(i < length), byte.into()].map(F128::from_raw);
        let bytes = bytes
            .chain(iter::repeat(0))
            .take(region.capacity_bytes() as usize);
        Ok(Some(bytes.enumerate().map(pack).collect()))
    }

    pub(super) fn reduce_stream<T: PreparedTranscript, B: ProvingBackend>(
        self,
        backend: &B,
        address: &[F128],
        bit: &[F128],
        transcript: &mut T,
        wire: &mut Output,
        sends: &mut B::Sink,
    ) -> Result<StreamAdvice, BinaryJoltProverError> {
        let source = match self {
            Self::Genesis(source) => source,
            Self::Hidden(advice) => {
                let _span = tracing::info_span!("rv64i.advice.reduction").entered();
                let (region, rows) = (advice.region, &advice.rows);
                let reduced =
                    advice::prove_stream(&region, rows, address, bit, (transcript, wire, sends));
                return Ok(StreamAdvice::Hidden(reduced.map_err(AdviceError::from)?.0));
            }
            Self::Absent | Self::Imported => return Ok(StreamAdvice::Absent),
        };
        let _span = tracing::info_span!("rv64i.advice.reduction").entered();
        let committed = source.source;
        let generation = committed.source.generation();
        let (evaluation, claim) = backend.reduce_advice_stream_for_generation(
            &committed.state,
            generation,
            AdviceReductionRequest {
                region: committed.source.identity().region(),
                rows: committed.source.rows(),
                address,
                bit,
            },
            transcript,
            wire,
            sends,
        )?;
        Ok(StreamAdvice::Clear(Box::new(PendingAdvice {
            state: committed.state,
            generation,
            evaluation,
            claim,
        })))
    }
}

pub(super) struct PendingAdvice {
    state: AdviceCommitmentState,
    generation: Option<u64>,
    evaluation: F128,
    claim: ColumnsClaim,
}

/// A genesis's reduced advice: none, a clear claim that the advice opening proves, or the
/// evaluation of a zero-knowledge genesis, whose joint opening proves its claim.
pub(super) enum StreamAdvice {
    Absent,
    Clear(Box<PendingAdvice>),
    Hidden(F128),
}

impl StreamAdvice {
    pub(super) fn genesis_evaluation(&self) -> Option<F128> {
        match self {
            Self::Absent => None,
            Self::Clear(pending) => Some(pending.evaluation),
            Self::Hidden(evaluation) => Some(*evaluation),
        }
    }

    pub(super) fn open_stream<T: PreparedTranscript, B: ProvingBackend>(
        self,
        backend: &B,
        transcript: &mut T,
        wire: &mut Output,
        sends: &mut B::Sink,
    ) -> Result<(), BinaryJoltProverError> {
        if let Self::Clear(pending) = self {
            let pending = *pending;
            let _span = tracing::info_span!("rv64i.advice.opening").entered();
            backend.open_advice_stream_for_generation(
                pending.state,
                pending.generation,
                &pending.claim.opening(),
                transcript,
                wire,
                sends,
            )?;
        }
        Ok(())
    }
}
