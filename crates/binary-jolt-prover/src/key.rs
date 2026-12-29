//! Trusted derivation of immutable program keys and their shared static tables, and
//! the prover's rows for a public program.

use crate::commitment::{
    driver::{BitsCommitmentDriver, SchemeError, StaticKey},
    BitsCommitmentProver,
};
use crate::error::BinaryJoltProverError;
use crate::optimized::routers::router_shapes;
use crate::plane::{DigitWord, TraceRef};
use crate::state::BinaryProofState;
use binary_jolt_arith::bytecode::ImageBytecodeError;
use binary_jolt_arith::{
    BitsRow, Bytecode, BytecodeError, Configuration, Layout, LoweringError, ROW_WORDS,
};
use binary_jolt_isa::ProgramError as ElfError;
use binary_jolt_kernels::residency::CpuResidency;
use binary_jolt_kernels::router::shape::RouterShape;
use binary_jolt_kernels::source::layout::TraceLayout;
use binary_jolt_kernels::source::trace::{BytecodeView, BytecodeViewError, TraceGeometry};
use binary_jolt_verifier::admission::descriptor::{
    DescriptorDigest, DomainError, RegistrationDescriptor,
};
use binary_jolt_verifier::admission::Admission;
use binary_jolt_verifier::commitment::{Face, StaticGeometry, StaticWire};
use binary_jolt_verifier::hash_suite::HashSuite;
use binary_jolt_verifier::key::{
    static_transcript_descriptor, zk_key_convention, KeyError, ProgramKey, ProgramMetadata,
};
use binary_jolt_verifier::points::PointsError;
use binary_jolt_verifier::program::{
    describe, encode_bytecode, ProgramDescription, ProgramError, PublicProgram,
};
use binary_jolt_verifier::public::bytecode::packed_bytecode_columns;
#[cfg(feature = "test-utils")]
use binary_jolt_verifier::public::routes::straddle_control_disabled_for_test;
use binary_jolt_verifier::public::routes::RouteTensors;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use jolt_field::{JoltField, F128};
use jolt_kernels::KernelError;
use jolt_riscv::SourceInstruction;
use std::convert::Infallible;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use thiserror::Error;

/// Canonical decoded program and nonzero image words, relative to the layout's lowest address.
pub struct ProgramSource<'a> {
    pub instructions: &'a [SourceInstruction],
    pub entry_pc: u64,
    pub image: &'a [(u64, u64)],
    pub layout: &'a Layout,
}

/// Cached lane route tensors and router shapes for one `(TraceLayout, Layout, straddle_load)` key.
pub type CachedRoutes = (Arc<RouteTensors>, Arc<[RouterShape]>);
type RouteCacheEntry = ((Layout, Layout, bool), CachedRoutes);

#[derive(Default)]
pub(crate) struct RouteCache(Mutex<Vec<RouteCacheEntry>>);

impl RouteCache {
    fn lock(&self) -> MutexGuard<'_, Vec<RouteCacheEntry>> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    pub(crate) fn is_warm(&self, columns: &TraceLayout, layout: &Layout, load: bool) -> bool {
        #[cfg(feature = "test-utils")]
        if straddle_control_disabled_for_test() {
            return true;
        }
        let key = (columns.layout(), layout, load);
        self.lock().iter().any(|((t, d, l), _)| (t, d, *l) == key)
    }

    fn get_or_build<E>(
        &self,
        columns: &TraceLayout,
        layout: &Layout,
        load: bool,
        build: impl FnOnce() -> Result<CachedRoutes, E>,
    ) -> Result<CachedRoutes, E> {
        #[cfg(feature = "test-utils")]
        if straddle_control_disabled_for_test() {
            return build();
        }
        let key = (columns.layout(), layout, load);
        let find = |entries: &[RouteCacheEntry]| {
            entries
                .iter()
                .find(|((t, d, l), _)| (t, d, *l) == key)
                .map(|(_, v)| v.clone())
        };
        if let Some(hit) = find(&self.lock()) {
            return Ok(hit);
        }
        let built = build()?;
        let mut cache = self.lock();
        if let Some(hit) = find(&cache) {
            return Ok(hit);
        }
        cache.push(((key.0.clone(), key.1.clone(), key.2), built.clone()));
        Ok(built)
    }

    fn shapes(
        columns: &TraceLayout,
        layout: &Layout,
        routes: &RouteTensors,
    ) -> Result<Arc<[RouterShape]>, KernelError<F128>> {
        tracing::info_span!("router.shapes")
            .in_scope(|| router_shapes(columns, layout, routes))
            .map(Into::into)
    }

    pub(crate) fn route_shapes(
        &self,
        columns: &TraceLayout,
        layout: &Layout,
        load: bool,
    ) -> Result<CachedRoutes, BinaryJoltProverError> {
        self.get_or_build(columns, layout, load, || {
            let routes = Arc::new(RouteTensors::lane(layout, load)?);
            let shapes = Self::shapes(columns, layout, &routes)
                .map_err(|error| BinaryJoltProverError::Prover(error.into()))?;
            Ok((routes, shapes))
        })
    }
}

/// Immutable preprocessing shared by proofs of one program.
/// Proofs borrow the rows, retained scheme state and witness bytecode. A committed
/// program's rows are the whole static table and its scheme state is present; a public
/// program's rows are its encoded bytecode and it has no scheme state.
pub struct ProverStatic<S: BitsCommitmentDriver> {
    pub rows: Arc<Vec<BitsRow>>,
    pub state: Option<S::StaticProverState>,
    pub bytecode: StaticBytecode,
    pub(crate) image: Arc<Vec<(u64, u64)>>,
    pub(crate) routes: RouteCache,
}

/// A program's bytecode and its column-major view, built together once so a
/// witness cannot pair a view with another program. Witness constructors take
/// this handle and never rebuild the view. The CPU provers and a device
/// preparation read the same view under every configuration.
#[derive(Clone, Debug)]
pub struct StaticBytecode {
    bytecode: Arc<Bytecode>,
    view: Option<Arc<BytecodeView<CpuResidency>>>,
}

impl StaticBytecode {
    /// Builds the host view; rejects failed column allocations.
    pub fn new(bytecode: impl Into<Arc<Bytecode>>) -> Result<Self, BytecodeViewError<Infallible>> {
        let bytecode = bytecode.into();
        let view = Arc::new(BytecodeView::host(&bytecode)?);
        Ok(Self {
            bytecode,
            view: Some(view),
        })
    }

    /// Scout-only handle carrying only the decoded bytecode without building
    /// host trace columns. Must never be used to construct a proving witness.
    pub(crate) fn scout_only(bytecode: Arc<Bytecode>) -> Self {
        Self {
            bytecode,
            view: None,
        }
    }

    pub fn bytecode(&self) -> &Arc<Bytecode> {
        &self.bytecode
    }

    /// The column view of this program, under every configuration. A device
    /// stage that reads its register column or the `rv64i` trace words checks
    /// the configuration before it runs.
    pub(crate) fn view(&self) -> Option<&Arc<BytecodeView<CpuResidency>>> {
        self.view.as_ref()
    }

    /// Whether `view` is this program's view.
    #[cfg(test)]
    pub(crate) fn has_view(&self, view: &Arc<BytecodeView<CpuResidency>>) -> bool {
        self.view.as_ref().is_some_and(|v| Arc::ptr_eq(v, view))
    }
}

#[derive(Clone)]
#[cfg_attr(feature = "allocative", derive(allocative::Allocative))]
pub(crate) struct StaticRows {
    rows: Arc<Vec<BitsRow>>,
    bytecode_rows: usize,
    #[cfg_attr(feature = "allocative", allocative(skip))]
    configuration: Configuration,
}

impl StaticRows {
    pub(crate) fn bytecode_rows(&self) -> Option<&[BitsRow]> {
        self.rows.get(..self.bytecode_rows)
    }

    pub(crate) fn bytecode_columns<F: JoltField>(
        &self,
        point: &[F],
    ) -> Result<Vec<F>, PointsError> {
        let rows = self.bytecode_rows().ok_or(PointsError::Dimension {
            expected: self.bytecode_rows,
            actual: self.rows.len(),
        })?;
        packed_bytecode_columns(rows, point, self.configuration)
    }

    /// Shares rows `offset..offset + len` of the retained table without copying them.
    pub(crate) fn image(&self, offset: usize, len: usize) -> Result<ImageRows, PointsError> {
        ImageRows::new(Arc::clone(&self.rows), offset, len)
    }
}

/// The image face of the static rows, range-checked at construction.
#[cfg_attr(feature = "allocative", derive(allocative::Allocative))]
pub(crate) struct ImageRows {
    rows: Arc<Vec<BitsRow>>,
    offset: usize,
    len: usize,
}

impl ImageRows {
    pub(crate) fn new(
        rows: Arc<Vec<BitsRow>>,
        offset: usize,
        len: usize,
    ) -> Result<Self, PointsError> {
        if rows.get(offset..offset + len).is_none() {
            return Err(PointsError::Dimension {
                expected: offset + len,
                actual: rows.len(),
            });
        }
        Ok(Self { rows, offset, len })
    }

    pub(crate) fn rows(&self) -> &[BitsRow] {
        &self.rows[self.offset..self.offset + self.len]
    }
}

impl<S: BitsCommitmentDriver> ProverStatic<S> {
    /// Shares a public program's encoded bytecode rows; nothing is committed.
    pub(crate) fn public(
        program: &PublicProgram,
        bytecode: Arc<Bytecode>,
    ) -> Result<Self, ProgramKeyError<SchemeError<S>>> {
        Self::new(
            bytecode,
            clone_image(program.image())?,
            Arc::clone(program.rows()),
            None,
        )
    }

    fn new(
        bytecode: Arc<Bytecode>,
        image: Arc<Vec<(u64, u64)>>,
        rows: Arc<Vec<BitsRow>>,
        state: Option<S::StaticProverState>,
    ) -> Result<Self, ProgramKeyError<SchemeError<S>>> {
        Ok(Self {
            rows,
            state,
            bytecode: static_bytecode(bytecode)?,
            image,
            routes: RouteCache::default(),
        })
    }

    /// Scout-only static handle: retains the bytecode view and image words
    /// without static commitment rows or opening state.
    pub(crate) fn scout_only(bytecode: StaticBytecode, image: Arc<Vec<(u64, u64)>>) -> Self {
        Self {
            rows: Arc::new(Vec::new()),
            state: None,
            bytecode,
            image,
            routes: RouteCache::default(),
        }
    }

    pub(crate) fn from_descriptor_key(
        setup: &S::ProverSetup,
        bytecode: Arc<Bytecode>,
        image: Vec<(u64, u64)>,
        key: &ProgramKey<S::Scheme>,
        descriptor: DescriptorDigest,
        admission: &Admission,
        entry_pc: u64,
    ) -> Result<Self, ProgramKeyError<SchemeError<S>>>
    where
        StaticKey<S>: PartialEq,
    {
        let ProgramDescription {
            metadata,
            program_digest,
        } = describe(&bytecode, &image, entry_pc)?;
        if &metadata != key.metadata() {
            return Err(ProgramKeyError::CachedMetadata);
        }
        if &program_digest != key.program_digest() {
            return Err(ProgramKeyError::CachedProgram);
        }
        let transcript =
            static_transcript_descriptor(descriptor, &program_digest, &metadata, admission)
                .map_err(|error| ProgramKeyError::Key(error.with_scheme()))?;
        let (static_key, rows, state) = commit_static_rows::<S>(
            setup,
            key.hash_suite(),
            &bytecode,
            &image,
            &metadata,
            transcript,
        )?;
        let row = admission.resolve_row(&descriptor).ok();
        let static_key = row.and_then(|row| static_key.under_convention(zk_key_convention(row)));
        if static_key.as_ref() != Some(key.static_key()) {
            return Err(ProgramKeyError::CachedCommitment);
        }
        Self::new(bytecode, Arc::new(image), rows, Some(state))
    }

    /// Cached `(RouteTensors, Arc<[RouterShape]>)` keyed by
    /// `(columns.layout(), layout, straddle_load)`.
    pub fn route_shapes(
        &self,
        columns: &TraceLayout,
        layout: &Layout,
        straddle_load: bool,
    ) -> Result<CachedRoutes, BinaryJoltProverError> {
        self.routes.route_shapes(columns, layout, straddle_load)
    }

    pub(crate) fn proof_state_with_shapes<D: DigitWord>(
        &self,
        trace: TraceRef<'_, D>,
        shapes: Arc<[RouterShape]>,
    ) -> Result<BinaryProofState<D>, KernelError<F128>> {
        BinaryProofState::with_router_shapes(
            trace,
            shapes,
            Some(StaticRows {
                rows: Arc::clone(&self.rows),
                bytecode_rows: self.bytecode.bytecode().rows().len(),
                configuration: self.bytecode.bytecode().configuration(),
            }),
        )
    }

    /// Starts a proof's state sharing the encoded static rows retained by key derivation.
    /// Batch `memory.image` shares the image face; batch `memory.bytecode` clones the handle without copying or re-encoding the table.
    /// `routes` must be derived from the trace's layout.
    pub fn proof_state<D: DigitWord>(
        &self,
        trace: TraceRef<'_, D>,
        routes: &RouteTensors,
    ) -> Result<BinaryProofState<D>, KernelError<F128>> {
        let replay = trace.replay();
        let layout = trace.plane_view().layout;
        let (_, shapes) = self.routes.get_or_build::<KernelError<F128>>(
            replay.layout(),
            layout,
            routes.straddle_load(),
            || {
                Ok((
                    Arc::new(routes.clone()),
                    RouteCache::shapes(replay.layout(), layout, routes)?,
                ))
            },
        )?;
        self.proof_state_with_shapes(trace, shapes)
    }
}

/// ELF admission or key derivation failed for the scoped advice descriptor.
#[derive(Debug, Error)]
pub enum AdviceKeyError<E> {
    #[error(transparent)]
    Elf(#[from] ElfError),
    #[error(transparent)]
    Key(#[from] ProgramKeyError<E>),
}

/// Invalid source contents or failure to derive their static commitment.
#[derive(Debug, PartialEq, Eq, Error)]
pub enum ProgramKeyError<E = Infallible> {
    #[error(transparent)]
    ImageBytecode(#[from] ImageBytecodeError),
    #[error(transparent)]
    Bytecode(BytecodeError),
    #[error("instruction family {family} is absent from the configuration")]
    AbsentFamily { family: u16 },
    #[error(transparent)]
    Program(#[from] ProgramError),
    #[error("static bytecode columns have inconsistent dimensions")]
    Columns,
    #[error("static table allocation failed")]
    Allocation,
    #[error(transparent)]
    Key(#[from] KeyError<E>),
    #[error("static commitment failed")]
    Commitment(#[source] E),
    #[error("cached program key metadata differs from the supplied program")]
    CachedMetadata,
    #[error("cached program key digest differs from the supplied program digest")]
    CachedProgram,
    #[error("cached program key commitment differs from the supplied program commitment")]
    CachedCommitment,
}

impl<E> From<BytecodeError> for ProgramKeyError<E> {
    fn from(error: BytecodeError) -> Self {
        if let BytecodeError::Lowering(LoweringError::AbsentFamily { family }) = error {
            Self::AbsentFamily { family }
        } else {
            Self::Bytecode(error)
        }
    }
}

type DerivedProgram<S, D = S> = (ProgramKey<S>, ProverStatic<D>);

/// Raw instructions and image words cannot establish ELF section permissions or overlap.
pub(crate) fn check_raw_source<E>(row: &RegistrationDescriptor) -> Result<(), KeyError<E>> {
    if row.requires_advice_envelope() {
        return Err(KeyError::Descriptor(DomainError::Context(
            "advised ELF admission required",
        )));
    }
    Ok(())
}

/// Derives the program digest, static commitment and reusable key from the program itself.
/// The verifier or its trusted preprocessing pipeline runs this once per program and profile.
/// Cache keys are identified by their key digest: lookup by program digest and profile must also
/// select and check the expected metadata through `ProgramKey::metadata`. Decoding does not make
/// a key trusted; its root must be locally re-derived or supplied by that trusted pipeline.
pub fn derive_program_key<S: BitsCommitmentProver>(
    setup: &S::ProverSetup,
    program: &ProgramSource<'_>,
    admission: &Admission,
) -> Result<DerivedProgram<S>, ProgramKeyError<S::Error>> {
    derive_program_key_with_driver::<S>(setup, program, admission)
}

/// Derives the verifier scheme's key and the driver's reusable proving state.
pub fn derive_program_key_with_driver<S: BitsCommitmentDriver>(
    setup: &S::ProverSetup,
    program: &ProgramSource<'_>,
    admission: &Admission,
) -> Result<DerivedProgram<S::Scheme, S>, ProgramKeyError<SchemeError<S>>> {
    let row = admission.selected_row();
    check_raw_source(row)?;
    let bytecode = Arc::new(Bytecode::preprocess(program.instructions, program.layout)?);
    derive_from_bytecode_descriptor(
        setup,
        bytecode,
        clone_image(program.image)?,
        row.digest(),
        admission,
        program.entry_pc,
    )
}

fn clone_image<E>(words: &[(u64, u64)]) -> Result<Arc<Vec<(u64, u64)>>, ProgramKeyError<E>> {
    let mut image = Vec::new();
    image
        .try_reserve_exact(words.len())
        .map_err(|_| ProgramKeyError::Allocation)?;
    image.extend_from_slice(words);
    Ok(Arc::new(image))
}

pub(crate) fn derive_from_bytecode_descriptor<S: BitsCommitmentDriver>(
    setup: &S::ProverSetup,
    bytecode: Arc<Bytecode>,
    image: impl Into<Arc<Vec<(u64, u64)>>>,
    digest: DescriptorDigest,
    admission: &Admission,
    entry_pc: u64,
) -> Result<DerivedProgram<S::Scheme, S>, ProgramKeyError<SchemeError<S>>> {
    let image = image.into();
    let ProgramDescription {
        metadata,
        program_digest,
    } = describe(&bytecode, &image, entry_pc)?;
    ProgramKey::<S::Scheme>::check_descriptor_context(digest, &metadata, admission)?;
    let suite = admission.selected_row().hash_suite();
    let transcript = static_transcript_descriptor(digest, &program_digest, &metadata, admission)
        .map_err(|error| ProgramKeyError::Key(error.with_scheme()))?;
    let (static_key, rows, state) =
        commit_static_rows::<S>(setup, suite, &bytecode, &image, &metadata, transcript)?;
    let key = ProgramKey::new_descriptor(
        S::verifier_setup(setup),
        digest,
        program_digest,
        metadata,
        static_key,
        admission,
    )?;
    Ok((key, ProverStatic::new(bytecode, image, rows, Some(state))?))
}

type StaticCommit<S> = (
    StaticKey<S>,
    Arc<Vec<BitsRow>>,
    <S as BitsCommitmentDriver>::StaticProverState,
);

fn commit_static_rows<S: BitsCommitmentDriver>(
    setup: &S::ProverSetup,
    suite: HashSuite,
    bytecode: &Bytecode,
    image: &[(u64, u64)],
    metadata: &ProgramMetadata,
    mut transcript: BinaryJoltTranscript,
) -> Result<StaticCommit<S>, ProgramKeyError<SchemeError<S>>> {
    let rows = fill_static_rows(metadata.geometry, metadata.image_start, image, |rows| {
        encode_bytecode(bytecode, rows)
    })?;
    let (static_key, state) =
        S::commit_static(setup, suite, metadata.geometry, &rows, &mut transcript)
            .map_err(ProgramKeyError::Commitment)?;
    #[cfg(feature = "test-utils")]
    jolt_transcript::record_static_transcript(binary_jolt_transcript::inspect_prover_lane_work(
        &transcript,
    ));
    Ok((static_key, rows, state))
}

fn fill_static_rows<E>(
    geometry: StaticGeometry,
    image_start: u64,
    image: &[(u64, u64)],
    encode: impl FnOnce(&mut [BitsRow]) -> Result<(), ProgramError>,
) -> Result<Arc<Vec<BitsRow>>, ProgramKeyError<E>> {
    let count = 1usize << geometry.table().log_rows;
    let mut rows = Vec::new();
    rows.try_reserve_exact(count)
        .map_err(|_| ProgramKeyError::Allocation)?;
    rows.resize(count, BitsRow::default());
    encode(&mut rows)?;
    let image_offset = geometry.face_offset(Face::Image);
    for &(index, value) in image {
        // for_image_words bounds this offset below 2^26, which fits usize.
        let word = (index - image_start) as usize;
        rows[image_offset + word / ROW_WORDS][word % ROW_WORDS] = value;
    }
    // Only the small Arc header uses the infallible allocator; moving the Vec
    // retains the one table allocation guarded by try_reserve_exact above.
    Ok(Arc::new(rows))
}

pub(crate) fn static_bytecode<E>(
    bytecode: Arc<Bytecode>,
) -> Result<StaticBytecode, ProgramKeyError<E>> {
    StaticBytecode::new(bytecode).map_err(|error| match error {
        BytecodeViewError::Configuration { configuration } => {
            ProgramKeyError::Program(ProgramError::Configuration { configuration })
        }
        BytecodeViewError::Allocation => ProgramKeyError::Allocation,
        BytecodeViewError::BufferShape => ProgramKeyError::Columns,
        BytecodeViewError::Residency(never) => match never {},
    })
}

#[cfg(all(test, not(target_os = "zkvm")))]
mod port_fixture {
    use super::{fill_static_rows, ProgramKeyError};
    use crate::commitment::transparent::{TransparentBits, TransparentError};
    use binary_jolt_arith::BitsRow;
    use binary_jolt_verifier::program::PortProgram;
    use binary_jolt_verifier::transcript::{BinaryJoltTranscript, Digest256};

    /// The fixture retains only the challenge after absorbing the static table.
    /// Its tagged encoding has no registered transparent key's row-aligned length.
    #[derive(Debug, PartialEq, Eq)]
    pub(super) struct PortStaticCommitment([u8; 32]);

    impl PortStaticCommitment {
        pub(super) fn commit(
            program: &PortProgram<'_>,
        ) -> Result<Self, ProgramKeyError<TransparentError>> {
            let rows = fill_static_rows(
                program.geometry(),
                program.image_start(),
                program.image(),
                |rows| program.encode_bytecode(rows),
            )?;
            Self::from_rows(program, &rows).map_err(ProgramKeyError::Commitment)
        }

        pub(super) fn from_rows(
            program: &PortProgram<'_>,
            rows: &[BitsRow],
        ) -> Result<Self, TransparentError> {
            let mut transcript = BinaryJoltTranscript::new_with_seed(
                &(*b"binary-jolt/port-fixture/test/v1").into(),
                &Digest256(*program.program_digest()),
                [0; 32],
            );
            TransparentBits::absorb_static_rows(program.geometry(), rows, &mut transcript)?;
            Ok(Self(transcript.verifier_message()))
        }

        pub(super) fn write(&self, out: &mut Vec<u8>) {
            out.extend_from_slice(b"port/v1");
            out.extend_from_slice(&self.0);
        }
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "invalid fixtures fail the enclosing test"
)]
pub(crate) mod tests;
