//! Inputs shared by the CPU and device proving backends.

use super::*;
use crate::bitz::exponent::Stream;

/// Opaque, non-cloneable handle to device-resident prepared rows and views
/// passed across the prover/device boundary without host `BitsRow` storage.
pub struct ResidentRowHandle {
    payload: Box<dyn Any + Send + Sync>,
}

impl Debug for ResidentRowHandle {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_struct("ResidentRowHandle").finish_non_exhaustive()
    }
}

impl ResidentRowHandle {
    pub fn new<T: Any + Send + Sync + 'static>(payload: T) -> Self {
        Self {
            payload: Box::new(payload),
        }
    }

    pub fn downcast<T: Any + Send + Sync + 'static>(self) -> Result<Box<T>, Self> {
        self.payload
            .downcast::<T>()
            .map_err(|payload| Self { payload })
    }

    pub fn downcast_ref<T: Any + Send + Sync + 'static>(&self) -> Option<&T> {
        self.payload.downcast_ref::<T>()
    }
}

/// The CPU kernel registry that a proof over digit word `D` hands each
/// [`ProvingBackend`] method.
pub type CpuKernels<'a, D> =
    KernelContext<'a, F128, BinaryJoltBackend<F128, D>, BinaryJoltPlane, BinaryProofState<D>>;

/// The committed trace rows after ingress, typed by where they reside.
pub enum TraceRows<'a, R = ()> {
    /// Exactly the `2^log_rows` packed rows the commit reads, in host memory.
    Host(&'a Arc<[BitsRow]>),
    /// The same rows after a device backend's ingress copied them into its
    /// device memory, carrying the backend's residency token alongside the
    /// host rows kept for CPU stages.
    Resident {
        host: &'a Arc<[BitsRow]>,
        resident: R,
    },
}

impl<'a, R> TraceRows<'a, R> {
    /// The host rows, which every variant keeps.
    pub fn host(&self) -> &'a Arc<[BitsRow]> {
        match self {
            Self::Host(rows) | Self::Resident { host: rows, .. } => rows,
        }
    }
}

/// The checked geometry of one trace commit, shared by every backend.
pub struct TraceCommit<'a, S: BitsCommitmentDriver> {
    pub setup: &'a S::ProverSetup,
    pub suite: HashSuite,
    pub parameters: &'a S::TraceParameters,
    pub geometry: BitsGeometry,
    pub trace_opening: TraceOpening,
}

/// The two openings the trace oracle answers: the trace alone for a public
/// program, or the trace with the program's static faces when it is committed.
pub enum TraceOpeningRequest<'a, 'q, S: BitsCommitmentDriver> {
    Public(&'a BitsOpening<'q>),
    Committed {
        trace: &'a BitsOpening<'q>,
        static_state: &'a S::StaticProverState,
        statics: &'a StaticOpening<'q>,
    },
}

/// A trace opening request and the linear equations its opening proves with
/// it. A request converted from [`TraceOpeningRequest`] has none.
pub struct LinearTraceRequest<'a, 'q, S: BitsCommitmentDriver> {
    pub request: TraceOpeningRequest<'a, 'q, S>,
    pub equations: LinearEquations<'q>,
}

impl<'a, 'q, S: BitsCommitmentDriver> From<TraceOpeningRequest<'a, 'q, S>>
    for LinearTraceRequest<'a, 'q, S>
{
    fn from(request: TraceOpeningRequest<'a, 'q, S>) -> Self {
        Self {
            request,
            equations: LinearEquations::empty(),
        }
    }
}

/// Trace and upstream claims for the memory read checks.
pub struct MemoryReadInputs<'a> {
    #[cfg(not(target_os = "zkvm"))]
    pub port_prefix: Option<&'a OwnedPortPrefix>,
    pub witness: BinaryWitnessView<'a>,
    pub router_slots: &'a RouterSlotsBatchOutput,
    pub router_cycles: &'a RouterCyclesBatchOutput,
    pub memory: Option<RamMemoryRead<F128>>,
}

/// Trace, upstream claims, and continuation inputs for the memory value checks.
pub struct MemoryValueInputs<'a> {
    pub witness: BinaryWitnessView<'a>,
    pub router_slots: &'a RouterSlotsBatchOutput,
    pub memory_read: &'a MemoryReadBatchOutput,
    pub memory_image: Option<&'a MemoryImageBatchOutput>,
    pub snapshots: &'a SnapshotEvaluations,
    pub advice: AdvisedRam,
}

/// Trace and upstream claims for bytecode address reduction.
pub struct MemoryBytecodeInputs<'a> {
    pub witness: BinaryWitnessView<'a>,
    pub router_slots: &'a RouterSlotsBatchOutput,
    pub router_cycles: &'a RouterCyclesBatchOutput,
    pub memory_read: &'a MemoryReadBatchOutput,
    pub memory_value: &'a MemoryValueBatchOutput,
    pub bigint_lanes: Option<BigintLaneClaims>,
    /// A zero-knowledge row's stall read `p(r_3)`.
    pub stall: Option<F128>,
}

/// Trace and upstream claims for the terminal cycle reduction.
pub struct ReduceCyclesInputs<'a> {
    pub witness: BinaryWitnessView<'a>,
    pub router_slots: &'a RouterSlotsBatchOutput,
    pub router_cycles: &'a RouterCyclesBatchOutput,
    pub memory_read: &'a MemoryReadBatchOutput,
    pub memory_value: &'a MemoryValueBatchOutput,
    pub memory_bytecode: &'a MemoryBytecodeBatchOutput,
    pub bridge: Option<BitsColumnClaim<F128>>,
}

/// Scoped chain and vector cursor access for shared BitZ/Keccak ticks.
#[cfg(not(target_os = "zkvm"))]
pub(crate) trait SharedChainAccess {
    fn has_shared_ticks(&self) -> bool;

    fn with_chain(
        &mut self,
        run: &mut dyn FnMut(
            &mut KeccakChain<'_>,
            &mut VectorProver,
        ) -> Result<IntegerRun, BinaryJoltProverError>,
    ) -> Result<IntegerRun, BinaryJoltProverError>;
}

#[cfg(not(target_os = "zkvm"))]
impl SharedChainAccess for (&mut KeccakChain<'_>, &mut VectorProver) {
    fn has_shared_ticks(&self) -> bool {
        self.0.has_shared_ticks()
    }

    fn with_chain(
        &mut self,
        run: &mut dyn FnMut(
            &mut KeccakChain<'_>,
            &mut VectorProver,
        ) -> Result<IntegerRun, BinaryJoltProverError>,
    ) -> Result<IntegerRun, BinaryJoltProverError> {
        run(self.0, self.1)
    }
}

/// Witness source carried by [`SharedBitzAdapter`].
#[cfg(not(target_os = "zkvm"))]
#[non_exhaustive]
pub enum SharedBitzSource<'a> {
    Prepared(&'a IntegerSlot),
    Bigint {
        rows: &'a [BigintRows],
        witness: &'a BinaryJoltWitness,
    },
    /// Device-resident prepared source without host witness tables.
    Resident(&'a ResidentRowHandle),
}

/// Scoped adapter pairing an arithmetic source with an optional shared-tick
/// Keccak chain and protected vector cursor.
#[cfg(not(target_os = "zkvm"))]
pub struct SharedBitzAdapter<'a> {
    source: SharedBitzSource<'a>,
    chain: Option<&'a mut dyn SharedChainAccess>,
}

#[cfg(not(target_os = "zkvm"))]
impl<'a> SharedBitzAdapter<'a> {
    pub(crate) fn new(
        source: SharedBitzSource<'a>,
        chain: Option<&'a mut dyn SharedChainAccess>,
    ) -> Self {
        Self { source, chain }
    }

    /// Constructs a resident-source adapter with no host witness tables.
    pub fn resident(handle: &'a ResidentRowHandle) -> Self {
        Self {
            source: SharedBitzSource::Resident(handle),
            chain: None,
        }
    }

    pub fn source(&self) -> &SharedBitzSource<'a> {
        &self.source
    }

    pub fn resident_handle(&self) -> Option<&'a ResidentRowHandle> {
        match self.source {
            SharedBitzSource::Resident(handle) => Some(handle),
            SharedBitzSource::Prepared(_) | SharedBitzSource::Bigint { .. } => None,
        }
    }

    pub fn has_shared_ticks(&self) -> bool {
        self.chain
            .as_ref()
            .is_some_and(|chain| chain.has_shared_ticks())
    }

    /// Runs a device-resident BitZ closure inside this adapter's shared-Keccak
    /// ticked envelope (`prove_ticked_resident_deferred`), exposing the live
    /// [`SharedKeccakDriver`] in verifier tick order.
    pub fn with_shared_keccak<T: PreparedTranscript>(
        self,
        transcript: &mut T,
        sends: &mut dyn Sends<F128>,
        prove: impl FnOnce(
            &mut T,
            &mut VectorProver,
            Option<&mut dyn SharedKeccakDriver>,
        ) -> Result<IntegerRun, BinaryJoltProverError>,
    ) -> Result<IntegerRun, BinaryJoltProverError> {
        let Some(chain) = self.chain else {
            return Err(BinaryJoltProverError::Device(Box::new(IoError::new(
                ErrorKind::InvalidInput,
                "shared Keccak adapter carries no chain",
            ))));
        };
        let mut prove = Some(prove);
        chain.with_chain(&mut |keccak, vectors| {
            let prove = prove.take().ok_or_else(shape)?;
            keccak.prove_ticked_resident_deferred(
                (transcript, vectors),
                |transcript, vectors, driver| prove(transcript, vectors, Some(driver)),
                &mut *sends,
            )
        })
    }

    /// Unwraps the host source and optional chain cursor for the CPU oracle.
    /// Refuses resident handles with a typed error rather than synthesizing host state.
    pub(crate) fn prove_cpu<S: BitsCommitmentScheme, T: PreparedTranscript>(
        self,
        checked: &CheckedInputs<'_, S>,
        proving: &(impl ProvingBackend + ?Sized),
        transcript: &mut T,
        (mut wire, sends): Stream<'_>,
    ) -> Result<IntegerRun, BinaryJoltProverError> {
        match (self.source, self.chain) {
            (SharedBitzSource::Resident(_), _) => {
                Err(BinaryJoltProverError::Device(Box::new(IoError::new(
                    ErrorKind::Unsupported,
                    "CPU backend cannot prove a resident BitZ handle",
                ))))
            }
            (SharedBitzSource::Prepared(slot), Some(chain)) => {
                let prepared = checked.prepared_integer()?;
                chain.with_chain(&mut |keccak, vectors| {
                    IntegerRun::prove_with_backend_stream(
                        slot,
                        prepared,
                        proving,
                        transcript,
                        (wire.as_deref_mut(), &mut *sends),
                        Some((keccak, vectors)),
                    )
                })
            }
            (SharedBitzSource::Prepared(slot), None) => IntegerRun::prove_with_backend_stream(
                slot,
                checked.prepared_integer()?,
                proving,
                transcript,
                (wire, sends),
                None,
            ),
            (SharedBitzSource::Bigint { rows, witness }, Some(chain)) => {
                let rows: &[BigintRows; BIGINT_CLASSES] = rows.try_into().map_err(|_| shape())?;
                chain.with_chain(&mut |keccak, vectors| {
                    IntegerRun::prove_bigint_with_backend_stream(
                        checked,
                        rows,
                        witness,
                        proving,
                        transcript,
                        (wire.as_deref_mut(), &mut *sends),
                        Some((keccak, vectors)),
                    )
                })
            }
            (SharedBitzSource::Bigint { rows, witness }, None) => {
                let rows = rows.try_into().map_err(|_| shape())?;
                IntegerRun::prove_bigint_with_backend_stream(
                    checked,
                    rows,
                    witness,
                    proving,
                    transcript,
                    (wire, sends),
                    None,
                )
            }
        }
    }
}

/// Witness inputs for the arithmetic front. The checked descriptor supplies
/// the schedule and table geometry for the selected input.
#[non_exhaustive]
pub enum BitzInput<'a> {
    /// Prepared native integer records, possibly empty.
    /// Read the plan and layout from [`CheckedInputs::prepared_integer`].
    Prepared(&'a IntegerSlot),
    /// Packed bigint rows by descriptor class, with the native records from the same trace.
    /// Read the plan and layout from [`CheckedInputs::bigint_plan`] and
    /// [`CheckedInputs::bigint_layout`].
    Bigint {
        rows: &'a [BigintRows],
        witness: &'a BinaryJoltWitness,
    },
    /// Scoped front input carrying either a host source with an optional shared
    /// Keccak chain cursor or a device-resident [`ResidentRowHandle`].
    #[cfg(not(target_os = "zkvm"))]
    Shared(SharedBitzAdapter<'a>),
}
