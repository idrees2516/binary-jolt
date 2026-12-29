//! Ordered proving over shared packed witnesses and the nine kernel registries.
//!
//! [`prove_admitted_in`] is the general entry and takes the [`ProvingBackend`]
//! explicitly, in every build. [`prove_wide`], [`prove_owned`],
//! [`prove_with_untrusted_advice_in`] and the integer transcript entry take it
//! too. The statement-only conveniences ([`prove`], [`prove_with_parameters`],
//! [`prove_with_untrusted_advice`] and the test-utils variants) prove with
//! [`CpuBackend`].
mod admission;
pub(crate) mod advice;
use advice::ProverAdvice;
pub use advice::{advice_identity, HiddenAdvice};
pub mod backend;
#[cfg(not(target_os = "zkvm"))]
use crate::stages::link::keccak::framework::KeccakChain;
pub use backend::{
    ClearSends, CpuBackend, CpuKernels, FrontTicket, FrontTicketKey, FrontTicketMeta,
    LinearTraceRequest, ProvingBackend, ResidentRowHandle, SinkBackend, StageSink, TraceCommit,
    TraceOpeningRequest, TraceRows,
};
#[cfg(not(target_os = "zkvm"))]
pub use backend::{IntegerRun, SharedBitzAdapter, SharedBitzSource};
pub mod bigint;
pub(crate) mod execution;
#[cfg(test)]
use admission::admit;
use admission::AdmittedFamily;
pub use admission::{admit_resident_statement, ResidentAdmissionSpec, WitnessAdmission};
#[cfg(any(test, feature = "test-utils"))]
pub use admission::{family_commitment, CommittedFamily};
use execution::ProofExecution;

mod descriptor;
pub use descriptor::PendingAdviceCommit;
#[cfg(all(feature = "test-utils", not(target_os = "zkvm")))]
pub mod mutant;

#[cfg(feature = "test-utils")]
use crate::commitment::driver::VerifierSetup;
use crate::key::{ProverStatic, StaticBytecode};
use crate::optimized::source::SourcePreparation;
use crate::plane::clear_spare_columns;
use crate::{
    backend::BinaryJoltBackend,
    commitment::{driver::BitsCommitmentDriver, BitsCommitmentProver, PcsDispatchError},
    error::BinaryJoltProverError,
    family::{BigintRecordSource, FamilyWitness},
    plane::{BinaryJoltPlane, BinaryJoltWitness, DigitWord, InitialRam, TraceRef, WitnessTrace},
    stages::reduce::cycles::family::{prove_columns_stream, FamilyProver},
    state::{
        BinaryProofState, CompleteBytecode, CompleteDeviceBatch, CompleteImage, CompleteTail,
        DeviceBatch, HostMembers, ProofScope, TakeBytecode, TakeHostedOutcomes, TakeImage,
        TakeReadChecks, TakeRouterSlots, TakeRouters, TakeTail,
    },
};
use backend::driver::{DriverBackend, TraceSource};
use binary_jolt_arith::{BitsRow, Bytecode, LOG_SHEET_COLUMNS};
use binary_jolt_kernels::source::trace::TraceGeometry;
#[cfg(feature = "test-utils")]
use binary_jolt_verifier::key::ProgramKey;
use binary_jolt_verifier::{
    admission::descriptor::DomainError,
    commitment::{BitsCommitmentScheme, BitsGeometry, BitsOpening, OpeningRequest, StaticOpening},
    continuation,
    error::{BinaryJoltVerifierError, ProofDecodeError},
    grinding::VectorProver,
    preprocessing::VerifierPreprocessing,
    program::ProgramShape,
    public::bytecode::HaltSuccessor,
    stages::reduce::cycles::family::FamilyMember,
    statement::{CheckedInputs, Statement},
    transcript::{BinaryJoltTranscript, PreparedTranscript},
    verifier::SheetFold,
};
use jolt_field::F128;
use jolt_kernels::{KernelContext, KernelError};
use std::io::{Error as IoError, ErrorKind};
use std::ops::Deref;
use std::sync::Arc;
use tracing::Span;

/// Shared verifier preprocessing and scheme-specific prover setup for a single program.
pub struct ProverPreprocessing<S: BitsCommitmentDriver> {
    verifier: VerifierPreprocessing<S::Scheme>,
    scheme: S::ProverSetup,
    statics: ProverStatic<S>,
}

impl<S: BitsCommitmentDriver> Deref for ProverPreprocessing<S> {
    type Target = VerifierPreprocessing<S::Scheme>;
    fn deref(&self) -> &Self::Target {
        &self.verifier
    }
}
impl<S: BitsCommitmentDriver> ProverPreprocessing<S> {
    pub fn verifier(&self) -> &VerifierPreprocessing<S::Scheme> {
        &self.verifier
    }

    /// Trace options for the parameter set bound by the selected registration.
    pub fn registered_parameters(&self) -> Result<S::TraceParameters, BinaryJoltProverError> {
        let id = self.admission().selected_row().fields().parameter_set;
        u8::try_from(id)
            .ok()
            .and_then(S::registered_parameters)
            .ok_or_else(|| {
                BinaryJoltVerifierError::Descriptor(DomainError::Unknown("parameter set")).into()
            })
    }

    /// Borrowed program rows, and a committed program's state for static reductions and openings.
    pub fn statics(&self) -> &ProverStatic<S> {
        &self.statics
    }

    pub fn prover_setup(&self) -> &S::ProverSetup {
        &self.scheme
    }

    /// Deliberately pairs foreign verifier key material with this prover's static state.
    #[cfg(feature = "test-utils")]
    pub fn with_foreign_key(self, foreign_key: Arc<ProgramKey<S::Scheme>>) -> Self
    where
        VerifierSetup<S>: Clone,
    {
        Self {
            verifier: VerifierPreprocessing::committed(
                foreign_key,
                self.verifier.scheme().clone(),
                self.verifier.admission(),
            ),
            scheme: self.scheme,
            statics: self.statics,
        }
    }

    fn image_words(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.statics.image.iter().copied()
    }

    /// Initial witness words: public inputs followed by the program image.
    pub fn initial_ram(&self, checked: &CheckedInputs<'_, S::Scheme>) -> Vec<(u64, u64)> {
        checked
            .input_words()
            .iter()
            .copied()
            .chain(self.image_words())
            .collect()
    }
    pub fn bytecode(&self) -> &Bytecode {
        self.statics.bytecode.bytecode()
    }
    pub fn shared_bytecode(&self) -> &StaticBytecode {
        &self.statics.bytecode
    }
}

/// Proves the statement using the reference protocol transcript and the supplied kernel registries.
/// Returns the first witness, batch
/// or commitment error; output agreement is checked by the protocol.
pub fn prove<S: BitsCommitmentDriver>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend<F128>,
) -> Result<Vec<u8>, BinaryJoltProverError> {
    let parameters = preprocessing.registered_parameters()?;
    prove_with_parameters(preprocessing, statement, witness, backend, &parameters)
}

fn prove_cpu<S: BitsCommitmentDriver, T: PreparedTranscript>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend,
    parameters: &S::TraceParameters,
    observe: impl FnMut(&'static str),
) -> Result<(Vec<u8>, T), BinaryJoltProverError> {
    prove_inner(
        preprocessing,
        statement,
        witness,
        None,
        backend,
        (SinkBackend::default(), &mut ClearSends),
        parameters,
        SourcePreparation::Cpu,
        observe,
    )
}

/// Proves with per-proof trace options while reusing the program's static preprocessing.
pub fn prove_with_parameters<S: BitsCommitmentDriver>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend<F128>,
    parameters: &S::TraceParameters,
) -> Result<Vec<u8>, BinaryJoltProverError> {
    prove_cpu::<S, BinaryJoltTranscript>(
        preprocessing,
        statement,
        witness,
        backend,
        parameters,
        |_| {},
    )
    .map(|(proof, _)| proof)
}

/// Proves the checked statement using the witness's RAM exponent and final PC.
/// Checks row count, layout and initial RAM before commitment; public outputs remain protocol obligations.
#[cfg(any(test, feature = "test-utils"))]
pub fn prove_with_transcript<S: BitsCommitmentDriver, T: PreparedTranscript>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend,
) -> Result<(Vec<u8>, T), BinaryJoltProverError> {
    let parameters = preprocessing.registered_parameters()?;
    prove_cpu(
        preprocessing,
        statement,
        witness,
        backend,
        &parameters,
        |_| {},
    )
}

/// Observes phase boundaries on the canonical proving path without changing its transcript.
/// Names are `admit`, `commit`, the batch labels, `open`, `static_open` and `complete`;
/// a public program has no `memory.image` or `static_open`. Each callback starts the named phase;
/// `complete` ends the openings.
#[cfg(any(test, feature = "test-utils"))]
pub fn prove_observed<S: BitsCommitmentDriver>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend,
    observe: impl FnMut(&'static str),
) -> Result<Vec<u8>, BinaryJoltProverError> {
    let parameters = preprocessing.registered_parameters()?;
    prove_cpu::<S, BinaryJoltTranscript>(
        preprocessing,
        statement,
        witness,
        backend,
        &parameters,
        observe,
    )
    .map(|(proof, _)| proof)
}

/// Proves on the CPU with every sent element passed through `sends`, which
/// returns what the proof writes and the transcript binds.
#[cfg(any(test, feature = "test-utils"))]
pub fn prove_with_sends<S: BitsCommitmentProver, E: StageSink>(
    preprocessing: &ProverPreprocessing<S>,
    statement: &Statement,
    witness: &BinaryJoltWitness,
    backend: &BinaryJoltBackend,
    sends: &mut E,
) -> Result<Vec<u8>, BinaryJoltProverError> {
    prove_inner::<S, BinaryJoltTranscript, E>(
        preprocessing,
        statement,
        witness,
        None,
        backend,
        (&SinkBackend::default(), sends),
        &preprocessing.registered_parameters()?,
        SourcePreparation::Cpu,
        |_| {},
    )
    .map(|(proof, _)| proof)
}

mod entry;
mod genesis;
pub(crate) use entry::prove_cpu_owned;
use entry::prove_inner;
pub use entry::{
    prove_admitted_in, prove_owned, prove_staged, prove_wide, prove_with_front,
    prove_with_untrusted_advice, prove_with_untrusted_advice_in,
};
pub(crate) use execution::bridged::prove_integer_admitted;
#[cfg(feature = "test-utils")]
pub use genesis::prove_admitted_imported;
pub(crate) use genesis::{
    prove_admitted_imported_owned, prove_admitted_with_advice, prove_admitted_with_advice_owned,
};

/// Commits device-resident rows owned by [`ResidentRowHandle`] through the
/// backend's private commitment entry without constructing host `BitsRow`
/// buffers, `SourcePreparation::Cpu`, or `TraceRows::Host`.
pub fn commit_resident_cut<S: BitsCommitmentProver, T: PreparedTranscript, B: ProvingBackend>(
    preprocessing: &ProverPreprocessing<S>,
    checked: &CheckedInputs<'_, S>,
    parameters: &S::TraceParameters,
    rows: ResidentRowHandle,
    proving: &B,
    transcript: &mut T,
) -> Result<(S::Commitment, B::Oracle<S>), BinaryJoltProverError> {
    if checked.preprocessing().program().binding_digest()
        != preprocessing.verifier().program().binding_digest()
    {
        return Err(BinaryJoltProverError::Device(Box::new(IoError::new(
            ErrorKind::InvalidInput,
            "resident commit preprocessing disagrees with checked inputs",
        ))));
    }
    let geometry = BitsGeometry {
        log_rows: checked.families().placement().log_rows(),
    };
    let commit = TraceCommit::<S> {
        setup: &preprocessing.scheme,
        suite: preprocessing.hash_suite(),
        parameters,
        geometry,
        trace_opening: checked.trace_opening(),
    };
    proving
        .commit_resident_trace(commit, rows, transcript)
        .map_err(|error| BinaryJoltProverError::Scheme(Box::new(error)))
}

/// Routes a device-resident [`ResidentRowHandle`] through the strict front
/// adapter, enforcing admitted chain ticks, non-host residency, and
/// [`IntegerRun::validate_front`].
#[cfg(not(target_os = "zkvm"))]
pub fn prove_resident_front<S: BitsCommitmentScheme, T: PreparedTranscript>(
    checked: &CheckedInputs<'_, S>,
    handle: &ResidentRowHandle,
    proving: &impl ProvingBackend,
    transcript: &mut T,
    chains: Option<(&mut KeccakChain<'_>, &mut VectorProver)>,
) -> Result<IntegerRun, BinaryJoltProverError> {
    let (plan, auxiliary) = if checked.bigint_plan().is_some() {
        (checked.bigint_plan(), checked.bigint_auxiliary())
    } else if checked.families().integer_placement().is_some() {
        let prepared = checked.prepared_integer()?;
        (prepared.plan(), prepared.auxiliary())
    } else {
        (None, None)
    };
    ProofExecution::prove_resident_front(
        checked, handle, plan, auxiliary, proving, transcript, chains,
    )
}

fn proof_preamble<S: BitsCommitmentDriver, T: PreparedTranscript>(
    checked: &CheckedInputs<'_, S::Scheme>,
    parameters: &S::TraceParameters,
) -> Result<T, BinaryJoltProverError> {
    tracing::info_span!("rv64i.preamble")
        .in_scope(|| {
            binary_jolt_verifier::bitz::placement::commit_preamble::<S::Scheme, T>(
                checked,
                S::transcript_parameter_set(parameters),
            )
        })
        .map_err(|error| BinaryJoltVerifierError::from(error).into())
}

/// Commits and proves an admitted trace; admission has fixed its digit width.
#[expect(
    clippy::too_many_arguments,
    reason = "the admitted inputs of `prove_inner`, passed through unchanged"
)]
fn prove_typed<S: BitsCommitmentDriver, T: PreparedTranscript, D: DigitWord, E: StageSink>(
    preprocessing: &ProverPreprocessing<S>,
    checked: CheckedInputs<'_, S::Scheme>,
    log_K_ram: u8,
    trace: TraceRef<'_, D>,
    family: Option<FamilyWitness>,
    backend: &BinaryJoltBackend<F128, D>,
    (proving, sends): (impl DriverBackend<S, E>, &mut E),
    parameters: &S::TraceParameters,
    preparation: SourcePreparation,
    mut observe: impl FnMut(&'static str),
) -> Result<(Vec<u8>, T), BinaryJoltProverError> {
    ProofExecution::new(preparation).run(|execution| {
        prove_in_execution(
            preprocessing,
            checked,
            log_K_ram,
            trace,
            family.as_ref().map(|family| (family, None)),
            backend,
            (proving, sends),
            parameters,
            execution,
            None,
            &mut observe,
        )
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "checked proof inputs and the owning execution"
)]
fn prove_in_execution<
    S: BitsCommitmentDriver,
    T: PreparedTranscript,
    D: DigitWord,
    E: StageSink,
>(
    preprocessing: &ProverPreprocessing<S>,
    checked: CheckedInputs<'_, S::Scheme>,
    log_K_ram: u8,
    trace: TraceRef<'_, D>,
    admitted_family: Option<AdmittedFamily<'_>>,
    backend: &BinaryJoltBackend<F128, D>,
    (proving, sends): (impl DriverBackend<S, E>, &mut E),
    parameters: &S::TraceParameters,
    execution: &ProofExecution,
    transcript: Option<T>,
    observe: impl FnMut(&'static str),
) -> Result<(Vec<u8>, T), BinaryJoltProverError> {
    prove_in_execution_with(
        preprocessing,
        checked,
        log_K_ram,
        trace,
        admitted_family,
        backend,
        (proving, sends),
        parameters,
        execution,
        (transcript, None),
        (),
        observe,
    )
}

struct ResidentBigintGuard<'a, B: ProvingBackend> {
    backend: &'a B,
    proof: ProofScope,
}

impl<B: ProvingBackend> Drop for ResidentBigintGuard<'_, B> {
    fn drop(&mut self) {
        self.backend.release_bigint_resident(self.proof);
    }
}

/// Writes the bytes of a proof before its stages and commits its trace rows on
/// the transcript, returning those bytes and the trace state.
type Written = (Vec<u8>, CrossingRecords);
type Front<'a, T, O> =
    Box<dyn FnOnce(&Arc<[BitsRow]>, &mut T) -> Result<(Written, O), BinaryJoltProverError> + 'a>;

#[expect(
    clippy::too_many_arguments,
    reason = "checked proof inputs and the owning execution"
)]
fn prove_in_execution_with<
    S: BitsCommitmentDriver,
    T: PreparedTranscript,
    D: DigitWord,
    E: StageSink,
    B: DriverBackend<S, E>,
>(
    preprocessing: &ProverPreprocessing<S>,
    checked: CheckedInputs<'_, S::Scheme>,
    log_K_ram: u8,
    trace: TraceRef<'_, D>,
    admitted_family: Option<AdmittedFamily<'_>>,
    backend: &BinaryJoltBackend<F128, D>,
    (dispatch, sends): (B, &mut E),
    parameters: &S::TraceParameters,
    execution: &ProofExecution,
    (transcript, front): (Option<T>, Option<Front<'_, T, B::Oracle>>),
    advice: impl ProverAdvice,
    mut observe: impl FnMut(&'static str),
) -> Result<(Vec<u8>, T), BinaryJoltProverError> {
    let proving = dispatch.backend();
    proving.check_configuration(checked.layout().configuration())?;
    if !checked.role().has_output()
        && !HaltSuccessor::ends_at(
            preprocessing.bytecode(),
            checked.final_pc(),
            checked.statement().device.panic,
        )
    {
        return Err(BinaryJoltVerifierError::FinalPcNotHalt {
            final_pc: checked.final_pc(),
        }
        .into());
    }
    let (family, admitted_rows) = admitted_family.map_or((None, None), |(f, r)| (Some(f), r));
    let trace_setup = tracing::info_span!("rv64i.trace_setup").entered();
    let initialized_rows = match (family, admitted_rows) {
        (Some(family), None)
            if matches!(
                family.bigint_source(),
                Some(BigintRecordSource::Resident(_))
            ) && checked.families().integer_placement().is_none()
                && checked.families().binary().is_empty()
                && checked.families().keccak_ports().is_empty() =>
        {
            None
        }
        (Some(family), None) => Some(family.committed_trace(trace, checked.families())?),
        _ => None,
    };
    let relaid = match &initialized_rows {
        Some(rows) => trace.with_relayout_rows(checked.layout(), Arc::clone(rows))?,
        None => trace.relayout(checked.layout())?,
    };
    let trace = relaid
        .as_ref()
        .map_or(trace, |relaid| relaid.trace_ref(trace));
    drop(trace_setup);
    // Unentered lifetime spans preserve the existing stage-root paths.
    let source_through_slots = tracing::info_span!("rv64i.source_through_router_slots");
    // The producer needs unique ownership of admitted rows after sealing.
    let family_rows = admitted_rows.or(initialized_rows.as_ref());
    // CPU stages borrow the native prefix. Clear stale spare columns if a
    // previously family-carrying witness is re-proved with no family.
    let trace_rows: Option<Arc<[BitsRow]>> =
        if family_rows.is_none() && trace.plane_view().has_family_columns {
            let _clear = tracing::info_span!("rv64i.trace.clear").entered();
            let view = trace.plane_view();
            let mut clean: Arc<[BitsRow]> = view.host_bits()?.to_vec().into();
            clear_spare_columns(Arc::make_mut(&mut clean), view.layout(), view.cycle_count());
            Some(clean)
        } else {
            None
        };
    let trace = match (&trace_rows, family_rows) {
        (Some(rows), _) => trace.with_host_bits(rows),
        (None, Some(rows)) => trace.with_native_prefix(rows)?,
        (None, None) => trace,
    };
    let witness = trace.plane_view();
    let log_rows = checked.log_T()
        + if family.is_some() {
            checked.families().placement().log_committed_sheets()
        } else {
            checked.layout().log_sheets()
        };
    let mut transcript =
        transcript.map_or_else(|| proof_preamble::<S, T>(&checked, parameters), Ok)?;
    advice.bind_identity(
        &checked,
        S::transcript_parameter_set(parameters),
        &mut transcript,
    )?;
    let geometry = BitsGeometry { log_rows };
    observe("commit");
    let setup = tracing::info_span!("rv64i.proof_state").entered();
    let mut straddle_res = Ok(None);
    let mut proof_state = rayon::in_place_scope(|scope| {
        if let Some(family) = family {
            scope.spawn(|_| straddle_res = family.straddle_counts().map(|c| Some(Arc::new(c))));
        }
        let (_, shapes) = preprocessing.statics.route_shapes(
            trace.replay().layout(),
            checked.layout(),
            checked.families().has_straddle_load(),
        )?;
        let state = preprocessing
            .statics
            .proof_state_with_shapes(trace, shapes)
            .map(|state| state.with_preparation(execution.preparation.clone()));
        #[cfg(feature = "test-utils")]
        let state =
            state.and_then(|state| execution.preparation.step_fault("setup").map(|()| state));
        state.map_err(|error| BinaryJoltProverError::Prover(error.into()))
    })?;
    proof_state.straddle_present = checked.families().straddle_records().map(|c| c.is_some());
    if let Some(straddle_counts) =
        straddle_res.map_err(|error| BinaryJoltProverError::Prover(error.into()))?
    {
        proof_state.straddle_counts = straddle_counts;
    }
    drop(setup);
    let rows = witness
        .bits
        .host()
        .map_err(|error| BinaryJoltProverError::Prover(error.into()))?;
    let scope = proof_state.proof_scope();
    let _bigint = checked
        .families()
        .has_bigint_records()
        .then_some(ResidentBigintGuard {
            backend: proving,
            proof: scope,
        });
    let (start, state) = tracing::info_span!("rv64i.commit").in_scope(|| {
        if let Some(front) = front {
            let ((bytes, classes), state) = front(rows, &mut transcript)?;
            return Ok((Start::Written(bytes, classes), state));
        }
        let replay = proving.prepare_batch_replay(&checked, scope, witness, rows)?;
        let trace_commit = TraceCommit::<S> {
            setup: &preprocessing.scheme,
            suite: preprocessing.hash_suite(),
            parameters,
            geometry,
            trace_opening: checked.trace_opening(),
        };
        tracing::info_span!("commit.pcs")
            .in_scope(|| {
                dispatch.commit(
                    &checked,
                    trace_commit,
                    TraceSource {
                        rows,
                        trace,
                        rects: if family.is_some() {
                            checked.families().placement().rects()
                        } else {
                            &[]
                        },
                        replay,
                    },
                    &mut transcript,
                )
            })
            .map(|(bits, state)| (Start::Clear(bits), state))
            .map_err(|error| BinaryJoltProverError::Scheme(Box::new(error)))
    })?;
    let state = if checked.continuation().is_some() {
        dispatch.defer(state)
    } else {
        state
    };
    let setup = tracing::info_span!("rv64i.setup").entered();
    let mut kernels = KernelContext::<_, _, BinaryJoltPlane, _>::with_plane(
        backend,
        Box::new(witness),
        proof_state,
    );
    let family = FamilyInput::prepare(family, family_rows)?;
    drop(setup);
    let proved = prove_batches(
        preprocessing,
        &checked,
        &mut kernels,
        transcript,
        state,
        geometry,
        (
            log_K_ram,
            witness.final_pc,
            start,
            witness.initial_ram,
            witness.final_ram.as_slice(),
        ),
        witness,
        &mut observe,
        source_through_slots,
        (family, execution),
        advice,
        dispatch,
        sends,
    );
    observe("complete");
    tracing::info_span!("rv64i.kernels_finish").in_scope(|| kernels.finish());
    tracing::info_span!("rv64i.host_locals_drop").in_scope(|| {
        if trace_rows.is_some() || initialized_rows.is_some() || relaid.is_some() {
            execution::defer_drop((trace_rows, initialized_rows, relaid));
        }
    });
    proved
}

mod batches;
pub use batches::records::{classes as crossing_records, CrossingRecords};
pub use batches::stall::column as stall_column;
use batches::Start;
#[cfg(feature = "test-utils")]
pub mod wire_log;
pub use batches::family_inputs::ResidentFamilyHandle;
#[cfg(all(test, feature = "test-utils"))]
pub(crate) use batches::gf as gf_fixture;
use batches::{prove_batches, FamilyInput};

#[cfg(all(test, feature = "test-utils"))]
mod planner_admission_tests;

#[cfg(all(test, feature = "test-utils"))]
#[expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "fixture construction and verification must succeed"
)]
mod tests;

#[cfg(all(test, feature = "test-utils"))]
mod p7_tests;

#[cfg(all(test, feature = "test-utils"))]
mod coverage_tests;
