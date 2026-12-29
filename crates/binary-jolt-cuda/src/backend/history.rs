//! Tie submission and opening telemetry to the proof that staged each row lease.
use super::bitz::{
    finish_strict_bigint_slot, invalidate_strict_bigint_slot, BitzError, StrictBigintState,
};
use super::{device, scheme, CudaOracle, CudaResidentRows, CudaSession, History, ProofBinding};
use crate::device::telemetry::{
    self, Execution, Observation, Outcome, Producer, ProofExecution, Stage,
};
use crate::device::whir::FoldedWhirError;
use crate::{CapabilityMiss, DeviceTelemetry};
use binary_jolt_prover::commitment::{BitsCommitmentProver, PcsDispatchError};
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::prover::{TraceOpeningRequest, TraceRows};
use binary_jolt_prover::state::ProofScope;
use binary_jolt_transcript::schedule::Output as WireOutput;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::PreparedTranscript;
use std::fmt::Debug;
use std::sync::{Arc, Mutex, PoisonError, Weak};
use std::thread;
use thiserror::Error;

impl History {
    fn resolve(
        &self,
        matches: impl Fn(&ProofBinding) -> bool,
    ) -> Result<Arc<ProofBinding>, BinaryJoltProverError> {
        let mut found = self
            .bindings
            .iter()
            .filter_map(Weak::upgrade)
            .filter(|binding| matches(binding));
        let binding = found
            .next()
            .ok_or_else(|| device(FoldedWhirError::Binding))?;
        if found.next().is_some() {
            return Err(device(FoldedWhirError::Binding));
        }
        Ok(binding)
    }

    pub(super) fn commit(
        &mut self,
        rows: &TraceRows<'_, CudaResidentRows>,
    ) -> Result<Option<Arc<ProofBinding>>, PcsDispatchError> {
        let thread = thread::current().id();
        let mut matches = self.pending.iter().enumerate().filter(|(_, entry)| {
            entry.thread == thread
                && match rows {
                    TraceRows::Resident { resident, .. } => resident.proof == Some(entry.proof),
                    TraceRows::Host(host) => entry
                        .rows
                        .as_ref()
                        .is_some_and(|rows| rows.ptr_eq(&Arc::downgrade(host))),
                }
        });
        let Some((index, _)) = matches.next() else {
            return Ok(None);
        };
        if matches.next().is_some() {
            return Err(scheme(FoldedWhirError::Binding));
        }
        let binding = Arc::new(self.pending.remove(index));
        self.bindings.retain(|weak| weak.strong_count() != 0);
        self.bindings.push(Arc::downgrade(&binding));
        Ok(Some(binding))
    }
}

fn run_observed<R>(diag: bool, body: impl FnOnce() -> R) -> R {
    #[cfg(any(test, feature = "test-utils"))]
    return telemetry::with_diagnostic(diag, body);
    #[cfg(not(any(test, feature = "test-utils")))]
    {
        let _ = diag;
        body()
    }
}

fn frozen_diagnostic(session: &CudaSession<'_>, active: Option<usize>) -> bool {
    #[cfg(any(test, feature = "test-utils"))]
    return active
        .and_then(|index| {
            session
                .proofs
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .proofs
                .get(index)
                .map(|report| report.diagnostic)
        })
        .unwrap_or_else(|| session.diagnostic());
    #[cfg(not(any(test, feature = "test-utils")))]
    {
        let _ = (session, active);
        false
    }
}

pub(super) fn observe_batch<R, E: Debug>(
    stage: Stage,
    body: impl FnOnce() -> Result<R, E>,
) -> (Result<R, E>, Vec<Execution>) {
    telemetry::observe(stage, Producer::Batch, body)
}

impl CudaSession<'_> {
    #[cfg(any(test, feature = "test-utils"))]
    pub fn executions(&self) -> Vec<ProofExecution> {
        self.proofs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .proofs
            .clone()
    }

    pub(super) fn scoped(
        &self,
        matches: impl Fn(&ProofBinding) -> bool,
    ) -> Result<Self, BinaryJoltProverError> {
        let history = self.proofs.lock().unwrap_or_else(PoisonError::into_inner);
        Ok(Self {
            shared: Arc::clone(&self.shared),
            binding: Some(history.resolve(matches)?),
        })
    }

    pub(super) fn for_proof<S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
    ) -> Result<Self, BinaryJoltProverError> {
        let admission = Arc::downgrade(checked.shared_io());
        self.scoped(|binding| binding.admission.ptr_eq(&admission))
    }

    pub(super) fn bind_scope(&self, scope: ProofScope) -> Result<(), BinaryJoltProverError> {
        let binding = self
            .binding
            .as_ref()
            .ok_or_else(|| device(FoldedWhirError::Binding))?;
        let mut history = self.proofs.lock().unwrap_or_else(PoisonError::into_inner);
        if history
            .bindings
            .iter()
            .filter_map(Weak::upgrade)
            .any(|other| {
                other.proof != binding.proof && history.proofs[other.proof].scope == Some(scope)
            })
        {
            return Err(device(FoldedWhirError::Binding));
        }
        let proof = &mut history.proofs[binding.proof];
        if *proof.scope.get_or_insert(scope) != scope {
            return Err(device(FoldedWhirError::Binding));
        }
        Ok(())
    }

    pub(super) fn run_in_session_mode<R>(&self, body: impl FnOnce() -> R) -> R {
        run_observed(
            frozen_diagnostic(self, self.binding.as_ref().map(|binding| binding.proof)),
            body,
        )
    }

    pub(super) fn track<R, E: Debug>(
        &self,
        stage: Stage,
        body: impl FnOnce() -> Result<R, E>,
    ) -> Result<R, E> {
        self.track_for(
            self.binding.as_ref().map(|binding| binding.proof),
            stage,
            body,
        )
    }

    pub(super) fn track_for<R, E: Debug>(
        &self,
        active: Option<usize>,
        stage: Stage,
        body: impl FnOnce() -> Result<R, E>,
    ) -> Result<R, E> {
        let (result, events) = run_observed(frozen_diagnostic(self, active), || {
            observe_batch(stage, body)
        });
        if let Some(index) = active {
            if let Some(report) = self
                .proofs
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .proofs
                .get_mut(index)
            {
                report.events.extend(events);
            }
        }
        result
    }

    pub(super) fn track_ingress<'a, S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
        stage: impl FnOnce() -> Result<TraceRows<'a, CudaResidentRows>, BinaryJoltProverError>,
    ) -> Result<TraceRows<'a, CudaResidentRows>, BinaryJoltProverError> {
        #[cfg(any(test, feature = "test-utils"))]
        let diag = self.diagnostic();
        #[cfg(not(any(test, feature = "test-utils")))]
        let diag = false;
        let (mut result, events) = run_observed(diag, || observe_batch(Stage::Ingress, stage));
        let mut history = self.proofs.lock().unwrap_or_else(PoisonError::into_inner);
        let proof = history.proofs.len();
        history.proofs.push(ProofExecution {
            #[cfg(any(test, feature = "test-utils"))]
            session: self.session_id(),
            proof,
            cut: checked.continuation().map(|header| header.index()),
            scope: None,
            integer: checked.families().has_integer_records()
                || checked.families().has_bigint_records(),
            image: checked.preprocessing().key().is_some() && !checked.role().has_input(),
            #[cfg(any(test, feature = "test-utils"))]
            diagnostic: diag,
            events,
        });
        if let Ok(rows) = &mut result {
            if let TraceRows::Resident { resident, .. } = rows {
                resident.proof = Some(proof);
            }
            history.pending.retain(|entry| {
                entry.admission.strong_count() != 0
                    && entry
                        .rows
                        .as_ref()
                        .is_some_and(|rows| rows.strong_count() != 0)
            });
            history.pending.push(ProofBinding {
                ram_ports: Default::default(),
                compact_ports: Default::default(),
                rows: Some(Arc::downgrade(rows.host())),
                admission: Arc::downgrade(checked.shared_io()),
                proof,
                #[cfg(any(test, feature = "test-utils"))]
                diagnostic: diag,
                thread: thread::current().id(),
                program: *checked.preprocessing().program().binding_digest(),
                history: Arc::downgrade(&self.proofs),
            });
        }
        result
    }

    pub(super) fn open_tracked<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        setup: &S::ProverSetup,
        oracle: CudaOracle<S>,
        request: TraceOpeningRequest<'_, '_, S>,
        transcript: &mut T,
        wire: &mut WireOutput,
    ) -> Result<(), PcsDispatchError> {
        let resident = matches!(&oracle, CudaOracle::Device(_));
        let mut oracle = oracle;
        let binding = oracle.binding().take();
        let strict = self.is_strict();
        if (strict && binding.is_none())
            || binding
                .as_ref()
                .is_some_and(|binding| !binding.history.ptr_eq(&Arc::downgrade(&self.proofs)))
        {
            return Err(scheme(FoldedWhirError::Binding));
        }
        let history = Arc::clone(&self.proofs);
        let scope = binding.as_ref().and_then(|binding| {
            history
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .proofs[binding.proof]
                .scope
        });
        if ProofScope::opening_scope().is_some_and(|expected| scope != Some(expected)) {
            return Err(scheme(FoldedWhirError::Binding));
        }
        #[cfg(any(test, feature = "test-utils"))]
        let diag = binding
            .as_ref()
            .map_or_else(|| self.diagnostic(), |b| b.diagnostic);
        #[cfg(not(any(test, feature = "test-utils")))]
        let diag = false;
        let (opened, observation) = run_observed(diag, || {
            let observation = Observation::start();
            // A CPU oracle's opening releases the words too. A device oracle's
            // opening also excludes readers while it runs.
            self.context.whir_workspace().overwriting_expansion(|| ());
            let opened = self.measure(2, || {
                self.open_rows(setup, oracle, request, transcript, wire)
            });
            (opened, observation)
        });
        if resident && opened.is_ok() {
            self.record(2);
        }
        if opened.is_ok() {
            self.record_strict_bigint_whir_close(scope)
                .map_err(scheme)?;
        }
        let Some(binding) = binding else {
            return opened;
        };
        let trace_error = opened.as_ref().err().map(|error| format!("{error:?}"));
        let strict_bigint = Arc::clone(&self.strict_bigint);
        let finish = move |error: Option<&BinaryJoltProverError>| {
            let late_failure = trace_error.is_none() && error.is_some();
            let has_error = trace_error.is_some() || late_failure;
            let error = trace_error.or_else(|| error.map(|error| format!("{error:?}")));
            let mut events = observation.finish(Stage::Open, Producer::Batch, error);
            if let Some(open) = events.last_mut().filter(|_| late_failure) {
                open.outcome = if open.traffic == DeviceTelemetry::default() {
                    Outcome::Failed
                } else {
                    Outcome::FailedAfterSubmission
                };
            }
            finish_proof_execution(
                &history,
                binding.proof,
                strict,
                &strict_bigint,
                scope,
                events,
                has_error,
            )
        };
        match scope {
            Some(scope) => scope.finish_after_openings(finish)?,
            None => finish(None)?,
        }
        opened
    }
}

#[derive(Debug, Error)]
#[error("{source}: {detail}")]
struct ProofExecutionMiss {
    #[source]
    source: CapabilityMiss,
    detail: String,
}

/// Single-owner proof-closing audit called by `open_tracked` after all openings
/// complete: appends `Stage::Open` events, enforces strict `ProofExecution::complete()`,
/// and retires/validates any active strict Xbigint binding via `finish_strict_bigint_slot`.
pub(super) fn finish_proof_execution(
    history: &Mutex<History>,
    proof: usize,
    strict: bool,
    strict_bigint: &Mutex<Option<StrictBigintState>>,
    scope: Option<ProofScope>,
    events: Vec<Execution>,
    has_error: bool,
) -> Result<(), PcsDispatchError> {
    let mut history = history.lock().unwrap_or_else(PoisonError::into_inner);
    let report = &mut history.proofs[proof];
    report.events.extend(events);
    if strict && !report.complete() {
        let detail = report
            .first_failure()
            .unwrap_or_else(|| "incomplete proof execution".to_owned());
        tracing::error!(
            proof = report.proof,
            cut = ?report.cut,
            %detail,
            "strict proof execution check failed"
        );
        invalidate_strict_bigint_slot(strict_bigint);
        return Err(scheme(ProofExecutionMiss {
            source: CapabilityMiss::Stage {
                stage: "proof.execution",
            },
            detail,
        }));
    }
    if has_error {
        invalidate_strict_bigint_slot(strict_bigint);
    } else if strict_bigint
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .is_some()
    {
        let expected_scope = scope.ok_or_else(|| scheme(BitzError::ScheduleReceipt))?;
        let _ = finish_strict_bigint_slot(strict_bigint, expected_scope).map_err(scheme)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{finish_proof_execution, History};
    use crate::device::telemetry::{
        Execution, Outcome, Phase, Producer, ProofExecution, Route, Stage,
    };
    use crate::{CapabilityMiss, DeviceTelemetry};
    use binary_jolt_prover::commitment::PcsDispatchError;
    use binary_jolt_prover::error::BinaryJoltProverError;
    use binary_jolt_prover::state::ProofScope;
    use std::error::Error as StdError;
    use std::iter::successors;
    use std::sync::Mutex;

    // keep: (b) strict proof.execution failure reports the failing WitnessPayload event and keeps its Scheme/CapabilityMiss chain
    #[test]
    #[expect(clippy::unwrap_used, reason = "test fixtures and error assertions")]
    fn strict_proof_execution_failure_names_witness_payload_d2h() {
        let scope = Some(ProofScope::issue().unwrap());
        let mut history = History::default();
        history.proofs.push(ProofExecution {
            session: 1,
            proof: 0,
            cut: Some(0),
            scope,
            integer: true,
            image: false,
            diagnostic: false,
            events: vec![Execution::for_test(
                Stage::Bitz,
                Producer::WitnessPayload,
                Phase::Submission,
                Route::Device,
                Outcome::Resident,
                DeviceTelemetry {
                    launches: 1,
                    h2d_bytes: 0,
                    d2h_bytes: 128,
                    ..DeviceTelemetry::default()
                },
                1,
            )],
        });
        let error = finish_proof_execution(
            &Mutex::new(history),
            0,
            true,
            &Mutex::new(None),
            scope,
            Vec::new(),
            false,
        )
        .unwrap_err();
        assert!(matches!(error, PcsDispatchError::Scheme(_)));
        let prover_error = BinaryJoltProverError::Scheme(Box::new(error));
        assert_eq!(
            prover_error.to_string(),
            "commitment scheme failed: commitment scheme failed: the device plan cannot execute proof.execution: event stage=Bitz producer=WitnessPayload outcome=Resident launches=1 h2d_bytes=0 d2h_bytes=128"
        );
        let debug = format!("{prover_error:?}");
        assert!(
            debug.contains("proof.execution") && debug.contains("d2h_bytes=128"),
            "{debug}"
        );
        let cause = successors(Some(&prover_error as &dyn StdError), |&e| e.source())
            .find_map(|e| e.downcast_ref::<CapabilityMiss>())
            .map(ToString::to_string);
        assert_eq!(
            cause.as_deref(),
            Some("the device plan cannot execute proof.execution")
        );
    }
}
