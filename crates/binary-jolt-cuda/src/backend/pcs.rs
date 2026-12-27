//! Ownership of staged trace rows, committed oracles and their opening dispatch.

use std::error::Error as StdError;
use std::fmt::{Debug, Formatter, Result as FmtResult};
use std::ptr;
use std::sync::{Arc, PoisonError};
use std::thread::{scope, Builder};

use binary_jolt_arith::family::segments::Rect;
use binary_jolt_arith::BitsRow;
use binary_jolt_pcs::backend::CheckedCommitShape;
use binary_jolt_prover::commitment::{BitsCommitmentProver, CommitExecution, PcsDispatchError};
use binary_jolt_prover::error::BinaryJoltProverError;
use binary_jolt_prover::plane::{BinaryWitnessView, CompactIngressInputs, CycleReader, DigitWord};
use binary_jolt_prover::prover::{
    CpuKernels, ProvingBackend, TraceCommit, TraceOpeningRequest, TraceRows,
};
use binary_jolt_transcript::schedule::Output as WireOutput;
use binary_jolt_verifier::bitz::auxiliary::AuxSource;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::commitment::BitsWire;
use binary_jolt_verifier::statement::{CheckedInputs, FamilyDescriptor};
use binary_jolt_verifier::transcript::PreparedTranscript;
use jolt_field::F128;

use super::proving::spawn_prebuild;
use super::resident::ResidentTraceLease;
use super::{device, CudaOracle, CudaResidentRows, CudaSession, DeviceOracle, ProofBinding};
use crate::device::telemetry::Stage;
#[cfg(feature = "cuda")]
use crate::device::whir::PopulatedAuxiliaryRows;
use crate::device::whir::{
    self, FoldedAuxiliaryOracle, FoldedWhirError, RecordRows, RecordRowsLease, RowsClaim,
    WhirWorkspace,
};
use crate::device::{expand, ConstantSuffix, DeviceTable, ExpandSource, ExpandedTrace, OpError};
#[cfg(all(test, feature = "cuda"))]
use crate::device::{CpuWords, GpuError};

impl CudaResidentRows {
    pub(super) fn matches(&self, workspace: &Arc<WhirWorkspace>, host: &Arc<[BitsRow]>) -> bool {
        self.claimed.belongs_to(workspace)
            && Arc::ptr_eq(&self.host, host)
            && host.len() == self.claimed.rows()
    }
}

/// Committed rows that a [`CudaSession`] keeps for its trace expansion. They
/// share the claim under which ingress staged them, so no other ingress can
/// replace the region's contents before expansion publishes the trace under
/// that claim, whether the CPU or the device committed them.
pub(super) struct StagedRows {
    /// The staged host rows, held so that their address stays theirs.
    pub(super) host: Arc<[BitsRow]>,
    pub(super) claim: RowsClaim,
    pub(super) owner: Arc<()>,
}

impl StagedRows {
    pub(super) fn new(resident: &CudaResidentRows) -> Self {
        Self {
            host: Arc::clone(&resident.host),
            claim: resident.claimed.share(),
            owner: Arc::new(()),
        }
    }

    /// Whether the region still holds these rows under `workspace`'s claim
    /// and they begin with the witness's `native` rows.
    pub(super) fn holds(&self, workspace: &Arc<WhirWorkspace>, native: &[BitsRow]) -> bool {
        self.claim.belongs_to(workspace)
            && ptr::eq(self.host.as_ptr(), native.as_ptr())
            && native.len() <= self.host.len()
    }
}

impl Debug for StagedRows {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_struct("StagedRows")
            .field("rows", &self.host.len())
            .finish_non_exhaustive()
    }
}

pub(super) fn scheme(error: impl StdError + Send + Sync + 'static) -> PcsDispatchError {
    PcsDispatchError::Scheme(Box::new(error))
}

pub(super) struct CudaAuxiliaryCommitted {
    pub(super) source: AuxSource,
    pub(super) oracle: FoldedAuxiliaryOracle,
}

#[cfg(feature = "cuda")]
impl CudaAuxiliaryCommitted {
    pub(super) fn commit<T: PreparedTranscript>(
        source: &AuxSource,
        rows: PopulatedAuxiliaryRows,
        transcript: &mut T,
        wire: Option<&mut WireOutput>,
    ) -> Result<(Vec<u8>, Self), BinaryJoltProverError> {
        let (root, oracle) = rows.commit(transcript).map_err(device)?;
        if let Some(out) = wire {
            out.append("bitz.auxiliary", "digest", &root.root);
            if !root.samples.is_empty() {
                out.fields("bitz.auxiliary.samples", &root.samples);
            }
        }
        let mut commitment = Vec::new();
        BitsWire::write(&root, &mut commitment);
        Ok((
            commitment,
            Self {
                source: source.clone(),
                oracle,
            },
        ))
    }
}

pub(super) struct CompactCommitInput<'a, D: DigitWord> {
    pub(super) rows: &'a Arc<[BitsRow]>,
    pub(super) compact: Option<CompactIngressInputs<'a>>,
    pub(super) rects: &'a [Rect],
    pub(super) reader: Option<CycleReader<'a, D>>,
}

impl CudaSession<'_> {
    pub(super) fn record_rows_lease(&self) -> Option<Arc<RecordRows>> {
        self.record_rows
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()?
            .upgrade()
    }

    pub(super) fn committed_record_rows(
        &self,
        expanded: &RowsClaim,
        integer_rows: Option<&Arc<[BitsRow]>>,
    ) -> Result<Option<DeviceTable<F128>>, BinaryJoltProverError> {
        let Some(records) = self.record_rows_lease() else {
            return Ok(None);
        };
        if !records.matches(self.context.whir_workspace(), expanded, integer_rows) {
            return Ok(None);
        }
        let Some(id) = self.context.device().plan.committed_rows() else {
            return Ok(None);
        };
        let len = expanded
            .rows()
            .checked_mul(2)
            .ok_or_else(|| device(OpError::Address))?;
        let table = self
            .context
            .reserve(id, len)
            .map_err(device)?
            .into_read_only();
        Ok(Some(table))
    }

    #[cfg(test)]
    pub(super) fn stage_ingress<'a>(
        &self,
        rows: TraceRows<'a, CudaResidentRows>,
    ) -> Result<TraceRows<'a, CudaResidentRows>, BinaryJoltProverError> {
        self.stage_ingress_compact(rows, None, &[])
    }

    pub(super) fn stage_ingress_compact<'a>(
        &self,
        rows: TraceRows<'a, CudaResidentRows>,
        compact: Option<CompactIngressInputs<'_>>,
        rects: &[Rect],
    ) -> Result<TraceRows<'a, CudaResidentRows>, BinaryJoltProverError> {
        let workspace = self.context.whir_workspace();
        let host = match rows {
            TraceRows::Host(host) => host,
            TraceRows::Resident { host, resident } => {
                if !resident.matches(workspace, host) {
                    return Err(device(FoldedWhirError::Binding));
                }
                return Ok(TraceRows::Resident { host, resident });
            }
        };
        // A second proof may not displace rows that a live proof has yet to
        // expand. A running expansion has taken its rows out of the session,
        // and their claim refuses the upload below.
        {
            let mut staged = self.staged.lock().unwrap_or_else(PoisonError::into_inner);
            drop(staged.take_if(|rows| rows.can_replace()));
            if staged.is_some() {
                return Err(device(FoldedWhirError::Claimed));
            }
        }
        let Some(offset) = whir::rows_offset(&self.context.device().plan, host.len()) else {
            return Err(self.fail_device_stage("ingress"));
        };
        #[cfg(feature = "cuda")]
        let compact_claimed = {
            let staged = self
                .staged_ingress
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take();
            let expand_gate = self
                .expand_gate
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take();
            let result = match compact {
                Some(inputs) => whir::stage_rows_compact_or_staged(
                    &self.context,
                    offset,
                    host,
                    inputs,
                    rects,
                    staged,
                )
                .map_err(device),
                None if staged.is_some() => self
                    .context
                    .drain_staged_ingress()
                    .map_err(device)
                    .map(|()| None),
                None => Ok(None),
            };
            if let Some(gate) = expand_gate {
                if result.is_ok() {
                    gate.signal_ready();
                } else {
                    gate.cancel();
                }
            }
            result?
        };
        #[cfg(not(feature = "cuda"))]
        let compact_claimed = {
            let _ = (compact, rects);
            None
        };
        let claimed = match compact_claimed {
            Some(claimed) => claimed,
            None => whir::stage_rows(&self.context, offset, host.len(), host.as_flattened())
                .map_err(device)?,
        };
        self.record(0);
        Ok(TraceRows::Resident {
            host,
            resident: CudaResidentRows {
                proof: None,
                claimed,
                host: Arc::clone(host),
            },
        })
    }

    pub(super) fn ingress_and_commit_compact_stream<
        S: BitsCommitmentProver,
        T: PreparedTranscript,
        D: DigitWord,
    >(
        &self,
        checked: &CheckedInputs<'_, S>,
        commit: TraceCommit<'_, S>,
        input: CompactCommitInput<'_, D>,
        transcript: &mut T,
        execution: CommitExecution,
    ) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
        let CompactCommitInput {
            rows,
            compact,
            rects,
            reader,
        } = input;
        let Some(stream) = self.stream.as_ref() else {
            let staged = self
                .ingress_compact(checked, TraceRows::Host(rows), compact, rects)
                .map_err(|error| PcsDispatchError::Scheme(Box::new(error)))?;
            return self.commit_trace_with(commit, staged, transcript, execution, None);
        };
        let mut pending = stream.take_pending(rows);
        if let Some(job) = pending.as_ref() {
            job.boost();
        }
        stream.set_host_quiet(false);
        let mut prepared = stream.take_prepared(rows);
        let upload_bytes = self.context.device().plan.upload_bytes();
        let prebuild = self.shape.expand_layout().zip(reader);
        let stage_layout = self
            .shape
            .expand_layout_for(checked.families())
            .filter(|layout| {
                layout.can_stage_at_commit()
                    && (!self.shape.has_bitz_layouts()
                        || (self.is_strict() && checked.families().has_integer_records()))
            });
        let (committed, built) = scope(|threads| {
            let mut worker = None;
            let staged = self.checked_ingress(checked, || {
                worker = prebuild.and_then(|(layout, reader)| {
                    if upload_bytes == 0 || prepared.is_some() || pending.is_some() {
                        return None;
                    }
                    let dispatch = tracing::dispatcher::get_default(Clone::clone);
                    let build = move || {
                        tracing::dispatcher::with_default(&dispatch, || {
                            let span = tracing::info_span!("continuation.expand.prebuild.overlap");
                            let _entered = span.enter();
                            stream.build_input(layout, upload_bytes, rows, &reader)
                        })
                    };
                    spawn_prebuild(|| Builder::new().spawn_scoped(threads, build))
                });
                self.stage_ingress_compact(TraceRows::Host(rows), compact, rects)
            });
            let mut built = None;
            let mut collect = || {
                prepared.take().or_else(|| {
                    if let Some(job) = pending.take() {
                        let _wait = tracing::info_span!("cuda.expand.producer_join").entered();
                        job.finish().ok().flatten()
                    } else {
                        worker.take().and_then(|worker| {
                            let _wait = tracing::info_span!("cuda.expand.prebuild_join").entered();
                            worker.join().ok().flatten()
                        })
                    }
                })
            };
            let committed = staged
                .map_err(|error| PcsDispatchError::Scheme(Box::new(error)))
                .and_then(|staged| {
                    if let Some(layout) = stage_layout {
                        let mut stage_during_commit = || {
                            if let Some(mut prebuilt) = collect() {
                                prebuilt.stage_on(&self.context, layout, stream);
                                built = Some(prebuilt);
                            }
                        };
                        self.commit_trace_with(
                            commit,
                            staged,
                            transcript,
                            execution,
                            Some(&mut stage_during_commit),
                        )
                    } else {
                        self.commit_trace_with(commit, staged, transcript, execution, None)
                    }
                });
            let built = built.or_else(collect);
            (committed, built)
        });
        let mut committed = committed?;
        if let (CudaOracle::Device(device), Some(input)) = (&mut committed.1, built) {
            device.oracle.prebuilt = Some(stream.bind_prebuilt(input));
        }
        Ok(committed)
    }

    pub(super) fn commit_trace_with<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        commit: TraceCommit<'_, S>,
        rows: TraceRows<'_, CudaResidentRows>,
        transcript: &mut T,
        execution: CommitExecution,
        after_encode: Option<&mut dyn FnMut()>,
    ) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
        let binding = self
            .proofs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .commit(&rows)?;
        let proof = binding.as_ref().map(|binding| binding.proof);
        let mut committed = self.track_for(proof, Stage::Commit, || {
            self.measure(1, || {
                self.commit_rows(commit, rows, transcript, execution, after_encode)
            })
        })?;
        *committed.1.binding() = binding;
        self.check_strict_bigint_commit_shape(committed.1.device_shape())
            .map_err(scheme)?;
        Ok(committed)
    }

    pub(super) fn commit_rows<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        commit: TraceCommit<'_, S>,
        rows: TraceRows<'_, CudaResidentRows>,
        transcript: &mut T,
        execution: CommitExecution,
        after_encode: Option<&mut dyn FnMut()>,
    ) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
        let (host, resident) = match rows {
            TraceRows::Host(_) => {
                return Err(scheme(self.fail_device_stage("whir.commit")));
            }
            TraceRows::Resident { host, resident } => (host, resident),
        };
        if !resident.matches(self.context.whir_workspace(), host) {
            return Err(scheme(FoldedWhirError::Binding));
        }
        // Later stages borrow the staged rows under the commit's claim.
        let owner = self.keep_rows_after_commit().then(|| {
            let staged = StagedRows::new(&resident);
            let owner = Arc::clone(&staged.owner);
            *self.staged.lock().unwrap_or_else(PoisonError::into_inner) = Some(staged);
            owner
        });
        self.commit_resident(
            commit,
            (host, resident),
            transcript,
            execution,
            owner.as_ref(),
            after_encode,
        )
        .inspect_err(|_| self.release_staged(owner.as_ref()))
    }

    /// Private resident trace commit entry of the resident front. Validates session owner,
    /// arena/generation, enrolled ready event, exact row bounds, and WHIR
    /// output non-overlap from `ResidentTraceLease` without borrowing or
    /// comparing any host `Arc<[BitsRow]>`, synchronizes `ready_event` before
    /// commit reads, and returns a strict-compatible [`DeviceOracle`] binding.
    pub(super) fn commit_resident_handle<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        commit: TraceCommit<'_, S>,
        lease: ResidentTraceLease,
        binding: Arc<ProofBinding>,
        transcript: &mut T,
    ) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
        let session = self.resident_session_binding();
        let expected_rows = 1_usize
            .checked_shl(commit.geometry.log_rows as u32)
            .ok_or_else(|| scheme(FoldedWhirError::Geometry))?;
        lease
            .validate(&self.context, &session, expected_rows)
            .map_err(scheme)?;
        let types = S::whir().ok_or(PcsDispatchError::UnsupportedScheme)?;
        let parameters = (types.parameters)(commit.parameters);
        let shape = CheckedCommitShape::trace(commit.geometry, parameters, commit.trace_opening)
            .map_err(|_| scheme(FoldedWhirError::Geometry))?
            .with_hash_suite(commit.suite);
        if !whir::admits(&self.context.device().plan, &shape) {
            return Err(PcsDispatchError::MissingResidentLease);
        }
        lease
            .synchronize_ready(&self.context, &session)
            .map_err(scheme)?;
        let staged = if lease.expanded.is_some() {
            let host = binding
                .rows
                .as_ref()
                .and_then(|rows| rows.upgrade())
                .filter(|rows| rows.len() == expected_rows)
                .ok_or_else(|| scheme(FoldedWhirError::Binding))?;
            Some(StagedRows {
                host,
                claim: lease.claimed.share(),
                owner: Arc::new(()),
            })
        } else {
            None
        };
        let record_rows = staged
            .as_ref()
            .filter(|_| self.shape.holds_record_rows())
            .map(|rows| RecordRowsLease::new(&lease.claimed, Arc::clone(&rows.host)));
        let generation = lease.generation;
        let (commitment, oracle) = {
            let _span = tracing::info_span!("cuda.whir.commit").entered();
            whir::commit_claimed(&self.context, lease.claimed, shape.clone(), transcript)
                .inspect_err(|_| self.poison_resident_generation(generation))
                .map_err(scheme)?
        };
        if let Some(expanded) = lease.expanded {
            *self.expanded.lock().unwrap_or_else(PoisonError::into_inner) = Some(expanded);
            *self.staged.lock().unwrap_or_else(PoisonError::into_inner) = staged;
            *self
                .record_rows
                .lock()
                .unwrap_or_else(PoisonError::into_inner) =
                record_rows.as_ref().map(RecordRowsLease::downgrade);
            self.record(4);
        }
        self.record(1);
        self.note_whir_commit_completion();
        Ok((
            (types.commitment)(commitment),
            CudaOracle::Device(Box::new(DeviceOracle {
                binding: Some(binding),
                shape,
                oracle: oracle.retain_record_rows(record_rows),
            })),
        ))
    }

    /// Commits ingress's rows on the device, failing closed when the plan does
    /// not admit the commit shape.
    fn commit_resident<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        commit: TraceCommit<'_, S>,
        (host, resident): (&Arc<[BitsRow]>, CudaResidentRows),
        transcript: &mut T,
        _execution: CommitExecution,
        _expansion_owner: Option<&Arc<()>>,
        after_encode: Option<&mut dyn FnMut()>,
    ) -> Result<(S::Commitment, CudaOracle<S>), PcsDispatchError> {
        let device = S::whir().and_then(|types| {
            let parameters = (types.parameters)(commit.parameters);
            CheckedCommitShape::trace(commit.geometry, parameters, commit.trace_opening)
                .ok()
                .map(|shape| shape.with_hash_suite(commit.suite))
                .filter(|shape| whir::admits(&self.context.device().plan, shape))
                .map(|shape| (types, shape))
        });
        let record_rows = self.shape.holds_record_rows().then(|| {
            let lease = RecordRowsLease::new(&resident.claimed, Arc::clone(host));
            *self
                .record_rows
                .lock()
                .unwrap_or_else(PoisonError::into_inner) = Some(lease.downgrade());
            lease
        });
        let Some((types, shape)) = device else {
            return Err(scheme(self.fail_device_stage("whir.commit")));
        };
        let committed_shape = shape.clone();
        let (commitment, oracle) = {
            let _span = tracing::info_span!("cuda.whir.commit").entered();
            whir::commit_claimed_with(
                &self.context,
                resident.claimed,
                shape,
                transcript,
                after_encode,
            )
            .map_err(scheme)?
        };
        self.record(1);
        self.note_whir_commit_completion();
        Ok((
            (types.commitment)(commitment),
            CudaOracle::Device(Box::new(DeviceOracle {
                binding: None,
                shape: committed_shape,
                oracle: oracle.retain_record_rows(record_rows),
            })),
        ))
    }

    pub(super) fn open_rows<S: BitsCommitmentProver, T: PreparedTranscript>(
        &self,
        _setup: &S::ProverSetup,
        oracle: CudaOracle<S>,
        request: TraceOpeningRequest<'_, '_, S>,
        transcript: &mut T,
        wire: &mut WireOutput,
    ) -> Result<(), PcsDispatchError> {
        let oracle = match oracle {
            CudaOracle::Host {
                expansion_owner,
                record_rows,
                ..
            } => {
                self.release_staged(expansion_owner.as_ref());
                drop(record_rows);
                return Err(scheme(self.fail_device_stage("whir.open")));
            }
            CudaOracle::Device(device) => device.oracle,
        };
        if !oracle.belongs_to(self.context.whir_workspace()) {
            return Err(scheme(FoldedWhirError::Binding));
        }
        drop(self.take_staged());
        drop(
            self.record_rows
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .take(),
        );
        let Some(types) = S::whir() else {
            return Err(PcsDispatchError::DeviceOracle);
        };
        match request {
            TraceOpeningRequest::Public(trace) => {
                oracle.open_stream(trace, transcript, wire).map_err(scheme)
            }
            TraceOpeningRequest::Committed {
                trace,
                static_state: state,
                statics,
            } => oracle
                .open_committed_stream(
                    (types.static_state)(state),
                    trace,
                    statics,
                    transcript,
                    wire,
                )
                .map_err(scheme),
        }
        .inspect_err(|_| {
            let generation = self.resident_session_binding().active_generation;
            if generation != 0 {
                self.poison_resident_generation(generation);
            }
        })?;
        self.note_whir_main_open_completion();
        Ok(())
    }

    pub(super) fn release_staged(&self, owner: Option<&Arc<()>>) {
        if let Some(owner) = owner {
            let mut staged = self.staged.lock().unwrap_or_else(PoisonError::into_inner);
            drop(staged.take_if(|rows| Arc::ptr_eq(&rows.owner, owner)));
        }
    }

    pub(super) fn take_staged(&self) -> Option<StagedRows> {
        self.staged
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take()
    }

    /// Expands the trace words into the shape's expansion tables when the
    /// shape declared them and ingress staged this witness's rows: committed
    /// rows that begin with the witness's native rows, which family growth
    /// sheets may follow. Leaves the CPU's words as the only copy otherwise.
    pub(super) fn expand_trace<D: DigitWord>(
        &self,
        kernels: &CpuKernels<'_, D>,
        witness: BinaryWitnessView<'_>,
        native: &[BitsRow],
        staged: StagedRows,
        late: Option<&FamilyDescriptor>,
    ) -> Result<Option<ExpandedTrace>, BinaryJoltProverError> {
        let Some(layout) = late.map_or_else(
            || self.shape.expand_layout(),
            |families| self.shape.expand_layout_for(families),
        ) else {
            return Ok(None);
        };
        let Ok(reader) = kernels.session().cycle_reader(witness) else {
            return Ok(None);
        };
        let suffix = ConstantSuffix::of_reader(&reader, witness.cycle_count());
        let source = ExpandSource {
            layout: witness.layout(),
            bytecode: witness.bytecode().rows(),
            rows: native,
            claim: staged.claim,
            cycles: witness.cycle_count(),
            ram_trace: self.shape.memory_trace(),
            truth: &reader,
            suffix,
        };
        let scope = kernels.session().proof_scope();
        let expanded = expand(&self.context, layout, source, self.stream.as_ref())
            .map_err(device)?
            .map(|trace| trace.bind_proof(scope));
        if expanded.is_some() {
            let existing = self.reserved_replay_invocation(scope);
            self.clear_proof_router_state();
            // Preserve a Z2 ReplayTargets::invocation() reservation already
            // saved before scatter; otherwise draw from Z2's single monotonic
            // replay invocation counter before any outer/router stage runs.
            let invocation = match existing {
                Some(invocation) => invocation,
                None => crate::device::schedule::ram::ports::indexed::replay::next_invocation()
                    .map_err(device)?,
            };
            self.reserve_replay_invocation(scope, invocation);
        }
        if expanded.is_some() && self.stream.is_some() {
            // Expansion checked the witness against the planned bytecode before staging.
            let mut history = self.proofs.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(binding) = &self.binding {
                history.program = Some(binding.program);
            }
        }
        Ok(expanded)
    }

    /// Expands and publishes the trace under the lock shared with its readers
    /// and openings.
    #[cfg(all(test, feature = "cuda"))]
    pub(crate) fn publish_expansion<T: CpuWords>(
        &self,
        source: ExpandSource<'_, T>,
    ) -> Result<(), GpuError> {
        let Some(layout) = self.shape.expand_layout() else {
            return Ok(());
        };
        let mut slot = self.expanded.lock().unwrap_or_else(PoisonError::into_inner);
        let expanded = expand(&self.context, layout, source, self.stream.as_ref())?;
        if expanded.is_some() {
            self.record(4);
        }
        *slot = expanded;
        Ok(())
    }
}
