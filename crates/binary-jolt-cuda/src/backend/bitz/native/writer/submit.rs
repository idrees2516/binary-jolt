use super::*;

use crate::bitz::aux_reduce::records_projection::ScatterRows;
use crate::device::schedule::SchedulePlan;
use crate::device::{Handle, Status, SUCCESS};

use binary_jolt_verifier::grinding::VectorProver;

use std::ffi::{c_uint, c_void};
use std::{ptr, sync::Arc};
use tracing::{field::Empty, Span};

pub(in crate::backend) struct Input<'a, 'k> {
    pub source: CompactSource,
    pub native: Option<(&'a CudaSession<'a>, ScatterRows<'a>, PlacedGeometry<'a>)>,
    pub transcript: &'a mut BinaryJoltTranscript,
    pub wire: &'a mut Output,
    pub scatter: &'a mut Scatter<'a>,
    pub keccak: Option<Shared<'a, 'k>>,
    pub vectors: Option<&'a mut VectorProver>,
}
impl BitzLayouts {
    pub(in crate::backend) fn submit_placed(
        &self,
        ctx: &ProofContext,
        input: Option<Input<'_, '_>>,
    ) -> Result<IntegerRun, BinaryJoltProverError> {
        let Some(Input {
            source,
            native,
            transcript,
            wire,
            scatter,
            keccak,
            vectors,
        }) = input
        else {
            crate::device::telemetry::decline("bitz.missing_placement", true);
            return Err(BinaryJoltProverError::Device(Box::new(MissingPlacement)));
        };
        let error = |e| BinaryJoltProverError::Device(Box::new(e));
        if native
            .as_ref()
            .is_some_and(|(_, _, p)| !self.admits_placed(p))
        {
            return Err(error(BitzError::Shape));
        }
        let joint = (!self.sparse.is_empty()).then(|| Arc::new(JointOuter::default()));
        let native = native.map(|(session, rows, _)| {
            (
                session,
                SparseReplay {
                    rows,
                    writer: joint.clone(),
                },
            )
        });
        let mut pending = replay_verifier(transcript);
        let mut writer = ArithmeticWriter {
            layouts: self,
            ctx,
            source,
            transcript: &mut pending,
            wire,
            scatter,
            keccak,
            vectors,
        };
        let run = self
            .produce(
                ctx,
                BorrowedArithmetic {
                    source,
                    native,
                    writer: &mut writer,
                },
            )
            .map_err(error)?;
        transcript.duplex_sponge_state = pending.duplex_sponge_state;
        Ok(run)
    }
}

type Ptr = *mut c_void;
#[repr(C)]
struct CompletionKey {
    ticket: u64,
    generation: u64,
    source: u64,
    primary: u64,
    secondary: u64,
}
#[repr(u32)]
#[derive(Clone, Copy)]
pub(super) enum Op {
    Roots = 2,
    Compile = 4,
    Project = 5,
    Normalize = 6,
}

#[expect(
    unsafe_code,
    reason = "device calls borrow the front and forest workspaces on one proof stream"
)]
unsafe extern "C" {
    pub(super) fn binary_jolt_bitz_front_setup(
        stream: Ptr,
        node: Ptr,
        front: Ptr,
        bytes: u64,
        fault: *mut u32,
        prime: &PrimeParameters,
        plan: &FrontPlan,
    ) -> i32;
    pub(super) fn binary_jolt_bitz_front_run(
        stream: Ptr,
        node: Ptr,
        front: Ptr,
        fault: *mut u32,
        slots: u64,
        bits_log: u64,
        levels: u64,
        max_blocks: u32,
    ) -> i32;
    pub(super) fn binary_jolt_bitz_forest_init(
        stream: Ptr,
        node: Ptr,
        plan: &BatchPlan,
        leases: *const ForestLease,
        args: &ForestArgs,
    ) -> i32;
    fn binary_jolt_bitz_forest_step(
        stream: Ptr,
        node: Ptr,
        fault: *mut u32,
        op: u32,
        index: u64,
        max_blocks: u32,
    ) -> i32;
    fn binary_jolt_bitz_forest_round(
        stream: Ptr,
        node: Ptr,
        fault: *mut u32,
        plan: &BatchPlan,
        index: u64,
        max_blocks: u32,
        count: u32,
        rho_lo: u64,
        rho_hi: u64,
    ) -> i32;
    fn binary_jolt_bitz_forest_round_dev(
        stream: Ptr,
        node: Ptr,
        fault: *mut u32,
        plan: &BatchPlan,
        index: u64,
        max_blocks: u32,
        count: u32,
        rho_dev: *const c_void,
    ) -> i32;
    fn binary_jolt_bitz_forest_apply_selector_dev(
        stream: Ptr,
        node: Ptr,
        fault: *mut u32,
        receipt_header: *mut c_void,
        selector_dev: *const c_void,
    ) -> i32;
    fn binary_jolt_bitz_complete(
        stream: Ptr,
        node: *const c_void,
        bytes: u64,
        fault: *mut u32,
        key: CompletionKey,
        output: *mut u64,
    ) -> i32;
    #[link_name = "cudaEventCreateWithFlags"]
    fn cuda_event_create_with_flags(event: *mut Handle, flags: c_uint) -> Status;
    #[link_name = "cudaEventDestroy"]
    fn cuda_event_destroy(event: Handle) -> Status;
    #[link_name = "cudaEventRecord"]
    fn cuda_event_record(event: Handle, stream: Handle) -> Status;
    #[link_name = "cudaEventElapsedTime"]
    fn cuda_event_elapsed_time(milliseconds: *mut f32, start: Handle, end: Handle) -> Status;
    #[link_name = "cudaGetLastError"]
    fn cuda_get_last_error() -> Status;
}

pub(super) struct Launch<'a> {
    pub ctx: &'a ProofContext,
    pub tables: Vec<&'a Table>,
    pub config: &'a FrontPlan,
    pub args: &'a ForestArgs,
    pub banks: &'a PlacedBanks,
    pub front: &'a Table,
    pub node: &'a Table,
    pub fault: &'a Table,
    pub completion: &'a Table,
}
fn checked(symbol: &'static str, f: impl FnOnce() -> i32) -> Result<(), i32> {
    let status = SchedulePlan::bitz_launch(symbol, f);
    if status == 0 {
        Ok(())
    } else {
        Err(status)
    }
}

const ERROR_MEMORY_ALLOCATION: Status = 2;
#[derive(Default)]
pub(in crate::backend::bitz) struct EventLog {
    pool: Vec<Handle>,
    buckets: Vec<u8>,
    active: bool,
}
#[expect(unsafe_code, reason = "non-blocking CUDA timing events")]
impl Drop for EventLog {
    fn drop(&mut self) {
        for &event in &self.pool {
            // SAFETY: each handle came from `cudaEventCreateWithFlags`; CUDA defers reclamation if pending.
            let _ = unsafe { cuda_event_destroy(event) };
        }
    }
}
#[expect(unsafe_code, reason = "non-blocking CUDA timing events")]
impl EventLog {
    pub(in crate::backend::bitz) fn reset(&mut self, span: &Span) {
        self.buckets.clear();
        self.active = !span.is_disabled();
    }
    pub(in crate::backend::bitz) fn mark(&mut self, stream: Handle, bucket: u8) {
        if !self.active || stream.is_null() {
            self.active = false;
            return;
        }
        let idx = self.buckets.len();
        if idx == self.pool.len() {
            let mut event = ptr::null_mut();
            // SAFETY: caller selected the stream's device and provided writable storage.
            let status = unsafe { cuda_event_create_with_flags(&raw mut event, 0) };
            if status != SUCCESS {
                if status == ERROR_MEMORY_ALLOCATION {
                    // SAFETY: clear only the optional event OOM before disabling timing.
                    let _ = unsafe { cuda_get_last_error() };
                }
                self.active = false;
                return;
            }
            self.pool.push(event);
        }
        // SAFETY: event and stream belong to the selected device.
        if unsafe { cuda_event_record(self.pool[idx], stream) } == SUCCESS {
            self.buckets.push(bucket);
        } else {
            self.active = false;
        }
    }
    pub(in crate::backend::bitz) fn finish(&mut self, span: &Span, names: &[&str]) {
        if !std::mem::take(&mut self.active) || self.buckets.len() < 2 {
            return;
        }
        let mut totals = vec![0.0_f64; names.len()];
        for (i, &b) in self.buckets.iter().enumerate().skip(1) {
            let mut ms = 0.0_f32;
            // SAFETY: both events were recorded before the stream synchronized.
            if unsafe { cuda_event_elapsed_time(&raw mut ms, self.pool[i - 1], self.pool[i]) }
                != SUCCESS
                || !ms.is_finite()
            {
                return;
            }
            if let Some(slot) = totals.get_mut(usize::from(b)) {
                *slot += f64::from(ms);
            }
        }
        for (&name, &ms) in names.iter().zip(&totals) {
            let _ = span.record(name, ms);
        }
    }
}
#[expect(
    unsafe_code,
    reason = "the proof stream pins all nested tables until the completion receipt"
)]
impl Launch<'_> {
    fn segment(
        &self,
        name: &'static str,
        f: impl FnOnce(Ptr, Ptr, *mut u32) -> Result<(), i32>,
    ) -> Result<(), BitzError> {
        self.ctx
            .launch(name, self.tables.iter().copied(), |stream| {
                f(
                    stream,
                    self.node.device_mut(),
                    self.fault.device_mut().cast(),
                )
                .err()
                .unwrap_or_default()
            })?;
        Ok(())
    }
    pub(super) fn front(&self, prime: &PrimeParameters) -> Result<u32, BitzError> {
        let span = tracing::info_span!(
            "cuda.bitz.front",
            init_ms = Empty,
            setup_ms = Empty,
            run_ms = Empty
        );
        let _enter = span.enter();
        let mut log = EventLog::default();
        log.reset(&span);
        let c = self.config;
        self.segment("binary_jolt_launch_bitz_resident", |stream, node, fault| {
            let front = self.front.device_mut();
            log.mark(stream, u8::MAX);
            // SAFETY: the shape reserved the queried byte extents and one lease per scheduled forest.
            unsafe {
                checked("binary_jolt_launch_bitz_forest_init", || {
                    binary_jolt_bitz_forest_init(
                        stream,
                        node,
                        &self.banks.schedule,
                        self.banks.leases.as_ptr(),
                        self.args,
                    )
                })?;
                log.mark(stream, 0);
                checked("binary_jolt_launch_bitz_front_setup", || {
                    binary_jolt_bitz_front_setup(
                        stream,
                        node,
                        front,
                        len(self.front) * 16,
                        fault,
                        prime,
                        c,
                    )
                })?;
                log.mark(stream, 1);
                checked("binary_jolt_launch_bitz_resident", || {
                    binary_jolt_bitz_front_run(
                        stream,
                        node,
                        front,
                        fault,
                        c.slots,
                        c.bits_log,
                        c.levels,
                        self.banks.max_blocks,
                    )
                })?;
                log.mark(stream, 2);
            }
            Ok(())
        })?;
        let status = self.fault.read_prefix(1)?[0].to_raw() as u32;
        log.finish(&span, &["init_ms", "setup_ms", "run_ms"]);
        Ok(status)
    }
    fn enqueue_step(
        &self,
        stream: Ptr,
        node: Ptr,
        fault: *mut u32,
        op: u32,
        index: u64,
    ) -> Result<(), i32> {
        // SAFETY: the continuation uses the original node and pinned operand tables.
        unsafe {
            checked("binary_jolt_launch_bitz_forest_step", || {
                binary_jolt_bitz_forest_step(stream, node, fault, op, index, self.banks.max_blocks)
            })
        }
    }
    fn enqueue_finish(
        &self,
        stream: Ptr,
        node: Ptr,
        fault: *mut u32,
        pieces: u64,
        log: &mut EventLog,
    ) -> Result<(), i32> {
        log.mark(stream, u8::MAX);
        self.enqueue_step(stream, node, fault, Op::Compile as u32, 0)?;
        log.mark(stream, 0);
        self.enqueue_step(stream, node, fault, Op::Project as u32, pieces)?;
        log.mark(stream, 1);
        self.enqueue_step(stream, node, fault, Op::Normalize as u32, 0)?;
        log.mark(stream, 2);
        let c = self.config;
        let key = CompletionKey {
            ticket: c.ticket,
            generation: c.generation,
            source: c.source,
            primary: c.bits.p[0],
            secondary: c.bits.p[3],
        };
        // SAFETY: after normalization the completion slot has at least one writable field.
        unsafe {
            checked("binary_jolt_launch_bitz_complete", || {
                binary_jolt_bitz_complete(
                    stream,
                    node,
                    self.args.bytes,
                    fault,
                    key,
                    self.completion.device_mut().cast(),
                )
            })?;
        }
        log.mark(stream, 3);
        Ok(())
    }

    fn read_completion(&self) -> Result<u32, BitzError> {
        let [ticket, status] = limbs(self.completion.read_prefix(1)?[0]);
        if ticket != self.config.ticket {
            return Err(BitzError::ScheduleReceipt);
        }
        status.try_into().map_err(|_| BitzError::ScheduleReceipt)
    }

    pub(super) fn forest(&self, plan: &BitzPlan) -> Result<u32, BitzError> {
        self.segment("binary_jolt_bitz_forest_step", |stream, node, fault| {
            self.enqueue_step(stream, node, fault, Op::Roots as u32, 0)?;
            let batch = Batch::new(&plan.schedule.levels);
            for layer in batch.layers() {
                for (round, count) in round_groups(batch, layer.parent_vars()) {
                    let index = ((layer.index() as u64) << 32) | round as u64;
                    self.enqueue_round(stream, node, fault, index, count)?;
                }
            }
            let mut log = EventLog::default();
            self.enqueue_finish(stream, node, fault, self.args.split_fields[3], &mut log)
        })?;
        self.read_completion()
    }

    pub(super) fn step_op(&self, op: u32, index: u64) -> Result<u32, BitzError> {
        let _span = tracing::info_span!("cuda.bitz.forest_step", op).entered();
        self.segment("binary_jolt_bitz_forest_step", |stream, node, fault| {
            self.enqueue_step(stream, node, fault, op, index)
        })?;
        Ok(self.fault.read_prefix(1)?[0].to_raw() as u32)
    }

    fn enqueue_round(
        &self,
        stream: Ptr,
        node: Ptr,
        fault: *mut u32,
        index: u64,
        count: u32,
    ) -> Result<(), i32> {
        // SAFETY: the segment pins the node and tables. The launcher reads the plan by value.
        unsafe {
            checked("binary_jolt_launch_bitz_forest_round", || {
                binary_jolt_bitz_forest_round(
                    stream,
                    node,
                    fault,
                    &self.banks.schedule,
                    index,
                    self.banks.max_blocks,
                    count,
                    0,
                    0,
                )
            })
        }
    }

    pub(super) fn unshared_layer_rounds(
        &self,
        layer_index: usize,
        groups: impl IntoIterator<Item = (usize, u32)>,
    ) -> Result<u32, BitzError> {
        let _span = tracing::info_span!("cuda.bitz.unshared_layer", layer = layer_index).entered();
        self.segment("binary_jolt_bitz_forest_round", |stream, node, fault| {
            for (round, count) in groups {
                let index = ((layer_index as u64) << 32) | round as u64;
                self.enqueue_round(stream, node, fault, index, count)?;
            }
            Ok(())
        })?;
        Ok(self.fault.read_prefix(1)?[0].to_raw() as u32)
    }

    pub(super) fn enqueue_shared_round_dev(
        &self,
        index: u64,
        rho_dev: u64,
    ) -> Result<(), BitzError> {
        self.segment(
            "binary_jolt_bitz_forest_round_dev",
            |stream, node, fault| {
                // SAFETY: the segment pins `node` and `fault`; `rho_dev` is null on round 0 or points to `SharedTickReceipt::challenges` on the same compute stream.
                unsafe {
                    checked("binary_jolt_launch_bitz_forest_round_dev", || {
                        binary_jolt_bitz_forest_round_dev(
                            stream,
                            node,
                            fault,
                            &self.banks.schedule,
                            index,
                            self.banks.max_blocks,
                            1,
                            rho_dev as *const c_void,
                        )
                    })
                }
            },
        )
    }

    pub(super) fn enqueue_apply_selector_dev(
        &self,
        receipt_header: u64,
        selector_dev: u64,
    ) -> Result<(), BitzError> {
        self.segment(
            "binary_jolt_bitz_forest_apply_selector_dev",
            |stream, node, fault| {
                // SAFETY: the segment pins `node` and `fault`; `receipt_header` and `selector_dev` point into `SharedTickReceipt` on the same compute stream.
                unsafe {
                    checked("binary_jolt_launch_bitz_forest_apply_selector_dev", || {
                        binary_jolt_bitz_forest_apply_selector_dev(
                            stream,
                            node,
                            fault,
                            receipt_header as *mut c_void,
                            selector_dev as *const c_void,
                        )
                    })
                }
            },
        )
    }

    pub(super) fn finish_shared_forest(&self, pieces: u64) -> Result<u32, BitzError> {
        let span = tracing::info_span!(
            "cuda.bitz.finish_forest",
            compile_ms = Empty,
            project_ms = Empty,
            normalize_ms = Empty,
            complete_ms = Empty
        );
        let _enter = span.enter();
        let mut log = EventLog::default();
        log.reset(&span);
        self.segment("binary_jolt_bitz_forest_step", |stream, node, fault| {
            self.enqueue_finish(stream, node, fault, pieces, &mut log)
        })?;
        let status = self.read_completion()?;
        log.finish(
            &span,
            &["compile_ms", "project_ms", "normalize_ms", "complete_ms"],
        );
        Ok(status)
    }
}
