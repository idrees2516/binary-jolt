use std::mem;
use std::ptr;

use binary_jolt_transcript::schedule::Op;

use super::{Span, Step};
use crate::device::ffi::{
    cuda_event_create_with_flags, cuda_event_destroy, cuda_event_elapsed_time,
    cuda_event_record_with_flags, Handle, Status, EVENT_RECORD_EXTERNAL, SUCCESS,
};
use crate::device::GpuError;

#[cfg(any(test, feature = "test-utils"))]
pub mod receipts;

struct Event {
    handle: Handle,
}

impl Event {
    fn new() -> Result<Self, Status> {
        let mut handle = ptr::null_mut();
        // SAFETY: the schedule has selected the stream's device and provided writable storage.
        let status = unsafe { cuda_event_create_with_flags(&raw mut handle, 0) };
        if status == SUCCESS {
            Ok(Self { handle })
        } else {
            Err(status)
        }
    }

    fn capture(&self, stream: Handle) -> Status {
        // SAFETY: the event and the captured stream belong to the selected device.
        unsafe { cuda_event_record_with_flags(self.handle, stream, EVENT_RECORD_EXTERNAL) }
    }

    fn destroy_handle(handle: Handle) -> Status {
        // SAFETY: the event belongs to this guard; CUDA defers reclamation if it is still in use.
        unsafe { cuda_event_destroy(handle) }
    }

    fn close(self) -> Status {
        let handle = self.handle;
        mem::forget(self);
        Self::destroy_handle(handle)
    }
}

impl Drop for Event {
    fn drop(&mut self) {
        let _ = Self::destroy_handle(self.handle);
    }
}

pub(super) struct EventPair {
    start: Event,
    end: Event,
}

impl EventPair {
    pub(super) fn new() -> Result<Self, Status> {
        Ok(Self {
            start: Event::new()?,
            end: Event::new()?,
        })
    }

    pub(super) fn begin(&self, stream: Handle) -> Status {
        self.start.capture(stream)
    }

    pub(super) fn end(&self, stream: Handle) -> Status {
        self.end.capture(stream)
    }

    pub(super) fn elapsed_ms(&self) -> Result<f64, GpuError> {
        elapsed_between(&self.start, &self.end)
    }

    pub(super) fn close(self) -> Result<(), GpuError> {
        let first = self.start.close();
        let second = self.end.close();
        let status = if first != SUCCESS { first } else { second };
        if status == SUCCESS {
            Ok(())
        } else {
            Err(GpuError::from_status("cudaEventDestroy", status))
        }
    }

    fn offsets_ns(&self, origin: &Event) -> Result<(u64, u64), GpuError> {
        let start_ms = elapsed_between(origin, &self.start)?;
        let end_ms = elapsed_between(origin, &self.end)?;
        if !start_ms.is_finite() || !end_ms.is_finite() || start_ms < 0.0 || end_ms < start_ms {
            return Err(GpuError::from_status("cudaEventElapsedTime", 1));
        }
        Ok((
            (start_ms * 1e6).round() as u64,
            (end_ms * 1e6).round() as u64,
        ))
    }

    fn emit(&self, phase: &str, index: u32, start_ns: u64, end_ns: u64) -> Result<(), GpuError> {
        let device_ms = self.elapsed_ms()?;
        tracing::info!(
            target: "binary_jolt_cuda::router_cycles_timing",
            phase,
            index,
            device_ms,
            start_ns,
            end_ns
        );
        Ok(())
    }
}

fn elapsed_between(start: &Event, end: &Event) -> Result<f64, GpuError> {
    let mut ms = 0.0;
    // SAFETY: both event nodes completed when the schedule drained the stream.
    let status = unsafe { cuda_event_elapsed_time(&raw mut ms, start.handle, end.handle) };
    if status != SUCCESS {
        return Err(GpuError::from_status("cudaEventElapsedTime", status));
    }
    Ok(f64::from(ms))
}

pub(super) struct RouterTimings {
    pub(super) graph: EventPair,
    steps: Vec<(&'static str, u32, EventPair)>,
}

impl RouterTimings {
    pub(super) fn new(spans: &[Span]) -> Result<Self, Status> {
        let mut round = 0;
        let steps = spans
            .iter()
            .map(|span| match span.step {
                Step::Produce {
                    op: Op::AbsorbRound { .. },
                    ..
                } => {
                    let index = round;
                    round += 1;
                    Ok(("round", index, EventPair::new()?))
                }
                Step::Produce { .. } => Ok(("terminal", span.ops.start, EventPair::new()?)),
                Step::Interpret(_) => Ok(("interpret", span.ops.start, EventPair::new()?)),
                Step::Grind(_) => Ok(("grind", span.ops.start, EventPair::new()?)),
            })
            .collect::<Result<_, Status>>()?;
        Ok(Self {
            graph: EventPair::new()?,
            steps,
        })
    }

    pub(super) fn step(&self, index: usize) -> Option<&EventPair> {
        self.steps.get(index).map(|(_, _, pair)| pair)
    }

    pub(super) fn emit_plan(&self) {
        let steps = self
            .steps
            .iter()
            .map(|(phase, index, _)| format!("{phase}:{index}"))
            .collect::<Vec<_>>()
            .join(",");
        tracing::info!(
            target: "binary_jolt_cuda::router_cycles_plan",
            steps = %steps
        );
    }

    pub(super) fn emit(&self, launch_ns: u64, sync_ns: u64) -> Result<(), GpuError> {
        let graph_ms = self.graph.elapsed_ms()?;
        let graph_ns = if graph_ms.is_finite() && graph_ms > 0.0 {
            (graph_ms * 1e6).round() as u64
        } else {
            0
        };
        let origin = if sync_ns == 0 || launch_ns.saturating_add(graph_ns) <= sync_ns {
            launch_ns
        } else {
            sync_ns.saturating_sub(graph_ns)
        };
        tracing::info!(
            target: "binary_jolt_cuda::router_cycles_timing",
            phase = "graph",
            index = 0u32,
            device_ms = graph_ms,
            start_ns = origin,
            end_ns = origin.saturating_add(graph_ns)
        );
        for (phase, index, pair) in &self.steps {
            let (start_ns, end_ns) = pair.offsets_ns(&self.graph.start)?;
            pair.emit(
                phase,
                *index,
                origin.saturating_add(start_ns),
                origin.saturating_add(end_ns),
            )?;
        }
        Ok(())
    }
}
