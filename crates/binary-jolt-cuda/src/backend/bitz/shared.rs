//! One device reduction inside the shared BitZ envelope.

use super::BitzError;
use crate::backend::{device, CudaSession};
use crate::keccak_gkr::KeccakGkrBackend;
#[cfg(feature = "cuda")]
use crate::{
    backend::bitz::native::writer::submit::EventLog,
    device::{DeviceTable, Handle},
    keccak_gkr::{
        DeviceTickTable, SharedTickPlan, SharedTickReceipt, SHARED_MAX_BITZ, SHARED_MAX_ROUNDS,
        SHARED_MAX_Y_VARS,
    },
};
use binary_jolt_keccak::{LayerChallenge, ProveError, ProverBackend, RoundEvaluations, Shape};
use binary_jolt_prover::error::BinaryJoltProverError;
#[cfg(feature = "cuda")]
use binary_jolt_prover::prover::bigint::SharedKeccakDriver;
#[cfg(feature = "cuda")]
use binary_jolt_transcript::schedule::Output;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::grinding::VectorProver;
#[cfg(feature = "cuda")]
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use jolt_field::F128;
use std::cell::RefCell;
#[cfg(all(test, feature = "cuda"))]
use std::error::Error;
use std::rc::Rc;

#[cfg(feature = "cuda")]
pub(in crate::backend) struct Shared<'a, 'k> {
    pub(super) session: &'a CudaSession<'a>,
    pub(super) driver: &'a mut (dyn SharedKeccakDriver + 'k),
    pub(super) receipt: &'a mut Option<Completed>,
}

pub(in crate::backend) struct Completed {
    #[cfg(feature = "cuda")]
    layers: usize,
}

#[cfg(feature = "cuda")]
impl Completed {
    pub(in crate::backend) fn layers(self) -> usize {
        self.layers
    }
}

struct SharedKeccakState {
    device: KeccakGkrBackend,
    layers: usize,
}

/// Handle to the resident Keccak GKR backend shared with [`Kernels`] on one stream.
#[cfg(feature = "cuda")]
pub(super) struct SharedTickHandle {
    state: Rc<RefCell<SharedKeccakState>>,
    stream: Handle,
    timing: RefCell<(EventLog, usize, bool)>,
}

#[cfg(feature = "cuda")]
impl SharedTickHandle {
    fn dev<T, E>(
        &self,
        f: impl FnOnce(&mut KeccakGkrBackend) -> Result<T, E>,
    ) -> Result<T, BitzError> {
        f(&mut self.state.borrow_mut().device).map_err(|_| BitzError::ScheduleReceipt)
    }

    fn mark(&self, bucket: u8) {
        self.timing.borrow_mut().0.mark(self.stream, bucket);
    }

    fn mark_bitz_before(&self, round: usize, clear_keccak: bool) {
        let (log, bitz_rounds, after_keccak) = &mut *self.timing.borrow_mut();
        let skip = clear_keccak && std::mem::replace(after_keccak, false);
        if !skip && round < *bitz_rounds {
            log.mark(self.stream, 0);
        }
    }

    pub(super) fn state_addr(&self) -> u64 {
        self.state.borrow().device.shared_tick_state_addr()
    }

    pub(super) fn y_vars(&self) -> usize {
        self.state.borrow().device.shared_tick_y_vars()
    }

    pub(super) fn start_device_tick(
        &self,
        plan: &mut SharedTickPlan,
    ) -> Result<DeviceTickTable, BitzError> {
        let span = tracing::info_span!(
            "cuda.bitz.shared_tick.start",
            layer = self.state.borrow().layers
        );
        let _enter = span.enter();
        let table = self.dev(|d| d.start_device_tick(plan))?;
        let (log, bitz_rounds, after_keccak) = &mut *self.timing.borrow_mut();
        *bitz_rounds = plan.bitz_rounds as usize;
        *after_keccak = false;
        log.reset(&span);
        log.mark(self.stream, u8::MAX);
        Ok(table)
    }

    pub(super) fn enqueue_round_work(
        &self,
        round: usize,
        table: &mut DeviceTickTable,
        rho_prev_dev: u64,
    ) -> Result<(), BitzError> {
        self.mark_bitz_before(round, false);
        self.dev(|d| d.enqueue_device_tick_round_work(round, table, rho_prev_dev))?;
        self.mark(1);
        self.timing.borrow_mut().2 = true;
        Ok(())
    }

    pub(super) fn enqueue_step(&self, round: usize) -> Result<(), BitzError> {
        self.mark_bitz_before(round, true);
        self.dev(|d| d.enqueue_device_tick_step(round))?;
        self.mark(2);
        Ok(())
    }

    pub(super) fn enqueue_finish(&self) -> Result<(), BitzError> {
        self.mark(0);
        self.dev(KeccakGkrBackend::enqueue_device_tick_finish)?;
        self.mark(3);
        Ok(())
    }

    pub(super) fn download_receipt(&self) -> Result<SharedTickReceipt, BitzError> {
        use tracing::field::Empty;

        let span = tracing::info_span!(
            "cuda.bitz.shared_tick.wait",
            layer = self.state.borrow().layers,
            bitz_ms = Empty,
            keccak_ms = Empty,
            step_grind_ms = Empty,
            finish_ms = Empty
        );
        let _enter = span.enter();
        self.mark(0);
        let receipt = self.dev(KeccakGkrBackend::download_shared_tick_receipt)?;
        self.timing.borrow_mut().0.finish(
            &span,
            &["bitz_ms", "keccak_ms", "step_grind_ms", "finish_ms"],
        );
        Ok(receipt)
    }

    pub(super) fn finish_device_tick_layer(&self) -> Result<(), BitzError> {
        self.dev(KeccakGkrBackend::finish_device_tick_layer)?;
        self.state.borrow_mut().layers += 1;
        Ok(())
    }
}
#[cfg(feature = "cuda")]
impl Shared<'_, '_> {
    pub(super) fn prove(
        self,
        transcript: &mut BinaryJoltTranscript,
        vectors: &mut VectorProver,
        wire: &mut Output,
        mut body: impl FnMut(
            &mut BinaryJoltTranscript,
            &mut dyn SharedKeccakDriver,
            &SharedTickHandle,
        ) -> Result<(), BinaryJoltProverError>,
    ) -> Result<(), BinaryJoltProverError> {
        let device_ticked_mask = {
            let mut mask = 0u32;
            for tick in self.driver.plan().ticks() {
                if let (Some(bitz), Some(keccak_layer)) = (tick.bitz, tick.keccak) {
                    let b = bitz.parent_vars();
                    let k = tick.keccak_rounds();
                    let y = k.checked_sub(11).ok_or_else(|| device(BitzError::Shape))?;
                    if keccak_layer >= 32
                        || !(1..=SHARED_MAX_BITZ).contains(&b)
                        || !(5..=SHARED_MAX_Y_VARS).contains(&y)
                        || b.max(k) > SHARED_MAX_ROUNDS
                    {
                        return Err(device(BitzError::Shape));
                    }
                    mask |= 1u32 << keccak_layer;
                }
            }
            mask
        };
        let shared_slot: Rc<RefCell<Option<SharedTickHandle>>> = Rc::new(RefCell::new(None));
        let seed_slot = Rc::clone(&shared_slot);
        let run_slot = Rc::clone(&shared_slot);
        self.driver.with_deferred_chain(&mut |chain, sends| {
            chain.prove_ticked_device(
                (transcript, vectors),
                (&mut *wire, sends),
                |shape, inputs, point| {
                    let (kernels, lanes) = Kernels::seed_with_mask(
                        self.session,
                        shape,
                        inputs,
                        point,
                        self.receipt,
                        device_ticked_mask,
                    )?;
                    let handle = kernels.handle(self.session.context.device().compute);
                    *seed_slot.borrow_mut() = Some(handle);
                    Ok((kernels, lanes))
                },
                &mut |transcript: &mut BinaryJoltTranscript,
                      driver: &mut dyn SharedKeccakDriver| {
                    let handle_ref = run_slot.borrow();
                    let handle = handle_ref
                        .as_ref()
                        .ok_or_else(|| device(BitzError::ScheduleReceipt))?;
                    body(transcript, driver, handle)
                },
            )
        })?;
        if self.driver.layer() != self.driver.depth() {
            return Err(device(BitzError::ScheduleReceipt));
        }
        Ok(())
    }
}

#[cfg(feature = "cuda")]
fn reserve_keccak_arena(
    session: &CudaSession<'_>,
) -> Result<Option<DeviceTable<u8>>, BinaryJoltProverError> {
    let ctx = &session.context;
    let keccak_slot = session
        .active_strict_release_cut()
        .and_then(|families| session.shape.keccak_for(&families))
        .or(session.shape.keccak);
    keccak_slot
        .map(|(id, bytes)| ctx.reserve(id, bytes))
        .transpose()
        .map_err(device)
}

// The ticked wrapper uses ProveError. Count only completed endpoint downloads
// and issue the receipt after the final input fold has synchronized.
pub(in crate::backend) struct Kernels<'a> {
    state: Rc<RefCell<SharedKeccakState>>,
    completion: &'a mut Option<Completed>,
}

impl<'a> Kernels<'a> {
    #[cfg(feature = "cuda")]
    fn handle(&self, stream: Handle) -> SharedTickHandle {
        SharedTickHandle {
            state: Rc::clone(&self.state),
            stream,
            timing: RefCell::new((EventLog::default(), 0, false)),
        }
    }

    pub(in crate::backend) fn seed(
        session: &CudaSession<'_>,
        shape: Shape,
        inputs: &[&[[u64; 25]]],
        point: &[F128],
        completion: &'a mut Option<Completed>,
    ) -> Result<(Self, Vec<[F128; 25]>), BinaryJoltProverError> {
        #[cfg(feature = "cuda")]
        {
            let ctx = &session.context;
            let arena = reserve_keccak_arena(session)?;
            if arena.is_some() {
                // Earlier users of the same range may have queued copies.
                ctx.sync().map_err(device)?;
            }
            let (device, lanes) =
                KeccakGkrBackend::shared(ctx.device().ordinal, shape, inputs, point, arena)
                    .map_err(device)?;
            Ok((
                Self {
                    state: Rc::new(RefCell::new(SharedKeccakState { device, layers: 0 })),
                    completion,
                },
                lanes,
            ))
        }
        #[cfg(not(feature = "cuda"))]
        {
            let _ = (session, shape, inputs, point, completion);
            Err(device(BitzError::ScheduleReceipt))
        }
    }

    #[cfg(feature = "cuda")]
    fn seed_with_mask(
        session: &CudaSession<'_>,
        shape: Shape,
        inputs: &[&[[u64; 25]]],
        point: &[F128],
        completion: &'a mut Option<Completed>,
        ticked_mask: u32,
    ) -> Result<(Self, Vec<[F128; 25]>), BinaryJoltProverError> {
        let ctx = &session.context;
        let arena = reserve_keccak_arena(session)?;
        if ticked_mask != 0
            && (arena.is_none()
                || !(5..=SHARED_MAX_Y_VARS).contains(&shape.y_vars())
                || shape.depth() > 32)
        {
            return Err(device(BitzError::Shape));
        }
        if arena.is_some() {
            // Earlier users of the same range may have queued copies.
            ctx.sync().map_err(device)?;
        }
        let (mut device, lanes) =
            KeccakGkrBackend::shared(ctx.device().ordinal, shape, inputs, point, arena)
                .map_err(device)?;
        device.set_ticked_layers(ticked_mask);
        Ok((
            Self {
                state: Rc::new(RefCell::new(SharedKeccakState { device, layers: 0 })),
                completion,
            },
            lanes,
        ))
    }
}

impl ProverBackend for Kernels<'_> {
    type Error = ProveError;

    fn shape(&self) -> Shape {
        self.state.borrow().device.shape()
    }

    fn middle_words(&mut self, instance: &[F128]) -> Result<Vec<F128>, ProveError> {
        self.state
            .borrow_mut()
            .device
            .middle_words(instance)
            .map_err(|_| ProveError::Device)
    }

    fn products(
        &mut self,
        step: usize,
        point: &[F128],
        weights: &[F128],
    ) -> Result<[F128; 47], ProveError> {
        let mut state = self.state.borrow_mut();
        if step != state.layers {
            return Err(ProveError::Device);
        }
        state
            .device
            .products(step, point, weights)
            .map_err(|_| ProveError::Device)
    }

    fn prepare_layer(&mut self, step: usize, challenge: LayerChallenge) -> Result<(), ProveError> {
        self.state
            .borrow_mut()
            .device
            .prepare_layer(step, challenge)
            .map_err(|_| ProveError::Device)
    }

    fn round(&mut self, later: &[F128]) -> Result<RoundEvaluations, ProveError> {
        self.state
            .borrow_mut()
            .device
            .round(later)
            .map_err(|_| ProveError::Device)
    }

    fn bind(&mut self, rho: F128) -> Result<(), ProveError> {
        self.state
            .borrow_mut()
            .device
            .bind(rho)
            .map_err(|_| ProveError::Device)
    }

    fn finish_layer(&mut self) -> Result<Vec<F128>, ProveError> {
        let mut state = self.state.borrow_mut();
        let endpoint = state
            .device
            .finish_layer()
            .map_err(|_| ProveError::Device)?;
        state.layers += 1;
        Ok(endpoint)
    }

    fn fold_inputs(&mut self, pack: &[F128]) -> Result<Vec<F128>, ProveError> {
        let mut state = self.state.borrow_mut();
        if state.layers != state.device.shape().depth() || self.completion.is_some() {
            return Err(ProveError::Device);
        }
        let inputs = state
            .device
            .fold_inputs(pack)
            .map_err(|_| ProveError::Device)?;
        *self.completion = Some(Completed {
            #[cfg(feature = "cuda")]
            layers: state.layers,
        });
        Ok(inputs)
    }
}

// keep: (e) An input fold without the device layer endpoints cannot certify shared ticks.
#[cfg(all(test, feature = "cuda"))]
#[ignore = "requires CUDA"]
#[test]
fn strict_keccak_rejects_premature_fold() -> Result<(), Box<dyn Error>> {
    use crate::{CudaBackend, Shape as ArenaShape};

    let shape = Shape::new(9, 12)?;
    let mut receipt = None;
    let plan = ArenaShape::new(9, 1, vec![]);
    let backend = CudaBackend::new(0, &plan)?;
    let session = backend.session(&plan)?;
    let (mut kernels, _) =
        Kernels::seed(&session, shape, &[&[]], &[F128::default(); 9], &mut receipt)?;
    assert_eq!(
        kernels.fold_inputs(&[F128::default(); 5]),
        Err(ProveError::Device)
    );
    assert!(receipt.is_none());
    Ok(())
}
