//! The image batch and the static opening read the same immutable table.

use std::sync::Arc;

use binary_jolt_arith::BitsRow;
use binary_jolt_pcs::commit::StaticProverState;
use binary_jolt_verifier::commitment::{Face, StaticGeometry};
use binary_jolt_verifier::whir::merkle::Digest;

use super::{
    lock, ArenaStream, FoldedWhirError, Span, StaticKey, WhirStream, WhirWorkspace,
    STATIC_CODEWORD, STATIC_ROWS, STATIC_TREE,
};
use crate::device::{telemetry, ArenaPlan, ProofContext};

/// Arena spans of the three immutable static WHIR regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::device) struct StaticSpans {
    pub(super) rows: Span,
    pub(super) codeword: Span,
    pub(super) tree: Span,
}

/// Authenticated static WHIR table resident on a parked [`DeviceInner`](crate::device::DeviceInner).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::device) struct AuthenticatedStatic {
    pub(in crate::device) spans: StaticSpans,
    pub(super) key: StaticKey,
}

pub(in crate::device) fn plan_preserves_spans(plan: &ArenaPlan, spans: StaticSpans) -> bool {
    let preserves = |name: &str, expected: Span| {
        plan.regions().iter().any(|&(region, offset)| {
            region.name == name
                && region.first == 0
                && region.last == u32::MAX
                && offset == expected.offset
                && region.bytes >= expected.bytes
        })
    };
    preserves(STATIC_ROWS, spans.rows)
        && preserves(STATIC_CODEWORD, spans.codeword)
        && preserves(STATIC_TREE, spans.tree)
}

#[derive(Debug)]
pub(super) enum StaticCache {
    Staged(StaticKey),
    Authenticated(StaticKey),
}

impl StaticCache {
    /// Clears any cached static table on `ctx`'s parked device whose spans are
    /// not preserved across the active plan.
    pub(super) fn reconcile_plan(ctx: &ProofContext) {
        ctx.device().reconcile_static_whir(&ctx.device().plan);
    }

    pub(super) fn invalidate_context(ctx: Option<&ProofContext>) {
        if let Some(ctx) = ctx {
            ctx.device().invalidate_static_whir();
        }
    }

    pub(super) fn try_reuse(
        cache: &mut Option<Self>,
        stream: &dyn WhirStream,
        plan: &ArenaPlan,
        key: &StaticKey,
        rows: &[BitsRow],
        rows_offset: u64,
        exact_spans: Option<StaticSpans>,
    ) -> bool {
        if cache.is_some() {
            return false;
        }
        let Some(ctx) = stream.context() else {
            return false;
        };
        let device = ctx.device();
        if device.arena.is_null() {
            return false;
        }
        let rows_bytes = size_of_val(rows) as u64;
        let mut slot = lock(&device.static_whir);
        let Some(entry) = slot.as_ref() else {
            return false;
        };
        let matches = plan_preserves_spans(plan, entry.spans)
            && entry.key == *key
            && entry.spans.rows.offset == rows_offset
            && entry.spans.rows.bytes == rows_bytes
            && exact_spans.is_none_or(|spans| entry.spans == spans);
        if matches {
            *cache = Some(Self::Authenticated(key.clone()));
            true
        } else {
            *slot = None;
            false
        }
    }

    pub(super) fn record_authenticated(
        stream: &dyn WhirStream,
        spans: StaticSpans,
        key: &StaticKey,
    ) {
        let Some(ctx) = stream.context() else {
            return;
        };
        let device = ctx.device();
        if device.arena.is_null() || !plan_preserves_spans(&device.plan, spans) {
            device.invalidate_static_whir();
            return;
        }
        *lock(&device.static_whir) = Some(AuthenticatedStatic {
            spans,
            key: key.clone(),
        });
    }

    pub(super) fn stage(
        cache: &mut Option<Self>,
        stream: &dyn WhirStream,
        offset: u64,
        key: &StaticKey,
        rows: &[BitsRow],
    ) -> Result<(), FoldedWhirError> {
        match cache {
            Some(Self::Staged(held) | Self::Authenticated(held)) if held != key => {
                Err(FoldedWhirError::Binding)
            }
            Some(_) => Ok(()),
            None => {
                Self::invalidate_context(stream.context());
                stream.upload(offset, rows.as_flattened())?;
                if stream.context().is_some() {
                    telemetry::static_rows_h2d(size_of_val(rows) as u64);
                }
                *cache = Some(Self::Staged(key.clone()));
                Ok(())
            }
        }
    }
}

#[derive(Debug)]
pub(crate) struct StaticRows {
    key: StaticKey,
    rows: Arc<Vec<BitsRow>>,
}

/// A read-only image span. The static row region is reserved for the full
/// lifetime of this context and only its compute stream reads the span.
pub(crate) struct ImageFace<'a> {
    ctx: &'a ProofContext,
    address: u64,
    words: usize,
}

impl ImageFace<'_> {
    pub(crate) fn address(&self, ctx: &ProofContext, words: usize) -> Option<u64> {
        (ctx.same_context(self.ctx) && words == self.words).then_some(self.address)
    }
}

impl StaticRows {
    pub(crate) fn new(
        geometry: StaticGeometry,
        rows: &Arc<Vec<BitsRow>>,
        state: &StaticProverState,
    ) -> Option<Self> {
        if geometry != state.geometry() || !std::ptr::eq(rows.as_slice(), state.rows()) {
            return None;
        }
        Some(Self {
            key: StaticKey {
                geometry,
                suite: state.hash_suite(),
                root: state.root(),
            },
            rows: Arc::clone(rows),
        })
    }

    pub(crate) fn image(&self) -> &[u64] {
        let start = self.key.geometry.face_offset(Face::Image);
        let words = 1 << self.key.geometry.log_image_words();
        &self.rows[start..].as_flattened()[..words]
    }

    pub(crate) fn borrow_image<'a>(
        &self,
        ctx: &'a ProofContext,
        digest: Digest,
    ) -> Result<Option<ImageFace<'a>>, FoldedWhirError> {
        let Some(start) = self.stage_image(
            &ArenaStream(ctx.clone()),
            &ctx.device().plan,
            ctx.whir_workspace(),
            digest,
        )?
        else {
            return Ok(None);
        };
        let image = self.image();
        let address = ctx.arena_address(start, size_of_val(image))?.addr() as u64;
        Ok(Some(ImageFace {
            ctx,
            address,
            words: image.len(),
        }))
    }

    pub(super) fn stage_image(
        &self,
        stream: &dyn WhirStream,
        plan: &ArenaPlan,
        workspace: &WhirWorkspace,
        digest: Digest,
    ) -> Result<Option<u64>, FoldedWhirError> {
        let Some(&(region, offset)) = plan
            .regions()
            .iter()
            .find(|(region, _)| region.name == STATIC_ROWS)
        else {
            if let Some(ctx) = stream.context() {
                StaticCache::reconcile_plan(ctx);
            }
            return Ok(None);
        };
        if workspace
            .program
            .get()
            .is_some_and(|(bound, key)| *bound != digest || *key != self.key)
            || region.bytes < size_of_val(self.rows.as_slice()) as u64
        {
            return Err(FoldedWhirError::Binding);
        }
        let mut cache = lock(&workspace.static_cache);
        let _ = StaticCache::try_reuse(
            &mut cache, stream, plan, &self.key, &self.rows, offset, None,
        );
        StaticCache::stage(&mut cache, stream, offset, &self.key, &self.rows)?;
        let face = self.key.geometry.face_offset(Face::Image);
        Ok(Some(offset + (face * size_of::<BitsRow>()) as u64))
    }
}

#[cfg(all(test, feature = "cuda"))]
mod tests {
    #![expect(
        clippy::unwrap_used,
        reason = "device static cache parity test constructs valid fixtures"
    )]

    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    use binary_jolt_pcs::backend::CheckedCommitShape;
    use binary_jolt_pcs::commit::{commit_static, commit_with_parameters, StaticProverState};
    use binary_jolt_pcs::open::{
        open_committed_backend_oracle_with_selection, open_committed_with_selection,
    };
    use binary_jolt_transcript::{LaneInspection, ScriptedLaneInspection};
    use binary_jolt_verifier::commitment::{
        BitsGeometry, BitsOpening, FaceClaim, StaticGeometry, StaticOpening,
    };
    use binary_jolt_verifier::transcript::recorded_fixture;
    use binary_jolt_verifier::whir::join::CommittedOpeningProof;
    use binary_jolt_verifier::whir::join_schedule::Selection;
    use binary_jolt_verifier::whir::params::{ParameterSet, TraceOpening};
    use jolt_field::F128;
    use tracing::span::Id;
    use tracing::Subscriber;
    use tracing_subscriber::layer::{Context, Layer, SubscriberExt};
    use tracing_subscriber::registry::LookupSpan;

    use super::super::{commit, FoldedWhirOracle, WhirArena};
    use super::{ArenaStream, BitsRow, StaticRows, WhirStream};
    use crate::device::budget::OPEN;
    use crate::device::{Device, DeviceTelemetry, Shape};

    fn values(seed: u128, len: usize) -> Vec<F128> {
        (0..len as u128)
            .map(|i| F128::from_raw((seed + i).rotate_left(43) ^ 0x5bd1_e995))
            .collect()
    }

    fn test_rows(log_rows: usize, salt: u64) -> Vec<BitsRow> {
        (0_u64..(1_u64 << log_rows))
            .map(|i| {
                [
                    i.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ salt,
                    i.rotate_left(17) ^ 0xa5a5_5a5a_1234_5678,
                    i.wrapping_mul(3) ^ salt.rotate_left(9),
                    i.wrapping_add(11),
                ]
            })
            .collect()
    }

    struct StaticCase {
        geometry: BitsGeometry,
        statics: StaticGeometry,
        selection: Selection,
        trace_rows: Arc<[BitsRow]>,
        static_rows: Arc<Vec<BitsRow>>,
        static_state: StaticProverState,
        points: [Vec<F128>; 6],
        program_digest: [u8; 32],
    }

    impl StaticCase {
        fn new(
            log_rows: usize,
            bytecode_log: usize,
            static_salt: u64,
            point_seed: u128,
            program_digest: [u8; 32],
        ) -> Self {
            let geometry = BitsGeometry { log_rows };
            let statics = StaticGeometry::new(bytecode_log, 2).unwrap();
            let join = Selection::force_join(geometry, statics, ParameterSet::default())
                .unwrap()
                .unwrap();
            let static_rows = Arc::new(test_rows(statics.log_rows(), static_salt));
            let (_, static_state) = commit_static(
                statics,
                &static_rows,
                &mut recorded_fixture(b"device-static-reuse"),
            )
            .unwrap();
            Self {
                geometry,
                statics,
                selection: Selection::Join(join),
                trace_rows: test_rows(log_rows, point_seed as u64).into(),
                static_rows,
                static_state,
                points: [
                    values(point_seed, log_rows),
                    values(point_seed + 100, 8),
                    values(point_seed + 200, 256),
                    values(point_seed + 300, bytecode_log),
                    values(point_seed + 400, 8),
                    values(point_seed + 500, 256),
                ],
                program_digest,
            }
        }

        fn commit_shape(&self) -> CheckedCommitShape {
            CheckedCommitShape::trace(
                self.geometry,
                ParameterSet::default(),
                TraceOpening::Committed {
                    statics: self.statics,
                },
            )
            .unwrap()
        }

        fn opening(&self) -> (BitsOpening<'_>, StaticOpening<'_>) {
            let [row, column, columns, bytecode_row, face_column, face_columns] = &self.points;
            let face = |row_point| FaceClaim {
                row_point,
                column_point: face_column,
                columns: face_columns,
            };
            (
                BitsOpening {
                    geometry: self.geometry,
                    row_point: row,
                    column_point: column,
                    columns,
                },
                StaticOpening {
                    geometry: self.statics,
                    bytecode: face(bytecode_row),
                    image: Some(face(&[])),
                },
            )
        }

        fn expected(&self) -> (CommittedOpeningProof, LaneInspection) {
            let mut transcript = recorded_fixture(b"device-static-reuse-open");
            let (_, state) = commit_with_parameters(
                self.geometry,
                ParameterSet::default(),
                TraceOpening::Committed {
                    statics: self.statics,
                },
                &self.trace_rows,
                &mut transcript,
            )
            .unwrap();
            let (trace, statics) = self.opening();
            let proof = open_committed_with_selection(
                state,
                &self.static_state,
                &trace,
                &statics,
                self.selection.clone(),
                &mut transcript,
            )
            .unwrap();
            (proof, transcript.state())
        }
    }

    struct StaticCommitCounter(Arc<AtomicUsize>);

    impl<S: Subscriber + for<'a> LookupSpan<'a>> Layer<S> for StaticCommitCounter {
        fn on_enter(&self, id: &Id, ctx: Context<'_, S>) {
            if ctx
                .span(id)
                .is_some_and(|span| span.name() == "cuda.whir.static_commit")
            {
                let _ = self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
    }

    fn run_fresh_context(
        device: &Device,
        case: &StaticCase,
    ) -> (CommittedOpeningProof, LaneInspection, u64, usize) {
        let commit_shape = case.commit_shape();
        let ctx = device.begin().unwrap();
        let arena = WhirArena::new(device.plan(), &commit_shape).unwrap();
        ArenaStream(ctx.clone())
            .upload(arena.rows.offset, case.trace_rows.as_flattened())
            .unwrap();
        ctx.whir_workspace()
            .bind_program(
                case.program_digest,
                case.statics,
                case.static_state.hash_suite(),
                case.static_state.root(),
            )
            .unwrap();
        let staged = StaticRows::new(case.statics, &case.static_rows, &case.static_state).unwrap();
        let commits = Arc::new(AtomicUsize::new(0));
        let subscriber =
            tracing_subscriber::registry().with(StaticCommitCounter(Arc::clone(&commits)));
        let before = DeviceTelemetry::local();
        let (proof, state) = tracing::subscriber::with_default(subscriber, || {
            let _image = staged.borrow_image(&ctx, case.program_digest).unwrap();
            let mut transcript = recorded_fixture(b"device-static-reuse-open");
            let resident = ctx.resident_rows(case.trace_rows.len());
            let (_, oracle) = commit(&ctx, resident, commit_shape, &mut transcript).unwrap();
            let FoldedWhirOracle { state, claim, .. } = oracle;
            let (trace, statics) = case.opening();
            let proof = open_committed_backend_oracle_with_selection(
                state,
                &case.static_state,
                &trace,
                &statics,
                case.selection.clone(),
                &mut transcript,
            )
            .unwrap();
            drop(claim);
            (proof, transcript.state())
        });
        let uploaded = DeviceTelemetry::local().since(before).static_rows_h2d;
        drop(ctx);
        (proof, state, uploaded, commits.load(Ordering::Relaxed))
    }

    // keep: (b) parked device reuses authenticated static WHIR across fresh contexts with CPU parity and invalidates on key change, arena reallocation, or incompatible replan
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn device_static_whir_reuses_across_contexts_and_invalidates() {
        let case_a1 = StaticCase::new(12, 1, 0x11, 1, [0xaa; 32]);
        let case_a2 = StaticCase::new(12, 1, 0x11, 77, [0xaa; 32]);
        let case_b = StaticCase::new(12, 1, 0x22, 155, [0xbb; 32]);
        assert_eq!(case_a1.static_state.root(), case_a2.static_state.root());
        assert_ne!(case_a1.static_state.root(), case_b.static_state.root());

        let static_bytes = size_of_val(case_a1.static_rows.as_slice()) as u64;
        let expected_a1 = case_a1.expected();
        let expected_a2 = case_a2.expected();
        let expected_b = case_b.expected();

        let commit_shape = case_a1.commit_shape();
        let mut base_shape = Shape::new(10, 4, Vec::new());
        base_shape.commit(&commit_shape).unwrap();
        let mut device = Device::new(0, &base_shape).unwrap();

        // Two fresh contexts on one parked device with the same key and spans:
        // one static upload and one static commit total, matching CPU parity on both.
        let (proof1, state1, upload1, commits1) = run_fresh_context(&device, &case_a1);
        assert_eq!((proof1, state1), expected_a1);
        assert_eq!((upload1, commits1), (static_bytes, 1));

        let (proof2, state2, upload2, commits2) = run_fresh_context(&device, &case_a2);
        assert_eq!((proof2, state2), expected_a2);
        assert_eq!((upload2, commits2), (0, 0));

        // Key change on the same arena invalidates and re-authenticates with CPU parity.
        let (proof3, state3, upload3, commits3) = run_fresh_context(&device, &case_b);
        assert_eq!((proof3, state3), expected_b);
        assert_eq!((upload3, commits3), (static_bytes, 1));

        // Arena reallocation invalidates the cached key even when the same key returns.
        let mut larger_shape = Shape::new(10, 4, Vec::new());
        larger_shape.commit(&commit_shape).unwrap();
        let _ = larger_shape.table::<u64>(4 << 20, 0..=OPEN).unwrap();
        device = device.replan(&larger_shape).unwrap();

        let (proof4, state4, upload4, commits4) = run_fresh_context(&device, &case_b);
        assert_eq!((proof4, state4), expected_b);
        assert_eq!((upload4, commits4), (static_bytes, 1));

        let (proof5, state5, upload5, commits5) = run_fresh_context(&device, &case_b);
        assert_eq!((proof5, state5), expected_b);
        assert_eq!((upload5, commits5), (0, 0));

        // Incompatible replan without arena reallocation invalidates the cached static table.
        let no_static_shape = Shape::new(10, 4, Vec::new());
        device = device.replan(&no_static_shape).unwrap();
        device = device.replan(&larger_shape).unwrap();

        let (proof6, state6, upload6, commits6) = run_fresh_context(&device, &case_b);
        assert_eq!((proof6, state6), expected_b);
        assert_eq!((upload6, commits6), (static_bytes, 1));
    }
}
