//! The image batch and the static opening read the same immutable table.

use std::sync::Arc;

use binary_jolt_arith::BitsRow;
use binary_jolt_pcs::commit::StaticProverState;
use binary_jolt_verifier::commitment::{Face, StaticGeometry};
use binary_jolt_verifier::whir::merkle::Digest;

use super::{
    lock, FoldedWhirError, Span, StaticKey, Stream, WhirWorkspace, STATIC_CODEWORD, STATIC_ROWS,
    STATIC_TREE,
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

    pub(super) fn invalidate_context(ctx: &ProofContext) {
        ctx.device().invalidate_static_whir();
    }

    pub(super) fn try_reuse(
        cache: &mut Option<Self>,
        stream: &Stream,
        plan: &ArenaPlan,
        key: &StaticKey,
        rows: &[BitsRow],
        rows_offset: u64,
        exact_spans: Option<StaticSpans>,
    ) -> bool {
        if cache.is_some() {
            return false;
        }
        let device = stream.context().device();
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

    pub(super) fn record_authenticated(stream: &Stream, spans: StaticSpans, key: &StaticKey) {
        let device = stream.context().device();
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
        stream: &Stream,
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
                telemetry::static_rows_h2d(size_of_val(rows) as u64);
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
            &Stream::Arena(ctx.clone()),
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
        stream: &Stream,
        plan: &ArenaPlan,
        workspace: &WhirWorkspace,
        digest: Digest,
    ) -> Result<Option<u64>, FoldedWhirError> {
        let Some(&(region, offset)) = plan
            .regions()
            .iter()
            .find(|(region, _)| region.name == STATIC_ROWS)
        else {
            StaticCache::reconcile_plan(stream.context());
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
