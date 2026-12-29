use super::folded::FoldedRecordLayout;
use super::{
    check_trace_domain, CompactError, CompactSource, RecordError, RecordMetadata, RecordTables,
};
use crate::device::schedule::bigint::{launch_payload_copy, BigintPayloadCopyArgs};
use crate::device::telemetry::{self, DeviceTelemetry, Producer, Stage};
use crate::device::{
    DeviceTable, ProofContext, RegionLease, Shape, TableId, BITZ_FRONT, MEMORY_BYTECODE,
};
use jolt_field::F128;
use std::ffi::c_void;

fn pack_words(words: &[u64]) -> Vec<F128> {
    words
        .chunks(2)
        .map(|pair| {
            let (lo, rest) = pair.split_first().unwrap_or((&0, &[]));
            F128::from_raw(u128::from(*lo) | u128::from(rest.first().copied().unwrap_or(0)) << 64)
        })
        .collect()
}

#[derive(Debug)]
pub(super) struct PlacedLayout {
    primary: (TableId<F128>, usize),
    secondary: Option<(TableId<F128>, usize)>,
    tables: [TableId<F128>; 5],
    templates: [Vec<F128>; 5],
    jobs: usize,
    trace_rows: u64,
}

impl PlacedLayout {
    pub(super) fn new(
        shape: &mut Shape,
        metadata: &RecordMetadata,
        minimum: usize,
        trace_rows: u64,
    ) -> Result<Self, RecordError> {
        let (first, second) = metadata.payload_lengths();
        let mut slot = |m_family: bool, bytes: usize, min_words: usize| {
            let words = bytes.div_ceil(16).max(min_words);
            let end = if m_family {
                MEMORY_BYTECODE + 1
            } else {
                BITZ_FRONT
            };
            Ok::<_, RecordError>((shape.table(words, 0..=end)?, words))
        };
        let primary = slot(metadata.layout().has_m_blocks(), first, minimum)?;
        let secondary = second.map(|bytes| slot(false, bytes, 0)).transpose()?;
        let [classes, equations, terms, rectangles] = metadata.descriptors();
        let (recipe, jobs) = metadata.recipe();
        let raw = [classes, equations, terms, rectangles, recipe];
        let mut declare =
            |words: &[u64]| shape.table(words.len().div_ceil(2).max(1), BITZ_FRONT..=BITZ_FRONT);
        let tables = [
            declare(raw[0])?,
            declare(raw[1])?,
            declare(raw[2])?,
            declare(raw[3])?,
            declare(raw[4])?,
        ];
        Ok(Self {
            primary,
            secondary,
            tables,
            templates: raw.map(pack_words),
            jobs,
            trace_rows,
        })
    }
}

impl FoldedRecordLayout {
    pub(crate) fn placed_capacities(&self) -> Result<(usize, Option<usize>), RecordError> {
        let layout = self
            .placed
            .as_ref()
            .ok_or(RecordError::Compact(CompactError::Binding))?;
        Ok((layout.primary.1, layout.secondary.map(|(_, words)| words)))
    }

    // Only shape-sized templates cross the host boundary. The replay writer
    // scatters both payloads, including the cycle references and placed advice.
    pub(crate) fn prepare_placed<E: From<RecordError>>(
        &self,
        ctx: &ProofContext,
        source: CompactSource,
        ticket: u64,
        scatter: impl FnOnce(
            PayloadWriter<'_>,
            Option<PayloadWriter<'_>>,
            &[Vec<F128>; 5],
            usize,
        ) -> Result<(), E>,
    ) -> Result<(Descriptors, DeviceTable<F128>, usize, ScatterReceipt), E> {
        let layout = self
            .placed
            .as_ref()
            .ok_or(RecordError::Compact(CompactError::Binding))?;
        if ticket == 0 || source.epoch == 0 || layout.trace_rows != source.trace_rows {
            return Err(RecordError::Compact(CompactError::Identity).into());
        }
        let reserve = |(id, words)| ctx.reserve(id, words).map_err(RecordError::from);
        let mut tables = [
            reserve((layout.tables[0], layout.templates[0].len()))?,
            reserve((layout.tables[1], layout.templates[1].len()))?,
            reserve((layout.tables[2], layout.templates[2].len()))?,
            reserve((layout.tables[3], layout.templates[3].len()))?,
            reserve((layout.tables[4], layout.templates[4].len()))?,
        ];
        telemetry::child(Stage::Bitz, Producer::WitnessMetadata, || {
            for (table, template) in tables.iter_mut().zip(&layout.templates) {
                PayloadWriter::new(table, source).write_payload(ctx, source, template)?;
            }
            Ok::<_, RecordError>(())
        })?;
        check_trace_domain(source.trace_rows).map_err(RecordError::from)?;
        let mut primary = reserve(layout.primary)?;
        let mut secondary = layout.secondary.map(reserve).transpose()?;
        let mut receipt = ScatterReceipt {
            ticket,
            primary: 0,
            secondary: 0,
        };
        scatter(
            PayloadWriter::tracked(&mut primary, source, &mut receipt.primary),
            secondary
                .as_mut()
                .map(|table| PayloadWriter::tracked(table, source, &mut receipt.secondary)),
            &layout.templates,
            layout.jobs,
        )?;
        if receipt.primary == 0 || (layout.secondary.is_some() && receipt.secondary == 0) {
            return Err(E::from(RecordError::Compact(CompactError::Identity)));
        }
        let [c, e, t, r, recipe] = tables.map(DeviceTable::into_read_only);
        let descriptors = Descriptors {
            source,
            primary: primary.into_read_only(),
            secondary: secondary.map(DeviceTable::into_read_only),
            tables: [c, e, t, r],
        };
        Ok((descriptors, recipe, layout.jobs, receipt))
    }
}

/// A loader can fill its slab once. Lending the table itself would let the
/// loader clone a writable handle before the allocator seals the original.
pub(crate) struct PayloadWriter<'a> {
    table: &'a mut DeviceTable<F128>,
    source: CompactSource,
    completion: Option<&'a mut u64>,
}

impl<'a> PayloadWriter<'a> {
    pub(crate) fn new(table: &'a mut DeviceTable<F128>, source: CompactSource) -> Self {
        Self {
            table,
            source,
            completion: None,
        }
    }

    fn tracked(
        table: &'a mut DeviceTable<F128>,
        source: CompactSource,
        destination: &'a mut u64,
    ) -> Self {
        Self {
            table,
            source,
            completion: Some(destination),
        }
    }

    pub(crate) fn capacity(&self) -> usize {
        self.table.len()
    }

    // Only a completed write can publish this particular ticket's destination.
    pub(crate) fn write_payload(
        self,
        ctx: &ProofContext,
        source: CompactSource,
        fields: &[F128],
    ) -> Result<(), RecordError> {
        if source != self.source || !ctx.same_context(&self.table.ctx) {
            return Err(CompactError::Identity.into());
        }
        if fields.len() != self.capacity() {
            return Err(CompactError::Shape.into());
        }
        self.table.ctx.write_host(self.table, fields)?;
        if let Some(destination) = self.completion {
            *destination = self.table.device_mut().addr() as u64;
        }
        Ok(())
    }

    /// Scatters a device-resident payload table directly into this slab via the
    /// grid-stride resident copy kernel (`bjg_bigint_scatter_payload`) with zero
    /// host/device transfers.
    pub(crate) fn write_from_device(
        self,
        ctx: &ProofContext,
        source: CompactSource,
        resident: &DeviceTable<F128>,
    ) -> Result<(), RecordError> {
        if !ctx.same_context(&resident.ctx) || resident.len() != self.capacity() {
            return Err(CompactError::Shape.into());
        }
        if source != self.source || !ctx.same_context(&self.table.ctx) {
            return Err(CompactError::Identity.into());
        }
        let dst = self.table.device_mut().addr() as u64;
        let len = self.capacity() as u64;
        let before = DeviceTelemetry::local();
        let leases: [&RegionLease; 2] = [&self.table.lease, &resident.lease];
        ctx.launch_leases("bjg_bigint_scatter_payload", leases.into_iter(), |stream| {
            let args = BigintPayloadCopyArgs {
                src: resident.device(),
                dst: dst as *mut c_void,
                len,
            };
            #[expect(
                unsafe_code,
                reason = "both pointers are leased device tables validated on `stream`"
            )]
            // SAFETY: `resident` and `self.table` are live leased tables of length `len` on `ctx`.
            unsafe {
                launch_payload_copy(&args, stream)
            }
        })?;
        let work = DeviceTelemetry::local().since(before);
        if work.launches == 0 || work.h2d_bytes != 0 || work.d2h_bytes != 0 {
            return Err(CompactError::Shape.into());
        }
        if let Some(destination) = self.completion {
            *destination = dst;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
#[repr(C)]
pub(crate) struct ScatterReceipt {
    ticket: u64,
    primary: u64,
    secondary: u64,
}

impl ScatterReceipt {
    pub(crate) fn matches(&self, ticket: u64, [primary, _, _, secondary]: [u64; 4]) -> bool {
        self.ticket == ticket && self.primary == primary && self.secondary == secondary
    }
}

pub(crate) struct Descriptors {
    source: CompactSource,
    primary: DeviceTable<F128>,
    secondary: Option<DeviceTable<F128>>,
    tables: [DeviceTable<F128>; 4],
}

impl Descriptors {
    pub(crate) fn tables(&self, source: CompactSource) -> Result<RecordTables<'_>, CompactError> {
        if self.source != source
            || !self.primary.is_read_only()
            || self.secondary.as_ref().is_some_and(|t| !t.is_read_only())
        {
            return Err(CompactError::Identity);
        }
        Ok(RecordTables::borrow(
            &self.primary,
            self.secondary.as_ref(),
            self.tables.each_ref(),
        ))
    }
}
