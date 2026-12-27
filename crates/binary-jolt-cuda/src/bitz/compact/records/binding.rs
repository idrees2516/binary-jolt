use super::folded::{pack_words, FoldedRecordLayout};
use super::{
    check_trace_domain, CompactError, CompactSource, RecordError, RecordMetadata, RecordTables,
};
use crate::device::schedule::bigint::{launch_payload_copy, BigintPayloadCopyArgs};
use crate::device::telemetry::{self, DeviceTelemetry, Producer, Stage};
use crate::device::{
    DeviceTable, Handle, ProofContext, RegionLease, Shape, Status, TableId, BITZ_FRONT,
    MEMORY_BYTECODE,
};
use jolt_field::F128;
use std::ffi::c_void;

#[derive(Clone, Copy, Debug)]
struct PayloadSlot {
    id: TableId<F128>,
    words: usize,
}

// Only the allocator can issue a payload. Its read-only handle pins the
// allocation, so another generation cannot reuse its address while borrowed.
struct Payload {
    source: CompactSource,
    table: DeviceTable<F128>,
}

impl PayloadSlot {
    fn seal(self, source: CompactSource, table: DeviceTable<F128>) -> Payload {
        debug_assert_eq!(self.words, table.len());
        Payload {
            source,
            table: table.into_read_only(),
        }
    }
}

#[derive(Debug)]
pub(crate) struct BindingLayout {
    primary: PayloadSlot,
    secondary: Option<PayloadSlot>,
    tables: [TableId<F128>; 4],
    recipes: TableId<F128>,
}

#[derive(Debug)]
pub(super) struct PlacedLayout {
    binding: BindingLayout,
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
        let [classes, equations, terms, rectangles] = metadata.descriptors();
        let (recipe, jobs) = metadata.recipe();
        let templates = [classes, equations, terms, rectangles, recipe].map(pack_words);
        Ok(Self {
            binding: metadata.declare_slots(shape, minimum)?,
            templates,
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
        Ok((
            layout.binding.primary.words,
            layout.binding.secondary.map(|slot| slot.words),
        ))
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
        let reserve = |id, i: usize| {
            ctx.reserve(id, layout.templates[i].len())
                .map_err(RecordError::from)
        };
        let [c, e, t, r] = layout.binding.tables;
        let mut tables = [
            reserve(c, 0)?,
            reserve(e, 1)?,
            reserve(t, 2)?,
            reserve(r, 3)?,
            reserve(layout.binding.recipes, 4)?,
        ];
        telemetry::child(Stage::Bitz, Producer::WitnessMetadata, || {
            for (table, template) in tables.iter_mut().zip(&layout.templates) {
                PayloadWriter::new(table, source).write_payload(ctx, source, template)?;
            }
            Ok::<_, RecordError>(())
        })?;
        let mut receipt = ScatterReceipt {
            ticket,
            primary: 0,
            secondary: 0,
        };
        let (primary, secondary) = layout.binding.fill(ctx, source, |primary, secondary| {
            let mixed = secondary.is_some();
            scatter(
                primary.track(&mut receipt.primary),
                secondary.map(|w| w.track(&mut receipt.secondary)),
                &layout.templates,
                layout.jobs,
            )?;
            if receipt.primary == 0 || (mixed && receipt.secondary == 0) {
                return Err(E::from(RecordError::Compact(CompactError::Identity)));
            }
            Ok(())
        })?;
        let [c, e, t, r, recipe] = tables.map(DeviceTable::into_read_only);
        let descriptors = Descriptors {
            primary,
            secondary,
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

    fn track<'b>(self, destination: &'b mut u64) -> PayloadWriter<'b>
    where
        'a: 'b,
    {
        PayloadWriter {
            table: self.table,
            source: self.source,
            completion: Some(destination),
        }
    }

    pub(crate) fn address(&self) -> u64 {
        self.table.device_mut().addr() as u64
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
        let address = self.address();
        if let Some(destination) = self.completion {
            *destination = address;
        }
        Ok(())
    }

    /// Launches a device-resident kernel that fills this payload slab with zero
    /// host/device transfers, and publishes this ticket's completion destination
    /// only after the launch succeeds with at least one launch and zero transfers.
    pub(crate) fn write_resident<'b>(
        self,
        ctx: &ProofContext,
        source: CompactSource,
        call: &'static str,
        reads: impl Iterator<Item = &'b RegionLease> + Clone,
        kernel: impl FnOnce(Handle, u64, usize) -> Status,
    ) -> Result<(), RecordError>
    where
        'a: 'b,
    {
        if source != self.source || !ctx.same_context(&self.table.ctx) {
            return Err(CompactError::Identity.into());
        }
        let address = self.address();
        let capacity = self.capacity();
        let before = DeviceTelemetry::local();
        ctx.launch_leases(
            call,
            std::iter::once(&self.table.lease).chain(reads),
            |stream| kernel(stream, address, capacity),
        )?;
        let work = DeviceTelemetry::local().since(before);
        if work.launches == 0 || work.h2d_bytes != 0 || work.d2h_bytes != 0 {
            return Err(CompactError::Shape.into());
        }
        if let Some(destination) = self.completion {
            *destination = address;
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
        self.write_resident(
            ctx,
            source,
            "bjg_bigint_scatter_payload",
            std::iter::once(&resident.lease),
            |stream, dst, len| {
                let args = BigintPayloadCopyArgs {
                    src: resident.device(),
                    dst: dst as *mut c_void,
                    len: len as u64,
                };
                #[expect(
                    unsafe_code,
                    reason = "both pointers are leased device tables validated on `stream`"
                )]
                // SAFETY: `resident` and `self.table` are live leased tables of length `len` on `ctx`.
                unsafe {
                    launch_payload_copy(&args, stream)
                }
            },
        )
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
    primary: Payload,
    secondary: Option<Payload>,
    tables: [DeviceTable<F128>; 4],
}

impl Descriptors {
    pub(crate) fn borrow<'a>(
        &'a self,
        source: CompactSource,
        primary: &'a DeviceTable<F128>,
        secondary: Option<&'a DeviceTable<F128>>,
    ) -> Result<RecordTables<'a>, CompactError> {
        let check = |expected: &Payload, actual: &DeviceTable<F128>| {
            if expected.source != source
                || !expected.table.ctx.same_context(&actual.ctx)
                || !expected.table.lease.same_claim(&actual.lease)
                || expected.table.len() != actual.len()
                || !actual.is_read_only()
            {
                return Err(CompactError::Identity);
            }
            Ok(())
        };
        check(&self.primary, primary)?;
        match (&self.secondary, secondary) {
            (Some(expected), Some(actual)) => check(expected, actual)?,
            (None, None) => {}
            _ => return Err(CompactError::Shape),
        }
        Ok(RecordTables::borrow(
            primary,
            secondary,
            self.tables.each_ref(),
        ))
    }

    pub(crate) fn tables(&self, source: CompactSource) -> Result<RecordTables<'_>, CompactError> {
        self.borrow(
            source,
            &self.primary.table,
            self.secondary.as_ref().map(|p| &p.table),
        )
    }
}

impl BindingLayout {
    fn fill<E: From<RecordError>>(
        &self,
        ctx: &ProofContext,
        source: CompactSource,
        write: impl FnOnce(PayloadWriter<'_>, Option<PayloadWriter<'_>>) -> Result<(), E>,
    ) -> Result<(Payload, Option<Payload>), E> {
        check_trace_domain(source.trace_rows).map_err(RecordError::from)?;
        let reserve =
            |slot: PayloadSlot| ctx.reserve(slot.id, slot.words).map_err(RecordError::from);
        let mut primary = reserve(self.primary)?;
        let mut secondary = self.secondary.map(reserve).transpose()?;
        write(
            PayloadWriter::new(&mut primary, source),
            secondary
                .as_mut()
                .map(|table| PayloadWriter::new(table, source)),
        )?;
        Ok((
            self.primary.seal(source, primary),
            self.secondary
                .zip(secondary)
                .map(|(slot, table)| slot.seal(source, table)),
        ))
    }
}

impl RecordMetadata {
    fn declare_slots(
        &self,
        shape: &mut Shape,
        minimum: usize,
    ) -> Result<BindingLayout, RecordError> {
        let (first, second) = self.payload_lengths();
        let mut slot =
            |m_family: bool, bytes: usize, min_words: usize| -> Result<PayloadSlot, RecordError> {
                let words = bytes.div_ceil(16).max(min_words);
                let stages = if m_family {
                    0..=MEMORY_BYTECODE + 1
                } else {
                    0..=BITZ_FRONT
                };
                Ok(PayloadSlot {
                    words,
                    id: shape.table(words, stages)?,
                })
            };
        let primary = slot(self.layout().has_m_blocks(), first, minimum)?;
        let secondary = second.map(|bytes| slot(false, bytes, 0)).transpose()?;
        let mut declare =
            |words: &[u64]| shape.table(words.len().div_ceil(2).max(1), BITZ_FRONT..=BITZ_FRONT);
        let [classes, equations, terms, rectangles] = self.descriptors();
        Ok(BindingLayout {
            primary,
            secondary,
            tables: [
                declare(classes)?,
                declare(equations)?,
                declare(terms)?,
                declare(rectangles)?,
            ],
            recipes: declare(self.recipe().0)?,
        })
    }
}
