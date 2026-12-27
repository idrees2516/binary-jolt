#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
mod messages;
#[cfg(all(test, feature = "test-utils"))]
pub(in crate::backend) mod oracle;
#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
pub(in crate::backend) mod writer;
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use std::sync::Arc;
#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
use writer::Layout as WriterLayout;
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use writer::{ArithmeticWriter, Scatter};

#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use super::shared::Shared;
use crate::backend::CudaSession;
use crate::bitz::aux_reduce::records_projection::PlacedRows;
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use crate::bitz::aux_reduce::records_projection::ScatterRows;
use crate::bitz::aux_reduce::records_projection::{folded_view, split_catalogue};
use crate::bitz::compact::{
    CompactSource, PayloadWriter, RecordError, RecordMetadata, RecordTables, ScatterReceipt,
};
use crate::bitz::launch::BitzBitViewArgs;
use crate::device::DeviceTable;
use binary_jolt_integer::Modulus;
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use binary_jolt_prover::bitz::front::IntegerRun;
use binary_jolt_prover::bitz::front::PlacedGeometry;
use binary_jolt_prover::error::BinaryJoltProverError;
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use binary_jolt_transcript::schedule::Output;
use binary_jolt_verifier::bitz::auxiliary::AuxSource;
use binary_jolt_verifier::bitz::leaves::PieceClass;
use binary_jolt_verifier::bitz::piop::IntegerLayout;
use binary_jolt_verifier::bitz::plan::{BitzPlan, PrimeSource};
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use binary_jolt_verifier::grinding::VectorProver;
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use binary_jolt_verifier::transcript::BinaryJoltTranscript;
use std::sync::atomic::{AtomicU64, Ordering};

use jolt_field::F128;

use crate::bitz::aux_reduce::FoldedReduction;
use crate::bitz::tree::folded::{PlacedBanks, PlacedForestLayout};
use crate::device::replay::m_records::{MScatterPlan, M_STATUS_WORDS};
use crate::device::replay::x_ingress::{XIngressPlan, X_EVENT_WORDS, X_PORT_SIDE_WORDS};
use crate::device::whir::{AuxiliaryRows, AuxiliaryWhir, GRIND_FIELDS};
use crate::device::{ProofContext, Shape, TableId, BITZ_FRONT, OUTER};

use super::partials::PartialLayout;
use super::piop::BitzPiopLayout;
#[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
use super::piop::PrimeParameters;
use super::{device_error, BitzError};
#[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
use crate::backend::outer::sparse::JointOuter;
use crate::backend::outer::sparse::{SparseLayout, SparseReplay};

#[derive(Debug, thiserror::Error)]
#[error("resident BitZ requires the placed arithmetic binding for this proof")]
pub(super) struct MissingPlacement;

#[derive(Debug, Clone, Copy)]
pub(in crate::backend) struct ResidentMPackScratch {
    pub class_table: TableId<u8>,
    pub max_bytecode_rows: usize,
    pub tiles: TableId<u64>,
    pub tile_words: usize,
    pub status: TableId<u64>,
}

#[derive(Debug, Clone, Copy)]
pub(in crate::backend) struct ResidentXPackScratch {
    pub events: TableId<u64>,
    pub events_words: usize,
    pub port_side: TableId<u64>,
    pub port_side_words: usize,
    pub tile_counts: TableId<u32>,
    pub tile_words: usize,
}

#[derive(Debug, Clone, Copy)]
pub(in crate::backend) struct ResidentPackScratch {
    pub m: Option<ResidentMPackScratch>,
    pub x: Option<ResidentXPackScratch>,
}

#[derive(Debug)]
pub(crate) struct BitzLayouts {
    integer: IntegerLayout,
    plan: BitzPlan,
    pub(in crate::backend) sparse: Vec<SparseLayout>,
    piop: BitzPiopLayout,
    partials: PartialLayout,
    tree: Box<PlacedForestLayout>,
    auxiliary: Option<Auxiliary>,
    guard: TableId<F128>,
    #[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
    writer: Option<WriterLayout>,
    catalogue: (TableId<F128>, Vec<[u64; 10]>),
    fault_slot: Option<TableId<F128>>,
    staged_primary: Option<TableId<F128>>,
    staged_secondary: Option<TableId<F128>>,
    pack_scratch: Option<ResidentPackScratch>,
}

#[derive(Debug)]
struct Auxiliary {
    source: AuxSource,
    reduction: FoldedReduction,
    whir: AuxiliaryWhir,
}

impl From<RecordError> for BitzError {
    fn from(error: RecordError) -> Self {
        device_error(error)
    }
}

pub(in crate::backend) struct ArithmeticWorkspace<'a> {
    pub ticket: u64,
    pub scatter: ScatterReceipt,
    pub fq: DeviceTable<F128>,
    pub grind: DeviceTable<F128>,
    pub recipe: (&'a DeviceTable<F128>, usize),
    pub partials: [DeviceTable<F128>; 3],
    pub split: [DeviceTable<F128>; 4],
    pub catalogue: DeviceTable<F128>,
    pub auxiliary: Option<(&'a AuxSource, &'a FoldedReduction, AuxiliaryRows)>,
}

// Scatter and template installation precede the device prime draw.
pub(in crate::backend) trait ArithmeticReplay<R> {
    fn scatter(
        &mut self,
        payloads: (PayloadWriter<'_>, Option<PayloadWriter<'_>>),
        templates: &[Vec<F128>; 5],
        catalogue: (PayloadWriter<'_>, &[[u64; 10]]),
        jobs: usize,
    ) -> Result<(), BitzError>;

    fn bind(
        &mut self,
        plan: &BitzPlan,
        records: (RecordTables<'_>, BitzBitViewArgs),
        native: Option<&PlacedRows>,
        banks: &PlacedBanks,
        workspace: ArithmeticWorkspace<'_>,
    ) -> Result<R, BitzError>;
}

pub(in crate::backend) struct BorrowedArithmetic<'a, R> {
    pub(in crate::backend) source: CompactSource,
    pub(in crate::backend) native: Option<(&'a CudaSession<'a>, SparseReplay<'a>)>,
    pub(in crate::backend) writer: &'a mut dyn ArithmeticReplay<R>,
}

impl BitzLayouts {
    pub(in crate::backend) fn admits_placed(&self, geometry: &PlacedGeometry<'_>) -> bool {
        &self.integer == geometry.layout
            && &self.plan == geometry.plan
            && self.auxiliary.as_ref().map(|a| &a.source) == geometry.auxiliary
            && self
                .sparse
                .iter()
                .map(|l| &l.member)
                .eq(geometry.sparse.members().iter())
    }

    pub(in crate::backend) fn placed_payload_capacities(
        &self,
        trace_rows: u64,
    ) -> Result<(usize, usize, Option<usize>), BitzError> {
        let advice = if self.integer.has_m_blocks() {
            self.piop
                .records
                .placed_advice(trace_rows)
                .map_err(device_error)?
        } else {
            0
        };
        let (primary, secondary) = self.piop.records.placed_capacities()?;
        Ok((advice, primary, secondary))
    }

    #[cfg(feature = "cuda")]
    pub(in crate::backend) fn auxiliary_reduction(&self) -> Option<&FoldedReduction> {
        self.auxiliary.as_ref().map(|a| &a.reduction)
    }

    pub(crate) fn auxiliary_whir(&self) -> Option<&AuxiliaryWhir> {
        self.auxiliary.as_ref().map(|a| &a.whir)
    }

    #[cfg(all(not(feature = "cuda"), test, feature = "test-utils"))]
    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors submit::Input fields for host-backed tests"
    )]
    pub(in crate::backend) fn submit_placed_host<'a>(
        &self,
        ctx: &ProofContext,
        source: CompactSource,
        native: Option<(&'a CudaSession<'a>, ScatterRows<'a>, PlacedGeometry<'a>)>,
        transcript: &'a mut BinaryJoltTranscript,
        scatter: &'a mut Scatter<'a>,
        keccak: Option<Shared<'a, '_>>,
        vectors: Option<&'a mut VectorProver>,
        wire: &'a mut Output,
    ) -> Result<IntegerRun, BinaryJoltProverError> {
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
        let mut pending = crate::backend::memory::replay_verifier(transcript);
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

    #[cfg(not(feature = "cuda"))]
    pub(in crate::backend) fn submit_placed<R>(
        &self,
        ctx: &ProofContext,
        input: Option<BorrowedArithmetic<'_, R>>,
    ) -> Result<R, BinaryJoltProverError> {
        let Some(input) = input else {
            crate::device::telemetry::decline("bitz.missing_placement", true);
            return Err(BinaryJoltProverError::Device(Box::new(MissingPlacement)));
        };
        self.produce(ctx, input)
            .map_err(|error| BinaryJoltProverError::Device(Box::new(error)))
    }

    fn produce<R>(
        &self,
        ctx: &ProofContext,
        input: BorrowedArithmetic<'_, R>,
    ) -> Result<R, BitzError> {
        let BorrowedArithmetic {
            source,
            native,
            writer,
        } = input;
        if !self.sparse.is_empty()
            && native
                .as_ref()
                .is_none_or(|(_, replay)| replay.writer.is_none())
        {
            return Err(device_error(MissingPlacement));
        }
        if self.integer.has_m_blocks() != native.is_some()
            || native.as_ref().is_some_and(|(session, replay)| {
                !ctx.same_context(session.context()) || source != replay.rows.source
            })
        {
            return Err(BitzError::Shape);
        }
        self.staged(ctx, source, writer, |writer, records, banks, workspace| {
            let submit = |placed: Option<&PlacedRows>| {
                let (view, _leases) = folded_view(
                    records,
                    placed.map(|rows| &rows.slab),
                    self.integer.has_m_blocks(),
                    self.piop.compact().rectangles.len(),
                )
                .map_err(device_error)?;
                if !workspace.scatter.matches(workspace.ticket, view.p) {
                    return Err(BitzError::ScheduleReceipt);
                }
                writer.bind(&self.plan, (records, view), placed, banks, workspace)
            };
            match native {
                Some((session, replay)) => session.install_placed_sparse(
                    replay,
                    &self.piop.records,
                    records.primary()[0],
                    |rows| submit(Some(rows)),
                ),
                None => submit(None),
            }
        })
    }

    fn staged<R, W: ArithmeticReplay<R> + ?Sized>(
        &self,
        ctx: &ProofContext,
        source: CompactSource,
        writer: &mut W,
        finish: impl FnOnce(
            &mut W,
            RecordTables<'_>,
            &PlacedBanks,
            ArithmeticWorkspace<'_>,
        ) -> Result<R, BitzError>,
    ) -> Result<R, BitzError> {
        let forests = &self.tree;
        let (slot, windows) = &self.catalogue;
        let mut catalogue = ctx.reserve(*slot, windows.len() * 5)?;
        let banks = forests.bind(ctx).map_err(BitzError::Device)?;
        if banks.forests.len() != forests.forest_count()
            || banks.descriptors.len() != banks.forests.len()
            || banks.leases.len() != banks.forests.len()
            || !(1..=4096).contains(&banks.max_blocks)
            || banks
                .batch
                .iter()
                .chain(banks.forests.iter().flatten())
                .any(DeviceTable::is_empty)
        {
            return Err(BitzError::Shape);
        }
        let fq = self.piop.bind(ctx).map_err(device_error)?;
        let grind = ctx.reserve(self.guard, GRIND_FIELDS)?;
        let partials = self.partials.bind(ctx)?;
        let split = self.piop.records.bind_split(ctx)?;
        let auxiliary = self
            .auxiliary
            .as_ref()
            .map(|aux| {
                aux.whir
                    .reserve(ctx)
                    .map(|rows| (&aux.source, &aux.reduction, rows))
            })
            .transpose()
            .map_err(device_error)?;
        if auxiliary.is_some() != (self.plan.schedule.levels.len() > 1) {
            return Err(BitzError::Shape);
        }
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let ticket = NEXT
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |x| x.checked_add(1))
            .map_err(|_| BitzError::ScheduleReceipt)?;
        let (bound, recipe, jobs, scatter) = self.piop.records.prepare_placed(
            ctx,
            source,
            ticket,
            |primary, secondary, templates, jobs| {
                writer.scatter(
                    (primary, secondary),
                    templates,
                    (PayloadWriter::new(&mut catalogue, source), windows),
                    jobs,
                )
            },
        )?;
        let records = bound.tables(source).map_err(device_error)?;
        let workspace = ArithmeticWorkspace {
            ticket,
            scatter,
            fq,
            grind,
            recipe: (&recipe, jobs),
            partials,
            split,
            catalogue: catalogue.into_read_only(),
            auxiliary,
        };
        if workspace.recipe.1 == 0
            || workspace.catalogue.is_empty()
            || workspace.auxiliary.is_some() != self.plan.schedule.aux.is_some()
            || workspace
                .partials
                .iter()
                .chain(&workspace.split)
                .chain([&workspace.fq, &workspace.grind])
                .any(DeviceTable::is_empty)
        {
            return Err(BitzError::Shape);
        }
        finish(writer, records, &banks, workspace)
    }

    pub(crate) fn declare_placed_arithmetic(
        shape: &mut Shape,
        geometry: &PlacedGeometry<'_>,
        classes: &[PieceClass],
        bytecode_rows: usize,
        placed: bool,
    ) -> Result<Self, BitzError> {
        let mut layouts = Self::arithmetic(
            shape,
            geometry.layout,
            geometry.plan,
            geometry.auxiliary,
            Vec::new(),
        )?;
        let (_, windows) = &layouts.catalogue;
        layouts.sparse = SparseLayout::placed(shape, geometry, classes, windows)?;
        if placed || geometry.layout.has_m_blocks() {
            layouts.fault_slot = Some(shape.table(1, BITZ_FRONT..=OUTER)?);
        }
        if placed {
            let (primary_cap, secondary_cap) = layouts.piop.records.placed_capacities()?;
            layouts.staged_primary =
                Some(shape.table(primary_cap.max(1), BITZ_FRONT..=BITZ_FRONT)?);
            layouts.staged_secondary = secondary_cap
                .map(|cap| shape.table(cap.max(1), BITZ_FRONT..=BITZ_FRONT))
                .transpose()?;
            let m = if geometry.layout.has_m_blocks() && bytecode_rows > 0 {
                let trace_rows = 1usize.checked_shl(shape.log_t()).ok_or(BitzError::Shape)?;
                let tile_words =
                    MScatterPlan::required_tile_words(trace_rows).ok_or(BitzError::Shape)?;
                Some(ResidentMPackScratch {
                    class_table: shape.table(bytecode_rows, BITZ_FRONT..=BITZ_FRONT)?,
                    max_bytecode_rows: bytecode_rows,
                    tiles: shape.table(tile_words.max(1), BITZ_FRONT..=BITZ_FRONT)?,
                    tile_words,
                    status: shape.table(M_STATUS_WORDS, BITZ_FRONT..=BITZ_FRONT)?,
                })
            } else {
                None
            };
            let x_live: u64 = geometry
                .layout
                .bigint_blocks()
                .try_fold(0u64, |acc, (_, b)| acc.checked_add(b.records))
                .ok_or(BitzError::Shape)?;
            let x = if x_live > 0 {
                let live_usize = usize::try_from(x_live).map_err(|_| BitzError::Shape)?;
                let events_words = live_usize
                    .checked_mul(X_EVENT_WORDS)
                    .ok_or(BitzError::Shape)?;
                let port_side_words = live_usize
                    .checked_mul(X_PORT_SIDE_WORDS)
                    .ok_or(BitzError::Shape)?;
                let tile_words =
                    XIngressPlan::required_tile_words(x_live).map_err(|_| BitzError::Shape)?;
                Some(ResidentXPackScratch {
                    events: shape.table(events_words.max(1), BITZ_FRONT..=BITZ_FRONT)?,
                    events_words,
                    port_side: shape.table(port_side_words.max(1), BITZ_FRONT..=BITZ_FRONT)?,
                    port_side_words,
                    tile_counts: shape.table(tile_words.max(1), BITZ_FRONT..=BITZ_FRONT)?,
                    tile_words,
                })
            } else {
                None
            };
            layouts.pack_scratch = Some(ResidentPackScratch { m, x });
        }
        Ok(layouts)
    }

    pub(in crate::backend) fn fault_slot(&self) -> Option<TableId<F128>> {
        self.fault_slot
    }

    pub(in crate::backend) fn staged_payload_slots(
        &self,
    ) -> (Option<TableId<F128>>, Option<TableId<F128>>) {
        (self.staged_primary, self.staged_secondary)
    }

    pub(in crate::backend) fn resident_pack_scratch(&self) -> Option<&ResidentPackScratch> {
        self.pack_scratch.as_ref()
    }

    pub(in crate::backend) fn arithmetic(
        shape: &mut Shape,
        integer: &IntegerLayout,
        plan: &BitzPlan,
        source: Option<&AuxSource>,
        sparse: Vec<SparseLayout>,
    ) -> Result<Self, BitzError> {
        let levels = &plan.schedule.levels;
        let (windows, split_pieces) = split_catalogue(integer, plan).map_err(device_error)?;
        if split_pieces == 0
            || windows.is_empty()
            || plan.guards != (integer.equation_slots() > 1)
            || plan.schedule.sites.joint != integer.outer_draw_loss() as u64
        {
            return Err(BitzError::Shape);
        }
        let catalogue = (
            shape.table(
                windows.len().checked_mul(5).ok_or(BitzError::Shape)?,
                BITZ_FRONT..=BITZ_FRONT,
            )?,
            windows,
        );
        // RecordMetadata builds symbolic coefficient jobs. Only shape and recipe
        // words enter the layout. The device transcript supplies the actual q.
        let sizing_q = match plan.schedule.prime {
            PrimeSource::Fixed { q0, .. } => q0,
            PrimeSource::Sampled { low, .. } => low | 1,
        };
        let piop = Modulus::new(sizing_q)
            .map_err(device_error)?
            .with_proof_prime(|fq| {
                let metadata = RecordMetadata::new(&fq, integer).map_err(device_error)?;
                BitzPiopLayout::declare_placed(shape, &metadata, split_pieces).map_err(device_error)
            })?;
        let partials = PartialLayout::declare(shape, levels)?;
        let tree = Box::new(
            PlacedForestLayout::declare(shape, integer, levels, BITZ_FRONT)
                .map_err(BitzError::Device)?,
        );
        let guard = shape.table(GRIND_FIELDS, 0..=u32::MAX)?;
        let auxiliary = source
            .map(|source| {
                let reduction = FoldedReduction::declare_resident(shape, source, levels)
                    .map_err(device_error)?;
                let whir = shape.declare_auxiliary_whir(source).map_err(device_error)?;
                Ok::<_, BitzError>(Auxiliary {
                    source: source.clone(),
                    reduction,
                    whir,
                })
            })
            .transpose()?;
        Ok(Self {
            integer: integer.clone(),
            plan: plan.clone(),
            sparse,
            piop,
            partials,
            tree,
            auxiliary,
            guard,
            #[cfg(any(feature = "cuda", all(test, feature = "test-utils")))]
            writer: Some(WriterLayout::declare(shape, integer, plan, split_pieces)?),
            catalogue,
            fault_slot: None,
            staged_primary: None,
            staged_secondary: None,
            pack_scratch: None,
        })
    }
}
