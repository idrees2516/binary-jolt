use binary_jolt_verifier::bitz::auxiliary::reduce::term_table;
use binary_jolt_verifier::bitz::auxiliary::{AuxError, AuxSource};
use binary_jolt_verifier::bitz::exponent::claims::TensorTerm;
use binary_jolt_verifier::bitz::plan::Levels;
use jolt_field::F128;
use thiserror::Error;

use super::plan::{Plan, DESCRIPTOR_WORDS};
use super::{FIELD_WORDS, PARTIALS, SYMBOL_LOG};
use crate::device::encoding::from_limbs;
use crate::device::{
    DeviceTable, GpuError, PlanError, ProofContext, Shape, TableId, BITZ_FRONT, OUTER,
};
use crate::error::CudaError;

const DESCRIPTOR_FIELDS: usize = DESCRIPTOR_WORDS / FIELD_WORDS;

#[derive(Debug, Error)]
pub(crate) enum FoldedReductionError {
    #[error("invalid folded auxiliary reduction geometry")]
    Geometry,
    #[error(transparent)]
    Plan(#[from] PlanError),
    #[error(transparent)]
    Device(#[from] GpuError),
    #[error(transparent)]
    Projection(#[from] CudaError),
    #[error(transparent)]
    Terms(#[from] AuxError),
}

mod hosted;
mod weights;

use weights::Weights;

/// The hosted auxiliary reduction reuses its planned tables in order.
#[derive(Clone, Debug)]
pub(crate) struct FoldedReduction {
    descriptors: TableId<F128>,
    coefficients: TableId<F128>,
    lift: TableId<F128>,
    bank: TableId<F128>,
    scratch: TableId<F128>,
    replies: TableId<F128>,
    symbols: usize,
    source: AuxSource,
}

struct ProjectionTables {
    plan: Plan,
    descriptors: DeviceTable<F128>,
    coefficients: DeviceTable<F128>,
}

// Keep whole 128-row groups together. The direct factors occupy one upload
// at the start of the coefficients, followed by widened factors and equality
// tables. The descriptor order remains the transcript order.
fn place_factors(plan: &mut Plan, terms: &[&TensorTerm]) -> Vec<F128> {
    let mut direct = Vec::new();
    let mut end = plan.rows;
    plan.row_weight_base = 0;
    for (projection, term) in plan.terms.iter_mut().zip(terms) {
        projection.eq_base += plan.rows as u64;
        projection.row_base = if term.rows.len() == projection.rows as usize {
            let start = direct.len();
            direct.extend_from_slice(&term.rows);
            start
        } else {
            end -= projection.rows as usize;
            end
        } as u64;
    }
    direct
}

impl FoldedReduction {
    pub(crate) fn declare_resident(
        shape: &mut Shape,
        source: &AuxSource,
        levels: &Levels,
    ) -> Result<Self, FoldedReductionError> {
        if source.layout() != &levels.aux_layout() || source.layout().tables().is_empty() {
            return Err(FoldedReductionError::Geometry);
        }
        let log = source
            .variables()
            .checked_sub(SYMBOL_LOG)
            .and_then(|n| u32::try_from(n).ok())
            .ok_or(FoldedReductionError::Geometry)?;
        let symbols = 1usize
            .checked_shl(log)
            .ok_or(FoldedReductionError::Geometry)?;
        let mut terms = Vec::new();
        for (table, next) in source
            .layout()
            .tables()
            .iter()
            .zip(levels.as_slice().iter().skip(1))
        {
            for width in [SYMBOL_LOG, SYMBOL_LOG.max(usize::from(next.r()))] {
                let columns = usize::from(table.log_bits())
                    .checked_sub(width)
                    .ok_or(FoldedReductionError::Geometry)?;
                let rows = 1usize
                    .checked_shl(width as u32)
                    .ok_or(FoldedReductionError::Geometry)?;
                terms.push(((table.offset() >> SYMBOL_LOG) as usize, rows, columns));
            }
        }
        let plan = Plan::geometry(symbols, terms.into_iter())?;
        let [descriptors, coefficients, scratch, replies, lift, bank] = plan.folded_lengths()?;
        shape.declaring(|shape| {
            let live = BITZ_FRONT..=OUTER;
            Ok(Self {
                descriptors: shape.table(descriptors, live.clone())?,
                coefficients: shape.table(coefficients, live.clone())?,
                scratch: shape.table(scratch, live.clone())?,
                replies: shape.table(replies, live)?,
                lift: shape.table(lift, OUTER..=OUTER)?,
                bank: shape.table(bank, OUTER..=OUTER)?,
                symbols,
                source: source.clone(),
            })
        })
    }

    fn prepare(
        &self,
        ctx: &ProofContext,
        terms: &[&TensorTerm],
    ) -> Result<ProjectionTables, FoldedReductionError> {
        let source = &self.source;
        let shapes = terms
            .iter()
            .map(|term| {
                let table = term_table(source.layout(), term, source.variables())?;
                let rows = term.rows.len().max(PARTIALS);
                let column_log = usize::from(table.log_bits())
                    .checked_sub(rows.ilog2() as usize)
                    .ok_or(FoldedReductionError::Geometry)?;
                Ok(((table.offset() >> SYMBOL_LOG) as usize, rows, column_log))
            })
            .collect::<Result<Vec<_>, FoldedReductionError>>()?;
        let mut plan = Plan::geometry(self.symbols, shapes.into_iter())?;
        let direct = place_factors(&mut plan, terms);
        let mut descriptors = Vec::with_capacity(plan.terms.len() * DESCRIPTOR_FIELDS);
        for &projection in &plan.terms {
            let [first_symbol, rows, columns, row_base, eq_base, low] = projection.encode();
            descriptors.extend(
                [[first_symbol, rows], [columns, row_base], [eq_base, low]].map(from_limbs),
            );
        }
        let mut first = descriptors.len();
        for term in terms.iter().filter(|term| term.rows.len() < PARTIALS) {
            descriptors.extend_from_slice(&term.rows);
        }
        descriptors.resize(descriptors.len().max(1), F128::default());
        let descriptors =
            DeviceTable::from_host(ctx, self.descriptors, &descriptors)?.into_read_only();
        let coefficients = ctx.reserve(self.coefficients, plan.lengths[1].div_ceil(FIELD_WORDS))?;
        if !direct.is_empty() {
            ctx.write_host(&coefficients, &direct)?;
        }
        for (&projection, term) in plan.terms.iter().zip(terms) {
            Weights::project(&coefficients, term, projection, &descriptors, first)?;
            if term.rows.len() < PARTIALS {
                first += term.rows.len();
            }
        }
        Ok(ProjectionTables {
            plan,
            descriptors,
            coefficients,
        })
    }

    fn rows(
        &self,
        ctx: &ProofContext,
        rows: &DeviceTable<[u64; 4]>,
        source: &AuxSource,
    ) -> Result<DeviceTable<F128>, FoldedReductionError> {
        let symbols = rows
            .len()
            .checked_mul(2)
            .ok_or(FoldedReductionError::Geometry)?;
        if !ctx.same_context(&rows.ctx)
            || !rows.is_read_only()
            || &self.source != source
            || self.symbols != symbols
            || source.variables() != SYMBOL_LOG + symbols.ilog2() as usize
        {
            return Err(FoldedReductionError::Geometry);
        }
        // Each packed row is two fields. The view shares its immutable oracle lease.
        Ok(DeviceTable::new(ctx.clone(), rows.lease.clone(), symbols).into_read_only())
    }
}

impl Plan {
    fn joint_scratch(&self) -> usize {
        let tiles = self
            .round_geometry(0)
            .1
            .max(self.round_geometry(SYMBOL_LOG).1);
        (3 * tiles).max(self.lengths[4].div_ceil(FIELD_WORDS))
    }

    fn folded_lengths(&self) -> Result<[usize; 6], CudaError> {
        let count = self.terms.len();
        let fields = self.lengths.map(|n| n.div_ceil(FIELD_WORDS));
        let lengths = [
            count
                .checked_mul(DESCRIPTOR_FIELDS + PARTIALS / 2)
                .ok_or(CudaError::LaunchGeometry)?
                .max(1),
            fields[1],
            self.joint_scratch(),
            fields[5],
            fields[2],
            fields[3],
        ];
        // Each table has its own aligned lease. The final two start at OUTER.
        for (tables, limit) in [(&lengths[..4], 8 << 20), (&lengths[4..], 144 << 20)] {
            let bytes = tables.iter().try_fold(0usize, |sum, n| {
                sum.checked_add(
                    n.checked_mul(size_of::<F128>())?
                        .checked_next_multiple_of(256)?,
                )
            });
            if bytes.is_none_or(|n| n > limit) {
                return Err(CudaError::LaunchGeometry);
            }
        }
        Ok(lengths)
    }
}
