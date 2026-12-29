use jolt_field::F128;
use thiserror::Error;

use crate::bitz::compact::{
    CompactLayout, FoldedRecordLayout, Geometry, RecordError, RecordMetadata,
};
use crate::bitz::query::QueryGeometry;
use crate::device::{DeviceTable, ProofContext, Shape, TableId, BITZ_FRONT};

#[derive(Debug, Error)]
pub(crate) enum BitzPiopError {
    #[error("the BitZ round receipt disagrees with its phase")]
    Receipt,
    #[error(transparent)]
    Records(#[from] RecordError),
}

#[derive(Debug)]
pub(crate) struct BitzPiopLayout {
    pub(super) records: FoldedRecordLayout,
    arena: TableId<F128>,
    words: usize,
}

impl BitzPiopLayout {
    pub(super) fn declare_placed(
        shape: &mut Shape,
        metadata: &RecordMetadata,
        split_pieces: usize,
    ) -> Result<Self, BitzPiopError> {
        let layout = metadata.layout();
        let records = FoldedRecordLayout::declare_placed(shape, metadata, split_pieces)?;
        // Only claims and challenges survive the transition between Fq phases.
        let outer = Geometry::workspace_bytes(
            layout,
            metadata.compact(),
            metadata.initial_words(),
            metadata.bank_words(),
        )
        .map_err(RecordError::from)?;
        let inner = QueryGeometry::workspace_bytes(layout, metadata.compact())
            .map_err(RecordError::from)?;
        let words =
            usize::try_from(outer.max(inner).div_ceil(16)).map_err(|_| BitzPiopError::Receipt)?;
        let arena = shape
            .table(words, BITZ_FRONT..=BITZ_FRONT)
            .map_err(RecordError::from)?;
        Ok(Self {
            records,
            arena,
            words,
        })
    }

    pub(super) fn bind(&self, ctx: &ProofContext) -> Result<DeviceTable<F128>, BitzPiopError> {
        ctx.reserve(self.arena, self.words)
            .map_err(RecordError::from)
            .map_err(Into::into)
    }

    pub(crate) fn compact(&self) -> &CompactLayout {
        &self.records.compact
    }
}

use super::BitzError;
use crate::prime_word::PrimeWord;
use binary_jolt_integer::{MAX_SAMPLE_ATTEMPTS, SMALL_PRIMES};
use binary_jolt_transcript::LANE_RATE_BYTES;
use binary_jolt_verifier::bitz::plan::{
    BitzPlan, BitzVersion, FqSites, PrimeSource, BUDGETED_PRIME_RAW_DRAWS, MAX_PRIME_CANDIDATES,
};
use binary_jolt_verifier::grinding::{GrindBits, MAX_GRINDING_BITS};

#[derive(Clone, Copy, Default)]
#[repr(C)]
struct Price {
    start: PrimeWord,
    bits: [u32; 4],
}

#[repr(C)]
pub(in crate::backend) struct PrimeParameters {
    low: PrimeWord,
    high: PrimeWord,
    bases: u32,
    candidates: u32,
    draws: u32,
    attempts: u32,
    prices: [Price; 13],
    nonce_limit: u64,
    max_bits: u32,
    rate: u32,
    primes: [u32; SMALL_PRIMES.len()],
    projection: u32,
    price_count: u32,
    products: [u32; 129],
}

impl PrimeParameters {
    pub(super) fn new(plan: &BitzPlan) -> Result<Self, BitzError> {
        let schedule = &plan.schedule;
        if !schedule
            .prime
            .admissible(schedule.sites)
            .map_err(super::device_error)?
        {
            return Err(BitzError::Shape);
        }
        Self::lower(schedule.prime, schedule.sites)
    }

    fn lower(source: PrimeSource, sites: FqSites) -> Result<Self, BitzError> {
        let (low, high, projection) = match source {
            PrimeSource::Fixed { q0, .. } => (q0, q0, 0),
            PrimeSource::Sampled {
                low,
                high,
                projection_grind,
                ..
            } => (low, high, projection_grind),
        };
        // Sampled intervals span at most three bits, with four priced sites.
        let mut prices = [Price::default(); 13];
        let starts = source
            .price_interval_starts(sites)
            .map_err(super::device_error)?;
        if starts.is_empty() || starts.len() > prices.len() {
            return Err(BitzError::Shape);
        }
        for (price, &q) in prices.iter_mut().zip(&starts) {
            let grind = source.fq_grind(sites, q).map_err(super::device_error)?;
            price.start = PrimeWord::new(q);
            price.bits = sites
                .priced(grind)
                .map(|(_, n, g)| if n == 0 { 0 } else { u32::from(g) });
        }
        Ok(Self {
            low: PrimeWord::new(low),
            high: PrimeWord::new(high),
            bases: BitzVersion::XBIGINT.sampler.mr_bases,
            candidates: MAX_PRIME_CANDIDATES,
            draws: BUDGETED_PRIME_RAW_DRAWS,
            attempts: MAX_SAMPLE_ATTEMPTS,
            prices,
            nonce_limit: const { GrindBits::new(MAX_GRINDING_BITS).unwrap().nonce_bound() },
            max_bits: MAX_GRINDING_BITS,
            rate: LANE_RATE_BYTES as u32,
            primes: SMALL_PRIMES,
            projection: u32::from(projection),
            price_count: starts.len() as u32,
            products: std::array::from_fn(|bits| {
                binary_jolt_verifier::bitz::prime::strong_test_products(bits as u32)
            }),
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResidentFault {
    InvalidCycle,
    SparseStale,
    SparseOrder,
    BadPlan,
    Work,
    RawDraws,
    Candidates,
    Range,
    NonceOutOfRange,
    Transcript,
    Stale,
    Order,
    Residual,
    RetryExhausted,
    GrindFailed,
    SearchFailed,
    SingleAttempt,
    Geometry,
    ForestStale,
    ForestOrder,
    Root,
    Leaf,
    Receipt,
    Unknown(u32),
}

pub(in crate::backend) fn resident_fault(code: u32) -> BitzError {
    BitzError::Resident(match code {
        0x1 => ResidentFault::InvalidCycle,
        0x2 => ResidentFault::SparseStale,
        0x3 => ResidentFault::SparseOrder,
        0x10001 => ResidentFault::BadPlan,
        0x10002 => ResidentFault::Work,
        0x10003 => ResidentFault::RawDraws,
        0x10004 => ResidentFault::Candidates,
        0x10005 => ResidentFault::Range,
        0x10006 => ResidentFault::NonceOutOfRange,
        0x10007 => ResidentFault::Transcript,
        0x10008 => ResidentFault::Stale,
        0x10009 => ResidentFault::Order,
        0x1000a => ResidentFault::Residual,
        0x1000b => ResidentFault::RetryExhausted,
        0x1000c => ResidentFault::GrindFailed,
        0x1000d => ResidentFault::SearchFailed,
        0x1000e => ResidentFault::SingleAttempt,
        0x20001 => ResidentFault::Geometry,
        0x20002 => ResidentFault::ForestStale,
        0x20003 => ResidentFault::ForestOrder,
        0x20004 => ResidentFault::Root,
        0x20005 => ResidentFault::Leaf,
        0x20006 => ResidentFault::Receipt,
        other => ResidentFault::Unknown(other),
    })
}
