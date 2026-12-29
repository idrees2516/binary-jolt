use super::*;
use crate::continuation::capacity::CapacityPolicy;
use crate::stages::link::ports::straddle::live_reads;
use binary_jolt_arith::family::capacity::{CapacityError, RecordEntries, RecordEntry};
use binary_jolt_arith::{keccak::KeccakPartition, FamilyKind};
use binary_jolt_kernels::memory::ports::RamPortError;
use binary_jolt_kernels::router::cycle::{CycleSupport, Gathered, SparseCycleError};
use binary_jolt_verifier::bitz::piop::RecordCounts;
use jolt_field::{One, F128};
use jolt_kernels::KernelError;
use std::num::NonZeroU32;

impl FamilyWitness {
    pub(crate) fn straddle_counts(&self) -> Result<[CycleSupport; 2], KernelError<F128>> {
        let [load, store] = &self.straddles;
        let [load_reads, store_reads] = &self.straddle_reads;
        let (load, store) = rayon::join(
            || count_slice(load, load_reads),
            || count_slice(store, store_reads),
        );
        Ok([load?, store?])
    }
}

/// Partition rank-ordered records into L2-sized ordinal buckets without
/// atomics, scatter each bucket locally, and gather into `CycleSupport`.
/// Neutral records, without a replay ordinal, have no call.
fn count_slice(
    records: &[PortRecord],
    reads: &[StraddleRead],
) -> Result<CycleSupport, KernelError<F128>> {
    let shape = || KernelError::backend(RamPortError::Shape);
    if records.len() != reads.len() {
        return Err(shape());
    }
    let n = live_reads(reads);
    if n == 0 {
        return Ok(CycleSupport::default());
    }
    let bucket_size = (n / 32).clamp(1 << 14, 1 << 30).next_power_of_two();
    let (shift, mask, num_buckets) = (
        bucket_size.trailing_zeros(),
        bucket_size - 1,
        n.div_ceil(bucket_size),
    );
    let chunk_len = reads
        .len()
        .div_ceil(rayon::current_num_threads().clamp(1, 24))
        .max(1 << 14);
    let parts = records
        .par_chunks(chunk_len)
        .zip(reads.par_chunks(chunk_len))
        .map(|(recs, rds)| {
            let cap = recs.len().div_ceil(num_buckets) + 16;
            let mut local: Vec<_> = (0..num_buckets).map(|_| Vec::with_capacity(cap)).collect();
            let mut overflow: Option<(usize, usize)> = None;
            for (record, read) in recs.iter().zip(rds) {
                let Some(ordinal) = read.ordinal else {
                    continue;
                };
                if record.flavour.is_none() || ordinal >= n {
                    return Err(());
                }
                let cycle = u32::try_from(record.cycle).unwrap_or_else(|_| {
                    if overflow.is_none_or(|(ord, _)| ordinal < ord) {
                        overflow = Some((ordinal, record.cycle));
                    }
                    0
                });
                local[ordinal >> shift].push(((ordinal & mask) as u32, cycle));
            }
            Ok((local, overflow))
        })
        .collect::<Result<Vec<_>, ()>>()
        .map_err(|()| shape())?;
    let buckets = (0..num_buckets)
        .into_par_iter()
        .map(|b| {
            let len = (n - b * bucket_size).min(bucket_size);
            let (mut slots, mut seen) = (vec![0_u32; len], vec![0_u64; len.div_ceil(64)]);
            for (local, _) in &parts {
                for &(at, cycle) in &local[b] {
                    let (at, bit) = (at as usize, 1_u64 << (at & 63));
                    let word = &mut seen[at >> 6];
                    if (*word & bit) != 0 {
                        return Err(());
                    }
                    *word |= bit;
                    slots[at] = cycle;
                }
            }
            Ok(slots)
        })
        .collect::<Result<Vec<_>, ()>>()
        .map_err(|()| shape())?;
    let overflow = parts
        .iter()
        .filter_map(|(_, ov)| *ov)
        .min_by_key(|&(ord, _)| ord);
    parts.into_par_iter().for_each(drop);
    if let Some((_, index)) = overflow {
        return Err(KernelError::backend(SparseCycleError::Index {
            index,
            domain: u32::MAX as usize + 1,
        }));
    }
    let mut gathered = CycleSupport::gather(n, 1, |ordinal, pushes| {
        pushes.push(0, buckets[ordinal >> shift][ordinal & mask], F128::one());
        Ok::<(), KernelError<F128>>(())
    })?;
    Ok(gathered
        .pop()
        .map_or_else(CycleSupport::default, Gathered::into_support))
}

#[cfg(all(test, feature = "test-utils"))]
fn count_records<'a>(
    records: impl ExactSizeIterator<Item = &'a PortRecord>,
    reads: &[StraddleRead],
) -> Result<CycleSupport, KernelError<F128>> {
    let records: Vec<_> = records.cloned().collect();
    count_slice(&records, reads)
}

pub fn exponents(calls: &TraceCalls, families: &[FamilyEntry]) -> Vec<u8> {
    exponents_from_counts(calls.counts(), families)
}

#[cfg(feature = "test-utils")]
fn binary_counts(positions: &[(usize, u8)]) -> [usize; RecordType::BINARY_CLASSES] {
    let mut counts = [0; RecordType::BINARY_CLASSES];
    for &(_, class) in positions {
        counts[usize::from(class)] += 1;
    }
    counts
}

impl TraceCalls {
    /// Reports family counts from the chunk's scan and replayed call rows.
    #[cfg(feature = "test-utils")]
    pub fn into_counts(
        self,
        witness: &BinaryJoltWitness,
    ) -> Result<FamilyCallCounts, BinaryJoltProverError> {
        let mut counts = self.counts();
        counts.m = witness.integer_records().map_or(0, |records| records.len());
        if witness.layout().configuration().port_calls() {
            if let Some(calls) = witness.view().precompile_cycles() {
                counts.keccak = witness_keccak_counts(witness);
                counts.bigint = calls.bigint_calls().len();
            }
        }
        Ok(counts)
    }

    pub(crate) fn counts(&self) -> FamilyCallCounts {
        let mut keccak = [0; 2];
        for &(_, call) in &self.keccak_calls {
            keccak[KeccakPartition::of(call).index()] += 1;
        }
        FamilyCallCounts {
            m: 0,
            gf: self.gf,
            carryless: self.carryless,
            keccak,
            bigint: self.bigint_calls,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FamilyCallCounts {
    pub m: usize,
    pub gf: [usize; RecordType::BINARY_CLASSES],
    pub carryless: [usize; RecordType::BINARY_CLASSES],
    pub keccak: [usize; 2],
    pub bigint: usize,
}

impl FamilyCallCounts {
    /// Use the per-class integer census, never the aggregate diagnostic counters.
    pub fn declare(
        &self,
        m: &RecordCounts,
        bigint: &BigintCounts,
        straddles: &[u64; RecordType::STRADDLE_CLASSES],
        policy: &CapacityPolicy,
    ) -> Result<RecordEntries, CapacityError> {
        RecordEntries::new(self.declarations(m, bigint, straddles, |ty, n| policy.capacity(ty, n))?)
    }

    pub(crate) fn declarations<F>(
        &self,
        m: &RecordCounts,
        bigint: &BigintCounts,
        straddles: &[u64; RecordType::STRADDLE_CLASSES],
        capacity: F,
    ) -> Result<impl Iterator<Item = RecordEntry> + use<F>, CapacityError>
    where
        F: Fn(RecordType, u32) -> Result<Option<NonZeroU32>, CapacityError>,
    {
        let mut entries = [None; RecordType::COUNT];
        for (id, entry) in entries.iter_mut().enumerate() {
            let ty = RecordType::from_id(id as u8).ok_or(CapacityError::ShapeMismatch)?;
            let count = match ty {
                RecordType::GfMultiply(i) => self.gf[usize::from(i)] as u64,
                RecordType::Keccak(partition) => self.keccak[partition.index()] as u64,
                RecordType::CarrylessMultiply(i) => self.carryless[usize::from(i)] as u64,
                RecordType::StraddleLoad(_) | RecordType::StraddleStore(_) => {
                    straddles[ty.straddle_index().ok_or(CapacityError::InvalidGeometry)?]
                }
                RecordType::M(opcode) => m[opcode as usize],
                RecordType::Bigint(flavour) => bigint[usize::from(flavour.index())],
            };
            let count = u32::try_from(count).map_err(|_| CapacityError::Overflow)?;
            if let Some(b) = capacity(ty, count)? {
                *entry = Some(RecordEntry::new(
                    ty,
                    b.get(),
                    ty.has_count().then_some(count),
                )?);
            }
        }
        Ok(entries.into_iter().flatten())
    }
}

#[cfg(feature = "test-utils")]
impl FamilyCallCounts {
    /// Reports the record counts retained during witness replay.
    pub fn of_witness(witness: &BinaryJoltWitness) -> Self {
        let mut counts = Self {
            m: witness.integer_records().map_or(0, |records| records.len()),
            ..Self::default()
        };
        if let Some(calls) = witness.view().precompile_cycles() {
            counts.gf = binary_counts(calls.gf());
            counts.carryless = binary_counts(calls.carryless());
            counts.keccak = witness_keccak_counts(witness);
            counts.bigint = calls.bigint_calls().len();
        }
        counts
    }
}

#[cfg(feature = "test-utils")]
fn witness_keccak_counts(witness: &BinaryJoltWitness) -> [usize; 2] {
    let mut counts = [0; 2];
    for port in witness.port_calls() {
        if let PortCall::Keccak(call) = port.call {
            counts[KeccakPartition::of(call).index()] += 1;
        }
    }
    counts
}

/// Exponent-only layouts declare the integer classes separately.
pub fn exponents_from_counts(counts: FamilyCallCounts, families: &[FamilyEntry]) -> Vec<u8> {
    FamilyEntry::exponent_slots(families)
        .map(|(entry, slot)| {
            let Some(kind) = FamilyKind::from_code(entry.kind) else {
                return 0;
            };
            let count = match kind {
                FamilyKind::GfMultiply => counts.gf.iter().sum(),
                FamilyKind::Keccak => counts.keccak[slot],
                FamilyKind::CarrylessMultiply => counts.carryless.iter().sum(),
                FamilyKind::IntegerM
                | FamilyKind::Bigint
                | FamilyKind::Rmw
                | FamilyKind::Trap
                | FamilyKind::StraddleLoad
                | FamilyKind::StraddleStore => 0,
            };
            kind.spec().records.size_byte(count)
        })
        .collect()
}

#[cfg(all(test, feature = "test-utils"))]
mod tests;
