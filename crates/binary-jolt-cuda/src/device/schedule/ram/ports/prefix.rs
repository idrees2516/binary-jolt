use binary_jolt_arith::family::capacity::RecordType;
use binary_jolt_arith::straddle::WORDS;
use binary_jolt_transcript::schedule::Failure;
use binary_jolt_verifier::bitz::bridge::ports::{PortPrefix, PortView, PortWeights};
use binary_jolt_verifier::bitz::bridge::weights::{Omega, WORD_BITS};
use binary_jolt_verifier::stages::memory::read::ports::RamPortFamily;
use binary_jolt_verifier::stages::memory::read::RamPortPlan;
use binary_jolt_verifier::statement::FamilyDescriptor;
use jolt_field::{Zero, F128};

use crate::device::schedule::ScheduleError;

/// Compact router weights before the memory fold. A RamPost term contributes
/// to both the old word and the increment, so the packet stores it once.
#[derive(Clone, Debug, Default)]
pub struct Prefix {
    families: Vec<RamPortFamily>,
    bit: Vec<F128>,
    fields: Vec<F128>,
}

fn invalid() -> ScheduleError {
    ScheduleError::at(0, Failure::TableShape)
}

fn pair(lo: usize, hi: usize) -> F128 {
    F128::from_raw(lo as u128 | (hi as u128) << 64)
}

fn directory(family: &RamPortFamily) -> Result<(usize, usize), ScheduleError> {
    let ports = family.lowering.ports();
    let bits = family.lowering.lane_bits();
    let lanes = 1usize.checked_shl(bits as u32).ok_or_else(invalid)?;
    if lanes > u16::MAX as usize || ports > u16::MAX as usize {
        return Err(invalid());
    }
    Ok((lanes, ports * lanes))
}

// Maximum over 0 <= count <= capacity of sum_{bit k set in count} (2 + k):
// each straddle tile emits one header, one folded row (low_log = 0) and k high points per lane.
fn max_class_weight_fields(mut capacity: u32) -> usize {
    let mut best = 0usize;
    let mut fixed = 0usize;
    while capacity != 0 {
        let msb = capacity.ilog2() as usize;
        best = best.max(fixed + msb * (msb + 3) / 2);
        fixed += 2 + msb;
        capacity ^= 1u32 << msb;
    }
    best.max(fixed)
}

impl Prefix {
    /// One header, a folded coefficient per low record and the high point per tensor.
    pub fn weight_fields(omega: &Omega) -> usize {
        omega
            .table_tensors()
            .iter()
            .map(|tensor| 1 + tensor.low_records() + tensor.point().len())
            .sum()
    }

    /// Worst-case straddle weight fields across every valid live rebind of `families`.
    pub(crate) fn straddle_weight_fields(
        families: &FamilyDescriptor,
    ) -> Result<usize, ScheduleError> {
        let entries = families.records().map_err(|_| invalid())?;
        let mut total = 0usize;
        for entry in entries.iter() {
            if matches!(
                entry.ty(),
                RecordType::StraddleLoad(_) | RecordType::StraddleStore(_)
            ) {
                let lanes = WORDS
                    .checked_mul(max_class_weight_fields(entry.capacity()))
                    .ok_or_else(invalid)?;
                total = total.checked_add(lanes).ok_or_else(invalid)?;
            }
        }
        Ok(total)
    }

    /// Combined prefix budget for all virtually reading families in `plan`, adding
    /// straddle tile headers, folded rows, and high points to `weight_fields`.
    pub(crate) fn capacity_for_families(
        families: &FamilyDescriptor,
        plan: &[RamPortFamily],
        weight_fields: usize,
    ) -> Result<usize, ScheduleError> {
        let weights = weight_fields
            .checked_add(Self::straddle_weight_fields(families)?)
            .ok_or_else(invalid)?;
        Self::capacity(plan, weights)
    }

    pub(crate) fn capacity(
        families: &[RamPortFamily],
        weight_fields: usize,
    ) -> Result<usize, ScheduleError> {
        if !families.iter().any(RamPortFamily::reads_virtually) {
            return Ok(0);
        }
        let mut fields = families
            .len()
            .checked_add(weight_fields)
            .ok_or_else(invalid)?;
        for family in families.iter().filter(|family| family.reads_virtually()) {
            fields = fields
                .checked_add(directory(family)?.1)
                .ok_or_else(invalid)?;
        }
        Ok(fields)
    }

    pub fn new(plan: &RamPortPlan, prefix: &PortPrefix<'_>) -> Result<Self, ScheduleError> {
        let families = plan.families();
        if !families.iter().any(RamPortFamily::reads_virtually) {
            return Ok(Self::default());
        }
        let mut packet = Self {
            families: families.to_vec(),
            bit: Vec::new(),
            fields: vec![F128::zero(); families.len()],
        };
        for (slot, family) in families.iter().enumerate() {
            if !family.reads_virtually() {
                continue;
            }
            let weights = prefix.weights(family.id).ok_or_else(invalid)?;
            if packet.bit.is_empty() {
                packet.bit.extend_from_slice(weights.r_bit);
            }
            if packet.bit != weights.r_bit {
                return Err(invalid());
            }
            emit(&mut packet.fields, slot, family, weights)?;
        }
        Ok(packet)
    }

    /// Number of F128 cells to reserve when declaring the Read layout.
    pub fn field_count(&self) -> usize {
        self.fields.len()
    }

    pub(crate) fn fields(&self) -> &[F128] {
        &self.fields
    }

    pub(super) fn record_bits(&self, slot: usize) -> Option<usize> {
        let family = self.families.get(slot)?;
        family
            .reads_virtually()
            .then(|| (self.fields[slot].to_raw() >> 96) as usize)
    }

    pub(super) fn matches(&self, plan: &RamPortPlan, bit: &[F128]) -> bool {
        if self.fields.is_empty() {
            !plan.families().iter().any(RamPortFamily::reads_virtually)
        } else {
            self.families == plan.families() && self.bit == bit
        }
    }
}

// ram/prefix.cuh indexes the family directory in verifier order, followed by
// one half-open range per (port, lane). Only the low record bits use a table.
fn emit(
    fields: &mut Vec<F128>,
    slot: usize,
    family: &RamPortFamily,
    weights: &PortWeights<'_>,
) -> Result<(), ScheduleError> {
    let (ports, bits, records) = weights.geometry();
    if ports != family.lowering.ports()
        || bits != family.lowering.lane_bits()
        || records > u32::BITS as usize
        || weights.r_bit.len() != WORD_BITS
    {
        return Err(invalid());
    }
    let (lanes, size) = directory(family)?;
    let base = fields.len();
    let mut buckets = vec![Vec::new(); size];
    for term in &weights.lanes {
        if !PortView::In.includes(term.source)
            || term.port >= ports
            || !family
                .lowering
                .active()
                .any(|(_, port, abi)| port == term.port && term.lane < abi.words)
            || !term.omega.fits(records)
        {
            return Err(invalid());
        }
        buckets[term.port * lanes + term.lane].push(term);
    }
    fields[slot] = pair(base, lanes | (ports << 16) | (records << 32));
    fields.resize(base.checked_add(size).ok_or_else(invalid)?, F128::zero());
    for (index, terms) in buckets.into_iter().enumerate() {
        let first = fields.len();
        for term in terms {
            let post = usize::from(PortView::Out.includes(term.source));
            for tensor in term.omega.table_tensors() {
                let rows = tensor.fold_bits(weights.r_bit).map_err(|_| invalid())?;
                let tag = tensor.low_log() | (tensor.point().len() << 8) | (post << 16);
                fields.push(pair(tensor.start(), tag));
                fields.extend(rows.into_iter().map(|value| term.coefficient * value));
                fields.extend_from_slice(tensor.point());
            }
        }
        fields[base + index] = pair(first, fields.len());
    }
    Ok(())
}
