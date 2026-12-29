//! Family records and their committed placement (`docs/book/src/05-layout.md`).

mod counts;
mod keccak_port;
pub(crate) mod records;
pub(crate) mod scatter;
use crate::plane::BinaryJoltWitness;
pub use counts::exponents;
#[cfg(feature = "test-utils")]
pub use counts::{exponents_from_counts, FamilyCallCounts};
#[cfg(not(feature = "test-utils"))]
pub(crate) use counts::{exponents_from_counts, FamilyCallCounts};

use crate::error::{BinaryJoltProverError, PrecompileReplayError, PrecompileStream};
use crate::integer::{IntegerRecords, IntegerWitnessError};
use crate::plane::{clear_spare_columns, CycleReader, DigitWord, TraceRef, WitnessTrace};
use crate::stages::link::binary::BinaryRecordTable;
use binary_jolt_arith::bytecode::Mode;
#[cfg(feature = "test-utils")]
use binary_jolt_arith::family::Call;
use binary_jolt_arith::family::{capacity::RecordType, FamilyError};
use binary_jolt_arith::integer::{placement::RecordPlacement, MOpcode, Record};
use binary_jolt_arith::keccak::KeccakPartition;
use binary_jolt_arith::records::{ExecutionRecords, KeccakRecord};
use binary_jolt_arith::{BitsRow, BytecodeRow, Layout, MemoryFamily};
use binary_jolt_isa::{KeccakCall, PortCall, PortCycle};
use binary_jolt_verifier::error::BinaryJoltVerifierError;
use binary_jolt_verifier::key::FamilyEntry;

use crate::bitz::piop::BigintRows;
use crate::prover::bigint::ResidentBigintBridge;
use crate::stages::link::ports::{straddle::StraddleRead, write_straddle_records, PortRecord};
use binary_jolt_pcs::advise_large_buffer;
use binary_jolt_tracer::segment::copy_zeroed_bits;
use binary_jolt_verifier::bitz::piop::{BigintCounts, BIGINT_CLASSES};
use binary_jolt_verifier::stages::link::binary::{self as binary_records, BinaryRecordShape};
use binary_jolt_verifier::stages::link::keccak_port::KeccakPortRecord;
use binary_jolt_verifier::statement::FamilyDescriptor;
use jolt_verifier::VerifierError;
use rayon::prelude::*;
use scatter::{execute_band_jobs, BandJob};
use std::fmt::Display;
use std::sync::Arc;

/// Allocates a demand-zeroed `Arc<[BitsRow]>` advised for 2 MiB transparent
/// huge pages before copying `bits` into its prefix in 2 MiB-aligned chunks,
/// leaving trailing growth sheets untouched.
pub(crate) fn copy_zeroed_bits_advised(bits: &[BitsRow], rows_needed: usize) -> Arc<[BitsRow]> {
    const COPY_CHUNK: usize = 65_536;
    let mut rows = copy_zeroed_bits(&[], rows_needed);
    let dst = Arc::make_mut(&mut rows);
    advise_large_buffer(dst);
    let copy_len = bits.len().min(rows_needed);
    dst[..copy_len]
        .par_chunks_mut(COPY_CHUNK)
        .zip(bits[..copy_len].par_chunks(COPY_CHUNK))
        .for_each(|(out, src)| out.copy_from_slice(src));
    rows
}

fn committed_row_count(descriptor: &FamilyDescriptor) -> usize {
    (1_usize << descriptor.log_T()) << descriptor.placement().log_committed_sheets()
}

fn row_count_err(expected: usize, bits: usize, words: usize) -> BinaryJoltProverError {
    BinaryJoltProverError::RowCount {
        expected,
        bits,
        words,
    }
}

fn allocate_same_layout_rows(
    bits: &[BitsRow],
    layout: &Layout,
    cycles: usize,
    has_family_columns: bool,
    rows_needed: usize,
) -> Arc<[BitsRow]> {
    let _allocation =
        tracing::info_span!("mext.witness.committed_rows.allocate", rows_needed).entered();
    let mut rows = copy_zeroed_bits_advised(bits, rows_needed);
    if has_family_columns {
        clear_spare_columns(Arc::make_mut(&mut rows), layout, cycles);
    }
    rows
}

/// Preallocated committed-table base rows and whether every family rectangle cell is known zero.
pub(crate) struct PreparedBaseRows {
    pub(crate) rows: Arc<[BitsRow]>,
    pub(crate) rectangles_clear: bool,
}

/// Allocates and populates the native prefix of a fresh committed `BitsRow`
/// table without requiring any `FamilyWitness` records yet, so owned admission
/// can overlap base-row allocation and recoding with family record construction.
pub(crate) fn prepare_base_rows<D: DigitWord>(
    trace: TraceRef<'_, D>,
    descriptor: &FamilyDescriptor,
) -> Result<PreparedBaseRows, BinaryJoltProverError> {
    let rows_needed = committed_row_count(descriptor);
    let view = trace.plane_view();
    let native_rows = view.cycle_count() << view.layout().log_sheets();
    if view.layout() == descriptor.layout() {
        let bits = view.host_bits()?;
        if bits.len() < native_rows {
            return Err(row_count_err(native_rows, bits.len(), view.cycle_count()));
        }
        if native_rows > rows_needed {
            return Err(row_count_err(rows_needed, native_rows, view.cycle_count()));
        }
        let rows = allocate_same_layout_rows(
            &bits[..native_rows],
            view.layout(),
            view.cycle_count(),
            view.has_family_columns,
            rows_needed,
        );
        return Ok(PreparedBaseRows {
            rows,
            rectangles_clear: view.canonical_rows,
        });
    }
    let _allocation =
        tracing::info_span!("mext.witness.committed_rows.allocate", rows_needed).entered();
    Ok(PreparedBaseRows {
        rows: trace.native_rows(descriptor.layout(), rows_needed)?,
        rectangles_clear: true,
    })
}

pub(crate) fn failure(reason: impl Display) -> BinaryJoltProverError {
    BinaryJoltVerifierError::from(VerifierError::StageClaimSumcheckFailed {
        stage: "family".to_owned(),
        reason: reason.to_string(),
    })
    .into()
}

impl From<FamilyError> for BinaryJoltProverError {
    fn from(error: FamilyError) -> Self {
        failure(error)
    }
}

/// The RV64M calls of a replayed trace in cycle order: every cycle whose
/// fetched row carries a direct or general multiply mode, with its source
/// words. This diagnostic is separate from BitZ admission.
#[cfg(feature = "test-utils")]
pub fn calls<D: DigitWord>(
    reader: &CycleReader<'_, D>,
) -> Result<Vec<Call>, BinaryJoltProverError> {
    let mut calls = Vec::new();
    if reader.common().layout().configuration().m() {
        for cycle in 0..reader.cycles() {
            let Some(mode @ Mode::Mul(_)) = family_row(reader, cycle).and_then(|row| row.mode)
            else {
                continue;
            };
            let base = reader.parts(cycle)?.base;
            calls.push(Call {
                cycle: cycle as u64,
                mode,
                rs1_value: base.rs1_value,
                rs2_value: base.rs2_value,
            });
        }
    }
    Ok(calls)
}

#[derive(Default)]
pub struct TraceCalls {
    records: Arc<ExecutionRecords>,
    carryless: [usize; RecordType::BINARY_CLASSES],
    gf: [usize; RecordType::BINARY_CLASSES],
    bigint_calls: usize,
    pub(crate) bigint_counts: BigintCounts,
    keccak_calls: Vec<(usize, KeccakCall)>,
}

impl TraceCalls {
    pub(crate) fn empty() -> Self {
        Self::default()
    }

    #[cfg(all(test, feature = "test-utils"))]
    pub(crate) fn with_records<D: DigitWord>(
        mut self,
        reader: &CycleReader<'_, D>,
        records: &Arc<ExecutionRecords>,
    ) -> Result<Self, BinaryJoltProverError> {
        if let Some(positions) = reader.common().precompile_cycles() {
            let (gf, cl) = check_binary_records(positions.gf(), positions.carryless(), records);
            gf?;
            cl?;
        }
        self.records = Arc::clone(records);
        Ok(self)
    }

    /// Counts Xbigint classes while matching the key's Keccak calls to their trace rows.
    #[cfg(all(test, feature = "test-utils"))]
    pub(crate) fn with_ports<D: DigitWord>(
        mut self,
        reader: &CycleReader<'_, D>,
        ports: &[PortCycle],
    ) -> Result<Self, BinaryJoltProverError> {
        let (calls, bigint_counts) = extract_ports(reader, ports)?;
        for (dst, src) in self.bigint_counts.iter_mut().zip(bigint_counts) {
            *dst += src;
        }
        self.keccak_calls = calls;
        Ok(self)
    }
}

/// Read the precompile cycle records for test and benchmark diagnostics.
#[cfg(feature = "test-utils")]
pub fn scan<D: DigitWord>(
    reader: &CycleReader<'_, D>,
) -> Result<TraceCalls, BinaryJoltProverError> {
    scan_family(reader, None, reader.common().precompile_records, false)
}

fn family_row<'a, D: DigitWord>(
    reader: &CycleReader<'a, D>,
    cycle: usize,
) -> Option<&'a BytecodeRow> {
    reader
        .bytecode_index(cycle)
        .and_then(|index| usize::try_from(index).ok())
        .and_then(|index| reader.common().bytecode().rows().get(index))
}

const SCAN_CHUNK: usize = 4_096;

enum CheckSlice<'a> {
    Cycles(&'a [usize], Option<MemoryFamily>),
    Binary(&'a [(usize, u8)], fn(u8) -> Mode),
    Lanes(&'a [(usize, u16)], MemoryFamily),
}

fn check_slice_positions<P: Sync, R: Sync>(
    stream: PrecompileStream,
    positions: &[P],
    records: &[R],
    matches: impl Fn(&P, &R) -> bool + Sync,
    cycle: impl Fn(&P) -> usize + Sync,
) -> Result<(), PrecompileReplayError> {
    if positions.len() != records.len() {
        return Err(PrecompileReplayError::Coverage {
            stream,
            expected: positions.len(),
            found: records.len(),
        });
    }
    positions
        .par_chunks(SCAN_CHUNK)
        .zip(records.par_chunks(SCAN_CHUNK))
        .map(|(ps, rs)| {
            ps.iter()
                .zip(rs)
                .find(|(p, r)| !matches(p, r))
                .map(|(p, _)| PrecompileReplayError::Row {
                    stream,
                    cycle: cycle(p),
                })
        })
        .reduce(|| None, Option::or)
        .map_or(Ok(()), Err)
}

fn check_binary_records(
    gf_pos: &[(usize, u8)],
    cl_pos: &[(usize, u8)],
    records: &ExecutionRecords,
) -> (
    Result<(), PrecompileReplayError>,
    Result<(), PrecompileReplayError>,
) {
    rayon::join(
        || {
            check_slice_positions(
                PrecompileStream::Gf,
                gf_pos,
                &records.gf,
                |&(c, f), r| r.cycle == c as u64 && r.class() == Some(usize::from(f)),
                |&(c, _)| c,
            )
        },
        || {
            check_slice_positions(
                PrecompileStream::Carryless,
                cl_pos,
                &records.carryless,
                |&(c, f), r| r.cycle == c as u64 && r.class() == Some(usize::from(f)),
                |&(c, _)| c,
            )
        },
    )
}

fn extract_ports<D: DigitWord>(
    reader: &CycleReader<'_, D>,
    ports: &[PortCycle],
) -> Result<(Vec<(usize, KeccakCall)>, BigintCounts), PrecompileReplayError> {
    let parts: Vec<_> = ports
        .par_chunks(SCAN_CHUNK)
        .map(|chunk| {
            let mut keccak = Vec::new();
            let mut bigint = [0; BIGINT_CLASSES];
            for port in chunk {
                match port.call {
                    PortCall::Keccak(flavour) => keccak.push((port.cycle, flavour)),
                    PortCall::Bigint(flavour) => bigint[usize::from(flavour.index())] += 1,
                }
            }
            (keccak, bigint)
        })
        .collect();
    let mut calls = Vec::with_capacity(parts.iter().map(|(k, _)| k.len()).sum());
    let mut bigint_counts = [0; BIGINT_CLASSES];
    for (keccak, counts) in parts {
        calls.extend(keccak);
        bigint_counts
            .iter_mut()
            .zip(counts)
            .for_each(|(d, s)| *d += s);
    }
    let rows = reader
        .common()
        .precompile_cycles()
        .map_or(&[][..], |rows| rows.keccak_calls());
    let common_len = calls.len().min(rows.len());
    if let Some(at) = (0..common_len)
        .into_par_iter()
        .find_first(|&i| calls[i].0 != rows[i])
        .or_else(|| (calls.len() != rows.len()).then_some(common_len))
    {
        return Err(PrecompileReplayError::Row {
            stream: PrecompileStream::KeccakCall,
            cycle: rows
                .get(at)
                .copied()
                .or_else(|| calls.get(at).map(|&(c, _)| c))
                .unwrap_or_default(),
        });
    }
    Ok((calls, bigint_counts))
}

fn check_stream_with<T: Sync>(
    stream: PrecompileStream,
    items: &[T],
    cycle: impl Fn(&T) -> usize + Sync,
    row_ok: impl Fn(&T) -> bool + Sync,
    bucket: impl Fn(&T) -> Option<usize> + Sync,
) -> (
    Option<PrecompileReplayError>,
    Option<PrecompileReplayError>,
    [usize; RecordType::BINARY_CLASSES],
) {
    items
        .par_chunks(SCAN_CHUNK)
        .enumerate()
        .map(|(chunk_idx, chunk)| {
            let (mut order, mut row, mut counts) = (None, None, [0; RecordType::BINARY_CLASSES]);
            let mut prev = (chunk_idx * SCAN_CHUNK)
                .checked_sub(1)
                .and_then(|i| items.get(i))
                .map(&cycle);
            for item in chunk {
                let c = cycle(item);
                order = order.or_else(|| {
                    prev.filter(|&p| c <= p)
                        .map(|previous| PrecompileReplayError::Order {
                            stream,
                            previous,
                            cycle: c,
                        })
                });
                prev = Some(c);
                if row.is_none() && !row_ok(item) {
                    row = Some(PrecompileReplayError::Row { stream, cycle: c });
                }
                if let Some(slot) = bucket(item).and_then(|i| counts.get_mut(i)) {
                    *slot += 1;
                }
            }
            (order, row, counts)
        })
        .reduce(
            || (None, None, [0; RecordType::BINARY_CLASSES]),
            |(lo, lr, mut lc), (ro, rr, rc)| {
                for (dst, src) in lc.iter_mut().zip(rc) {
                    *dst += src;
                }
                (lo.or(ro), lr.or(rr), lc)
            },
        )
}

/// Checks retained precompile positions, port calls, and emitted records
/// concurrently while preserving deterministic first-failure error order.
pub(crate) fn scan_family<D: DigitWord>(
    reader: &CycleReader<'_, D>,
    ports: Option<&[PortCycle]>,
    records: Option<&Arc<ExecutionRecords>>,
    require_records: bool,
) -> Result<TraceCalls, BinaryJoltProverError> {
    let common = reader.common();
    let config = common.layout().configuration();
    let check_cycles = config.zbc() || config.xgf128();
    let positions = common.precompile_cycles();
    if check_cycles && positions.is_none() {
        return Err(PrecompileReplayError::Missing.into());
    }
    let mut stream_res = Vec::new();
    let mut ports_res = Ok((Vec::new(), [0; BIGINT_CLASSES]));
    let mut keccak_rec_res = Ok(());
    let mut binary_rec_res = (Ok(()), Ok(()));
    rayon::in_place_scope(|scope| {
        if let Some(pos) = positions.filter(|_| check_cycles) {
            scope.spawn(|_| {
                use CheckSlice as Cs;
                use MemoryFamily as Mf;
                use PrecompileStream as Ps;
                let jobs = [
                    (Ps::Advice, Cs::Cycles(pos.advice(), None)),
                    (Ps::Gf, Cs::Binary(pos.gf(), Mode::Gf)),
                    (Ps::Carryless, Cs::Binary(pos.carryless(), Mode::Cl)),
                    (
                        Ps::KeccakCall,
                        Cs::Cycles(pos.keccak_calls(), Some(Mf::Keccak)),
                    ),
                    (Ps::KeccakLane, Cs::Lanes(pos.keccak_lanes(), Mf::Keccak)),
                    (
                        Ps::BigintCall,
                        Cs::Cycles(pos.bigint_calls(), Some(Mf::Bigint)),
                    ),
                    (Ps::BigintLane, Cs::Lanes(pos.bigint_lanes(), Mf::Bigint)),
                ];
                stream_res = jobs
                    .into_par_iter()
                    .map(|(s, slice)| match slice {
                        Cs::Cycles(xs, fam) => check_stream_with(
                            s,
                            xs,
                            |&c| c,
                            |&c| {
                                fam.is_none_or(|f| {
                                    family_row(reader, c)
                                        .and_then(|r| r.call)
                                        .is_some_and(|x| x.kind() == f)
                                })
                            },
                            |_| None,
                        ),
                        Cs::Binary(xs, mode) => check_stream_with(
                            s,
                            xs,
                            |&(c, _)| c,
                            |&(c, f)| family_row(reader, c).and_then(|r| r.mode) == Some(mode(f)),
                            |&(_, f)| Some(usize::from(f)),
                        ),
                        Cs::Lanes(xs, fam) => check_stream_with(
                            s,
                            xs,
                            |&(c, _)| c,
                            |&(c, tag)| {
                                family_row(reader, c)
                                    .and_then(|r| r.tag)
                                    .is_some_and(|e| e.family == fam.kind() && e.tag == tag)
                            },
                            |_| None,
                        ),
                    })
                    .collect();
            });
        }
        if let (Some(pos), Some(exec)) = (positions, records) {
            scope.spawn(|_| binary_rec_res = check_binary_records(pos.gf(), pos.carryless(), exec));
        }
        if let Some(ports) = ports.filter(|_| config.port_calls()) {
            ports_res = extract_ports(reader, ports);
        }
        if let (Ok((calls, _)), Some(exec)) = (&ports_res, records.filter(|_| require_records)) {
            keccak_rec_res = check_slice_positions(
                PrecompileStream::KeccakCall,
                calls,
                &exec.keccak,
                |&(c, call), r: &KeccakRecord| {
                    r.cycle == c && r.flags == std::array::from_fn(|i| i == usize::from(call as u8))
                },
                |&(c, _)| c,
            );
        }
    });
    let mut calls = TraceCalls::empty();
    if let Some(pos) = positions.filter(|_| check_cycles) {
        if let Some(err) = stream_res.iter_mut().find_map(|(order, _, _)| order.take()) {
            return Err(err.into());
        }
        if let Some(err) = stream_res[1].1.take() {
            return Err(err.into());
        }
        pos.check_coverage()?;
        if let Some(err) = stream_res.iter_mut().find_map(|(_, row, _)| row.take()) {
            return Err(err.into());
        }
        calls.gf = stream_res[1].2;
        calls.carryless = stream_res[2].2;
        calls.bigint_calls = pos.bigint_calls().len();
    }
    (calls.keccak_calls, calls.bigint_counts) = ports_res?;
    if let Some(exec) = records {
        if require_records {
            keccak_rec_res?;
        }
        binary_rec_res.0?;
        binary_rec_res.1?;
        calls.records = Arc::clone(exec);
    } else if require_records {
        return Err(PrecompileReplayError::Missing.into());
    }
    Ok(calls)
}

/// Binary and Keccak records plus the retained integer advice used by placement.
#[derive(Clone, Debug, Default)]
pub struct FamilyWitness {
    binary: Vec<BinaryRecordTable>,
    /// The `2^{m_K}` Keccak port records of a port key, padded.
    keccak_port: [Option<Arc<[KeccakPortRecord]>>; 2],
    pub(crate) straddles: [Arc<Vec<PortRecord>>; 2],
    pub(crate) straddle_reads: [Arc<Vec<StraddleRead>>; 2],
    pub(crate) straddle_witness: Option<Arc<BinaryJoltWitness>>,
    integer: Option<Arc<IntegerRecords>>,
    bigint: Option<BigintRecordSource>,
}

impl PartialEq for FamilyWitness {
    fn eq(&self, other: &Self) -> bool {
        self.binary == other.binary
            && self.keccak_port == other.keccak_port
            && self.straddles == other.straddles
            && self.straddle_reads == other.straddle_reads
            && self.integer == other.integer
            && self.bigint == other.bigint
            && match (&self.straddle_witness, &other.straddle_witness) {
                (Some(a), Some(b)) => a.id.same(&b.id),
                (None, None) => true,
                _ => false,
            }
    }
}

impl Eq for FamilyWitness {}

#[derive(Clone, Debug)]
pub struct ResidentBigintSource {
    counts: BigintCounts,
    bridge: Arc<dyn ResidentBigintBridge>,
}

impl ResidentBigintSource {
    pub fn new(counts: BigintCounts, bridge: Arc<dyn ResidentBigintBridge>) -> Self {
        Self { counts, bridge }
    }

    pub fn counts(&self) -> BigintCounts {
        self.counts
    }

    pub fn bridge(&self) -> &Arc<dyn ResidentBigintBridge> {
        &self.bridge
    }
}

impl PartialEq for ResidentBigintSource {
    fn eq(&self, other: &Self) -> bool {
        self.counts == other.counts && Arc::ptr_eq(&self.bridge, &other.bridge)
    }
}

impl Eq for ResidentBigintSource {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BigintRecordSource {
    Host(Box<BigintRecords>),
    Resident(ResidentBigintSource),
}

#[derive(Clone, Debug)]
pub(crate) struct BigintRecords {
    pub rows: [BigintRows; BIGINT_CLASSES],
    pub pointers: [Vec<usize>; BIGINT_CLASSES],
    pub witness: Arc<BinaryJoltWitness>,
}

impl BigintRecords {
    pub fn counts(&self) -> BigintCounts {
        self.rows.each_ref().map(|rows| rows.len() as u64)
    }
}

impl PartialEq for BigintRecords {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows
            && self.pointers == other.pointers
            && Arc::ptr_eq(&self.witness, &other.witness)
    }
}

impl Eq for BigintRecords {}

/// Borrowed host-staged Xbigint class rows, cycle pointers, and trace witness.
pub struct HostBigintView<'a> {
    pub rows: &'a [BigintRows; BIGINT_CLASSES],
    pub pointers: &'a [Vec<usize>; BIGINT_CLASSES],
    pub witness: &'a BinaryJoltWitness,
}

impl FamilyWitness {
    pub(crate) fn with_bigint_source(
        family: Option<Self>,
        bigint: Option<BigintRecordSource>,
        integer: Option<Arc<IntegerRecords>>,
    ) -> Option<Self> {
        if family.is_none() && bigint.is_none() && integer.is_none() {
            return None;
        }
        let mut family = family.unwrap_or_default();
        family.bigint = bigint;
        family.integer = integer;
        Some(family)
    }

    pub fn with_resident_bigint(
        family: Option<Self>,
        resident: ResidentBigintSource,
        integer: Option<Arc<IntegerRecords>>,
    ) -> Self {
        let mut family = family.unwrap_or_default();
        family.bigint = Some(BigintRecordSource::Resident(resident));
        family.integer = integer.or(family.integer);
        family
    }

    pub(crate) fn bigint_records(&self) -> Option<&BigintRecords> {
        match self.bigint_source()? {
            BigintRecordSource::Host(records) => Some(records),
            BigintRecordSource::Resident(_) => None,
        }
    }

    /// Host Xbigint class rows and cycle pointers when the family carries a
    /// host-staged Xbigint record source.
    pub fn host_bigint_rows_and_pointers(&self) -> Option<HostBigintView<'_>> {
        let records = self.bigint_records()?;
        Some(HostBigintView {
            rows: &records.rows,
            pointers: &records.pointers,
            witness: records.witness.as_ref(),
        })
    }

    /// Host integer (`M`) record buckets carried by this family witness, if any.
    pub fn host_integer_records(&self) -> Option<&IntegerRecords> {
        self.integer.as_deref()
    }

    /// Gathers canonical `M` catalog records for `op` directly from the witness
    /// paired with host-staged Xbigint records.
    pub fn gather_host_integer_records(
        &self,
        op: MOpcode,
        out: &mut [Record],
    ) -> Result<(), IntegerWitnessError> {
        let m_records = self
            .integer
            .as_deref()
            .ok_or(IntegerWitnessError::MissingRecords)?;
        let witness = self
            .bigint_records()
            .map(|r| r.witness.as_ref())
            .ok_or(IntegerWitnessError::MissingRecords)?;
        match &witness.trace {
            WitnessTrace::Narrow(narrow) => m_records.gather_records(
                op,
                0,
                &CycleReader::new(witness.view(), &narrow.trace),
                out,
            ),
            WitnessTrace::Wide(wide) => {
                m_records.gather_records(op, 0, &CycleReader::new(witness.view(), &wide.trace), out)
            }
        }
    }

    /// A port key's padded Keccak port records.
    pub(crate) fn keccak_port_records(
        &self,
        partition: KeccakPartition,
    ) -> Option<&[KeccakPortRecord]> {
        self.keccak_port[partition.index()].as_deref()
    }

    pub(crate) fn bigint_source(&self) -> Option<&BigintRecordSource> {
        self.bigint.as_ref()
    }

    fn retained_witnesses_mut(&mut self) -> impl Iterator<Item = &mut BinaryJoltWitness> {
        let bigint = match &mut self.bigint {
            Some(BigintRecordSource::Host(records)) => Some(Arc::make_mut(&mut records.witness)),
            _ => None,
        };
        let straddle = self.straddle_witness.as_mut().map(Arc::make_mut);
        bigint.into_iter().chain(straddle)
    }

    pub(crate) fn detach_bigint_bits(&mut self) {
        for retained in self.retained_witnesses_mut() {
            let _ = retained.bits.take_backing();
        }
    }

    pub(crate) fn bind_bigint_witness(&mut self, witness: &BinaryJoltWitness) {
        for retained in self.retained_witnesses_mut() {
            retained.layout = witness.layout.clone();
            retained.bits = witness.bits.clone();
            retained.trace = witness.trace.clone();
            retained.id = witness.id.clone();
        }
    }

    pub(crate) fn integer_records(&self) -> Option<&Arc<IntegerRecords>> {
        self.integer.as_ref()
    }

    pub(crate) fn with_integer_records(mut self, records: Arc<IntegerRecords>) -> Self {
        self.integer = Some(records);
        self
    }

    pub fn binary_tables(&self) -> &[BinaryRecordTable] {
        &self.binary
    }

    #[cfg(all(test, feature = "test-utils"))]
    pub(crate) fn binary_tables_mut(&mut self) -> &mut [BinaryRecordTable] {
        &mut self.binary
    }

    pub(crate) fn is_noop_for(&self, descriptor: &FamilyDescriptor) -> bool {
        let no_integer = descriptor.integer_placement().is_none_or(|placement| {
            placement.pointer().is_none()
                && self
                    .integer
                    .as_ref()
                    .is_some_and(|records| records.is_empty())
        });
        no_integer
            && self.bigint_records().is_none()
            && descriptor.binary().is_empty()
            && descriptor.keccak_ports().is_empty()
            && self.straddles.iter().all(|records| records.is_empty())
    }

    /// The committed table: the trace sheet `bits`, grown with zero rows to
    /// the placement's `P_C` sheets, with both families' records written by
    /// the owner at the placement's rectangles.
    pub fn committed_rows(
        &self,
        bits: &[BitsRow],
        descriptor: &FamilyDescriptor,
    ) -> Result<Arc<[BitsRow]>, BinaryJoltProverError> {
        let _span = tracing::info_span!("mext.witness.committed_rows").entered();
        let placement = descriptor.placement();
        let rows_needed = (1usize << descriptor.log_T()) << placement.log_committed_sheets();
        if bits.len() > rows_needed {
            return Err(failure(
                "the trace sheet is taller than the committed table",
            ));
        }
        let rows = tracing::info_span!("mext.witness.committed_rows.allocate", rows_needed)
            .in_scope(|| copy_zeroed_bits_advised(bits, rows_needed));
        self.write_committed_rows(rows, descriptor, false)
    }

    /// Builds native trace rows (plus any retained M advice) for a resident
    /// bigint admission without scattering host bigint records.
    pub(crate) fn resident_native_trace<D: DigitWord>(
        &self,
        trace: TraceRef<'_, D>,
        descriptor: &FamilyDescriptor,
    ) -> Result<Arc<[BitsRow]>, BinaryJoltProverError> {
        let rows_needed = committed_row_count(descriptor);
        let view = trace.plane_view();
        let rectangles_clear = view.layout() != descriptor.layout() || view.canonical_rows;
        let mut rows = trace.native_rows(descriptor.layout(), rows_needed)?;
        self.write_integer_records(Arc::make_mut(&mut rows), descriptor, rectangles_clear)?;
        Ok(rows)
    }

    pub(crate) fn committed_trace<D: DigitWord>(
        &self,
        trace: TraceRef<'_, D>,
        descriptor: &FamilyDescriptor,
    ) -> Result<Arc<[BitsRow]>, BinaryJoltProverError> {
        let _span = tracing::info_span!("mext.witness.committed_rows").entered();
        let rows_needed = committed_row_count(descriptor);
        let view = trace.plane_view();
        if view.layout() == descriptor.layout() {
            if !view.has_family_columns && self.is_noop_for(descriptor) {
                if let Ok(backing) = view.bits.host() {
                    if backing.len() == rows_needed {
                        return Ok(Arc::clone(backing));
                    }
                }
            }
            let bits = view.host_bits()?;
            if bits.len() > rows_needed {
                return Err(row_count_err(rows_needed, bits.len(), view.cycle_count()));
            }
            let rows = allocate_same_layout_rows(
                bits,
                view.layout(),
                view.cycle_count(),
                view.has_family_columns,
                rows_needed,
            );
            return self.write_committed_rows(rows, descriptor, view.canonical_rows);
        }
        let rows = tracing::info_span!("mext.witness.committed_rows.allocate", rows_needed)
            .in_scope(|| trace.native_rows(descriptor.layout(), rows_needed))?;
        self.write_committed_rows(rows, descriptor, true)
    }

    /// Reuses a uniquely owned witness `BitsRow` slab in place when its row
    /// count already matches the committed table, falling back to allocating
    /// only on sheet growth or shared `Arc` backing.
    pub(crate) fn committed_trace_owned<D: DigitWord>(
        &self,
        trace: TraceRef<'_, D>,
        mut owned: Arc<[BitsRow]>,
        canonical_rows: bool,
        has_family_columns: bool,
        descriptor: &FamilyDescriptor,
    ) -> Result<Arc<[BitsRow]>, BinaryJoltProverError> {
        let _span = tracing::info_span!("mext.witness.committed_rows").entered();
        let rows_needed = committed_row_count(descriptor);
        let view = trace.plane_view();
        let native_rows = view.cycle_count() << view.layout().log_sheets();
        if owned.len() < native_rows {
            return Err(row_count_err(native_rows, owned.len(), view.cycle_count()));
        }
        let same_layout = view.layout() == descriptor.layout();
        let rectangles_clear = !same_layout || canonical_rows;
        if same_layout {
            if native_rows > rows_needed {
                return Err(row_count_err(rows_needed, native_rows, view.cycle_count()));
            }
            if !has_family_columns && self.is_noop_for(descriptor) && owned.len() == rows_needed {
                return Ok(owned);
            }
        }
        if owned.len() == rows_needed {
            if let Some(slice) = Arc::get_mut(&mut owned) {
                if same_layout {
                    if has_family_columns {
                        clear_spare_columns(slice, view.layout(), view.cycle_count());
                    }
                } else {
                    trace.recode_in_place(descriptor.layout(), slice, canonical_rows)?;
                }
                return self.write_committed_rows(owned, descriptor, rectangles_clear);
            }
        }
        let rows = if same_layout {
            allocate_same_layout_rows(
                &owned[..native_rows],
                view.layout(),
                view.cycle_count(),
                has_family_columns,
                rows_needed,
            )
        } else {
            let borrowed = trace.with_borrowed_bits(
                &owned,
                native_rows,
                canonical_rows,
                has_family_columns,
            )?;
            tracing::info_span!("mext.witness.committed_rows.allocate", rows_needed)
                .in_scope(|| borrowed.native_rows(descriptor.layout(), rows_needed))?
        };
        drop(owned);
        self.write_committed_rows(rows, descriptor, rectangles_clear)
    }

    fn integer_placement_and_records<'a>(
        &'a self,
        descriptor: &'a FamilyDescriptor,
    ) -> Result<Option<(&'a RecordPlacement, &'a IntegerRecords)>, BinaryJoltProverError> {
        let Some(placement) = descriptor.integer_placement() else {
            return Ok(None);
        };
        let records = self
            .integer
            .as_deref()
            .ok_or_else(|| failure("missing BitZ records"))?;
        if placement.pointer().is_some() {
            Ok(Some((placement, records)))
        } else if !records.is_empty() {
            Err(failure("undeclared BitZ records"))
        } else {
            Ok(None)
        }
    }

    fn write_integer_records(
        &self,
        values: &mut [BitsRow],
        descriptor: &FamilyDescriptor,
        rectangles_clear: bool,
    ) -> Result<(), BinaryJoltProverError> {
        let Some((placement, records)) = self.integer_placement_and_records(descriptor)? else {
            return Ok(());
        };
        if rectangles_clear {
            crate::bitz::placement::write_retained_cleared(values, placement, records)
        } else {
            crate::bitz::placement::write_retained(values, placement, records)
        }
        .map_err(failure)
    }

    fn prepare_binary_jobs<'a>(
        &'a self,
        total_rows: usize,
        descriptor: &'a FamilyDescriptor,
        shapes: &[BinaryRecordShape],
        rectangles_clear: bool,
    ) -> Result<(Vec<BandJob<'a>>, Vec<usize>), BinaryJoltProverError> {
        let mut jobs = Vec::new();
        let mut fallback = Vec::new();
        for (idx, ((family, table), shape)) in descriptor
            .binary()
            .iter()
            .zip(&self.binary)
            .zip(shapes)
            .enumerate()
        {
            if !table
                .collect_jobs(
                    total_rows,
                    shape,
                    &family.rects,
                    rectangles_clear,
                    &mut jobs,
                )
                .map_err(failure)?
            {
                fallback.push(idx);
            }
        }
        Ok((jobs, fallback))
    }

    /// Scatters family records into a preallocated base `BitsRow` table produced by
    /// [`prepare_base_rows`].
    pub(crate) fn write_committed_rows_traced(
        &self,
        rows: Arc<[BitsRow]>,
        descriptor: &FamilyDescriptor,
        rectangles_clear: bool,
    ) -> Result<Arc<[BitsRow]>, BinaryJoltProverError> {
        let _span = tracing::info_span!("mext.witness.committed_rows").entered();
        self.write_committed_rows(rows, descriptor, rectangles_clear)
    }

    fn write_committed_rows(
        &self,
        mut rows: Arc<[BitsRow]>,
        descriptor: &FamilyDescriptor,
        rectangles_clear: bool,
    ) -> Result<Arc<[BitsRow]>, BinaryJoltProverError> {
        let values = Arc::make_mut(&mut rows);
        let total_rows = values.len();
        if !rectangles_clear {
            self.write_integer_records(values, descriptor, false)?;
        }
        let prepare = tracing::info_span!("mext.witness.committed_rows.prepare").entered();
        let shapes = binary_records::shapes(descriptor).map_err(BinaryJoltVerifierError::from)?;
        let (mut bitz_res, mut bigint_res, mut keccak_res, mut straddle_res) = (
            Ok(Vec::new()),
            Ok(Vec::new()),
            Ok(Vec::new()),
            Ok(Vec::new()),
        );
        // Keep binary job prep on the calling thread so mext.binary.write keeps its parent span.
        let binary_res = rayon::in_place_scope(|scope| {
            if rectangles_clear {
                scope.spawn(|_| {
                    bitz_res = collect_band_jobs(|jobs| {
                        if let Some((placement, records)) =
                            self.integer_placement_and_records(descriptor)?
                        {
                            crate::bitz::placement::collect_retained_cleared_jobs(
                                total_rows, placement, records, jobs,
                            )
                            .map_err(failure)?;
                        }
                        Ok(())
                    });
                });
            }
            scope.spawn(|_| {
                bigint_res = collect_band_jobs(|jobs| match self.bigint_source() {
                    Some(BigintRecordSource::Host(records)) => {
                        let placement = descriptor
                            .bigint_placement()
                            .ok_or_else(|| failure("missing bigint placement"))?;
                        crate::prover::bigint::collect_jobs(total_rows, placement, records, jobs)
                    }
                    Some(BigintRecordSource::Resident(_)) => Err(failure(
                        "resident bigint records cannot scatter through host witness",
                    )),
                    None => Ok(()),
                });
            });
            scope.spawn(|_| {
                keccak_res = collect_band_jobs(|jobs| {
                    for family in descriptor.keccak_ports() {
                        let records = self
                            .keccak_port_records(family.shape.partition())
                            .ok_or_else(|| failure("missing Keccak partition records"))?;
                        keccak_port::collect_jobs(
                            total_rows,
                            &family.shape,
                            &family.rects,
                            records,
                            jobs,
                        )
                        .map_err(failure)?;
                    }
                    Ok(())
                });
            });
            scope.spawn(|_| {
                if self.straddles.iter().any(|records| !records.is_empty()) {
                    straddle_res = collect_band_jobs(|jobs| {
                        write_straddle_records(total_rows, descriptor, &self.straddles, jobs)
                    });
                }
            });
            self.prepare_binary_jobs(total_rows, descriptor, &shapes, rectangles_clear)
        });
        let mut jobs = bitz_res?;
        jobs.extend(bigint_res?);
        let (binary_jobs, binary_fallback) = binary_res?;
        jobs.extend(binary_jobs);
        jobs.extend(keccak_res?);
        jobs.extend(straddle_res?);
        drop(prepare);

        execute_band_jobs(values, &jobs)?;
        for idx in binary_fallback {
            if let (Some(family), Some(table), Some(shape)) = (
                descriptor.binary().get(idx),
                self.binary.get(idx),
                shapes.get(idx),
            ) {
                table.write(values, shape, &family.rects).map_err(failure)?;
            }
        }
        let _share = tracing::info_span!("mext.witness.committed_rows.share").entered();
        Ok(rows)
    }
}

fn collect_band_jobs<'a>(
    fill: impl FnOnce(&mut Vec<BandJob<'a>>) -> Result<(), BinaryJoltProverError>,
) -> Result<Vec<BandJob<'a>>, BinaryJoltProverError> {
    let mut jobs = Vec::new();
    fill(&mut jobs)?;
    Ok(jobs)
}

#[cfg(all(test, feature = "test-utils"))]
#[expect(clippy::unwrap_used, reason = "fixture construction must succeed")]
mod tests {
    use super::*;
    use crate::test_programs::{program_words_fixture_with_facts, Program};
    use binary_jolt_arith::{Addon, Configuration};
    use binary_jolt_verifier::{program::ProgramMode, whir::WhirBits};

    // keep: (b) detaching family bits releases straddle_witness so owned admission reuses the BitsRow slab in place
    #[test]
    fn detach_and_rebind_releases_straddle_witness_bits() {
        let configuration = Configuration::RV64I.with(Addon::Zicclsm);
        let words = vec![0x0010_0093, 0x0000_006f];
        let (_, _, mut witness, _) = program_words_fixture_with_facts::<WhirBits>(
            Program::CountingLoop,
            8,
            words,
            1,
            ProgramMode::Public,
            configuration,
        );
        let fresh: Arc<[BitsRow]> = witness.bits().to_vec().into();
        witness.bits.restore(fresh, true, false);
        assert_eq!(Arc::strong_count(witness.bits()), 1);

        let mut family = FamilyWitness {
            binary: Vec::new(),
            keccak_port: [None, None],
            straddles: Default::default(),
            straddle_reads: Default::default(),
            straddle_witness: Some(Arc::new(witness.clone())),
            integer: None,
            bigint: None,
        };
        assert_eq!(Arc::strong_count(witness.bits()), 2);

        family.detach_bigint_bits();
        assert_eq!(Arc::strong_count(witness.bits()), 1);

        let replacement: Arc<[BitsRow]> = witness.bits().to_vec().into();
        witness.bits.restore(Arc::clone(&replacement), true, true);
        witness.id = witness.id.renewed();
        family.bind_bigint_witness(&witness);
        let rebound = family.straddle_witness.as_deref().unwrap();
        assert!(Arc::ptr_eq(rebound.bits(), &replacement));
        assert!(rebound.id.same(&witness.id));
    }
}
