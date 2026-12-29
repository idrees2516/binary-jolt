use std::ffi::c_void;
use std::ptr;

use binary_jolt_transcript::schedule::{Failure, FieldSource, Op};
use jolt_field::F128;

use super::{windows, Publication, SplitPoint, ValuePair};
use crate::device::schedule::registers::launch::{
    bjg_registers_address_message, bjg_registers_packed_address_message,
    bjg_registers_paired_claims, bjg_registers_paired_copy, bjg_registers_paired_cycle_message,
    bjg_registers_paired_decode, bjg_registers_paired_deltas, bjg_registers_paired_finish,
    bjg_registers_paired_round, bjg_registers_paired_scan, bjg_registers_paired_scan_packed,
    bjg_registers_point, bjg_registers_prefix, launch_seq, AddressMessageArgs, ClaimsArgs,
    CopyArgs, CycleMessageArgs, FinishArgs, PackedAddressMessageArgs, PairedDecodeArgs,
    PairedDeltasArgs, PairedRoundArgs, PairedScanArgs, PointArgs, PrefixArgs, TerminalPacket,
};
use crate::device::schedule::registers::{
    admit, chunking, draws, field, grid, validate_directory_live_gf, windows_end, writes_a, Member,
    MemberPlan, MemberStep, Slots, Table, INC_MAP_FIELDS, MAX_BLOCKS, MAX_CHUNKS, WARPS,
};
use crate::device::schedule::ScheduleError;
use crate::device::DeviceTable;

const PAIRED_DEGREE: [u8; 2] = [2, 4];
const PAIRED_DECODED: usize = 3;
const PAIRED_SCALAR: usize = 7 * MAX_BLOCKS;
const PAIRED_PACKED_STATE: usize = PAIRED_SCALAR - 9;
const _: () = assert!(9 * (MAX_CHUNKS / WARPS) <= PAIRED_PACKED_STATE);
const PAIRED_TAIL: usize = PAIRED_SCALAR + 1;
const PAIRED_VALUE_TAIL: usize = PAIRED_TAIL + 2;
const PAIRED_POINT: usize = PAIRED_TAIL + 4 * 2;
const PAIRED_COEFFICIENTS: usize = 6;

/// Fields of each table of a paired read check (`Member::ReadPaired`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairedReadSizes {
    pub operands: usize,
    pub inc: usize,
    pub directory: usize,
    pub inc_hi: usize,
    pub inc_map: usize,
    pub constants: usize,
    pub eq: usize,
    pub checkpoints: usize,
    pub scratch: usize,
    pub a: usize,
    pub b: usize,
}

impl PairedReadSizes {
    pub fn new(log_t: usize, bits: usize, live_gf: usize) -> Self {
        let (cycles, registers) = (1usize << log_t, 1usize << bits);
        let banked = paired_banked(log_t);
        Self {
            operands: cycles.div_ceil(4),
            inc: cycles,
            directory: cycles.div_ceil(32),
            inc_hi: live_gf.div_ceil(2).max(1),
            inc_map: INC_MAP_FIELDS,
            constants: PAIRED_COEFFICIENTS + registers + log_t,
            eq: windows_end(&windows(log_t), 1),
            checkpoints: (chunking(log_t).0 + 1) * registers,
            scratch: PAIRED_POINT
                + SplitPoint::new(log_t)
                    .fields()
                    .max(Member::ReadPaired.outputs()),
            a: if banked { cycles / 4 } else { 0 },
            b: if banked { cycles / 8 } else { 0 },
        }
    }
}

fn paired_banked(log_t: usize) -> bool {
    log_t > PAIRED_DECODED
}

/// Packs `(rs1, rs2, rd)`, `store` (bit 18), and checked `pair` (bit 19), four words a field.
pub fn pack_paired_operands(
    cycles: impl IntoIterator<Item = ([usize; 3], bool, bool)>,
) -> Vec<F128> {
    let words: Vec<u128> = cycles
        .into_iter()
        .map(|([rs1, rs2, rd], store, pair)| {
            (rs1 & 63
                | (rs2 & 63) << 6
                | (rd & 63) << 12
                | usize::from(store) << 18
                | usize::from(pair) << 19) as u128
        })
        .collect();
    words
        .chunks(4)
        .map(|chunk| F128::from_raw(chunk.iter().rev().fold(0, |acc, &word| acc << 32 | word)))
        .collect()
}

/// `[c_rs1, c_rs2, c_rd, c_rs1_hi, c_rs2_hi, c_rd_hi]`, initial registers, then `r_cycle`.
pub fn paired_read_constants(
    coefficients: [F128; 6],
    initial: &[F128],
    r_cycle: &[F128],
) -> Vec<F128> {
    [&coefficients[..], initial, r_cycle].concat()
}

/// Tables of a paired register read check; four columns `[Lo, Val, Pair, Hi]` at `T/4`, `T/8`.
#[derive(Clone, Copy, Debug)]
pub struct PairedReadTables<T> {
    pub operands: T,
    pub inc: T,
    pub directory: T,
    pub inc_hi: T,
    pub inc_map: T,
    pub constants: T,
    pub eq: T,
    pub checkpoints: T,
    pub scratch: T,
    pub a: [T; 4],
    pub b: [T; 4],
}

impl<T> PairedReadTables<T> {
    fn sources(self) -> [T; 7] {
        [
            self.operands,
            self.inc,
            self.directory,
            self.inc_hi,
            self.inc_map,
            self.constants,
            self.eq,
        ]
    }

    fn workspace(self, log_t: usize) -> impl Iterator<Item = T> {
        let banks = [self.a, self.b].into_iter().flatten();
        [self.checkpoints, self.scratch]
            .into_iter()
            .chain(banks.filter(move |_| paired_banked(log_t)))
    }
}

impl<T: Copy> PairedReadTables<T> {
    fn declarations(self, plan: &MemberPlan, live_gf: usize) -> Vec<(T, usize, bool)> {
        let sizes = PairedReadSizes::new(plan.log_t(), plan.bits(), live_gf);
        let lengths = PairedReadTables {
            operands: sizes.operands,
            inc: sizes.inc,
            directory: sizes.directory,
            inc_hi: sizes.inc_hi,
            inc_map: sizes.inc_map,
            constants: sizes.constants,
            eq: sizes.eq,
            checkpoints: sizes.checkpoints,
            scratch: sizes.scratch,
            a: [sizes.a; 4],
            b: [sizes.b; 4],
        };
        self.sources()
            .into_iter()
            .zip(lengths.sources())
            .map(|(table, len)| (table, len, false))
            .chain(
                self.workspace(plan.log_t())
                    .zip(lengths.workspace(plan.log_t()))
                    .map(|(table, len)| (table, len, true)),
            )
            .collect()
    }

    fn bank(&self, step: &impl Slots<T>, a: bool) -> Result<[*mut c_void; 4], Failure> {
        let cols = if a { self.a } else { self.b };
        Ok([
            step.input(cols[0])?.cast_mut(),
            step.input(cols[1])?.cast_mut(),
            step.input(cols[2])?.cast_mut(),
            step.input(cols[3])?.cast_mut(),
        ])
    }
}

struct PairedLeased {
    operands: *const c_void,
    inc: *const c_void,
    directory: *const c_void,
    inc_hi: *const c_void,
    inc_map: *const c_void,
    constants: *const c_void,
    eq: *const c_void,
    checkpoints: *const c_void,
    scratch: *const c_void,
}

fn checked_paired_publication(op: Op, first: usize, len: usize) -> Result<Publication, Failure> {
    let Op::Absorb {
        values,
        source: FieldSource::Computed,
        ..
    } = op
    else {
        return Err(Failure::TableShape);
    };
    let available = Member::ReadPaired
        .outputs()
        .checked_sub(first)
        .ok_or(Failure::TableShape)?;
    if len == 0 || len > available || len > values.len as usize {
        return Err(Failure::TableShape);
    }
    let len = len as u32;
    Ok(if first == 0 {
        Publication::Evaluate { len }
    } else {
        Publication::Copy {
            first: first as u32,
            len,
        }
    })
}

struct PairedTerminal<'a> {
    operands: &'a DeviceTable<F128>,
    scratch: &'a DeviceTable<F128>,
    value: ValuePair<&'a DeviceTable<F128>>,
    bits: usize,
    log_t: usize,
}

impl<'a> PairedTerminal<'a> {
    fn new(
        plan: &MemberPlan,
        tables: PairedReadTables<&'a DeviceTable<F128>>,
    ) -> Result<Self, ScheduleError> {
        if plan.member() != Member::ReadPaired {
            return Err(ScheduleError::at(0, Failure::TableShape));
        }
        let log_t = plan.log_t();
        let value = if !paired_banked(log_t) {
            ValuePair::Tail
        } else if writes_a(log_t - 1, PAIRED_DECODED) {
            ValuePair::Bank(tables.a[1])
        } else {
            ValuePair::Bank(tables.b[1])
        };
        Ok(Self {
            operands: tables.operands,
            scratch: tables.scratch,
            value,
            bits: plan.bits(),
            log_t,
        })
    }

    fn emit(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        first: usize,
        len: usize,
    ) -> Result<(i32, u8), Failure> {
        let publication = checked_paired_publication(step.op(), first, len)?;
        let last = self.bits + self.log_t;
        if step.draw(last).is_err() || step.draw(last + 1).is_ok() {
            return Err(Failure::RoundChallenge);
        }
        let scratch = step.input(self.scratch)?;
        let packet = TerminalPacket(field(scratch, PAIRED_POINT).cast_mut());
        let (out, stream) = step.destination();
        let status = match publication {
            Publication::Evaluate { len } => {
                let split = SplitPoint::new(self.log_t);
                let cycles = 1usize << self.log_t;
                let blocks = grid(cycles);
                let value = match self.value {
                    ValuePair::Tail => field(scratch, PAIRED_VALUE_TAIL),
                    ValuePair::Bank(table) => step.input(table)?,
                };
                let point = PointArgs {
                    bound: draws(step, self.bits + 1, self.log_t)?,
                    out: packet.0,
                    hi_offset: split.high_offset() as u64,
                    lo_bits: split.lo as u32,
                    hi_bits: split.hi as u32,
                };
                let claims = ClaimsArgs {
                    operands: step.input(self.operands)?,
                    eq: point.out.cast_const(),
                    partials: scratch.cast_mut(),
                    address: draws(step, 1, self.bits)?,
                    cycles: cycles as u64,
                    hi_offset: point.hi_offset,
                    lo_bits: point.lo_bits,
                    bits: self.bits as u32,
                    reserved: 0,
                    blocks: blocks as u32,
                };
                let finish = FinishArgs {
                    partials: claims.partials.cast_const(),
                    value,
                    out,
                    challenge: step.draw(last)?,
                    blocks: blocks as u64,
                    packet,
                    len,
                    reserved: 0,
                };
                // SAFETY: leased scratch covers both POINT uses; finish follows claims on stream.
                unsafe {
                    launch_seq!(
                        bjg_registers_point(&point, stream),
                        bjg_registers_paired_claims(&claims, stream),
                        bjg_registers_paired_finish(&finish, stream),
                    )
                }
            }
            Publication::Copy { first, len } => {
                let copy = CopyArgs {
                    packet,
                    out,
                    first,
                    len,
                };
                // SAFETY: packet was populated by first==0 on this stream and out bounds len.
                unsafe { bjg_registers_paired_copy(&copy, stream) }
            }
        };
        Ok((status, 0))
    }
}

/// Paired register read-check batched device producer.
pub struct PairedRegistersRead<'a> {
    plan: &'a MemberPlan,
    terminal: PairedTerminal<'a>,
    tables: PairedReadTables<&'a DeviceTable<F128>>,
    windows: Vec<[usize; 4]>,
    live_gf: u32,
    inputs: Vec<&'a DeviceTable<F128>>,
}

impl<'a> PairedRegistersRead<'a> {
    pub fn batch_inputs(&self) -> &[&'a DeviceTable<F128>] {
        &self.inputs
    }

    pub(crate) fn emit_batch(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        local: MemberStep,
    ) -> Result<(i32, u8), Failure> {
        let bits = self.plan.bits();
        match local {
            MemberStep::Round { round } if round < bits => self.address(step, round),
            MemberStep::Round { round } => self.cycle(step, round - bits),
            MemberStep::Terminal { first, len, .. } => self.terminal.emit(step, first, len),
        }
    }

    /// The caller must supply the exact contents uploaded to `tables.directory`.
    pub(crate) fn from_upload(
        plan: &'a MemberPlan,
        tables: PairedReadTables<&'a DeviceTable<F128>>,
        directory: &[F128],
        live_gf: usize,
    ) -> Result<Self, ScheduleError> {
        let invalid = || ScheduleError::at(0, Failure::TableShape);
        let live_gf_u32 = u32::try_from(live_gf).map_err(|_| invalid())?;
        validate_directory_live_gf(directory, plan.cycles(), live_gf)?;
        let sizes = PairedReadSizes::new(plan.log_t(), plan.bits(), live_gf);
        if tables.directory.region().fields != sizes.directory
            || tables.inc_hi.region().fields != sizes.inc_hi
        {
            return Err(invalid());
        }
        admit(&tables.declarations(plan, live_gf))?;
        let terminal = PairedTerminal::new(plan, tables)?;
        let inputs = tables
            .sources()
            .into_iter()
            .chain(tables.workspace(plan.log_t()))
            .collect();
        Ok(Self {
            plan,
            terminal,
            tables,
            windows: windows(plan.log_t()),
            live_gf: live_gf_u32,
            inputs,
        })
    }

    fn decoded_level(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        scratch: *const c_void,
    ) -> Result<[*mut c_void; 4], Failure> {
        if paired_banked(self.plan.log_t()) {
            self.tables.bank(step, true)
        } else {
            Ok([0, 2, 4, 6].map(|off| field(scratch, PAIRED_TAIL + off).cast_mut()))
        }
    }

    fn leased(&self, step: &impl Slots<&'a DeviceTable<F128>>) -> Result<PairedLeased, Failure> {
        let t = &self.tables;
        Ok(PairedLeased {
            operands: step.input(t.operands)?,
            inc: step.input(t.inc)?,
            directory: step.input(t.directory)?,
            inc_hi: step.input(t.inc_hi)?,
            inc_map: step.input(t.inc_map)?,
            constants: step.input(t.constants)?,
            eq: step.input(t.eq)?,
            checkpoints: step.input(t.checkpoints)?,
            scratch: step.input(t.scratch)?,
        })
    }

    fn address(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        bit: usize,
    ) -> Result<(i32, u8), Failure> {
        let l = self.leased(step)?;
        let (log_t, bits) = (self.plan.log_t(), self.plan.bits() as u32);
        let (chunks, chunk_len) = chunking(log_t);
        let split = SplitPoint::new(log_t);
        let (out, stream) = step.destination();
        let blocks = chunks.div_ceil(WARPS) as u64;
        let status = if bit >= 2 && bit.is_multiple_of(2) {
            let message = PackedAddressMessageArgs {
                partials: l.scratch,
                state: field(l.scratch, PAIRED_PACKED_STATE).cast_mut(),
                previous: step.draw(bit)?,
                coefficient: step.draw(0)?,
                out,
                blocks,
                mode: 2,
                reserved: 0,
            };
            // SAFETY: the preceding packed scan populated `PAIRED_PACKED_STATE` on this stream.
            unsafe { bjg_registers_packed_address_message(&message, stream) }
        } else {
            let scan = PairedScanArgs {
                operands: l.operands,
                inc: l.inc,
                directory: l.directory,
                inc_hi: l.inc_hi,
                inc_map: l.inc_map,
                checkpoints: l.checkpoints,
                eq: l.eq,
                coefficients: l.constants,
                partials: l.scratch.cast_mut(),
                bound: draws(step, 1, bit)?,
                chunks: chunks as u64,
                chunk_len: chunk_len as u64,
                hi_offset: split.high_offset() as u64,
                lo_bits: split.lo as u32,
                bit: bit as u32,
                bits,
                live_gf: self.live_gf,
            };
            if bit >= 1 && !bit.is_multiple_of(2) && bit + 1 < self.plan.bits() {
                let message = PackedAddressMessageArgs {
                    partials: l.scratch,
                    state: field(l.scratch, PAIRED_PACKED_STATE).cast_mut(),
                    previous: ptr::null(),
                    coefficient: step.draw(0)?,
                    out,
                    blocks,
                    mode: 1,
                    reserved: 0,
                };
                // SAFETY: every address is a leased input, destination, or draw slot checked in `from_upload`.
                unsafe {
                    launch_seq!(
                        bjg_registers_paired_scan_packed(&scan, stream),
                        bjg_registers_packed_address_message(&message, stream),
                    )
                }
            } else {
                let message = AddressMessageArgs {
                    partials: l.scratch,
                    coefficient: step.draw(0)?,
                    out,
                    blocks,
                };
                if bit == 0 {
                    let deltas = PairedDeltasArgs {
                        operands: l.operands,
                        inc: l.inc,
                        directory: l.directory,
                        inc_hi: l.inc_hi,
                        inc_map: l.inc_map,
                        initial: field(l.constants, PAIRED_COEFFICIENTS),
                        checkpoints: l.checkpoints.cast_mut(),
                        chunks: chunks as u64,
                        chunk_len: chunk_len as u64,
                        bits,
                        live_gf: self.live_gf,
                    };
                    let prefix = PrefixArgs {
                        checkpoints: l.checkpoints.cast_mut(),
                        chunks: chunks as u64,
                        bits,
                        reserved: 0,
                    };
                    // SAFETY: every address is a leased input, destination, or draw slot checked in `from_upload`.
                    unsafe {
                        launch_seq!(
                            bjg_registers_paired_deltas(&deltas, stream),
                            bjg_registers_prefix(&prefix, stream),
                            bjg_registers_paired_scan(&scan, stream),
                            bjg_registers_address_message(&message, stream),
                        )
                    }
                } else {
                    // SAFETY: every address is a leased input, destination, or draw slot checked in `from_upload`.
                    unsafe {
                        launch_seq!(
                            bjg_registers_paired_scan(&scan, stream),
                            bjg_registers_address_message(&message, stream),
                        )
                    }
                }
            }
        };
        Ok((status, PAIRED_DEGREE[0]))
    }

    fn cycle(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        cycle: usize,
    ) -> Result<(i32, u8), Failure> {
        let l = self.leased(step)?;
        let (log_t, bits) = (self.plan.log_t(), self.plan.bits());
        let decoded = PAIRED_DECODED.min(log_t);
        let [lo, lo_bits, hi, _] = *self.windows.get(cycle).ok_or(Failure::TableShape)?;
        let (chunks, chunk_len) = chunking(log_t);
        let pairs = self.plan.cycles() >> (cycle + 1);
        let bind = |c: usize| {
            if c == 0 {
                Ok(ptr::null())
            } else {
                step.draw(bits + c)
            }
        };
        let blocks = if cycle < PAIRED_DECODED {
            chunks.div_ceil(WARPS)
        } else {
            grid(pairs)
        };
        let (out, stream) = step.destination();
        let message = CycleMessageArgs {
            partials: l.scratch,
            coefficient: step.draw(0)?,
            tau: field(l.constants, PAIRED_COEFFICIENTS + self.plan.registers()),
            scalar: field(l.scratch, PAIRED_SCALAR).cast_mut(),
            out,
            bound: bind(cycle)?,
            blocks: blocks as u64,
            coordinate: cycle as u32,
            reset: u32::from(cycle == 0),
        };
        let status = if cycle < PAIRED_DECODED {
            let written = cycle + 1 == decoded;
            let decode = PairedDecodeArgs {
                operands: l.operands,
                inc: l.inc,
                directory: l.directory,
                inc_hi: l.inc_hi,
                inc_map: l.inc_map,
                checkpoints: l.checkpoints,
                coefficients: l.constants,
                eq: l.eq,
                partials: l.scratch.cast_mut(),
                out: if written {
                    self.decoded_level(step, l.scratch)?
                } else {
                    [ptr::null_mut(); 4]
                },
                address: draws(step, 1, bits)?,
                bound: draws(step, bits + 1, cycle)?,
                chunks: chunks as u64,
                chunk_len: chunk_len as u64,
                lo_offset: lo as u64,
                hi_offset: hi as u64,
                lo_bits: lo_bits as u32,
                cycle: cycle as u32,
                bits: bits as u32,
                live_gf: self.live_gf,
            };
            // SAFETY: leased and disjoint as checked in `from_upload`.
            unsafe {
                launch_seq!(
                    bjg_registers_paired_decode(&decode, stream),
                    bjg_registers_paired_cycle_message(&message, stream),
                )
            }
        } else {
            let from_a = writes_a(cycle - 1, decoded);
            let round = PairedRoundArgs {
                from: self
                    .tables
                    .bank(step, from_a)?
                    .map(<*mut c_void>::cast_const),
                to: self.tables.bank(step, !from_a)?,
                eq: l.eq,
                partials: l.scratch.cast_mut(),
                challenge: bind(cycle)?,
                pairs: pairs as u64,
                lo_offset: lo as u64,
                hi_offset: hi as u64,
                lo_bits: lo_bits as u32,
                blocks: blocks as u32,
            };
            // SAFETY: leased and disjoint as checked in `from_upload`; fused rounds alternate banks.
            unsafe {
                launch_seq!(
                    bjg_registers_paired_round(&round, stream),
                    bjg_registers_paired_cycle_message(&message, stream),
                )
            }
        };
        Ok((status, PAIRED_DEGREE[1]))
    }
}
