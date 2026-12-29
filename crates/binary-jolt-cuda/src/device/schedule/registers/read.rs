//! The register read check: `sum_{k,j} eq(r_cycle, j) Sel(k, j) Val(k, j)` with
//! `Sel(k, j) = c_rs1 [rs1_j = k] + c_rs2 [rs2_j = k] + c_rd [rd_j = k]` and
//! `Val(k, j)` the initial register plus the writes before `j`.
//!
//! Address round `b` scans every chunk of cycles from its checkpoint (round 0 first
//! builds the checkpoints), cycle rounds 0 and 1 decode the selector and value at the
//! bound address from the operands, and the later cycle rounds fold the banks. The
//! terminal sums the three operands' address openings over the bound cycle point,
//! each over every address coordinate: the verifier closes the relation as
//! `eq(r_cycle, point) sum_op c_op ra_op registers_val`.

mod paired;

pub use paired::{
    pack_paired_operands, paired_read_constants, PairedReadSizes, PairedReadTables,
    PairedRegistersRead,
};

use std::ffi::c_void;
use std::ptr;

use binary_jolt_transcript::schedule::{Failure, FieldSource, Op};
use jolt_field::F128;

use super::launch::{
    bjg_registers_claims, bjg_registers_copy, bjg_registers_cycle_message, bjg_registers_decode,
    bjg_registers_deltas, bjg_registers_finish, bjg_registers_packed_address_message,
    bjg_registers_point, bjg_registers_prefix, bjg_registers_round, bjg_registers_scan, launch_seq,
    ClaimsArgs, CopyArgs, CycleMessageArgs, DecodeArgs, DeltasArgs, FinishArgs,
    PackedAddressMessageArgs, PointArgs, PrefixArgs, RoundArgs, ScanArgs, TerminalPacket,
};
use super::{
    admit, chunking, draws, field, grid, round_windows, split_equality, windows_end, writes_a,
    Member, MemberPlan, MemberStep, Slots, MAX_BLOCKS, MAX_CHUNKS, WARPS,
};
use crate::device::schedule::ScheduleError;
use crate::device::DeviceTable;

const DEGREE: [u8; 2] = [2, 3];
/// Cycle rounds that decode the operands rather than read a bank.
const DECODED: usize = 2;
/// The running scalar's field in the scratch, after the block partials.
const SCALAR: usize = 3 * MAX_BLOCKS;
/// Cached nine four-corner moments of a 2-bit packed address scan, disjoint from its partials.
const PACKED_STATE: usize = SCALAR - 9;
const _: () = assert!(9 * (MAX_CHUNKS / WARPS) <= PACKED_STATE);
/// The scratch's two-entry selector and value columns of the last decoded level,
/// on a shape with no fused round.
const TAIL: usize = SCALAR + 1;
const VALUE_TAIL: usize = TAIL + 2;
/// The bound cycle point's split equality, then the ordered opening packet.
const POINT: usize = VALUE_TAIL + 2;
/// Leading fields of the constants: the operand coefficients.
const COEFFICIENTS: usize = 3;

/// Fields of each table of a read check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReadSizes {
    /// Packed operands: four cycles a field.
    pub operands: usize,
    /// The lifted increments, one a cycle.
    pub inc: usize,
    /// [`read_constants`].
    pub constants: usize,
    /// [`read_equality`].
    pub eq: usize,
    /// The register file before each chunk and after the last.
    pub checkpoints: usize,
    /// Block partials, the running scalar, the last decoded level of a shape with no
    /// fused round, and the larger of the split equality and the terminal packet.
    pub scratch: usize,
    /// Each column of bank `a`: zero on a shape with no fused round.
    pub a: usize,
    /// Each column of bank `b`: zero on a shape with no fused round.
    pub b: usize,
}

impl ReadSizes {
    pub fn new(log_t: usize, bits: usize) -> Self {
        let (cycles, registers) = (1usize << log_t, 1usize << bits);
        let banked = banked(log_t);
        Self {
            operands: cycles.div_ceil(4),
            inc: cycles,
            constants: COEFFICIENTS + registers + log_t,
            eq: windows_end(&windows(log_t), 1),
            checkpoints: (chunking(log_t).0 + 1) * registers,
            scratch: SplitPoint::new(log_t).scratch_fields(),
            a: if banked { cycles / 2 } else { 0 },
            b: if banked { cycles / 4 } else { 0 },
        }
    }
}

/// Whether a read check at `log_t` has a fused round, and so its banks.
fn banked(log_t: usize) -> bool {
    log_t > DECODED
}

/// Whether bank `a[0]` can hold the precomputed `eq * control` table for a packed
/// address scan at `bit` (0 or 2), with full 32-cycle chunks aligned to `lo_bits`.
fn packed_eq_c_fits(
    log_t: usize,
    bit: usize,
    lo_bits: usize,
    chunks: usize,
    chunk_len: usize,
) -> bool {
    banked(log_t)
        && (bit == 0 || bit == 2)
        && chunks > 0
        && chunks.is_multiple_of(WARPS)
        && chunk_len == (1usize << lo_bits)
        && chunk_len.is_multiple_of(32)
        && (3usize << (bit + lo_bits)) <= (1usize << (log_t - 1))
}

/// The low and high halves of a full cycle point: the low takes the odd bit.
struct SplitPoint {
    lo: usize,
    hi: usize,
}

impl SplitPoint {
    fn new(log_t: usize) -> Self {
        let hi = log_t / 2;
        Self { lo: log_t - hi, hi }
    }

    fn high_offset(&self) -> usize {
        1 << self.lo
    }

    fn fields(&self) -> usize {
        self.high_offset() + (1 << self.hi)
    }

    fn scratch_fields(&self) -> usize {
        // At log_t = 1 the split has only three fields. The packet still has four.
        POINT + self.fields().max(Member::Read.outputs())
    }
}

/// The address scan's split equality, then each cycle round's window.
fn windows(log_t: usize) -> Vec<[usize; 4]> {
    round_windows(log_t, 1, SplitPoint::new(log_t).fields())
}

/// `[c_rs1, c_rs2, c_rd]`, the initial lifted registers, then `r_cycle`.
pub fn read_constants(coefficients: [F128; 3], initial: &[F128], r_cycle: &[F128]) -> Vec<F128> {
    [&coefficients[..], initial, r_cycle].concat()
}

/// The split `eq(r_cycle, j)` of the address scans, then each cycle round `c`'s split
/// `eq(r_cycle[c + 1..], i)` over its pairs.
pub fn read_equality(r_cycle: &[F128]) -> Vec<F128> {
    let mut table = split_equality(r_cycle, SplitPoint::new(r_cycle.len()).lo);
    for cycle in 0..r_cycle.len() {
        let suffix = &r_cycle[cycle + 1..];
        table.extend(split_equality(suffix, suffix.len() / 2));
    }
    table
}

/// The tables of a read check, each of at least its [`ReadSizes`] fields and all
/// pairwise disjoint. The run writes the checkpoints, the scratch and the banks.
/// A shape with no fused round neither checks, leases nor touches the banks.
#[derive(Clone, Copy, Debug)]
pub struct ReadTables<T> {
    pub operands: T,
    pub inc: T,
    pub constants: T,
    pub eq: T,
    pub checkpoints: T,
    pub scratch: T,
    pub a: [T; 2],
    pub b: [T; 2],
}

impl<T> ReadTables<T> {
    pub(super) fn sources(self) -> [T; 4] {
        [self.operands, self.inc, self.constants, self.eq]
    }

    pub(super) fn workspace(self, log_t: usize) -> impl Iterator<Item = T> {
        let banks = [self.a, self.b].into_iter().flatten();
        [self.checkpoints, self.scratch]
            .into_iter()
            .chain(banks.filter(move |_| banked(log_t)))
    }
}

impl<T: Copy> ReadTables<T> {
    fn declarations(self, plan: &MemberPlan) -> Vec<(T, usize, bool)> {
        let sizes = ReadSizes::new(plan.log_t(), plan.bits());
        let lengths = ReadTables {
            operands: sizes.operands,
            inc: sizes.inc,
            constants: sizes.constants,
            eq: sizes.eq,
            checkpoints: sizes.checkpoints,
            scratch: sizes.scratch,
            a: [sizes.a; 2],
            b: [sizes.b; 2],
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

    fn bank(&self, step: &impl Slots<T>, a: bool) -> Result<[*mut c_void; 2], Failure> {
        let [x, y] = if a { self.a } else { self.b };
        Ok([step.input(x)?.cast_mut(), step.input(y)?.cast_mut()])
    }
}

/// The leased addresses every read-check launch starts from.
struct Leased {
    operands: *const c_void,
    inc: *const c_void,
    constants: *const c_void,
    eq: *const c_void,
    checkpoints: *const c_void,
    scratch: *const c_void,
}

/// A destination covers only this intersection, even if the enclosing absorb
/// extends past the register member into RAM.
enum Publication {
    Evaluate { len: u32 },
    Copy { first: u32, len: u32 },
}

impl Publication {
    fn checked(op: Op, first: usize, len: usize) -> Result<Self, Failure> {
        let Op::Absorb {
            values,
            source: FieldSource::Computed,
            ..
        } = op
        else {
            return Err(Failure::TableShape);
        };
        let available = Member::Read
            .outputs()
            .checked_sub(first)
            .ok_or(Failure::TableShape)?;
        if len == 0 || len > available || len > values.len as usize {
            return Err(Failure::TableShape);
        }
        let len = len as u32;
        Ok(if first == 0 {
            Self::Evaluate { len }
        } else {
            Self::Copy {
                first: first as u32,
                len,
            }
        })
    }
}

/// Resolve the last value pair without leasing an unused bank on tiny shapes.
enum ValuePair<T> {
    Tail,
    Bank(T),
}

/// Immutable across capture and replay. All pointers come from the current step.
struct Terminal<'a> {
    operands: &'a DeviceTable<F128>,
    scratch: &'a DeviceTable<F128>,
    value: ValuePair<&'a DeviceTable<F128>>,
    bits: usize,
    log_t: usize,
}

impl<'a> Terminal<'a> {
    fn new(
        plan: &MemberPlan,
        tables: ReadTables<&'a DeviceTable<F128>>,
    ) -> Result<Self, ScheduleError> {
        if plan.member() != Member::Read {
            return Err(ScheduleError::at(0, Failure::TableShape));
        }
        let log_t = plan.log_t();
        let value = if !banked(log_t) {
            ValuePair::Tail
        } else if writes_a(log_t - 1, DECODED) {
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
        let publication = Publication::checked(step.op(), first, len)?;
        let last = self.bits + self.log_t;
        if step.draw(last).is_err() || step.draw(last + 1).is_ok() {
            return Err(Failure::RoundChallenge);
        }
        let scratch = step.input(self.scratch)?;
        let packet = TerminalPacket(field(scratch, POINT).cast_mut());
        let (out, stream) = step.destination();
        let status = match publication {
            Publication::Evaluate { len } => {
                let split = SplitPoint::new(self.log_t);
                let cycles = 1usize << self.log_t;
                let blocks = grid(cycles);
                let value = match self.value {
                    ValuePair::Tail => field(scratch, VALUE_TAIL),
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
                // SAFETY: the leased scratch covers both uses of POINT. Claims
                // finishes reading it before Finish writes the packet.
                unsafe {
                    launch_seq!(
                        bjg_registers_point(&point, stream),
                        bjg_registers_claims(&claims, stream),
                        bjg_registers_finish(&finish, stream),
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
                // SAFETY: the checked partition starts with Finish on this stream.
                // The packet outlives every slice and the projection bounds out.
                unsafe { bjg_registers_copy(&copy, stream) }
            }
        };
        Ok((status, 0))
    }
}

/// The register read check's batched device producer.
pub struct RegistersRead<'a> {
    plan: &'a MemberPlan,
    terminal: Terminal<'a>,
    tables: ReadTables<&'a DeviceTable<F128>>,
    windows: Vec<[usize; 4]>,
    inputs: Vec<&'a DeviceTable<F128>>,
}

impl<'a> RegistersRead<'a> {
    pub(crate) fn batch_inputs(&self) -> &[&'a DeviceTable<F128>] {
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

    /// A read check of `plan` ([`Member::Read`]) over `tables`.
    pub fn new(
        plan: &'a MemberPlan,
        tables: ReadTables<&'a DeviceTable<F128>>,
    ) -> Result<Self, ScheduleError> {
        admit(&tables.declarations(plan))?;
        let terminal = Terminal::new(plan, tables)?;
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
            inputs,
        })
    }

    /// The two columns of the last decoded level: bank `a`, or the scratch's tail
    /// on a shape with no fused round.
    fn decoded_level(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        scratch: *const c_void,
    ) -> Result<[*mut c_void; 2], Failure> {
        if banked(self.plan.log_t()) {
            self.tables.bank(step, true)
        } else {
            Ok([TAIL, VALUE_TAIL].map(|at| field(scratch, at).cast_mut()))
        }
    }

    fn leased(&self, step: &impl Slots<&'a DeviceTable<F128>>) -> Result<Leased, Failure> {
        let t = &self.tables;
        Ok(Leased {
            operands: step.input(t.operands)?,
            inc: step.input(t.inc)?,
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
        let mode = if !bit.is_multiple_of(2) {
            2
        } else {
            u32::from(bit + 1 < self.plan.bits())
        };
        let eq_c = if mode == 1 && packed_eq_c_fits(log_t, bit, split.lo, chunks, chunk_len) {
            step.input(self.tables.a[0])?.cast_mut()
        } else {
            ptr::null_mut()
        };
        let scan = ScanArgs {
            operands: l.operands,
            inc: l.inc,
            checkpoints: l.checkpoints,
            eq: l.eq,
            coefficients: l.constants,
            partials: l.scratch.cast_mut(),
            eq_c,
            bound: draws(step, 1, bit)?,
            chunks: chunks as u64,
            chunk_len: chunk_len as u64,
            hi_offset: split.high_offset() as u64,
            lo_bits: split.lo as u32,
            bit: bit as u32,
            bits,
            mode,
        };
        let (out, stream) = step.destination();
        let message = PackedAddressMessageArgs {
            partials: l.scratch,
            state: field(l.scratch, PACKED_STATE).cast_mut(),
            previous: if mode == 2 {
                step.draw(bit)?
            } else {
                ptr::null()
            },
            coefficient: step.draw(0)?,
            out,
            blocks: chunks.div_ceil(WARPS) as u64,
            mode,
            reserved: 0,
        };
        let status = if bit == 0 {
            let deltas = DeltasArgs {
                operands: l.operands,
                inc: l.inc,
                initial: field(l.constants, COEFFICIENTS),
                checkpoints: l.checkpoints.cast_mut(),
                chunks: chunks as u64,
                chunk_len: chunk_len as u64,
                bits,
                reserved: 0,
            };
            let prefix = PrefixArgs {
                checkpoints: l.checkpoints.cast_mut(),
                chunks: chunks as u64,
                bits,
                reserved: 0,
            };
            // SAFETY: every address is a leased input, this step's destination or a draw
            // slot, sized and disjoint as `new` checked.
            unsafe {
                launch_seq!(
                    bjg_registers_deltas(&deltas, stream),
                    bjg_registers_prefix(&prefix, stream),
                    bjg_registers_scan(&scan, stream),
                    bjg_registers_packed_address_message(&message, stream),
                )
            }
        } else {
            // SAFETY: every address is a leased input, this step's destination or a draw
            // slot, sized and disjoint as `new` checked.
            unsafe {
                launch_seq!(
                    bjg_registers_scan(&scan, stream),
                    bjg_registers_packed_address_message(&message, stream),
                )
            }
        };
        Ok((status, DEGREE[0]))
    }

    fn cycle(
        &self,
        step: &impl Slots<&'a DeviceTable<F128>>,
        cycle: usize,
    ) -> Result<(i32, u8), Failure> {
        let l = self.leased(step)?;
        let (log_t, bits) = (self.plan.log_t(), self.plan.bits());
        let decoded = DECODED.min(log_t);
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
        let blocks = if cycle < DECODED {
            chunks.div_ceil(WARPS)
        } else {
            grid(pairs)
        };
        let (out, stream) = step.destination();
        let message = CycleMessageArgs {
            partials: l.scratch,
            coefficient: step.draw(0)?,
            tau: field(l.constants, COEFFICIENTS + self.plan.registers()),
            scalar: field(l.scratch, SCALAR).cast_mut(),
            out,
            bound: bind(cycle)?,
            blocks: blocks as u64,
            coordinate: cycle as u32,
            reset: u32::from(cycle == 0),
        };
        let status = if cycle < DECODED {
            let written = cycle + 1 == decoded;
            let decode = DecodeArgs {
                operands: l.operands,
                inc: l.inc,
                checkpoints: l.checkpoints,
                coefficients: l.constants,
                eq: l.eq,
                partials: l.scratch.cast_mut(),
                out: if written {
                    self.decoded_level(step, l.scratch)?
                } else {
                    [ptr::null_mut(); 2]
                },
                address: draws(step, 1, bits)?,
                challenge: bind(cycle)?,
                chunks: chunks as u64,
                chunk_len: chunk_len as u64,
                lo_offset: lo as u64,
                hi_offset: hi as u64,
                lo_bits: lo_bits as u32,
                cycle: cycle as u32,
                bits: bits as u32,
                reserved: 0,
            };
            // SAFETY: as in `address`.
            unsafe {
                launch_seq!(
                    bjg_registers_decode(&decode, stream),
                    bjg_registers_cycle_message(&message, stream),
                )
            }
        } else {
            let from_a = writes_a(cycle - 1, decoded);
            let round = RoundArgs {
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
            // SAFETY: as in `address`; a fused round reads one bank and writes the other.
            unsafe {
                launch_seq!(
                    bjg_registers_round(&round, stream),
                    bjg_registers_cycle_message(&message, stream),
                )
            }
        };
        Ok((status, DEGREE[1]))
    }
}
