use std::ffi::c_void;

use binary_jolt_arith::column::CONTROL_RESIDUAL_BITS;
use binary_jolt_arith::decode::CrossingControl;
use binary_jolt_arith::{
    load_form_for, shift_form, store_form_for, BytecodeRow, Chunk, Layout, Rails, ShortForm,
    Source, Term, Variant, BRANCH_FORM, MAX_CHUNKS,
};
use binary_jolt_kernels::source::layout::TraceLayout;
use jolt_field::F128;

use super::OuterError;
use crate::device::schedule::router_slots::CrossingMaps;
use crate::device::{ConstantSuffix, DeviceTable, ExpandedTrace, ProofContext};
use rayon::prelude::*;

const BYTECODE_WORDS: usize = 5;
const LINE_WORDS: usize = 9;
// Capacity for the catalogue of decode lines and their positional forms.
const FORM_WORDS: usize = 65_536;
const VALID: u64 = 1 << 2;
const STORE: u64 = 1 << 3;
const BRANCH: u64 = 1 << 4;
const STORE_FORM: u64 = 1 << 5;
const DIRECT_PC: u64 = 1 << 6;
const IDENTITY_RD: u64 = 1 << 7;
const IDENTITY_NEXT_PC: u64 = 1 << 8;
const STATIC_NEXT_PC_SHIFT: u32 = 9;
const NEEDS_POSITION: u64 = 1 << 11;
const CROSSING_MASK_SHIFT: u32 = 12;
const DIRECT_FORM: u64 = 1 << 63;

pub(super) struct Descriptor {
    words: Vec<u64>,
    bytecode_rows: u64,
    lowest_address: u64,
    branch: u64,
    delayed: u32,
    keys_differ: u32,
    should_branch: u32,
    jalr_low_bit: u32,
    ram_chunks: u32,
    ram: [u32; MAX_CHUNKS],
    pos: [u32; 2],
}

impl Descriptor {
    pub(super) fn capacity(bytecode_rows: usize) -> Option<usize> {
        bytecode_rows
            .checked_mul(BYTECODE_WORDS)?
            .checked_add(FORM_WORDS)
    }

    pub(super) fn new(layout: &Layout, bytecode: &[BytecodeRow]) -> Option<Self> {
        let capacity = Self::capacity(bytecode.len())?;
        if bytecode.is_empty() || u32::try_from(capacity).is_err() {
            return None;
        }
        let ram_chunks = layout.ram_ra();
        let pos = layout.pos_ra();
        let mut ram = [0; MAX_CHUNKS];
        if ram_chunks.len() > ram.len() || pos.iter().any(|chunk| chunk.bits() != 3) {
            return None;
        }
        for (encoded, &chunk) in ram.iter_mut().zip(ram_chunks) {
            *encoded = chunk_word(chunk);
        }
        let configuration = layout.configuration();
        let mut rows = Vec::with_capacity(capacity.div_ceil(BYTECODE_WORDS));
        bytecode
            .par_iter()
            .with_min_len(1024)
            .map(|row| {
                let variant = row.variant.map_or(0, |variant| variant.index() as u64 + 1);
                [
                    variant << 1 | u64::from(configuration.ap() && row.exit),
                    row.imm,
                    row.fall_through_pc,
                    row.pc_plus_imm,
                    row.pc,
                ]
            })
            .collect_into_vec(&mut rows);
        let mut words = rows.into_flattened();
        let lines = words.len();
        words.resize(lines + Variant::COUNT * LINE_WORDS, 0);
        let branch = append_form(&mut words, BRANCH_FORM);
        for variant in Variant::ALL {
            let line = variant.line_for(configuration);
            let (kind, forms) = match line.rails {
                Rails::None => (0, [&[][..]; 3]),
                Rails::Adder { left, right, sum } => (1, [left, right, sum]),
                Rails::And { left, right, out } => (2, [left, right, out]),
                Rails::Compare { keys, less_than } => {
                    let (left, right) = keys.keys();
                    (3, [left, right, less_than])
                }
            };
            if variant.key_kind().is_some() != (kind == 3) {
                return None;
            }
            let mut tags = kind | VALID;
            tags |= if variant.binds_store_value() {
                STORE
            } else {
                0
            };
            tags |= if line.branch.is_some() { BRANCH } else { 0 };
            let next_pc_source = full_word(line.next_pc_expected);
            if tags == VALID
                && line.rd_expected.is_empty()
                && line.control.is_empty()
                && next_pc_source == Some(Source::PC)
                && line.shift.is_none()
                && line.access.is_none()
            {
                tags |= DIRECT_PC;
            }
            let rd_source = full_word(line.rd_expected);
            if rd_source == Some(Source::RdWriteValue)
                || (tags & STORE != 0 && rd_source == Some(Source::RdPreValue))
            {
                tags |= IDENTITY_RD;
            }
            tags |= match next_pc_source {
                Some(Source::NextPC) => IDENTITY_NEXT_PC,
                // The offsets of these fields in the bytecode record are 2, 3, 4.
                Some(Source::FallThroughPC) => 1 << STATIC_NEXT_PC_SHIFT,
                Some(Source::PCPlusImm) => 2 << STATIC_NEXT_PC_SHIFT,
                Some(Source::PC) => 3 << STATIC_NEXT_PC_SHIFT,
                _ => 0,
            };
            let [left, right, out] = forms.map(|form| append_form(&mut words, form));
            let rd = append_form(&mut words, line.rd_expected);
            let next_pc = append_form(&mut words, line.next_pc_expected);
            let control = append_form(&mut words, line.control);
            let shift = match line.shift {
                Some(shift) => {
                    append_positions(&mut words, 64, |pos| shift_form(shift.kind, pos).ok())?
                }
                None => 0,
            };
            let access = match line.access.and_then(|access| access.kind) {
                Some(access) if access.is_store() => {
                    tags |= STORE_FORM;
                    append_positions(&mut words, 8, |pos| {
                        store_form_for(access, pos, configuration).ok()
                    })?
                }
                Some(access) => append_positions(&mut words, 8, |pos| {
                    load_form_for(access, pos, configuration).ok()
                })?,
                None => 0,
            };
            if let Some(control) = line.crossing_control {
                for pos in 0..8 {
                    tags |=
                        u64::from(control.evaluate(1 << pos) != 0) << (pos + CROSSING_MASK_SHIFT);
                }
            }
            if line.crossing_control.is_some()
                || kind == 3
                || shift != 0
                || access != 0
                || forms
                    .into_iter()
                    .chain([line.rd_expected, line.next_pc_expected, line.control])
                    .flatten()
                    .any(|term| matches!(term.source(), Source::Pos | Source::RamAddress))
            {
                tags |= NEEDS_POSITION;
            }
            let record = lines + variant.index() * LINE_WORDS;
            words
                .get_mut(record..record + LINE_WORDS)?
                .copy_from_slice(&[tags, left, right, out, rd, next_pc, control, shift, access]);
        }
        (words.len() <= capacity).then_some(Self {
            words,
            bytecode_rows: bytecode.len() as u64,
            lowest_address: layout.lowest_address(),
            branch,
            delayed: u32::from(configuration.zicclsm()),
            keys_differ: u32::try_from(layout.keys_differ()).ok()?,
            should_branch: u32::try_from(layout.should_branch()).ok()?,
            jalr_low_bit: u32::try_from(layout.jalr_low_bit()).ok()?,
            ram_chunks: ram_chunks.len() as u32,
            ram,
            pos: pos.map(chunk_word),
        })
    }

    // The DIRECT_PC path in resident.cu reads no committed bits. Expansion
    // repeats all its operands, including the fetch index, to the end.
    pub(super) fn zero_suffix(&self, suffix: ConstantSuffix) -> Option<usize> {
        // A fixed fetched row cannot certify the placed counts in its suffix.
        if self.delayed != 0 {
            return None;
        }
        let index = suffix.index as usize;
        if index >= self.bytecode_rows as usize {
            return None;
        }
        let row = index * BYTECODE_WORDS;
        let code = *self.words.get(row)?;
        let variant = usize::try_from(code >> 1).ok()?.checked_sub(1)?;
        let line = self.bytecode_rows as usize * BYTECODE_WORDS + variant * LINE_WORDS;
        (code & 1 == 0
            && self.words.get(line)? & DIRECT_PC != 0
            && suffix.words[TraceLayout::rd_pre_value()] == suffix.words[TraceLayout::inc_word()]
            && suffix.words[TraceLayout::next_pc()] == *self.words.get(row + 4)?)
        .then_some(suffix.start)
    }

    pub(super) fn words(&self) -> &[u64] {
        &self.words
    }

    pub(super) fn args(&self, buffers: Buffers, cycles: usize, patch_limit: usize) -> Args {
        Args {
            buffers,
            cycles: cycles as u64,
            bytecode_rows: self.bytecode_rows,
            lowest_address: self.lowest_address,
            branch: self.branch,
            control_mask: (1 << CONTROL_RESIDUAL_BITS) - 1,
            delayed: self.delayed,
            keys_differ: self.keys_differ,
            should_branch: self.should_branch,
            jalr_low_bit: self.jalr_low_bit,
            ram_chunks: self.ram_chunks,
            ram: self.ram,
            pos: self.pos,
            patch_limit: u32::try_from(patch_limit).unwrap_or(u32::MAX),
            variants: Variant::COUNT as u32,
            descriptor_words: self.words.len() as u32,
            crossing_bit: 1 << CrossingControl::BIT,
            crossings_bound: 0,
            crossings: [0; 2],
            history_fault: 0,
        }
    }
}

fn chunk_word(chunk: Chunk) -> u32 {
    u32::from(chunk.start()) | (u32::from(chunk.bits()) << 16)
}

fn full_word(form: &[Term]) -> Option<Source> {
    let [term] = form else { return None };
    (term.from() == 0 && term.to() == 0 && term.length() == 64 && !term.fill())
        .then_some(term.source())
}

fn append_form(words: &mut Vec<u64>, form: &[Term]) -> u64 {
    if form.is_empty() {
        return 0;
    }
    if let Some(source) = full_word(form) {
        return DIRECT_FORM | source as u64;
    }
    let start = words.len() as u64;
    words.extend(form.iter().map(|term| {
        term.source() as u64
            | (u64::from(term.from()) << 8)
            | (u64::from(term.to()) << 16)
            | (u64::from(term.length()) << 24)
            | (u64::from(term.fill()) << 32)
    }));
    start | ((form.len() as u64) << 32)
}

fn append_positions(
    words: &mut Vec<u64>,
    count: u8,
    form_at: impl Fn(u8) -> Option<ShortForm>,
) -> Option<u64> {
    let start = words.len();
    words.resize(start + usize::from(count), 0);
    for position in 0..count {
        let form = append_form(words, form_at(position)?.terms());
        *words.get_mut(start + usize::from(position))? = form;
    }
    Some(start as u64)
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(super) struct Buffers {
    pub rows: u64,
    pub trace: [u64; 8],
    pub index: u64,
    pub descriptor: u64,
    pub words: u64,
    pub flags: u64,
    pub status: u64,
    pub patches: u64,
}

impl Buffers {
    fn matches_trace(&self, index: &DeviceTable<u32>, words: &[DeviceTable<u64>]) -> bool {
        self.index == index.device().addr() as u64
            && self.trace.len() == words.len()
            && self
                .trace
                .iter()
                .zip(words)
                .all(|(&ptr, word)| ptr == word.device().addr() as u64)
    }
}

// Matches the launch argument in cuda/outer/resident.cu.
#[repr(C)]
pub(super) struct Args {
    buffers: Buffers,
    cycles: u64,
    bytecode_rows: u64,
    lowest_address: u64,
    branch: u64,
    control_mask: u64,
    delayed: u32,
    keys_differ: u32,
    should_branch: u32,
    jalr_low_bit: u32,
    ram_chunks: u32,
    ram: [u32; MAX_CHUNKS],
    pos: [u32; 2],
    patch_limit: u32,
    variants: u32,
    descriptor_words: u32,
    crossing_bit: u32,
    crossings_bound: u32,
    crossings: [u64; 2],
    history_fault: u64,
}

const _: () = assert!(size_of::<Args>() == 280);

impl Args {
    /// Binds validated [`CrossingMaps`] against the independent pre-scatter
    /// `expected_invocation` and returns all stream-ordered device leases.
    pub(super) fn bind_crossing_maps(
        &mut self,
        ctx: &ProofContext,
        maps: &CrossingMaps,
        trace: &ExpandedTrace,
        expected_invocation: u64,
    ) -> Result<Vec<DeviceTable<F128>>, OuterError> {
        let log_t = self.cycles.trailing_zeros() as usize;
        if self.delayed == 0
            || self.crossings_bound != 0
            || !self.cycles.is_power_of_two()
            || !self.buffers.matches_trace(trace.index(), trace.words())
            || !maps.matches_trace(ctx, trace, log_t, expected_invocation)
            || maps.fault_address.is_null()
        {
            return Err(OuterError::Relation);
        }
        self.crossings_bound = 1;
        self.crossings = [maps.addresses[0] as u64, maps.addresses[1] as u64];
        self.history_fault = maps.fault_address as u64;
        let mut leases = Vec::with_capacity(4 + trace.words().len());
        leases.extend(maps.maps.iter().flatten().cloned());
        leases.push(maps.fault.clone());
        leases.push(trace.index().ordered_fields());
        leases.extend(trace.words().iter().map(DeviceTable::ordered_fields));
        Ok(leases)
    }

    #[cfg(all(test, feature = "cuda"))]
    fn bind_maps(
        &mut self,
        ctx: &ProofContext,
        records: [Option<(usize, usize)>; 2],
        maps: [Option<&DeviceTable<u64>>; 2],
        fault: &DeviceTable<u32>,
    ) -> Result<Vec<DeviceTable<F128>>, OuterError> {
        if self.delayed == 0
            || self.crossings_bound != 0
            || !self.cycles.is_power_of_two()
            || fault.is_empty()
            || !fault.is_read_only()
            || !ctx.same_context(&fault.ctx)
        {
            return Err(OuterError::Relation);
        }
        let words = self.cycles.div_ceil(64) as usize;
        let mut remaining = self.cycles as usize;
        for (record, map) in records.into_iter().zip(maps) {
            match (record, map) {
                (None, None) => {}
                (Some((log, live)), Some(map))
                    if log <= self.cycles.ilog2() as usize
                        && (1..=1usize << log).contains(&live)
                        && live <= remaining
                        && map.len() == words
                        && map.is_read_only()
                        && !map.lease.same_claim(&fault.lease)
                        && ctx.same_context(&map.ctx) =>
                {
                    remaining -= live;
                }
                _ => return Err(OuterError::Relation),
            }
        }
        if let [Some(load), Some(store)] = maps {
            if load.lease.same_claim(&store.lease) {
                return Err(OuterError::Relation);
            }
        }
        self.crossings = maps.map(|map| map.map_or(0, |table| table.device().addr() as u64));
        self.history_fault = fault.device().addr() as u64;
        self.crossings_bound = 1;
        Ok(maps
            .into_iter()
            .flatten()
            .map(DeviceTable::ordered_fields)
            .chain([fault.ordered_fields()])
            .collect())
    }
}

// The low word counts patches. A nonzero high word reports malformed rows.
pub(super) fn count(receipt: &[F128]) -> Option<usize> {
    let [status] = receipt else { return None };
    u32::try_from(status.to_raw())
        .ok()
        .map(|count| count as usize)
}

/// The caller keeps the inputs and outputs alive through launch completion,
/// reserves three u64 words per cycle, one status field and 193 fields per patch.
#[expect(unsafe_code, reason = "the CUDA C ABI launch over leased tables")]
pub(super) unsafe fn launch(args: &Args, stream: *mut c_void) -> i32 {
    #[cfg(feature = "cuda")]
    {
        extern "C" {
            fn bjg_outer_resident(args: *const Args, stream: *mut c_void) -> i32;
        }
        crate::device::resident_launch_called("bjg_outer_resident");
        // SAFETY: forwarded from the caller.
        unsafe { bjg_outer_resident(args, stream) }
    }
    #[cfg(not(feature = "cuda"))]
    {
        let _ = (args, stream);
        crate::device::resident_unlinked()
    }
}

#[cfg(all(test, feature = "cuda"))]
mod crossings {
    #![expect(
        clippy::unwrap_used,
        reason = "fixture construction and oracle comparisons"
    )]

    use super::{Buffers, Descriptor};
    use binary_jolt_arith::column::CONTROL_RESIDUAL;
    use binary_jolt_arith::decode::CrossingControl;
    use binary_jolt_arith::straddle::Family;
    use binary_jolt_arith::{
        Addon, BaseWords, BitsRow, BytecodeRow, Configuration, LaneWitness, Layout, Variant,
    };
    use binary_jolt_kernels::outer::lane_rows::LaneSplit;

    const T: usize = 128;

    struct Fixture {
        layout: Layout,
        code: Vec<BytecodeRow>,
        rows: [BitsRow; T],
        rs2: [u64; T],
        masks: [[u64; T / 64]; 2],
    }

    impl Fixture {
        fn new() -> Self {
            let cfg = Configuration::RV64I.with(Addon::Zicclsm);
            let layout = Layout::new_with_configuration(7, cfg.min_log_ram(), 0, cfg).unwrap();
            let mut code = vec![
                BytecodeRow {
                    variant: Some(Variant::SUCCESS),
                    ..BytecodeRow::default()
                };
                T
            ];
            let mut rows = [[0; 4]; T];
            let mut rs2 = [0; T];
            let mut masks = [[0_u64; T / 64]; 2];
            for ((family, mask), first) in Family::ALL.into_iter().zip(&mut masks).zip([20, 60]) {
                for (i, pair) in family.pairs().iter().enumerate() {
                    let c = first + i;
                    code[c].variant = Variant::ALL
                        .into_iter()
                        .find(|v| v.line_for(cfg).access.and_then(|a| a.kind) == Some(pair.kind));
                    assert!(code[c].variant.is_some());
                    code[c].imm = 1;
                    rs2[c] = u64::from(pair.offset - 1);
                    layout.pos_ra()[0]
                        .write_digit(&mut rows[c], pair.offset)
                        .unwrap();
                    mask[c / 64] |= 1 << (c % 64);
                }
            }
            Self {
                layout,
                code,
                rows,
                rs2,
                masks,
            }
        }

        fn split(&self, masks: [[u64; T / 64]; 2]) -> LaneSplit {
            LaneSplit::collect(T, |c| {
                let base = BaseWords {
                    rs2_value: self.rs2[c],
                    ..BaseWords::default()
                };
                let mut lane =
                    LaneWitness::compute(&self.layout, &self.code[c], &base, &self.rows[c]);
                for mask in masks {
                    let placed = (mask[c / 64] >> (c % 64)) & 1;
                    lane.0[0] ^= placed << (CONTROL_RESIDUAL + CrossingControl::BIT);
                }
                Ok::<_, ()>(lane.lane_values())
            })
            .unwrap()
        }
    }

    // keep: (d) both count maps affect the full lane polynomial before regularity and patch selection.
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    #[expect(
        unsafe_code,
        reason = "the fixture leases all inputs through the checked receipt"
    )]
    fn resident_crossing_outer_matches_cpu_polynomials() {
        use super::{count, launch};
        use crate::device::schedule::outer::{
            bank_fields, FoldedOuter, OuterTables, RowPatches, RowTables, ROW_PATCH_FIELDS,
            SCRATCH_FIELDS,
        };
        use crate::device::schedule::TailMode;
        use crate::device::{Device, DeviceTable, Shape, OUTER};
        use binary_jolt_arith::LANE_ROW_VARIABLES;
        use binary_jolt_kernels::round::RoundEngine;
        use binary_jolt_transcript::schedule::EndState;
        use binary_jolt_transcript::LaneKeccak;
        use jolt_field::F128;
        use jolt_sumcheck::ProveRounds;
        use jolt_transcript::{protocol_tag, ProverState};

        let f = Fixture::new();
        let d = Descriptor::new(&f.layout, &f.code).unwrap();
        let mut shape = Shape::new(T.ilog2(), 1, Vec::new());
        shape.outer(2).unwrap();
        let ids = [T * 2, T / 4, T / 2, T / 2, d.words().len().div_ceil(2), 1]
            .map(|n| (shape.table::<F128>(n, OUTER..=OUTER).unwrap(), n));
        let map_ids = [(); 2].map(|()| shape.table::<u64>(T / 64, OUTER..=OUTER).unwrap());
        let fault_id = shape.table::<u32>(4, OUTER..=OUTER).unwrap();
        let layout = shape.outer_layout().unwrap();
        let ctx = Device::new(0, &shape).unwrap().begin().unwrap();
        let inputs = ids.map(|(id, n)| ctx.reserve(id, n).unwrap());
        let [rows, index, zero, rs2, code, status] = &inputs;
        let [tau_id, eq_id, scratch_id, word_id, flag_id, patch_id, row_id] = layout.inputs;
        let words = ctx.reserve(word_id, 3 * T / 2).unwrap();
        let flags = ctx.reserve(flag_id, T / 16).unwrap();
        let patches = ctx.reserve(patch_id, 2 * ROW_PATCH_FIELDS).unwrap();
        ctx.stage_table(rows, &f.rows).unwrap();
        ctx.stage_table(index, &(0..T as u32).collect::<Vec<_>>())
            .unwrap();
        ctx.stage_table(zero, &[0_u64; T]).unwrap();
        ctx.stage_table(rs2, &f.rs2).unwrap();
        ctx.stage_table(code, d.words()).unwrap();
        let addr = |t: &DeviceTable<F128>| t.device().addr() as u64;
        let mut trace = [addr(zero); 8];
        trace[1] = addr(rs2);
        let buffers = Buffers {
            rows: addr(rows),
            trace,
            index: addr(index),
            descriptor: addr(code),
            words: addr(&words),
            flags: addr(&flags),
            status: addr(status),
            patches: addr(&patches),
        };
        let submit = |masks: Option<[[u64; T / 64]; 2]>, failed: u32, capacity| {
            let maps: [Option<DeviceTable<u64>>; 2] = std::array::from_fn(|i| {
                masks.as_ref().map(|m| {
                    DeviceTable::from_host(&ctx, map_ids[i], &m[i])
                        .unwrap()
                        .into_read_only()
                })
            });
            let fault = DeviceTable::from_host(&ctx, fault_id, &[failed, 0, 0, 0])
                .unwrap()
                .into_read_only();
            if let [Some(m0), Some(m1)] = &maps {
                let (mut check, words) = (buffers, [0; 8].map(|_| m0.clone()));
                check.index = fault.device().addr() as u64;
                check.trace = [m0.device().addr() as u64; 8];
                assert!(check.matches_trace(&fault, &words));
                check.trace[0] = m1.device().addr() as u64;
                assert!(!check.matches_trace(&fault, &words));
            }
            let mut args = d.args(buffers, T, capacity);
            let records = masks.map_or([None; 2], |_| [Some((5, 26)), Some((4, 11))]);
            let leases = args
                .bind_maps(&ctx, records, maps.each_ref().map(Option::as_ref), &fault)
                .unwrap();
            let tables = inputs
                .iter()
                .chain([&words, &flags, &patches])
                .chain(&leases);
            // SAFETY: every buffer covers T cycles and the launch includes the masks and fault.
            ctx.launch("bj_outer_resident", tables, |stream| unsafe {
                launch(&args, stream)
            })
            .unwrap();
            count(&status.to_host().unwrap())
        };
        // With no crossing records a failed Keccak replay still poisons the receipt.
        let no_crossings = Descriptor::new(&f.layout, &[f.code[0]; T]).unwrap();
        ctx.stage_table(code, no_crossings.words()).unwrap();
        for capacity in [0, 2] {
            assert_eq!(submit(None, 1, capacity), None);
            assert_eq!(submit(None, 0, capacity), Some(0));
        }
        ctx.stage_table(code, d.words()).unwrap();
        assert_eq!(submit(Some(f.masks), 1, 2), None);
        let mut overlap = f.masks;
        overlap[1][0] |= 1 << 31;
        assert_eq!(submit(Some(overlap), 0, 2), None);
        let mut wrong = f.masks;
        wrong[1][0] ^= 1 << 63;
        wrong[0][1] ^= 1 << 63;
        assert_eq!(submit(Some(wrong), 0, 2), Some(2));
        let expected: Vec<_> = f
            .split(wrong)
            .irregular
            .into_iter()
            .flat_map(|(cycle, lane)| {
                std::iter::once(F128::from_raw(cycle as u128)).chain(lane.into_iter().flatten())
            })
            .collect();
        assert_eq!(patches.to_host().unwrap(), expected);
        // Malformed descriptors and out-of-range bytecode indices poison the receipt.
        let mut malformed = d.words().to_vec();
        malformed[0] = u64::MAX;
        ctx.stage_table(code, &malformed).unwrap();
        assert_eq!(submit(Some(f.masks), 0, 2), None);
        ctx.stage_table(code, d.words()).unwrap();
        let mut bad_index: Vec<u32> = (0..T as u32).collect();
        bad_index[32] = T as u32;
        ctx.stage_table(index, &bad_index).unwrap();
        assert_eq!(submit(Some(f.masks), 0, 2), None);
        ctx.stage_table(index, &(0..T as u32).collect::<Vec<_>>())
            .unwrap();
        assert_eq!(submit(Some(f.masks), 0, 2), Some(0));
        // SAFETY: the device receipt certified all T regular lanes and no patches.
        let patches = unsafe { RowPatches::on_device(flags, patches, T, 0) }.unwrap();
        let tau: Vec<_> = (0..layout.log_t + LANE_ROW_VARIABLES)
            .map(|i| F128::from_raw(321 + 37 * i as u128))
            .collect();
        let (eq, windows) = layout.plan.cycle_equality(&tau).unwrap();
        let (row_eq, window) = layout.plan.row_equality(&tau).unwrap();
        let [a, b] = bank_fields(layout.log_t).unwrap();
        let [a0, a1, a2, b0, b1, b2] = std::array::from_fn(|i| {
            ctx.reserve(layout.banks[i], if i < 3 { a } else { b })
                .unwrap()
        });
        let tables = OuterTables {
            a: [&a0, &a1, &a2],
            b: [&b0, &b1, &b2],
            tau: &DeviceTable::from_host(&ctx, tau_id, &tau).unwrap(),
            eq: &DeviceTable::from_host(&ctx, eq_id, &eq).unwrap(),
            scratch: &ctx.reserve(scratch_id, SCRATCH_FIELDS).unwrap(),
        };
        let row_tables = RowTables {
            words: &words,
            patches: &patches,
            eq: &DeviceTable::from_host(&ctx, row_id, &row_eq).unwrap(),
            window,
        };
        let producer = FoldedOuter::with_rows(&layout.plan, tables, windows, row_tables).unwrap();
        let tag = protocol_tag(b"crossing outer");
        let tape = ProverState::<LaneKeccak>::new_with_seed(&tag.into(), &7u64, [0; 32]);
        let start = EndState::capture(&tape).unwrap();
        let run = layout
            .lowered
            .prepare(&ctx)
            .unwrap()
            .run(&start, &layout.values().unwrap(), &producer, TailMode::Auto)
            .unwrap();
        let split = f.split(f.masks);
        let mut cpu =
            RoundEngine::from_words(split.words, split.flags, split.irregular, &tau).unwrap();
        let draws = &run.records.squeezed;
        let mut claim = F128::default();
        assert_eq!(run.records.rounds.len(), cpu.num_rounds());
        for (r, message) in run.records.rounds.iter().enumerate() {
            let poly = cpu
                .prove_round((r != 0).then_some(draws[r]), r, claim)
                .unwrap();
            let coeff =
                |i: usize| poly.coefficients().get(i).copied().unwrap_or_default() * draws[0];
            assert_eq!(message.compressed, [coeff(0), coeff(2), coeff(3)]);
            assert_eq!(message.omitted, coeff(1));
            claim = poly.evaluate(draws[r + 1]);
        }
        cpu.finish_rounds(*draws.last().unwrap()).unwrap();
        assert_eq!(run.records.computed, cpu.final_values().unwrap());
    }
}
