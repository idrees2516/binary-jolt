//! Early Keccak members hosted by the common bytecode batch.
//! A capture fixes the capacity. Each proof binds its live count in the receipt.

use std::mem::offset_of;

use super::records::{Invocation, Progress};
use binary_jolt_prover::stages::link::keccak::framework::ShardPlan;
use binary_jolt_verifier::stages::link::keccak_port::link::{
    LinkColumn, LinkGeometry, LinkOutput, LINK_MEMBER_COUNT,
};
use binary_jolt_verifier::stages::link::keccak_port::KeccakPortShape;
use jolt_field::{Field, F128};

#[cfg(all(test, feature = "test-utils"))]
mod tests;
#[cfg(all(test, feature = "test-utils"))]
pub(crate) use tests::Fixture;

#[derive(Debug, thiserror::Error, PartialEq, Eq)]
pub enum Error {
    #[error("unsupported Keccak record or pointer shape")]
    Shape,
    #[error("Keccak members are out of order or outside the hosted round range")]
    Schedule,
    #[error("missing, misaligned, overlapping or truncated early-link storage")]
    Storage,
    #[error("early-link CUDA launch failed with status {0}")]
    Launch(i32),
}

/// Little-endian polynomial-basis limbs.
pub type Element = [u64; 2];

#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct Input {
    pub cycle: [Element; 30],
    pub record: [Element; 24],
    pub bit: [Element; 6],
    pub ports: [Element; 3],
    pub lane: Element,
    pub weights: [Element; 2],
    pub count: Element,
    pub link: Element,
    pub live: u32,
    pub reserved: u32,
}

/// One address is retained for the late link. GroupFlags emits the wire prefix.
/// The tensor targets subtract the affine constants from those same values.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Endpoint {
    pub address: Element,
    pub draws: [Element; 15],
    pub inputs: [Element; LINK_MEMBER_COUNT],
    pub point: [Element; 24],
    pub wire: [Element; 22],
    pub linear: [Element; 22],
    pub weights: [[Element; 3]; 192],
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Plan {
    lowest: u64,
    corner: u32,
    records: u32,
    capacity: u32,
    offset: u32,
    columns: u32,
    digits: u32,
    max_degree: u32,
    draw_count: u32,
    masks: [u32; 2],
    shift: [u8; 6],
    radix: [u8; 6],
    direct: [u8; 6],
    mirror: [u8; 6],
    alpha: [u8; 6],
    beta: [u8; 6],
    flags: [u8; 2],
    degrees: [u8; LINK_MEMBER_COUNT],
    certified: u8,
    first_padding: u8,
    padding: [u8; 192],
    ends: [u8; LINK_MEMBER_COUNT],
    inputs: [[[u8; 2]; 2]; LINK_MEMBER_COUNT],
    // A 24-bit square-free product and a coefficient selector per term.
    // Six certified chunks and at most seven blocks need at most 35 terms.
    terms: [u32; 40],
}

pub(super) fn bank_sizes(rows: usize, outputs: usize) -> Option<[usize; 2]> {
    let bytes = outputs
        .checked_mul(size_of::<Element>())
        .filter(|&n| n != 0)?;
    let [first, second] = [2, 4].map(|n| rows.div_ceil(n).checked_mul(bytes));
    Some([first?, second?])
}

impl Plan {
    pub fn new(
        shape: &KeccakPortShape,
        geometry: &LinkGeometry,
        capacity: usize,
        offset: u32,
    ) -> Result<Self, Error> {
        let layout = shape.cycle_layout();
        let family = &geometry.port().family;
        ShardPlan::check_shape(shape, geometry).map_err(|_| Error::Shape)?;
        let mut masks = [0; 2];
        for (flavour, port, _) in family.lowering.active() {
            if flavour >= 2 || port >= 3 {
                return Err(Error::Shape);
            }
            masks[flavour] |= 1 << port;
        }
        let wire = shape.link_outputs();
        if shape.record_bits() > 24
            || capacity as u64 > shape.capacity()
            || !layout.is_affine()
            || layout.bits() > 30
            || !(1..=6).contains(&layout.chunks().len())
            || wire.len() > 22
        {
            return Err(Error::Shape);
        }
        // Parse ordinal tags once, so the device never reconstructs transcript order.
        let draw_count = shape.link_draws().map_err(|_| Error::Shape)?;
        if draw_count > 15 {
            return Err(Error::Shape);
        }
        // Coefficients 0, 1 and 2 select the lane, unit and mirror constant.
        let draw = shape
            .parse_link_draws(
                (3..3 + draw_count)
                    .map(|i| F128::from_raw(i as u128))
                    .collect(),
            )
            .map_err(|_| Error::Shape)?;
        let members = shape
            .link_template(&draw, F128::default(), F128::from_raw(2))
            .map_err(|_| Error::Shape)?;
        if members.len() != LINK_MEMBER_COUNT {
            return Err(Error::Schedule);
        }
        let selector = |x: F128| {
            u8::try_from(x.to_raw())
                .ok()
                .filter(|&i| usize::from(i) < draw_count + 3)
                .ok_or(Error::Shape)
        };
        let mut plan = Self {
            lowest: family.ram.lowest_address(),
            corner: shape.partition().index() as u32,
            records: shape.record_bits() as u32,
            capacity: capacity as u32,
            offset,
            columns: wire.len() as u32,
            digits: layout.chunks().len() as u32,
            max_degree: 0,
            draw_count: draw_count as u32,
            masks,
            shift: [0; 6],
            radix: [0; 6],
            direct: [0; 6],
            mirror: [0; 6],
            alpha: [0; 6],
            beta: [0; 6],
            flags: [0; 2],
            ends: [0; LINK_MEMBER_COUNT],
            inputs: [[[0; 2]; 2]; LINK_MEMBER_COUNT],
            terms: [0; 40],
            degrees: [0; LINK_MEMBER_COUNT],
            certified: 0,
            first_padding: wire.len() as u8,
            padding: [0; 192],
        };
        let mut count = 0;
        for (i, member) in members.iter().enumerate() {
            // A singleton has only an endpoint. Otherwise all members span the same rounds.
            let rounds = member.check().degrees();
            let degree = rounds.first().copied().unwrap_or_default();
            if rounds.len() != shape.record_bits()
                || degree > 8
                || rounds.iter().any(|&x| x == 0 || x != degree)
            {
                return Err(Error::Schedule);
            }
            plan.degrees[i] = degree as u8;
            plan.max_degree = plan.max_degree.max(degree as u32);
            for term in member.check().terms() {
                let mut mask = u32::from(selector(term.coefficient)?) << 24;
                for &factor in &term.factors {
                    let bit = match member.columns()[factor] {
                        LinkColumn::Equality => 23,
                        LinkColumn::Output(x) => {
                            wire.iter().position(|v| *v == x).ok_or(Error::Shape)?
                        }
                    };
                    if mask & (1 << bit) != 0 {
                        return Err(Error::Shape);
                    }
                    mask |= 1 << bit;
                }
                *plan.terms.get_mut(count).ok_or(Error::Shape)? = mask;
                count += 1;
            }
            plan.ends[i] = count as u8;
        }
        // Indices into tables()'s weight, count, link and address sources.
        let inputs = draw.input_terms([1, 2], 3, 4, 5);
        for (dest, terms) in plan.inputs.iter_mut().zip(inputs) {
            for (slot, (coefficient, source)) in dest.iter_mut().zip(terms.into_iter().flatten()) {
                *slot = [source, selector(coefficient)?];
            }
        }
        let draw_index = |x| selector(x)?.checked_sub(3).ok_or(Error::Shape);
        for (i, chunk) in layout.chunks().iter().enumerate() {
            if !(1..=5).contains(&chunk.bits.len()) {
                return Err(Error::Shape);
            }
            plan.shift[i] = chunk.bits.start as u8;
            plan.radix[i] = layout.radix(chunk) as u8;
            plan.beta[i] = draw_index(draw.certificate[i].padding)?;
        }
        let segments = shape.cycle_segments();
        for (i, output) in wire.into_iter().enumerate() {
            let column = i as u8;
            match output {
                LinkOutput::Flag(f) => plan.flags[f] = column,
                LinkOutput::Cycle(d) => plan.direct[d] = column,
                LinkOutput::Mirror(d) => {
                    plan.certified |= 1 << d;
                    plan.mirror[d] = column;
                    plan.alpha[d] = draw_index(draw.certificate[d].mirror.ok_or(Error::Shape)?)?;
                }
                LinkOutput::Padding(b) => {
                    plan.first_padding = plan.first_padding.min(column);
                    plan.padding[segments.blocks[b].columns.clone()].fill(column);
                }
            }
        }
        Ok(plan)
    }

    pub fn bind(
        self,
        headers: u64,
        input: u64,
        result: u64,
        banks: [u64; 2],
        workspace: u64,
    ) -> Part {
        Part {
            plan: self,
            headers,
            input,
            result,
            banks,
            workspace,
            receipt: 0,
        }
    }

    pub fn outputs(&self) -> usize {
        self.columns as usize
    }

    pub fn degrees(&self) -> [usize; LINK_MEMBER_COUNT] {
        self.degrees.map(usize::from)
    }

    /// Alternating banks are sized to the captured capacity, including a partial pair.
    pub fn bank_bytes(&self) -> Result<[usize; 2], Error> {
        bank_sizes(self.capacity as usize, self.outputs()).ok_or(Error::Storage)
    }
}

/// The shared bit and cycle points come from the enclosing proof driver.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
pub struct Context {
    pub driver: u64,
    pub r_bit: u64,
    pub r_3: u64,
    pub receipt: u64,
    pub invocation: u64,
}

pub const WORKSPACE_BYTES: usize = 368 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
pub struct Part {
    pub plan: Plan,
    pub headers: u64,
    pub input: u64,
    pub result: u64,
    pub banks: [u64; 2],
    pub workspace: u64,
    receipt: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
pub struct Batch {
    parts: [Part; 2],
    count: u32,
    rounds: u32,
    status: u64,
    context: Context,
    inverse: [Element; 16],
}

const _: () = {
    assert!(size_of::<Plan>() == 472);
    assert!(offset_of!(Plan, terms) == 312);
    assert!(size_of::<Input>() == 68 * 16 + 8);
    assert!(size_of::<Endpoint>() == 665 * 16);
    assert!(size_of::<Part>() == 528);
    assert!(offset_of!(Part, headers) == 472);
    assert!(size_of::<Batch>() == 1368);
    assert!(offset_of!(Batch, count) == 1056);
    assert!(offset_of!(Batch, context) == 1072);
    assert!(offset_of!(Context, invocation) == 32);
    assert!(offset_of!(Batch, inverse) == 1112);
};

impl Batch {
    /// The caller reserves the descriptor sizes, 16 bytes per header, both
    /// bank lengths and WORKSPACE_BYTES per declared partition.
    pub fn new(parts: &[Part], rounds: u32, status: u64, context: Context) -> Result<Self, Error> {
        let [first, others @ ..] = parts else {
            return Err(Error::Schedule);
        };
        let cycle_bits = |p: &Plan| {
            let last = p.digits as usize - 1;
            u32::from(p.shift[last]) + p.radix[last].ilog2()
        };
        if parts.len() > 2
            || others
                .first()
                .is_some_and(|p| p.plan.corner <= first.plan.corner)
            || parts.iter().any(|p| {
                p.plan.offset.checked_add(p.plan.records) != Some(rounds)
                    || cycle_bits(&p.plan) != cycle_bits(&first.plan)
            })
        {
            return Err(Error::Schedule);
        }
        let mut ranges = Vec::new();
        let mut add = |start: u64, size: usize, align: u64| {
            if size == 0 {
                return Ok(());
            }
            if start == 0 || !start.is_multiple_of(align) {
                return Err(Error::Storage);
            }
            ranges.push(start..start.checked_add(size as u64).ok_or(Error::Storage)?);
            Ok(())
        };
        add(status, 4, 4)?;
        add(context.driver, 40, 8)?;
        add(context.r_bit, 6 * 16, 8)?;
        add(context.r_3, cycle_bits(&first.plan) as usize * 16, 8)?;
        if context.receipt != 0 {
            add(context.receipt, size_of::<Progress>(), 8)?;
            add(context.invocation, size_of::<Invocation>(), 8)?;
            if parts.iter().any(|p| p.headers != first.headers) {
                return Err(Error::Storage);
            }
            let rows: usize = parts.iter().map(|p| p.plan.capacity as usize).sum();
            add(first.headers, rows * 16, 4)?;
        } else if !cfg!(test) || context.invocation != 0 {
            return Err(Error::Storage);
        }
        for p in parts {
            if context.receipt == 0 {
                add(p.headers, p.plan.capacity as usize * 16, 4)?;
            }
            add(p.input, size_of::<Input>(), 8)?;
            add(p.result, size_of::<Endpoint>(), 8)?;
            add(p.workspace, WORKSPACE_BYTES, 8)?;
            for (bank, n) in p.banks.into_iter().zip(p.plan.bank_bytes()?) {
                add(bank, n, 8)?;
            }
        }
        ranges.sort_unstable_by_key(|r| r.start);
        if ranges.windows(2).any(|pair| pair[0].end > pair[1].start) {
            return Err(Error::Storage);
        }
        let mut inverse = [[0; 2]; 16];
        for (j, v) in inverse.iter_mut().enumerate().skip(1) {
            let x = F128::from_raw(j as u128)
                .inverse()
                .ok_or(Error::Shape)?
                .to_raw();
            *v = [x as u64, (x >> 64) as u64];
        }
        Ok(Self {
            parts: [*first, *others.first().unwrap_or(first)].map(|mut p| {
                p.receipt = context.receipt;
                p
            }),
            count: parts.len() as u32,
            rounds,
            status,
            context,
            inverse,
        })
    }

    /// # Safety
    /// All host regions and callbacks are valid until this synchronous fixture returns.
    #[cfg(all(test, feature = "test-utils"))]
    pub(crate) unsafe fn host(&self) {
        // SAFETY: the test caller owns the complete binding and its callback script.
        unsafe { bjk_early_host(self) };
    }

    /// Enqueues all four nodes. Z can instead embed round_samples and publish
    /// in its own cooperative grid.
    ///
    /// # Safety
    /// All addresses must name initialized device allocations of the specified
    /// sizes on the stream's device. Install a compatible early::Driver and
    /// keep its callbacks, buffers and exclusive proof lease live through drain.
    #[cfg(feature = "cuda")]
    pub(in crate::keccak_gkr) unsafe fn enqueue(&self, stream: u64) -> Result<(), Error> {
        // SAFETY: the caller owns the live stream and regions. The launch copies
        // the checked descriptor by value.
        let code = unsafe { bjk_early_cuda(stream, self) };
        if code == 0 {
            Ok(())
        } else {
            Err(Error::Launch(code))
        }
    }
}

#[cfg(feature = "cuda")]
// SAFETY: early.cuh takes a pointer to this exact repr(C) descriptor for the duration of the launch.
unsafe extern "C" {
    fn bjk_early_cuda(stream: u64, batch: *const Batch) -> i32;
}

#[cfg(all(test, feature = "test-utils"))]
// SAFETY: the synchronous host implementation borrows this exact repr(C) batch.
unsafe extern "C" {
    fn bjk_early_host(batch: *const Batch);
}
