//! The prover of a zero-knowledge row's records host, after the stall host.

use super::lookup::grind;
use super::stall::{prove_rounds, term};
use crate::bitz::front::shape;
use crate::error::BinaryJoltProverError;
use binary_jolt_arith::family::capacity::{RecordType, Reservation};
use binary_jolt_arith::keccak::KeccakPartition;
use binary_jolt_arith::straddle::{straddles, Pair};
use binary_jolt_arith::{BitsRow, Bytecode, Layout, MemoryCall};
use binary_jolt_transcript::event::Sends;
use binary_jolt_transcript::schedule::Output as Wire;
use binary_jolt_verifier::commitment::BitsCommitmentScheme;
use binary_jolt_verifier::stages::memory::records::{
    classes as reserved, draw, exit_event, flags, keccak_ranks, loss, rounds, STAGE,
};
use binary_jolt_verifier::statement::CheckedInputs;
use binary_jolt_verifier::transcript::PreparedTranscript;
use jolt_field::{One, Zero, F128};

/// The reserved Keccak, crossing and Xbigint classes in increasing ID order, the cycles of their
/// records class by class over each capacity (0 past the live prefix), each Keccak record's
/// flags, bit `f` for flavour `f` of its partition (none past the live prefix), and the
/// Classes range: the columns `a` (each class's live prefix) and `b_1, …, b_t` (the borrows of comparing each
/// pointer with the next), each of `A_t` bits.
#[derive(Default)]
pub struct CrossingRecords {
    pub classes: Vec<Reservation>,
    pub cycles: Vec<u64>,
    pub flags: Vec<u8>,
    pub block: Vec<bool>,
}

fn block(cycles: &[u64], live: &[(usize, usize)], allowance: usize, t: usize) -> Vec<bool> {
    let mut block = vec![false; (1 + t) * allowance];
    for &(start, count) in live {
        let active = block.iter_mut().skip(start).take(count);
        active.for_each(|active| *active = true);
    }
    for (i, &x) in cycles.iter().enumerate() {
        let y = cycles.get(i + 1).copied().unwrap_or(0);
        let mut borrow = false;
        for h in 0..t {
            let (x, y) = (x >> h & 1 == 1, y >> h & 1 == 1);
            borrow = (!x && y) || (x == y && borrow);
            if let Some(bit) = block.get_mut((1 + h) * allowance + i) {
                *bit = borrow;
            }
        }
    }
    block
}

/// The reserved Keccak, crossing and Xbigint classes of `checked`'s zero-knowledge row, with
/// the cycles of the trace `rows` whose access crosses a word or that call the flavour.
pub fn classes<S: BitsCommitmentScheme>(
    checked: &CheckedInputs<'_, S>,
    (layout, bytecode): (&Layout, &Bytecode),
    rows: &[BitsRow],
) -> Result<CrossingRecords, BinaryJoltProverError> {
    let classes = reserved(checked)?;
    if classes.is_empty() {
        return Ok(CrossingRecords::default());
    }
    let mut cycles = vec![Vec::new(); classes.len()];
    for (cycle, row) in (0_u64..).zip(rows) {
        let code = usize::try_from(layout.bytecode_index(row)).ok();
        let code = code.and_then(|index| bytecode.rows().get(index));
        let mut flag = 0;
        let ty = if let Some(MemoryCall::Bigint(flavour)) = code.and_then(|code| code.call) {
            RecordType::Bigint(flavour)
        } else if let Some(MemoryCall::Keccak(call)) = code.and_then(|code| code.call) {
            let partition = KeccakPartition::ALL.into_iter().find_map(|partition| {
                let index = partition
                    .flavours()
                    .iter()
                    .position(|&flavour| flavour == call)?;
                Some((partition, index))
            });
            let (partition, index) = partition.ok_or_else(shape)?;
            flag = 1 << index;
            RecordType::Keccak(partition)
        } else {
            let access =
                code.and_then(|code| code.variant?.line_for(layout.configuration()).access);
            let Some(kind) = access.and_then(|access| access.kind) else {
                continue;
            };
            let offset = layout.pos(row) & 7;
            if !straddles(kind, offset) {
                continue;
            }
            RecordType::straddle(Pair { kind, offset }).ok_or_else(shape)?
        };
        let class = classes.iter().position(|class| class.ty() == ty);
        let class = class.and_then(|class| cycles.get_mut(class));
        class.ok_or_else(shape)?.push((cycle, flag));
    }
    // Each class fills its capacity past the live prefix with neutral records
    // at cycle 0.
    let (mut live, mut start) = (Vec::with_capacity(classes.len()), 0);
    for (class, cycles) in classes.iter().zip(&mut cycles) {
        let capacity = class.capacity() as usize;
        if cycles.len() > capacity {
            return Err(shape());
        }
        live.push((start, cycles.len()));
        cycles.resize(capacity, (0, 0));
        start += capacity;
    }
    let (cycles, flags): (Vec<u64>, Vec<u8>) = cycles.concat().into_iter().unzip();
    let t = checked.log_T();
    let allowance = 1 << rounds(t).ok_or_else(shape)?;
    if cycles.len() > allowance {
        let records = cycles.len();
        return Err(BinaryJoltProverError::CrossingAllowance { records, allowance });
    }
    let block = block(&cycles, &live, allowance, t);
    Ok(CrossingRecords {
        classes,
        cycles,
        flags,
        block,
    })
}

/// Sends the host when the row reserves a crossing class: the initial grind,
/// `log₂ A_t` rounds of `eq(τ,·) Σ_k c_k E_k`, low variable first, then the
/// exit.
pub(super) fn prove(
    records: &CrossingRecords,
    t: usize,
    (transcript, wire): (&mut impl PreparedTranscript, &mut Wire),
    sends: &mut impl Sends<F128>,
) -> Result<(), BinaryJoltProverError> {
    if records.classes.is_empty() {
        return Ok(());
    }
    let (variables, f) = (rounds(t).ok_or_else(shape)?, flags(&records.classes));
    grind(STAGE, (loss(variables), 0), (transcript, wire))?;
    let (tau, c) = draw(transcript, variables, (t, f))?;
    let bit = |on: bool| if on { F128::one() } else { F128::zero() };
    let column = |at: usize| {
        let on = |i: usize| records.block.get(at + i) == Some(&true);
        (0..1 << variables).map(|i| bit(on(i))).collect::<Vec<_>>()
    };
    let pointer = |h: usize, shift: usize| {
        let on = |i: usize| {
            records
                .cycles
                .get(i + shift)
                .is_some_and(|cycle| cycle >> h & 1 == 1)
        };
        (0..1 << variables).map(|i| bit(on(i))).collect::<Vec<_>>()
    };
    let mut next: Vec<F128> = column(0)
        .into_iter()
        .skip(1)
        .chain([F128::zero()])
        .collect();
    let mut end = 0;
    for class in &records.classes {
        end += class.capacity() as usize;
        next.get_mut(end - 1)
            .into_iter()
            .for_each(|last| *last = F128::zero());
    }
    let flag = |index: usize| {
        let on = |i: usize| {
            records
                .flags
                .get(i)
                .is_some_and(|flags| flags >> index & 1 == 1)
        };
        (0..1 << variables).map(|i| bit(on(i))).collect::<Vec<_>>()
    };
    let mut tables = vec![column(0), next];
    tables.extend((0..f).map(flag));
    tables.extend((0..t).map(|h| pointer(h, 0)));
    tables.extend((0..t).map(|h| pointer(h, 1)));
    tables.extend((1..=t).map(|j| column(j << variables)));
    let keccak = usize::try_from(keccak_ranks(&records.classes)).map_err(|_| shape())?;
    tables.extend((f > 0).then(|| (0..1 << variables).map(|i| bit(i < keccak)).collect()));
    let (a, next, x, y, b) = (
        1,
        2,
        |h| 3 + f + h,
        |h| 3 + f + t + h,
        |j| 2 + f + 2 * t + j,
    );
    let term = |coefficient, factors: &[usize]| term(coefficient, &[&[0], factors].concat());
    let mut terms = vec![term(c[0], &[a]), term(c[0], &[a, a])];
    terms.extend([term(c[1], &[next]), term(c[1], &[next, a])]);
    let o = c.len() - 1 - 3 * t;
    if f > 0 {
        let (s0, s1, k) = (3, 4, 3 + f + 3 * t);
        terms.extend([term(c[2], &[s0]), term(c[2], &[s0, s0])]);
        terms.extend([
            term(c[3], &[s1]),
            term(c[3], &[s1, s1]),
            term(c[4], &[s0, s1]),
        ]);
        terms.extend([
            term(c[5], &[k, s0]),
            term(c[5], &[k, s1]),
            term(c[5], &[k, a]),
        ]);
    }
    for h in 0..t {
        let (cx, cb, cr) = (c[o + 3 * h], c[o + 1 + 3 * h], c[o + 2 + 3 * h]);
        terms.extend([term(cx, &[x(h)]), term(cx, &[a, x(h)])]);
        terms.extend([term(cb, &[b(h + 1)]), term(cb, &[b(h + 1), b(h + 1)])]);
        terms.extend([
            term(cr, &[b(h + 1)]),
            term(cr, &[y(h)]),
            term(cr, &[x(h), y(h)]),
        ]);
        if h > 0 {
            terms.extend([term(cr, &[b(h)]), term(cr, &[x(h), b(h)])]);
            terms.push(term(cr, &[y(h), b(h)]));
        }
    }
    let gate = c[o + 3 * t];
    terms.extend([term(gate, &[next]), term(gate, &[next, b(t)])]);
    let host = (exit_event(t, f), tau.as_slice());
    prove_rounds(host, tables, terms, (transcript, wire), sends)?;
    Ok(())
}
