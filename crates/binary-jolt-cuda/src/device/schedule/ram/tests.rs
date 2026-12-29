#![expect(clippy::unwrap_used, reason = "fixture failures fail the test")]

use std::ops::Range;
use std::sync::Arc;

use super::cycle::cycle_member;
use super::input::{pack_initial, pack_ranges, pack_trace};
use super::*;
use binary_jolt_arith::{BitLinearMap, Configuration};
use binary_jolt_kernels::memory::MemoryTrace;
use binary_jolt_kernels::ram::{RamCore, RamOptions};
use binary_jolt_kernels::source::{CycleSource, PrepareRequest, ValidatedTrace};
use binary_jolt_kernels::synth::{SynthProfile, SyntheticTrace};
use binary_jolt_transcript::schedule::{
    run_host, BatchClaim, Channel, FieldSource, Op, OpSink, ProducerInputs, RoundEncoding,
    RoundForm, RoundMessage, Schedule, ValueRange, Values,
};
use binary_jolt_transcript::LaneKeccak;
use jolt_field::{One, F128};
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::ProveRounds;
use jolt_transcript::{protocol_tag, ProverState, TAG_BYTES};

const TAG: [u8; TAG_BYTES] = protocol_tag(b"folded ram member");
const ZERO: F128 = F128::from_raw(0);

fn tape() -> ProverState<LaneKeccak> {
    ProverState::new_with_seed(&TAG.into(), &7u64, [0; 32])
}

fn field(seed: u64) -> F128 {
    let mix = |x: u64| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29) ^ x;
    F128::from_raw(u128::from(mix(seed)) << 64 | u128::from(mix(!seed)))
}

fn word(seed: u64) -> u64 {
    field(seed).to_raw() as u64
}

/// `member` alone: the coefficient, the point draws, each round and its draw,
/// then one computed absorb of the outputs. With `prefix`, only the draws
/// before the first round. Slot 0 is the claim, then the draws, then outputs.
fn schedule(member: Member, prefix: bool) -> Schedule {
    let outputs = member.kind.outputs();
    schedule_with(member, member.kind.degree(), &[outputs], prefix)
}

/// [`schedule`] with rounds of `degree` and computed absorbs of `terminals` fields.
fn schedule_with(member: Member, degree: usize, terminals: &[usize], prefix: bool) -> Schedule {
    let draws = 1 + member.address_bits + member.rounds;
    let outputs: usize = terminals.iter().sum();
    let mut builder = Schedule::builder((1 + draws + outputs) as u32, 0, 0);
    let slot = |start: usize, len: usize| ValueRange {
        start: start as u32,
        len: len as u32,
    };
    let mut ops = vec![Op::Label(&TAG), Op::Squeeze { into: slot(1, 1) }];
    if member.address_bits > 0 {
        ops.push(Op::Squeeze {
            into: slot(2, member.address_bits),
        });
    }
    for round in (0..member.rounds).filter(|_| !prefix) {
        ops.push(Op::AbsorbRound {
            round: round as u32,
            form: RoundForm::Plain { degree },
            encoding: RoundEncoding::Private,
        });
        ops.push(Op::Squeeze {
            into: slot(2 + member.address_bits + round, 1),
        });
    }
    let mut start = 1 + draws;
    for &len in terminals.iter().filter(|_| !prefix) {
        ops.push(Op::Absorb {
            channel: Channel::Public,
            values: slot(start, len),
            source: FieldSource::Computed,
        });
        start += len;
    }
    for op in ops {
        builder.push(op).unwrap();
    }
    let claim = BatchClaim {
        inputs: slot(0, 1),
        coefficients: slot(1, 1),
    };
    builder.build((!prefix).then_some(claim)).unwrap()
}

/// The values of `schedule` with input claim `claim`.
fn values(schedule: &Schedule, claim: F128) -> Values {
    let mut fields = vec![None; schedule.slot_counts().0 as usize];
    fields[0] = Some(claim);
    Values::new(fields, Vec::new())
}

/// The draws the schedule of `member` makes before its first round.
fn prefix_draws(member: Member) -> Vec<F128> {
    let prefix = schedule(member, true);
    let run = run_host(
        &prefix,
        &mut tape(),
        &mut values(&prefix, ZERO),
        &mut Unused,
    )
    .unwrap();
    run.records.squeezed
}

struct Unused;

impl OpSink for Unused {
    fn round_message(&mut self, _: u32, _: ProducerInputs<'_>) -> Result<RoundMessage, Failure> {
        Err(Failure::Sink)
    }
}

/// A CPU core's rounds: the polynomial at `round` with the draws so far, and
/// the outputs after the final draw.
trait Reference {
    fn round(&mut self, squeezed: &[F128], round: usize, claim: F128) -> UnivariatePoly<F128>;
    fn finish(&mut self, bind: F128) -> Vec<F128>;
}

/// A CPU core as a schedule sink. A core whose polynomials are unweighted has
/// them scaled by the batching coefficient.
struct Cpu<R> {
    reference: R,
    weighted: bool,
    degree: usize,
    claim: F128,
    last: Option<UnivariatePoly<F128>>,
    outputs: Vec<F128>,
}

impl<R: Reference> OpSink for Cpu<R> {
    fn round_message(
        &mut self,
        round: u32,
        inputs: ProducerInputs<'_>,
    ) -> Result<RoundMessage, Failure> {
        let squeezed = inputs.recorded.squeezed;
        if let Some(last) = &self.last {
            self.claim = last.evaluate(*squeezed.last().unwrap());
        }
        let poly = self.reference.round(squeezed, round as usize, self.claim);
        let scale = if self.weighted {
            F128::one()
        } else {
            squeezed[0]
        };
        let coefficient = |k: usize| poly.coefficients().get(k).copied().unwrap_or(ZERO) * scale;
        let message = RoundMessage {
            compressed: (0..self.degree)
                .map(|k| coefficient(k + usize::from(k > 0)))
                .collect(),
            omitted: coefficient(1),
        };
        self.last = Some(poly);
        Ok(message)
    }

    fn computed_field(&mut self, _: u32, inputs: ProducerInputs<'_>) -> Result<F128, Failure> {
        if inputs.recorded.computed.is_empty() {
            let bind = *inputs.recorded.squeezed.last().unwrap();
            self.outputs = self.reference.finish(bind);
            self.outputs.reverse();
        }
        self.outputs.pop().ok_or(Failure::Sink)
    }
}

/// `eq(point, index)`, coordinate `k` paired with bit `k`.
fn eq(point: &[F128], index: u64) -> F128 {
    (point.iter().enumerate())
        .map(|(k, &r)| {
            if index >> k & 1 == 1 {
                r
            } else {
                F128::one() + r
            }
        })
        .product()
}

fn lift(weights: &[F128; 64], word: u64) -> F128 {
    (0..64)
        .filter(|b| word >> b & 1 == 1)
        .map(|b| weights[b])
        .sum()
}

/// A scratch whose every field, the reduction counter included, is nonzero.
fn dirty_scratch() -> Vec<F128> {
    (0..SCRATCH_FIELDS as u64).map(|k| field(!k)).collect()
}

/// A RAM trace: the synthetic trace's bytecode and registers, with chosen
/// word addresses and store flags.
struct Trace {
    base: SyntheticTrace,
    widths: Vec<usize>,
    addresses: Vec<usize>,
    stores: Vec<bool>,
}

impl Trace {
    /// `2^log_t` cycles over `bits` address bits: address 0 and the top
    /// address recur, a third of the cycles store.
    fn new(bits: usize, log_t: usize, seed: u64) -> Self {
        let base = SyntheticTrace::new(SynthProfile::Local, log_t.max(1), 64, 7103).unwrap();
        let mask = (1u64 << bits) - 1;
        let addresses = (0..1u64 << log_t)
            .map(|j| match j % 5 {
                0 => 0,
                1 => mask,
                _ => word(seed << 40 | j) & mask,
            } as usize)
            .collect();
        let stores = (0..1u64 << log_t)
            .map(|j| word(!seed << 40 | j).is_multiple_of(3))
            .collect();
        let mut widths = vec![4; bits.div_ceil(4)];
        *widths.last_mut().unwrap() = (bits - 1) % 4 + 1;
        Self {
            base,
            widths,
            addresses,
            stores,
        }
    }

    fn memory(self: &Arc<Self>) -> Arc<MemoryTrace> {
        let request = PrepareRequest {
            present: vec![(0..self.widths.len()).collect(), vec![8, 9, 10]],
            optional: vec![vec![11]],
        };
        let (_, groups) = ValidatedTrace::prepare(Arc::clone(self), request).unwrap();
        let mut present = groups.present.into_iter();
        let (ram, registers) = (present.next().unwrap(), present.next().unwrap());
        let store = groups.optional.into_iter().next().unwrap();
        Arc::new(MemoryTrace::new(Configuration::RV64I, ram, registers, store).unwrap())
    }
}

impl CycleSource for Trace {
    fn cycles(&self) -> usize {
        self.addresses.len()
    }
    fn trace_words(&self) -> usize {
        1
    }
    fn trace_word(&self, word: usize, cycle: usize) -> u64 {
        if word == 0 && cycle < self.cycles() {
            self.base.trace_word(5, cycle) | 1
        } else {
            0
        }
    }
    fn bytecode_rows(&self) -> usize {
        self.base.bytecode_rows()
    }
    fn bytecode_words(&self) -> usize {
        1
    }
    fn bytecode_word(&self, word: usize, row: usize) -> u64 {
        if word == 0 {
            self.base.bytecode_word(0, row)
        } else {
            0
        }
    }
    fn bytecode_index(&self, cycle: usize) -> usize {
        if cycle < self.cycles() {
            self.base.bytecode_index(cycle)
        } else {
            0
        }
    }
    fn digit_columns(&self) -> usize {
        12
    }
    fn bits(&self, column: usize) -> usize {
        if (8..=10).contains(&column) {
            5
        } else {
            self.widths.get(column).copied().unwrap_or(0)
        }
    }
    fn by_row(&self, column: usize) -> bool {
        (8..=10).contains(&column)
    }
    fn digit(&self, column: usize, cycle: usize) -> Option<usize> {
        if cycle >= self.cycles() {
            return None;
        }
        if column < self.widths.len() {
            Some((self.addresses[cycle] >> (4 * column)) & ((1 << self.widths[column]) - 1))
        } else if self.by_row(column) {
            self.row_digit(column, self.bytecode_index(cycle))
        } else if column == 11 {
            self.stores[cycle].then_some(0)
        } else if column < self.digit_columns() {
            Some(0)
        } else {
            None
        }
    }
    fn row_digit(&self, column: usize, row: usize) -> Option<usize> {
        (self.by_row(column) && row < self.bytecode_rows())
            .then(|| (self.bytecode_word(0, row) >> (5 * (column - 8))) as usize & 31)
    }
}

/// A RAM statement: the trace, its increments, initial words, lift weights,
/// cycle point and protected ranges with their challenge.
struct Fixture {
    trace: Arc<Trace>,
    memory: Arc<MemoryTrace>,
    inc: Vec<F128>,
    initial: Vec<(u64, u64)>,
    weights: [F128; 64],
    r_cycle: Vec<F128>,
    ranges: Vec<Range<u64>>,
    gamma: F128,
    bits: usize,
    log_t: usize,
}

impl Fixture {
    fn new(bits: usize, log_t: usize, protected: bool, seed: u64) -> Self {
        let trace = Arc::new(Trace::new(bits, log_t, seed));
        let memory = trace.memory();
        let inc = (0..1u64 << log_t)
            .map(|j| {
                if trace.stores[j as usize] {
                    field(seed << 48 | j)
                } else {
                    ZERO
                }
            })
            .collect();
        let top = 1u64 << bits;
        let mut initial: Vec<_> = [0, 1, top / 2, top - 1]
            .into_iter()
            .map(|k| (k, word(seed << 24 | k)))
            .collect();
        initial.dedup_by_key(|pair| pair.0);
        let ranges = match (protected, bits) {
            (false, _) => Vec::new(),
            (true, 1) => vec![Range { start: 1, end: 2 }],
            (true, _) => vec![1..3, top - 2..top],
        };
        Self {
            trace,
            memory,
            inc,
            initial,
            weights: std::array::from_fn(|b| field(seed << 8 | b as u64)),
            r_cycle: (0..log_t as u64).map(|k| field(seed << 20 | k)).collect(),
            ranges,
            gamma: field(seed ^ 0xA5),
            bits,
            log_t,
        }
    }

    /// `Σ_j eq(r_cycle, j) (Val(addr_j, j) + [store_j] gamma mask(addr_j) Inc(j))`.
    fn read_claim(&self) -> F128 {
        let mut cells: Vec<_> = vec![ZERO; 1 << self.bits];
        for &(k, word) in &self.initial {
            cells[k as usize] = lift(&self.weights, word);
        }
        let mut claim = ZERO;
        for (j, (&address, &store)) in self
            .trace
            .addresses
            .iter()
            .zip(&self.trace.stores)
            .enumerate()
        {
            let mut value = cells[address];
            if store
                && self
                    .ranges
                    .iter()
                    .any(|range| range.contains(&(address as u64)))
            {
                value += self.gamma * self.inc[j];
            }
            claim += eq(&self.r_cycle, j as u64) * value;
            if store {
                cells[address] += self.inc[j];
            }
        }
        claim
    }

    fn reference(&self) -> RamCore {
        let protection = Some((self.ranges.as_slice(), self.gamma));
        let lifted = Arc::new(BitLinearMap::new(&self.weights));
        let (memory, inc) = (Arc::clone(&self.memory), Arc::new(self.inc.clone()));
        let options = RamOptions::default();
        RamCore::new_native(
            memory,
            inc,
            &self.initial,
            lifted,
            &self.r_cycle,
            options,
            protection,
            None,
        )
        .unwrap()
    }

    fn addresses(&self) -> Vec<u64> {
        self.trace.addresses.iter().map(|&a| a as u64).collect()
    }

    fn trace_fields(&self) -> Vec<F128> {
        pack_trace(&self.addresses(), &self.trace.stores, self.bits, self.log_t).unwrap()
    }
}

mod members;
