//! Device RAM member test fixtures for `mod device`.

use super::super::cycle::chunk_fields;
use super::super::output::{output_member, pack_words};
use super::super::value::{less_than, value_member, value_params, value_suffix};
use super::*;
use binary_jolt_kernels::ram_output::RamOutputCore;
use binary_jolt_kernels::{ValEvaluationCore, ValEvaluationMember};
use jolt_sumcheck::{GroupMemberInput, GroupedRounds};

/// One member's table contents in its regions' order, its input claim, its
/// suffix windows and the CPU sink of its reference core.
struct Case<R> {
    member: Member,
    contents: Vec<Vec<F128>>,
    windows: Vec<[usize; 4]>,
    claim: F128,
    cpu: Cpu<R>,
}

/// The output check of `RamOutputCore` over `bits` address bits and `window`.
struct Output(RamOutputCore);

impl Reference for Output {
    fn round(&mut self, squeezed: &[F128], round: usize, claim: F128) -> UnivariatePoly<F128> {
        let bind = (round > 0).then(|| *squeezed.last().unwrap());
        self.0.prove_round(bind, round, claim).unwrap()
    }

    fn finish(&mut self, bind: F128) -> Vec<F128> {
        self.0.finish_rounds(bind).unwrap();
        vec![self.0.final_value()]
    }
}

/// Regions: banks `a`, `b`, `τ`, its equality table, scratch, the final and
/// I/O words, the lift weights and the point table.
fn output_case(bits: usize, window: Range<u64>, seed: u64) -> Case<Output> {
    let entries = 1u64 << bits;
    let words: Vec<_> = (0..entries).map(|k| word(seed << 32 | k)).collect();
    let io: Vec<_> = window.clone().map(|k| word(!seed << 32 | k)).collect();
    let weights: [F128; 64] = std::array::from_fn(|b| field(seed << 8 | b as u64));
    let tau: Vec<_> = (0..bits as u64).map(|k| field(seed << 16 | k)).collect();
    let claim = (window.clone())
        .map(|k| {
            eq(&tau, k)
                * lift(
                    &weights,
                    words[k as usize] ^ io[(k - window.start) as usize],
                )
        })
        .sum();
    let lifted = Arc::new(BitLinearMap::new(&weights));
    let range = window.start as usize..window.end as usize;
    let reference = RamOutputCore::new(Arc::new(words.clone()), range, &io, lifted, &tau).unwrap();
    let [a, b] = bank_fields(bits).unwrap();
    let (equality, windows) = suffix_equality(&tau);
    let mut contents = vec![vec![ZERO; a], vec![ZERO; a], vec![ZERO; b], vec![ZERO; b]];
    contents.extend([tau, equality, dirty_scratch(), pack_words(&words)]);
    contents.extend([
        pack_words(&io),
        weights.to_vec(),
        vec![ZERO; point_fields(bits)],
    ]);
    Case {
        member: output_member(bits),
        contents,
        windows,
        claim,
        cpu: Cpu {
            reference: Output(reference),
            weighted: false,
            degree: 3,
            claim,
            last: None,
            outputs: Vec::new(),
        },
    }
}

/// `RamCore`'s cycle rounds, after its address rounds at the prefix draws.
struct Cycle {
    core: RamCore,
    bits: usize,
}

impl Reference for Cycle {
    fn round(&mut self, squeezed: &[F128], round: usize, claim: F128) -> UnivariatePoly<F128> {
        let bind = Some(*squeezed.last().unwrap());
        self.core
            .prove_round(bind, self.bits + round, claim)
            .unwrap()
    }

    fn finish(&mut self, bind: F128) -> Vec<F128> {
        self.core.finish_rounds(bind).unwrap();
        self.core.final_values().unwrap().to_vec()
    }
}

/// Regions: banks `a`, `b`, `r_cycle`, its equality table, scratch, the
/// trace, `Inc`, the initial words, the lift weights, the protected ranges,
/// `gamma`, the point table and the chunk starts.
fn cycle_case(fixture: &Fixture) -> Case<Cycle> {
    let (bits, log_t) = (fixture.bits, fixture.log_t);
    let member = cycle_member(bits, log_t);
    let draws = prefix_draws(member);
    let mut core = fixture.reference();
    let mut claim = fixture.read_claim();
    for round in 0..bits {
        let bind = (round > 0).then(|| draws[round]);
        claim = core
            .prove_round(bind, round, claim)
            .unwrap()
            .evaluate(draws[round + 1]);
    }
    let [a, b] = bank_fields(log_t).unwrap();
    let (equality, windows) = suffix_equality(&fixture.r_cycle);
    let mut contents = vec![vec![ZERO; a], vec![ZERO; a], vec![ZERO; b], vec![ZERO; b]];
    contents.extend([fixture.r_cycle.clone(), equality, dirty_scratch()]);
    contents.extend([fixture.trace_fields(), fixture.inc.clone()]);
    contents.extend([
        pack_initial(&fixture.initial, bits).unwrap(),
        fixture.weights.to_vec(),
    ]);
    contents.extend([
        pack_ranges(&fixture.ranges, bits).unwrap(),
        vec![fixture.gamma],
        vec![ZERO; point_fields(bits)],
    ]);
    contents.push(vec![ZERO; chunk_fields(log_t).unwrap()]);
    Case {
        member,
        contents,
        windows,
        claim,
        cpu: Cpu {
            reference: Cycle { core, bits },
            weighted: false,
            degree: 3,
            claim,
            last: None,
            outputs: Vec::new(),
        },
    }
}

/// The RAM member of `ValEvaluationCore`'s group.
struct Value {
    core: ValEvaluationCore,
    member: ValEvaluationMember,
}

impl Reference for Value {
    fn round(&mut self, squeezed: &[F128], round: usize, claim: F128) -> UnivariatePoly<F128> {
        if round == 0 {
            let input = GroupMemberInput {
                slot: self.member.round_group().unwrap().slot,
                coefficient: squeezed[0],
                input_claim: claim,
            };
            self.core.configure(&[input]).unwrap();
        }
        let bind = (round > 0).then(|| *squeezed.last().unwrap());
        let poly = GroupedRounds::prove_round(&mut self.core, bind, round, claim).unwrap();
        self.member.accept_group_round(bind, round).unwrap();
        poly
    }

    fn finish(&mut self, bind: F128) -> Vec<F128> {
        GroupedRounds::finish_rounds(&mut self.core, bind).unwrap();
        self.member.accept_group_finish(bind).unwrap();
        self.member.final_values().unwrap().to_vec()
    }
}

/// Regions: banks `a`, `b`, `r_cycle`, its suffix table, the parameters, the
/// trace, `Inc`, the point table at `a_ram` and scratch.
fn value_case(fixture: &Fixture, protection: Option<F128>, seed: u64) -> Case<Value> {
    let (bits, log_t) = (fixture.bits, fixture.log_t);
    let a_ram: Vec<_> = (0..bits as u64).map(|k| field(seed << 12 | k)).collect();
    let [c_val, c_final] = [field(seed ^ 1), field(seed ^ 2)];
    let ra: Vec<_> = (fixture.trace.addresses.iter())
        .map(|&address| eq(&a_ram, address as u64))
        .collect();
    let (lt, weights) = (less_than(&fixture.r_cycle), equality(&fixture.r_cycle));
    let pw = protection.unwrap_or(ZERO);
    let claim: F128 = (0..1 << log_t)
        .filter(|&j| fixture.trace.stores[j])
        .map(|j| {
            let su = fixture.inc[j];
            (c_val * lt[j] + c_final) * ra[j] * su + c_val * pw * weights[j] * su
        })
        .sum();
    let mut core = ValEvaluationCore::new(
        Arc::clone(&fixture.memory),
        Arc::new(fixture.inc.clone()),
        &fixture.r_cycle,
    )
    .unwrap();
    let member = core
        .ram(ra, Vec::new(), [c_val, c_final], protection)
        .unwrap();
    let [a, b] = bank_fields(log_t).unwrap();
    let (suffix, windows) = value_suffix(&fixture.r_cycle);
    let mut contents = vec![vec![ZERO; a]; 3];
    contents.extend(vec![vec![ZERO; b]; 3]);
    contents.extend([
        fixture.r_cycle.clone(),
        suffix,
        value_params(c_val, c_final, pw).to_vec(),
    ]);
    contents.extend([
        fixture.trace_fields(),
        fixture.inc.clone(),
        point_table(&a_ram),
    ]);
    contents.push(dirty_scratch());
    let draws = prefix_draws(value_member(log_t));
    Case {
        member: value_member(log_t),
        contents,
        windows,
        claim,
        cpu: Cpu {
            reference: Value { core, member },
            weighted: true,
            degree: 4,
            claim: claim * draws[0],
            last: None,
            outputs: Vec::new(),
        },
    }
}

mod device;
