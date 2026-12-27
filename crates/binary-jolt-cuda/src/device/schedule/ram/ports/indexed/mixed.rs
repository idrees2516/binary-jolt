use super::super::append_rules;
use super::replay::Population;
use super::*;
use binary_jolt_arith::{Addon, Configuration, Layout as ProgramLayout, PortBytecode, PortFixture};
use binary_jolt_isa::{BigintFlavour, KeccakCall};
use binary_jolt_prover::test_programs::{program_fixture, Program};
use binary_jolt_verifier::statement::CheckedInputs;
use common::constants::RAM_START_ADDRESS;
use std::error::Error;

// Each writing lane has one constant output term. The two partitions
// have different lane widths and independently allocated directories.
fn virtual_prefix() -> Vec<F128> {
    let pair = |lo: usize, hi: usize| F128::from_raw(lo as u128 | ((hi as u128) << 64));
    let mut fields = vec![F128::default(); 4 + 3 * 4 + 2 * 32];
    for (slot, first, lanes, ports) in [(0, 4, 4, &[4, 4, 4][..]), (1, 16, 32, &[25, 17][..])] {
        fields[slot] = pair(first, lanes | (ports.len() << 16));
        for (port, &width) in ports.iter().enumerate() {
            for lane in 0..width {
                fields[first + port * lanes + lane] = pair(fields.len(), fields.len() + 2);
                fields.extend([pair(0, 1 << 16), pair(5 + 32 * port + lane, 0)]);
            }
        }
    }
    fields
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Scenario {
    Mixed,
    Empty,
    Sponge,
}

impl Scenario {
    pub(super) fn live(self, slot: usize) -> bool {
        self == Self::Mixed || (self == Self::Sponge && slot == 1)
    }
}

pub(super) fn plans(
    bits: usize,
    scenario: Scenario,
) -> Result<(RamPortPlan, ReplayPlan), Box<dyn Error>> {
    checked_plans(bits, scenario, None)
}

pub(super) fn checked_plans(
    bits: usize,
    scenario: Scenario,
    bigint: Option<BigintFlavour>,
) -> Result<(RamPortPlan, ReplayPlan), Box<dyn Error>> {
    let (statement, pp, witness) = program_fixture(Program::CountingLoop, 6);
    let mut config = Configuration::RV64I.with(Addon::Xkeccak);
    let calls = [KeccakCall::Sha3_256_64, KeccakCall::KeccakFXor];
    let mut words = calls.map(KeccakCall::word).to_vec();
    let mut exponents = calls
        .map(|call| (RamPortPlan::family(PortCall::Keccak(call)), 1))
        .to_vec();
    if let Some(b) = bigint {
        config = config.with(Addon::Xbigint);
        words.push(b.word());
        exponents.push((RamPortPlan::family(PortCall::Bigint(b)), 1));
    }
    let fixture = PortFixture::new(config).ok_or_else(invalid)?;
    let layout = ProgramLayout::new_with_configuration(8, 6, 0, config).map_err(|_| invalid())?;
    let source = words
        .iter()
        .enumerate()
        .map(|(i, &word)| {
            fixture
                .decoder()
                .decode_instruction(word, RAM_START_ADDRESS + 4 * i as u64, false)
                .map_err(|_| invalid())
        })
        .collect::<Result<Vec<_>, _>>()?;
    let code = PortBytecode::preprocess(&source, &layout, fixture).map_err(|_| invalid())?;
    let crossings = Family::ALL.map(|f| (f, 0));
    let checked = CheckedInputs::of_statement(
        pp.verifier(),
        &statement,
        witness.trace_exponent()?,
        witness.layout().log_K_ram() as u8,
        witness.final_pc(),
    )?
    .with_port_plan(&code, &exponents)?
    .with_straddle_plan(if scenario == Scenario::Mixed {
        &crossings
    } else {
        &[]
    })?;
    let plan = checked.port_plan();
    let mut rules = Vec::new();
    for (slot, family) in plan.families().iter().enumerate() {
        append_rules(&mut rules, &family.lowering, slot, 0)?;
    }
    let populations = rules
        .iter()
        .map(|r| Population {
            family: r[1] as usize,
            flag: r[7] as usize,
            live: usize::from(scenario.live(r[1] as usize) && (r[2] == 0 || r[7] == 0)),
        })
        .collect::<Vec<_>>();
    let replay = ReplayPlan::from_rules(9, bits, plan, rules, &populations)?;
    Ok((plan.clone(), replay))
}

pub(super) fn port_layout(
    shape: &mut Shape,
    plan: &RamPortPlan,
    replay: &ReplayPlan,
    capacity: usize,
) -> Result<Layout, ScheduleError> {
    let bits = replay.dimensions().1;
    let rules = replay.recipes().to_vec();
    Layout::from_rules(shape, bits, plan, rules, replay.counts(), capacity)
}

// keep: (c) The joint fixture uses the verifier's occupied ordering and both store lanes.
#[test]
fn mixed_program_matches_admitted_streams() -> Result<(), Box<dyn Error>> {
    for bits in [8, 21] {
        let (plan, replay) = plans(bits, Scenario::Mixed)?;
        let counts = replay.counts();
        assert_eq!(
            (counts.occurrences, counts.writers, counts.writer_groups),
            (58, 31, 3)
        );
        assert_eq!(replay.cycle_maps(), [true, true]);
        assert_eq!(plan.accessors().count(), 4);
        assert_eq!(
            replay.call(0, 0)?,
            PortCall::Keccak(KeccakCall::Sha3_256_64)
        );
        assert_eq!(replay.call(1, 1)?, PortCall::Keccak(KeccakCall::KeccakFXor));
        let _ = replay.overlay(virtual_prefix().len())?;
    }
    Ok(())
}

// keep: (b) The bounded driver reserves protection for both writers even without crossings.
#[test]
fn empty_native_layouts_preserve_declared_writers() -> Result<(), Box<dyn Error>> {
    for (scenario, groups, occurrences, writers) in
        [(Scenario::Empty, 0, 0, 0), (Scenario::Sponge, 1, 42, 25)]
    {
        let (plan, replay) = plans(8, scenario)?;
        assert_eq!(plan.accessors().count(), 2);
        assert_eq!(replay.cycle_maps(), [false; 2]);
        assert_eq!(replay.rank_range(0)?, 0..0);
        assert_eq!(replay.rank_range(1)?, 0..groups);
        let c = replay.counts();
        assert_eq!((c.families, c.writer_families, c.protected), (2, 2, true));
        assert_eq!(
            (c.groups, c.writer_groups, c.occurrences, c.writers),
            (groups, groups, occurrences, writers)
        );
        let capacity = groups * virtual_prefix().len();
        let mut shape = Shape::new(9, 1, Vec::new());
        let layout = port_layout(&mut shape, &plan, &replay, capacity)?;
        assert_eq!(layout.records.is_some(), groups != 0);
    }
    Ok(())
}

// keep: (e) Declared crossings require a record even alongside empty Keccak partitions.
#[test]
fn empty_keccak_before_live_crossings() -> Result<(), Box<dyn Error>> {
    let (plan, original) = plans(8, Scenario::Mixed)?;
    let mut rows = original.population().to_vec();
    for p in &mut rows {
        if p.family < 2 {
            p.live = 0;
        }
    }
    let build = |rows: &[Population]| {
        ReplayPlan::from_rules(9, 8, &plan, original.recipes().to_vec(), rows)
    };
    let mixed = build(&rows)?;
    assert_eq!(mixed.rank_range(2)?, 0..1);
    assert_eq!(mixed.rank_range(3)?, 1..2);
    assert_eq!(
        (mixed.counts().writer_families, mixed.counts().writer_groups),
        (3, 1)
    );
    let _ = mixed.overlay(0)?;
    for family in [2, 3] {
        let mut missing = rows.clone();
        for p in &mut missing {
            if p.family == family {
                p.live = 0;
            }
        }
        assert!(build(&missing).is_err());
    }
    Ok(())
}
