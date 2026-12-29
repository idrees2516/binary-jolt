use super::honest::target;
use super::*;

fn member(draws: &Draws, family: &PortFamily, relation: RecordRelation) -> PortMember {
    let members = draws.members(family);
    let found = members
        .into_iter()
        .find(|member| member.check().relation() == relation);
    found.unwrap()
}

/// Proves `relation` from `records` and verifies it against `target`.
fn verdict(
    family: &PortFamily,
    records: &[PortRecord],
    draws: &Draws,
    relation: RecordRelation,
    target: F128,
) -> Result<(), BinaryJoltVerifierError> {
    let pushed = |port, _, row| draws.pushed(port, row);
    let member = member(draws, family, relation);
    let tables = draws
        .witness(family, records, &pushed)
        .tables(&member)
        .unwrap();
    let prover = PortProver::new(&member, tables).unwrap();
    prove_and_verify(draws, &[member], vec![prover], &[target]).1
}

// keep: (e) the sponge message port contributes only its 17 lanes, even with a pushed weight on the other 15
#[test]
fn short_port_masks_cover_the_whole_family_cube() {
    let (family, records, _) = keccak();
    let draws = Draws::new(&family, 0x6a09_e667);
    let pushed = |port, _, row| draws.pushed(port, row);
    let member = member(&draws, &family, RecordRelation::PortAccess);
    let mut tables = draws
        .witness(&family, &records, &pushed)
        .tables(&member)
        .unwrap();
    let lanes = 1 << family.lane_bits();
    let mask = member
        .columns()
        .iter()
        .position(|column| matches!(column, PortColumn::Mask { words: 17 }))
        .unwrap();
    for (row, value) in tables[mask].iter_mut().enumerate() {
        if row % lanes >= 17 {
            *value = F128::one();
        }
    }
    let prover = PortProver::new(&member, tables).unwrap();
    let claimed = prover.input_claim();
    let (_, verdict) = prove_and_verify(&draws, &[member], vec![prover], &[claimed]);
    assert!(matches!(verdict, Err(BinaryJoltVerifierError::Verifier(_))));
}

// keep: (e) the base certificate rejects a nonzero base on a port the flavour leaves unused, and on a dead record
#[test]
fn port_one_hot_rejects_nonzero_bases_on_unused_ports_and_dead_records() {
    let (family, honest, _) = keccak();
    let draws = Draws::new(&family, 0xbb67_ae85);
    let one_hot = RecordRelation::PortOneHot;
    verdict(&family, &honest, &draws, one_hot, F128::zero()).unwrap();
    let mut unused = honest.clone();
    unused[0].bases[1] = 37;
    assert!(matches!(
        verdict(&family, &unused, &draws, one_hot, F128::zero()),
        Err(BinaryJoltVerifierError::Verifier(_))
    ));
    let mut dead = honest;
    dead[5].bases[0] = 9;
    assert!(matches!(
        verdict(&family, &dead, &draws, one_hot, F128::zero()),
        Err(BinaryJoltVerifierError::Verifier(_))
    ));
}

// keep: (e) the last-word bound rejects a four-word port whose last word is the first index past the RAM
#[test]
fn port_bounds_reject_a_last_word_past_the_ram_domain() {
    let (family, mut records, _) = mulmod();
    let draws = Draws::new(&family, 0x3c6e_f372);
    records[0].bases[2] = (1 << family.ram.log_K_ram()) - 3;
    assert!(matches!(
        verdict(
            &family,
            &records,
            &draws,
            RecordRelation::PortBounds,
            F128::zero(),
        ),
        Err(BinaryJoltVerifierError::Verifier(_))
    ));
}

// keep: (e) RA_P binds each head to its own word index: bases one word low miss the RAM reads
#[test]
fn port_access_rejects_a_head_shifted_by_one_word() {
    let (family, honest, after) = mulmod();
    let draws = Draws::new(&family, 0xa54f_f53a);
    let access = RecordRelation::PortAccess;
    let ram = target(access, &family, &honest, after, &draws);
    verdict(&family, &honest, &draws, access, ram).unwrap();
    let mut shifted = honest;
    for record in shifted.iter_mut().filter(|record| record.flavour.is_some()) {
        for base in &mut record.bases {
            *base -= 1;
        }
    }
    assert!(matches!(
        verdict(&family, &shifted, &draws, access, ram),
        Err(BinaryJoltVerifierError::Verifier(_))
    ));
}

// keep: (e) PortWrite ties a stored increment to its own port's head, not to another port of the record
#[test]
fn port_write_rejects_an_increment_moved_between_ports() {
    let (family, records, after) = mulmod();
    let draws = Draws::new(&family, 0x510e_527f);
    let write = RecordRelation::PortWrite;
    let honest = target(write, &family, &records, after, &draws);
    verdict(&family, &records, &draws, write, honest).unwrap();
    let points = &draws.points;
    let Selector::Tiles(tiles) = &family.selector else {
        panic!("MULMOD is a live-prefix class")
    };
    let live = tiles.live() as usize;
    // The same increments, written at port 0's words instead of port 2's.
    let mut moved = F128::zero();
    for (call, record) in records.iter().enumerate().take(live) {
        let at = |point: &[F128], index| eq_index(point, index).unwrap();
        let cycles = at(&points.r_5, record.cycle)
            + draws
                .mu
                .map_or(F128::zero(), |mu| mu * at(&points.r_4, record.cycle));
        for lane in 0..4 {
            let address = record.bases[2] + lane;
            let delta = lift(before(address) ^ after(call, lane, address), &points.r_bit).unwrap();
            let row = lane + (call << family.lane_bits());
            let residual = draws.mu_prime * draws.pushed(2, row);
            moved += delta * (at(&points.a_ram, record.bases[0] + lane) * cycles + residual);
        }
    }
    assert!(matches!(
        verdict(&family, &records, &draws, write, moved),
        Err(BinaryJoltVerifierError::Verifier(_))
    ));
}

// keep: (b) PortWitness::build rejects an oversized empty-tail record slice before trimming dead rows
#[test]
fn port_witness_rejects_oversized_empty_tail() {
    let (family, mut records, _) = keccak();
    let draws = Draws::new(&family, 0x1234_5678);
    let pushed = |port, _, row| draws.pushed(port, row);
    let calls = 1usize << family.records;
    let empty = PortRecord {
        flavour: None,
        cycle: 0,
        bases: vec![0; family.bases.len()],
        words: Vec::new(),
    };
    records.resize(calls + 1, empty);
    let witness = draws.witness(&family, &records, &pushed);
    let members = draws.members(&family);
    let refs: Vec<_> = members.iter().collect();
    assert!(witness.family(&refs).is_err());
}

// keep: (b) PortWitness::build and keccak::port_link::address_share validate 6-coordinate r_bit before equality_table
#[test]
fn port_witness_and_address_share_reject_wrong_bit_point_length() {
    use crate::stages::link::keccak::port_link::address_share;
    use binary_jolt_verifier::stages::reduce::ports::PortLink;

    let (family, records, _) = keccak();
    let mut draws = Draws::new(&family, 0x8765_4321);
    let members = draws.members(&family);
    let refs: Vec<_> = members.iter().collect();
    draws.points.r_bit.push(F128::one());
    let pushed = |port, _, row| draws.pushed(port, row);
    let witness = draws.witness(&family, &records, &pushed);
    assert!(witness.family(&refs).is_err());
    let link = PortLink {
        record: Vec::new(),
        terms: Vec::new(),
    };
    assert!(address_share(&family, &[], &link, &draws.points.r_bit).is_err());
}

/// `relation` over a store class of capacity 4 with three live records and a
/// neutral fourth, proved from the records after `tamper` and checked against
/// the honest sum.
fn store_class_verdict(
    relation: RecordRelation,
    tamper: impl FnOnce(&mut [PortRecord]),
) -> Result<(), BinaryJoltVerifierError> {
    use binary_jolt_arith::family::capacity::{RecordEntries, RecordEntry, RecordType};
    use binary_jolt_arith::straddle::Family;
    use binary_jolt_verifier::stages::reduce::ports::straddle_family;

    let kind = Family::StraddleStore;
    let entry = RecordEntry::new(RecordType::straddle(kind.pairs()[0]).unwrap(), 4, Some(3));
    let tiles = TileTable::straddle(&RecordEntries::new([entry.unwrap()]).unwrap(), kind, true);
    let (cycle, base) = (PointerLayout::affine(10, 2), PointerLayout::affine(12, 2));
    let ram = Layout::new(1, 12, 0).unwrap();
    let family = straddle_family(kind, 2, cycle.unwrap(), base.unwrap(), &ram, tiles.unwrap());
    let family = family.unwrap();
    let store = |g: usize| straddle_record(kind, 0, 9 + 5 * g, 20 + 2 * g, [g as u64, 7], 3);
    let mut records: Vec<_> = (0..3).map(store).collect();
    let neutral = straddle_record(kind, 0, 0, 0, [0; 2], 0);
    records.push(PortRecord {
        flavour: None,
        ..neutral
    });
    let (draws, members) = super::symbolic::straddle_draws(&family, kind, 0x700);
    let member = members.iter().find(|m| m.check().relation() == relation);
    let member = member.unwrap();
    let pushed = |port, _, row| draws.pushed(port, row);
    let prover = |records: &[PortRecord]| {
        let tables = draws.witness(&family, records, &pushed).tables(member);
        PortProver::new(member, tables.unwrap()).unwrap()
    };
    let honest = prover(&records).input_claim();
    tamper(&mut records);
    let tampered = vec![prover(&records)];
    prove_and_verify(&draws, std::slice::from_ref(member), tampered, &[honest]).1
}

// keep: (e) LinkWeights rejects a neutral store record whose increment words are
// equal and nonzero, which an unweighted sum over the two lanes would cancel
#[test]
fn link_weights_reject_a_neutral_store_increment() {
    let verdict = store_class_verdict(RecordRelation::LinkWeights, |records| {
        records[3].words[0].1.fill(1);
    });
    assert!(matches!(verdict, Err(BinaryJoltVerifierError::Verifier(_))));
}

// keep: (e) LinkCount counts the private activity, not the reserved ranks: a
// live store marked inactive drops out of the count and misses the trace's
// crossing selector
#[test]
fn link_count_rejects_a_live_store_marked_inactive() {
    let verdict = store_class_verdict(RecordRelation::LinkCount, |records| {
        records[2].flavour = None;
    });
    assert!(matches!(verdict, Err(BinaryJoltVerifierError::Verifier(_))));
}
