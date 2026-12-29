//! T26 capacity-fit tests for `PortProjectionPlan`.

#![expect(clippy::unwrap_used, reason = "test fixtures panic on invalid setup")]

use std::collections::BTreeMap;
use std::sync::Arc;

use binary_jolt_arith::{Addon, Configuration, Layout};
use binary_jolt_isa::{BigintFlavour, PortCall};
use binary_jolt_prover::prover::backend::{
    HostedDeviceSpec, PortCarrierSpec, PortSendSpec, PortTableSpec,
};
use binary_jolt_prover::stages::hosted::device::SymbolicPortFamily;
use binary_jolt_prover::stages::hosted::HostedProver;
use binary_jolt_prover::stages::link::ports::PortWitness;
use binary_jolt_verifier::bitz::bridge::weights::{Omega, OmegaTensor};
use binary_jolt_verifier::stages::link::pointer::MirrorCoefficients;
use binary_jolt_verifier::stages::link::record::RecordRelation;
use binary_jolt_verifier::stages::memory::read::ports::RamPortPlan;
use binary_jolt_verifier::stages::reduce::ports::{
    family_members, FamilyDraws, Functional, LateLink, LinkSelector, LinkTerm, PortFamily,
    PortLink, PortPoints, PortReads, Selector,
};
use binary_jolt_verifier::statement::FamilyDescriptor;
use jolt_field::{Zero, F128};
use jolt_poly::UnivariatePoly;
use jolt_sumcheck::{ProveRounds, RoundGroupKey, SumcheckError};

use super::compact::COMPACT_HOT_SLOTS;
use super::{CompactPortFamilyImage, PortProjectionCapacities, PortProjectionPlan};
use crate::device::schedule::bytecode::projection::{Family, Group};
use crate::device::schedule::hosted_records::HostedRecordError;
use crate::device::{Shape, MEMORY_BYTECODE};

const CONFIG: Configuration = Configuration::ALL_ON.with(Addon::Xbigint);
const CYCLE_BITS: usize = 26;
const RAM_BITS: usize = 25;
const ORIGIN: u64 = 0x7c00_0000;

fn rand_fields(mut state: u128) -> impl Iterator<Item = F128> {
    std::iter::from_fn(move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        Some(F128::from_raw(state))
    })
}

fn take_fields(it: &mut impl Iterator<Item = F128>, n: usize) -> Vec<F128> {
    it.take(n).collect()
}

struct TestCarrier {
    family: Arc<SymbolicPortFamily>,
    member: usize,
    relation: RecordRelation,
    input: F128,
    send: Option<TestSend>,
}

struct TestSend {
    family: PortFamily,
    points: PortPoints,
    mirror: Vec<Vec<MirrorCoefficients>>,
    opened: BTreeMap<Functional, usize>,
    tables: Vec<PortTableSpec>,
}

impl ProveRounds<F128> for TestCarrier {
    fn num_rounds(&self) -> usize {
        self.family.members()[self.member].degrees.len()
    }

    fn prove_round(
        &mut self,
        _bind: Option<F128>,
        _round: usize,
        _previous_claim: F128,
    ) -> Result<UnivariatePoly<F128>, SumcheckError<F128>> {
        Err(SumcheckError::backend(HostedRecordError::Unsupported))
    }

    fn finish_rounds(&mut self, _bind: F128) -> Result<(), SumcheckError<F128>> {
        Err(SumcheckError::backend(HostedRecordError::Unsupported))
    }
}

impl HostedProver for TestCarrier {
    fn device_spec(&self) -> Option<HostedDeviceSpec<'_>> {
        Some(HostedDeviceSpec::PortCarrier(PortCarrierSpec {
            relation: self.relation,
            kernel: None,
            symbolic: self.family.member_spec(self.member),
            send: self.send.as_ref().map(|send| PortSendSpec {
                family: &send.family,
                points: &send.points,
                mirror: &send.mirror,
                opened: &send.opened,
                tables: &send.tables,
                replay: None,
            }),
        }))
    }

    fn degrees(&self) -> &[usize] {
        &self.family.members()[self.member].degrees
    }

    fn serial_group(&self) -> Option<&RoundGroupKey> {
        Some(self.family.identity())
    }

    fn input_claim(&self) -> F128 {
        self.input
    }

    fn output_claims(&self) -> Result<Vec<F128>, SumcheckError<F128>> {
        Ok(Vec::new())
    }
}

fn assert_descriptor_port_capacities(
    descriptor: &FamilyDescriptor,
    seed: u128,
) -> (Vec<usize>, bool) {
    use binary_jolt_arith::straddle::Family as StraddleFamily;
    use binary_jolt_arith::FamilyKind;
    use binary_jolt_verifier::stages::reduce::ports::{LinkDraws, StraddlePoints};

    use super::lower::RankLayout;
    use crate::device::{fits, DEVICE_BYTES};

    let log_t = descriptor.log_T();
    let (ram_plan, links, port_families) = descriptor.staged_ports().unwrap();
    let ram_fields = ram_plan.fields(port_families.protected());
    let schedule = port_families.schedule();
    let mut member_degrees = schedule.members.iter();
    let mut shape = Shape::new(log_t as u32, 1, Vec::new());
    let mut rng = rand_fields(seed);
    let mut ids = Vec::with_capacity(port_families.families().len());
    let mut saw_aliased_witness_cols = false;

    for (slot, (geometry, &fields)) in port_families
        .families()
        .iter()
        .zip(&schedule.fields)
        .enumerate()
    {
        let family = &geometry.family;
        let id = geometry.id;
        let has_flag_link = links.flags.iter().any(|l| l.family == id);
        let has_class_link = links.classes.iter().any(|l| l.family == id);
        let count =
            family.members().len() + usize::from(has_flag_link) + 2 * usize::from(has_class_link);
        let degrees: Vec<Vec<usize>> = member_degrees
            .by_ref()
            .take(count)
            .map(|degrees| degrees.to_vec())
            .collect();
        assert_eq!(degrees.len(), count, "family {id}: schedule degree count");
        let mut grp = Group::sending(Family::Port { id }, degrees, fields);
        let caps = PortProjectionCapacities::for_family(geometry, &grp, log_t).unwrap();
        let _plan =
            PortProjectionPlan::declare(&mut shape, geometry, &grp, MEMORY_BYTECODE, slot).unwrap();

        let cycle_bits = family.cycle.bits();
        let ram_bits = family.ram.log_K_ram();
        let straddle = family.lowering.straddle_family().map(|kind| {
            let draw = LinkDraws {
                alpha: [rng.next().unwrap(), rng.next().unwrap()],
                u: take_fields(&mut rng, family.records),
            };
            let links = [
                (kind == StraddleFamily::StraddleLoad).then(|| draw.clone()),
                (kind == StraddleFamily::StraddleStore).then_some(draw),
            ];
            let tiles = descriptor
                .records()
                .unwrap()
                .class_tiles(FamilyKind::from_code(kind.kind()).unwrap())
                .unwrap();
            let mut gather = Omega::default();
            for tile in tiles.tiles() {
                let tensor = OmegaTensor::word_window(
                    tile.global_start as usize,
                    take_fields(&mut rng, tile.log_size as usize),
                    &std::array::from_fn(|_| rng.next().unwrap()),
                )
                .unwrap();
                gather.add_scaled(rng.next().unwrap(), &Omega::tensors(vec![tensor]).unwrap());
            }
            let mut trace = [None, None];
            trace[kind as usize] = Some(gather);
            StraddlePoints {
                r_3: take_fields(&mut rng, cycle_bits),
                links,
                trace,
            }
        });
        let points = PortPoints {
            straddle,
            a_ram: take_fields(&mut rng, ram_bits),
            r_bit: take_fields(&mut rng, 6),
            r_4: take_fields(&mut rng, cycle_bits),
            r_5: take_fields(&mut rng, cycle_bits),
            r_3: (!links.classes.is_empty()).then(|| take_fields(&mut rng, cycle_bits)),
        };
        let mut mirror: Vec<_> = family
            .bases
            .iter()
            .map(|b| {
                MirrorCoefficients::split(b, &take_fields(&mut rng, MirrorCoefficients::draws(b)))
                    .unwrap()
            })
            .collect();
        if family.lowering.straddle_family().is_some() {
            mirror.push(
                MirrorCoefficients::split(
                    &family.cycle,
                    &take_fields(&mut rng, MirrorCoefficients::draws(&family.cycle)),
                )
                .unwrap(),
            );
        }
        let parameters = family.parameters(ram_fields);
        let draws = FamilyDraws {
            mu: parameters.protected.then(|| rng.next().unwrap()),
            mu_prime: parameters.residual.then(|| rng.next().unwrap()),
            tau: take_fields(&mut rng, parameters.tau),
            eta: take_fields(&mut rng, parameters.bounds),
            mirror,
            group: Vec::new(),
        };
        let reads = PortReads::compile(
            family,
            &points,
            &vec![F128::zero(); family.lane_bits()],
            Some(&draws.mirror),
        )
        .unwrap();
        let mut members =
            family_members(family, &reads, &draws, rng.next().unwrap(), ram_fields).unwrap();
        if has_flag_link || has_class_link {
            let terms: Vec<_> = if has_class_link {
                (0..family.lowering.ports())
                    .map(|port| LinkTerm {
                        port,
                        coefficient: rng.next().unwrap(),
                        selector: LinkSelector::Live,
                    })
                    .collect()
            } else {
                family
                    .lowering
                    .active()
                    .map(|(flag, port, _)| LinkTerm {
                        port,
                        coefficient: rng.next().unwrap(),
                        selector: LinkSelector::Flag(flag),
                    })
                    .collect()
            };
            let late_link = LateLink {
                link: PortLink {
                    record: take_fields(&mut rng, family.records),
                    terms,
                },
                target: F128::zero(),
                weight: has_class_link.then_some(F128::zero()),
            };
            for (member, _) in family
                .link_members(&reads, &points, &late_link.family())
                .unwrap()
            {
                members.push(member);
            }
        }
        assert_eq!(
            members.len(),
            grp.degrees.len(),
            "family {id}: member count"
        );
        grp.relations = members.iter().map(|m| Some(m.check().relation())).collect();
        let live = match &family.selector {
            Selector::Tiles(tiles) => tiles.live() as usize,
            Selector::Flags => 1.min(caps.capacity),
        };
        let witness = PortWitness {
            family,
            points: &points,
            records: &[],
            mirror: Some(&draws.mirror),
            pushed: &|_, _, _| F128::zero(),
        };
        let member_refs: Vec<_> = members.iter().collect();
        let sym = witness.family_symbolic(&member_refs, live).unwrap();
        let mut send = Some(TestSend {
            family: family.clone(),
            points: points.clone(),
            mirror: draws.mirror.clone(),
            opened: sym.opened,
            tables: sym.tables,
        });
        let carriers: Vec<Box<dyn HostedProver>> = members
            .iter()
            .enumerate()
            .map(|(mi, member)| {
                Box::new(TestCarrier {
                    family: Arc::clone(&sym.family),
                    member: mi,
                    relation: member.check().relation(),
                    input: F128::zero(),
                    send: send.take(),
                }) as Box<dyn HostedProver>
            })
            .collect();
        let lower = |n| CompactPortFamilyImage::lower(&carriers, &grp, family, n);
        let image = lower(live).unwrap();
        let rank = RankLayout::for_family(family, caps.capacity);
        if family.lowering.straddle_family().is_some() {
            assert!(matches!(lower(live ^ 1), Err(HostedRecordError::Shape(_))));
            assert!(sym.family.opened().len() + rank.columns <= caps.witness_cols);
            assert!(live <= caps.capacity);
            assert_eq!(
                (rank.columns, image.num_pushed_cols, caps.pushed_cols),
                (2, 1, 1)
            );
            let (a, b) = caps.check_image(family.records, &image).unwrap();
            for short in [
                PortProjectionCapacities {
                    meta: image.meta.len() - 1,
                    ..caps
                },
                PortProjectionCapacities {
                    pub_tables: image.pub_tables.len() - 1,
                    ..caps
                },
                PortProjectionCapacities {
                    fold_state: image.fold_state.len() - 1,
                    ..caps
                },
                PortProjectionCapacities {
                    bank_a: a.fields - 1,
                    ..caps
                },
                PortProjectionCapacities {
                    bank_b: b.fields - 1,
                    ..caps
                },
                PortProjectionCapacities {
                    pushed_cols: 0,
                    ..caps
                },
            ] {
                assert!(short.check_image(family.records, &image).is_err());
            }
        }
        assert!(
            image.peak_slots <= COMPACT_HOT_SLOTS,
            "family {id}: peak_slots={} > {COMPACT_HOT_SLOTS}",
            image.peak_slots
        );
        for (member_img, &rel) in image.members.iter().zip(&grp.relations) {
            if rel == Some(RecordRelation::PortWrite) {
                assert!(
                    member_img.schedule.num_ops <= 80
                        && member_img.schedule.peak_slots <= COMPACT_HOT_SLOTS,
                    "family {id}: PortWrite ops={} slots={}",
                    member_img.schedule.num_ops,
                    member_img.schedule.peak_slots
                );
            }
        }
        let (ba, bb) = caps.check_image(family.records, &image).unwrap();
        assert!(
            image.num_witness_cols as usize <= caps.witness_cols,
            "family {id}: witness_cols={} > cap={}",
            image.num_witness_cols,
            caps.witness_cols
        );
        assert!(
            image.num_pushed_cols as usize <= caps.pushed_cols,
            "family {id}: pushed_cols={} > cap={}",
            image.num_pushed_cols,
            caps.pushed_cols
        );
        assert!(
            image.pub_tables.len() <= caps.pub_tables,
            "family {id}: pub_tables={} > cap={}",
            image.pub_tables.len(),
            caps.pub_tables
        );
        assert!(
            image.fold_state.len() <= caps.fold_state,
            "family {id}: fold_state={} > cap={}",
            image.fold_state.len(),
            caps.fold_state
        );
        assert!(
            image.meta.len() <= caps.meta,
            "family {id}: meta={} > cap={}",
            image.meta.len(),
            caps.meta
        );
        assert!(
            ba.fields <= caps.bank_a && bb.fields <= caps.bank_b,
            "family {id}: banks ({}, {}) exceed caps ({}, {})",
            ba.fields,
            bb.fields,
            caps.bank_a,
            caps.bank_b
        );
        if image.num_witness_cols as usize > grp.fields + rank.columns {
            saw_aliased_witness_cols = true;
        }
        if let Some(j) = grp.relations.iter().position(|r| *r != grp.relations[0]) {
            grp.relations.swap(0, j);
            assert!(CompactPortFamilyImage::lower(&carriers, &grp, family, live).is_err());
        }
        ids.push(id);
    }
    assert!(member_degrees.next().is_none());
    let plan = fits(&shape).unwrap();
    assert!(plan.bytes() <= DEVICE_BYTES);
    (ids, saw_aliased_witness_cols)
}

// keep: (c) real T26 Keccak 512/513, 26-flavour StraddleLoad, 11-flavour StraddleStore, recursion node, and aliased-origin descriptors lower within PortProjectionCapacities
#[test]
fn real_keccak_straddle_and_node_t26_descriptors_fit_declared_capacities() {
    use binary_jolt_arith::keccak::KeccakPartition;
    use binary_jolt_arith::straddle::Family as StraddleFamily;
    use binary_jolt_arith::FamilyKind;
    use binary_jolt_verifier::admission::descriptor::rows;
    use binary_jolt_verifier::key::FamilyEntry;

    let node_cfg = rows::node().unwrap().fields().configuration;
    let entries = FamilyEntry::of(node_cfg);
    let exponents: Vec<u8> = FamilyEntry::exponent_slots(&entries)
        .map(|(entry, slot)| match FamilyKind::from_code(entry.kind) {
            Some(FamilyKind::Keccak) if slot == 0 => 13,
            Some(FamilyKind::Keccak) if slot == 1 => 18,
            Some(FamilyKind::StraddleLoad) => 22,
            Some(FamilyKind::StraddleStore) => 22,
            _ => 0,
        })
        .collect();
    let expected = vec![
        RamPortPlan::keccak_family(KeccakPartition::Short),
        RamPortPlan::keccak_family(KeccakPartition::Sponge),
        StraddleFamily::StraddleLoad.ram_port_id(),
        StraddleFamily::StraddleStore.ram_port_id(),
    ];

    // Standard T26 recursion-node layout with Keccak 512 + 513 + 26-flavour Load + 11-flavour Store.
    let layout = Layout::new_with_configuration(19, RAM_BITS, ORIGIN, node_cfg).unwrap();
    let desc = FamilyDescriptor::new(&layout, CYCLE_BITS, &entries, &exponents).unwrap();
    let (ids, _) = assert_descriptor_port_capacities(&desc, 0x3100);
    assert_eq!(ids, expected);

    // Aliased-carry lowest_address (`0x7fff_8000` -> consecutive `radix - 1` address chunks)
    // exercises `num_witness_cols > group.fields` and verifies the unmerged functional sizing law.
    let aliased_layout =
        Layout::new_with_configuration(19, RAM_BITS, 0x7fff_8000, node_cfg).unwrap();
    let aliased_desc =
        FamilyDescriptor::new(&aliased_layout, CYCLE_BITS, &entries, &exponents).unwrap();
    let (aliased_ids, saw_alias) = assert_descriptor_port_capacities(&aliased_desc, 0x3150);
    assert_eq!(aliased_ids, expected);
    assert!(
        saw_alias,
        "expected lowest_address 0x7fff_8000 to exercise witness_cols > group.fields"
    );
}

// keep: (c) real T26 Ethereum census cuts and a 10-class Bigint cut lower every occupied port family within PortProjectionCapacities
#[test]
fn real_t26_ethereum_cuts_and_ten_class_bigint_fit_declared_capacities() {
    use binary_jolt_arith::keccak::KeccakPartition;
    use binary_jolt_arith::straddle::Family as StraddleFamily;
    use binary_jolt_arith::FamilyKind;
    use binary_jolt_verifier::admission::descriptor::rows;
    use binary_jolt_verifier::admission::{Admission, DescriptorPolicy};
    use binary_jolt_verifier::bitz::bigint::BigintHeader;
    use binary_jolt_verifier::continuation::Role;
    use binary_jolt_verifier::key::{FamilyEntry, ProgramKey};
    use binary_jolt_verifier::preprocessing::VerifierPreprocessing;
    use binary_jolt_verifier::whir::WhirBits;
    use binary_jolt_verifier::HashSuite;

    let row = rows::scoped_eth_block_for(CONFIG, HashSuite::Sha3_256).unwrap();
    let admission = Admission::admit(DescriptorPolicy::release(), &row.encode()).unwrap();
    let key_bytes = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../binary-jolt-verifier/src/statement/bigint/shapes/block-key.bin"
    ));
    let key =
        ProgramKey::<WhirBits>::from_bytes_descriptor(&(), row.digest(), key_bytes, &admission)
            .unwrap();
    let pp = VerifierPreprocessing::committed(key, (), &admission);
    let meta = pp.program().metadata();
    let layout = Layout::new_with_configuration(
        meta.geometry.log_K_bytecode(),
        25,
        meta.lowest_address,
        meta.profile.configuration(),
    )
    .unwrap();
    let exp = |n: u64| {
        if n == 0 {
            0
        } else {
            (n.next_power_of_two().ilog2() as u8) + 1
        }
    };
    let native_for = |sponge: u64, loads: u64, stores: u64| {
        let exponents: Vec<u8> = FamilyEntry::exponent_slots(&meta.families)
            .map(|(entry, slot)| match FamilyKind::from_code(entry.kind) {
                Some(FamilyKind::Keccak) if slot == 1 => exp(sponge),
                Some(FamilyKind::StraddleLoad) => exp(loads),
                Some(FamilyKind::StraddleStore) => exp(stores),
                _ => 0,
            })
            .collect();
        FamilyDescriptor::new(&layout, CYCLE_BITS, &meta.families, &exponents).unwrap()
    };

    // Block 26437503 cut 2 (worst-case straddles + sponge + bigint).
    let cut2_records = BigintHeader {
        counts: [405_945, 167, 1_328, 166, 0, 0, 0, 0, 0, 0],
        integer_counts: [75_305, 0, 0, 13_216, 0, 36, 0, 2, 0, 0, 0, 0, 0],
    };
    let cut2_native = native_for(69_020, 1_158_746, 1_067_730);
    let cut2_families = row
        .check_joint_budget(&pp, &cut2_native, Role::Middle, &cut2_records)
        .unwrap()
        .families;
    let (ids2, _) = assert_descriptor_port_capacities(&cut2_families, 0x3200);
    for id in [
        RamPortPlan::keccak_family(KeccakPartition::Sponge),
        StraddleFamily::StraddleLoad.ram_port_id(),
        StraddleFamily::StraddleStore.ram_port_id(),
    ] {
        assert!(ids2.contains(&id), "cut 2 missing family {id}: {ids2:?}");
    }
    for c in 0u8..4 {
        let id = RamPortPlan::family(PortCall::Bigint(BigintFlavour::from_index(c).unwrap()));
        assert!(
            ids2.contains(&id),
            "cut 2 missing bigint class {c}: {ids2:?}"
        );
    }

    // All 10 Bigint classes + Keccak Sponge + StraddleLoad + StraddleStore in one T26 cut.
    let ten_class_records = BigintHeader {
        counts: [4_096, 512, 2_048, 256, 1_024, 128, 512, 64, 256, 32],
        integer_counts: [1_024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    };
    let ten_class_native = native_for(1_024, 4_096, 2_048);
    let ten_class_families = row
        .check_joint_budget(&pp, &ten_class_native, Role::First, &ten_class_records)
        .unwrap()
        .families;
    let (ids10, _) = assert_descriptor_port_capacities(&ten_class_families, 0x3300);
    assert_eq!(
        ids10.len(),
        13,
        "expected 10 bigint + sponge + 2 straddle: {ids10:?}"
    );
    for c in 0u8..10 {
        let id = RamPortPlan::family(PortCall::Bigint(BigintFlavour::from_index(c).unwrap()));
        assert!(
            ids10.contains(&id),
            "10-class cut missing bigint class {c}: {ids10:?}"
        );
    }
}
