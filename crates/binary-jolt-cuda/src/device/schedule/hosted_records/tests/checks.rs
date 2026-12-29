use super::*;

#[cfg(feature = "cuda")]
mod device {
    use super::device_fixtures::{host_shape, Case, MEMBERS, SINGLETONS, ZBC_CASES};
    use super::*;
    use crate::device::schedule::TailMode;
    use crate::device::{Device, DeviceTelemetry};
    use binary_jolt_transcript::schedule::EndState;

    // keep: (d) native Zbc rounds and endpoints reproduce the CPU prover transcript
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn native_zbc_hosted_records_match_the_cpu_recorder() {
        for (name, make) in ZBC_CASES {
            let mut shape = host_shape();
            let case = Case::new(make, &mut shape);
            let device = Device::new(0, &shape).unwrap();
            let ctx = device.begin().unwrap();
            let producer = HostedRecords::new(&ctx, &case.program).unwrap();
            let start = EndState::capture(&tape()).unwrap();
            let run = producer.run(&start, &case.values, TailMode::Graph).unwrap();
            case.check(&run, name);
        }
    }

    // keep: (c) the CUDA kernels replay the CPU hosted recorder in one graph launch
    #[test]
    #[ignore = "device suite: cargo nextest run --run-ignored only -p binary-jolt-cuda (5090 rental)"]
    fn hosted_records_match_the_cpu_recorder_on_device() {
        for (name, make) in MEMBERS.into_iter().chain(SINGLETONS) {
            let mut shape = host_shape();
            let case = Case::new(make, &mut shape);
            let device = Device::new(0, &shape).unwrap();
            let ctx = device.begin().unwrap();
            let producer = HostedRecords::new(&ctx, &case.program).unwrap();
            assert_eq!(
                producer.launches(TailMode::Graph).unwrap(),
                producer.launches(TailMode::PerRound).unwrap(),
                "{name}"
            );
            let start = EndState::capture(&tape()).unwrap();
            let before = DeviceTelemetry::local();
            let run = producer.run(&start, &case.values, TailMode::Graph).unwrap();
            let cold = DeviceTelemetry::local().since(before);
            assert!(cold.launches >= 1, "{name}: launches");
            assert_eq!(cold.graph_nodes, 0, "{name}: {}", cold.graph_nodes);
            case.check(&run, name);
            let before_warm = DeviceTelemetry::local();
            let warm_run = producer.run(&start, &case.values, TailMode::Graph).unwrap();
            let warm = DeviceTelemetry::local().since(before_warm);
            assert_eq!(warm_run, run, "{name}: warm");
            assert_eq!(warm.launches, cold.launches, "{name}: warm launches");
            assert_eq!(warm.graph_nodes, 0, "{name}: warm {}", warm.graph_nodes);
        }
    }
}

// keep: (b) Declared hosted record arena caps match RecordImage::lower_strict across every verifier record family (Keccak sponge/short and binary, all senders and non-senders).
#[test]
fn declared_hosted_record_caps_cover_every_verifier_record_family() {
    use super::projection::HostedRecordProjectionPlan;
    use crate::device::schedule::bytecode::projection::{hosted_groups_for, Family};
    use binary_jolt_arith::family::binary::{CarrylessRecord, GfRecord};
    use binary_jolt_arith::{Addon, Configuration, FamilyKind, Layout};
    use binary_jolt_prover::stages::link::binary::{gf, BinaryRecordTable};
    use binary_jolt_prover::stages::link::keccak::port_link::link_provers;
    use binary_jolt_verifier::bitz::bridge::weights::Omega;
    use binary_jolt_verifier::grinding::{PhaseNonces, PhaseTable, VectorVerifier};
    use binary_jolt_verifier::hosting::Hosting;
    use binary_jolt_verifier::key::FamilyEntry;
    use binary_jolt_verifier::stages::link::binary as verifier_binary;
    use binary_jolt_verifier::stages::link::binary::gf::RecordReduction;
    use binary_jolt_verifier::stages::link::keccak_port::link::EarlyLink;
    use binary_jolt_verifier::stages::link::keccak_port::KeccakPortRecord;
    use binary_jolt_verifier::stages::link::pointer::MirrorCoefficients;
    use binary_jolt_verifier::stages::router::cycles::ports::FlagLinkDraw;
    use binary_jolt_verifier::statement::FamilyDescriptor;

    let configuration = Configuration::RV64I
        .with(Addon::Xkeccak)
        .with(Addon::Zbc)
        .with(Addon::Xgf128);
    let entries = FamilyEntry::of(configuration);
    let r_bit = fields(3, 6);

    for (log_t, exponent) in [(10_usize, 1_u8), (12, 4), (12, 10), (26, 10), (26, 12)] {
        let layout = Layout::new_with_configuration(8, 12, 0, configuration).unwrap();
        let exponents: Vec<u8> = FamilyEntry::exponent_slots(&entries)
            .map(|(entry, _)| exponent.max(entry.n_min() + 1))
            .collect();
        let descriptor = FamilyDescriptor::new(&layout, log_t, &entries, &exponents).unwrap();
        let (_, _, ports) = descriptor.staged_ports().unwrap();
        let hosting = Hosting::for_staged_descriptor(&descriptor).unwrap();
        let groups = hosted_groups_for(&descriptor, &hosting, &ports).unwrap();
        let r_3 = fields(4, log_t);
        let r_5 = fields(5, log_t);

        let mut saw_sponge = false;
        let mut saw_short = false;
        let mut saw_cl = false;
        let mut saw_gf = false;
        let mut plan_shape = Shape::new(log_t as u32, 1, Vec::new());

        for group in &groups {
            match group.family {
                Family::Keccak(partition) => {
                    saw_sponge |= partition == KeccakPartition::Sponge;
                    saw_short |= partition == KeccakPartition::Short;
                    let declared =
                        HostedRecordProjectionPlan::member_caps(group, &descriptor).unwrap();
                    let _ =
                        HostedRecordProjectionPlan::declare(&mut plan_shape, group, &descriptor, 0)
                            .unwrap();
                    let shape = &descriptor
                        .keccak_ports()
                        .iter()
                        .find(|t| t.shape.partition() == partition)
                        .unwrap()
                        .shape;
                    let rounds = shape.record_bits();
                    let domain = 1_usize << rounds;
                    let segments = shape.cycle_segments();
                    let cycle_layout = shape.cycle_layout();
                    let block_cycles: Vec<usize> = segments
                        .blocks
                        .iter()
                        .map(|block| {
                            let cell = block.columns.start;
                            let (committed, chunk) = segments
                                .chunks
                                .iter()
                                .zip(cycle_layout.chunks())
                                .find(|(committed, _)| committed.contains(&cell))
                                .unwrap();
                            let digit = cell - committed.start + cycle_layout.first_digit();
                            digit << chunk.bits.start
                        })
                        .collect();
                    // Unused flags and untouched padding blocks can prune terms even at full live.
                    for (live, full) in [(1_usize, false), (domain, false), (domain, true)] {
                        let records: Vec<KeccakPortRecord> = (0..live)
                            .map(|i| KeccakPortRecord {
                                s12: [i as u64 + 1; 32],
                                flags: [i % 2 == 0, i % 2 == 1],
                                cycle: if full {
                                    block_cycles
                                        .get(i)
                                        .copied()
                                        .unwrap_or((i + 1) & ((1_usize << log_t) - 1))
                                } else {
                                    (i + 1) & ((1_usize << log_t) - 1)
                                },
                                bases: [(i + 1) & 0xfff, (i + 2) & 0xfff, (i + 3) & 0xfff],
                                increment: [i as u64 + 7; 25],
                            })
                            .collect();
                        let draw = FlagLinkDraw {
                            ports: fields(6, 3),
                            keep: field(7),
                            lane: field(8),
                            code: field(9),
                            r_link: fields(10, rounds),
                        };
                        let link = EarlyLink {
                            draw: &draw,
                            z_link: field(11),
                            weights: &[field(12), field(13)],
                            count: field(14),
                            r_bit: &r_bit,
                            r_3: &r_3,
                        };
                        let mut transcript = tape();
                        let phases = PhaseTable::for_phases([shape.record_phase()]).unwrap();
                        let mut vectors = VectorVerifier::planned(
                            PhaseNonces::default(),
                            phases.planned_phases(),
                        );
                        let (_, members) = link_provers(
                            shape,
                            &records,
                            &link,
                            field(15),
                            (&mut transcript, &mut vectors),
                        )
                        .unwrap();
                        assert_eq!(members.len(), declared.len());
                        for (index, (member, &caps)) in members.iter().zip(&declared).enumerate() {
                            let spec = member.device_spec().unwrap();
                            let image =
                                RecordImage::lower_strict(&spec, &group.degrees[index]).unwrap();
                            let actual = image.caps();
                            assert!(
                                caps.fits(actual),
                                "Keccak({partition:?}) log_t={log_t} exp={exponent} live={live} full={full} member={index}: actual {actual:?} exceeds declared {caps:?}",
                            );
                            let link_spec = match &spec {
                                HostedDeviceSpec::KeccakLink(link_spec) => Some(link_spec),
                                _ => None,
                            };
                            let link_spec = link_spec.unwrap();
                            let template_terms = link_spec.check.unwrap().0.check().terms();
                            let active_terms = link_spec.kernel.device_terms();
                            let full_words: usize = template_terms
                                .iter()
                                .map(|term| TERM_WORDS + term.factors.len())
                                .sum();
                            let active_words: usize = active_terms
                                .iter()
                                .map(|term| TERM_WORDS + term.factors.len())
                                .sum();
                            let full_aligned = full_words.next_multiple_of(JOB_WORDS);
                            let active_aligned = active_words.next_multiple_of(JOB_WORDS);
                            let pruned_meta = (full_aligned - active_aligned) / 4;
                            assert_eq!(
                                (actual.meta + pruned_meta, actual.scratch),
                                (caps.meta, caps.scratch),
                                "Keccak({partition:?}) log_t={log_t} exp={exponent} live={live} full={full} member={index}: meta/scratch mismatch after term pruning",
                            );
                            if live == domain {
                                let pruned_terms = template_terms.len() - active_terms.len();
                                assert_eq!(
                                    (actual.inputs + pruned_terms, actual.levels),
                                    (caps.inputs, caps.levels),
                                    "Keccak({partition:?}) log_t={log_t} exp={exponent} full={full} member={index}: full-live inputs/levels mismatch",
                                );
                            }
                            if full {
                                assert_eq!(
                                    actual, caps,
                                    "Keccak({partition:?}) log_t={log_t} exp={exponent} member={index}: full-support caps should be exact"
                                );
                            }
                        }
                    }
                }
                Family::Binary { kind } => {
                    saw_cl |= kind == FamilyKind::CarrylessMultiply.code();
                    saw_gf |= kind == FamilyKind::GfMultiply.code();
                    let declared =
                        HostedRecordProjectionPlan::member_caps(group, &descriptor).unwrap();
                    let _ =
                        HostedRecordProjectionPlan::declare(&mut plan_shape, group, &descriptor, 0)
                            .unwrap();
                    assert_eq!(declared.len(), 1);
                    let (entry_index, shape) = verifier_binary::shapes(&descriptor)
                        .unwrap()
                        .into_iter()
                        .enumerate()
                        .find(|(_, s)| s.kind() == kind)
                        .unwrap();
                    let rounds = shape.rounds();
                    let domain = 1_usize << rounds;
                    let rects = descriptor.binary()[entry_index].rects.clone();
                    let table = if shape.is_gf() {
                        let records: Vec<GfRecord> = (0..domain)
                            .map(|i| {
                                GfRecord::new(
                                    (i as u64) & ((1_u64 << log_t) - 1),
                                    (i % 3) as u8,
                                    [u128::from(i as u64 + 1), u128::from(i as u64 + 3)],
                                    11,
                                )
                                .unwrap()
                            })
                            .collect();
                        BinaryRecordTable::gf(&records, &shape).unwrap()
                    } else {
                        let records: Vec<CarrylessRecord> = (0..domain)
                            .map(|i| {
                                CarrylessRecord::new(
                                    (i as u64) & ((1_u64 << log_t) - 1),
                                    (i % 3) as u8,
                                    i as u64 + 1,
                                    i as u64 + 3,
                                )
                                .unwrap()
                            })
                            .collect();
                        BinaryRecordTable::carryless(&records, &shape).unwrap()
                    };
                    let mirror = fields(16, MirrorCoefficients::draws(shape.pointer()));
                    let reduction = RecordReduction::new(
                        shape.clone(),
                        rects.clone(),
                        domain,
                        (&r_bit, &r_3, &r_5),
                        (Omega::default(), field(17), field(18)),
                        ZERO,
                        fields(19, rounds),
                        &mirror,
                    )
                    .unwrap();
                    let member = gf::member(&reduction, &table).unwrap();
                    let spec = member.device_spec().unwrap();
                    let image = RecordImage::lower_strict(&spec, &group.degrees[0]).unwrap();
                    let actual = image.caps();
                    assert!(
                        declared[0].fits(actual),
                        "Binary({kind}) log_t={log_t} exp={exponent}: actual {actual:?} exceeds declared {:?}",
                        declared[0],
                    );
                    assert_eq!(
                        (actual.meta, actual.scratch),
                        (declared[0].meta, declared[0].scratch),
                        "Binary({kind}) log_t={log_t} exp={exponent}: meta/scratch should be exact",
                    );

                    let bits = [ZERO; 6];
                    let zero = vec![ZERO; log_t];
                    let zero_mirror = vec![ZERO; mirror.len()];
                    let fused_reduction = RecordReduction::new(
                        shape.clone(),
                        rects,
                        domain,
                        (&bits, &zero, &zero),
                        (Omega::default(), ZERO, ZERO),
                        ZERO,
                        vec![ZERO; rounds],
                        &zero_mirror,
                    )
                    .unwrap();
                    let fused = gf::member(&fused_reduction, &table).unwrap();
                    let spec = fused.device_spec().unwrap();
                    let image = RecordImage::lower_strict(&spec, &group.degrees[0]).unwrap();
                    assert!(declared[0].fits(image.caps()));
                    assert_eq!(image.caps().meta, declared[0].meta);
                }
                _ => {}
            }
        }
        assert!(saw_sponge && saw_short && saw_cl && saw_gf);
    }
}
