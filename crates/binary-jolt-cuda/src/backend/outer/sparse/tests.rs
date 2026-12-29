use std::error::Error;

use binary_jolt_arith::integer::placement::RecordPlacement;
use binary_jolt_verifier::transcript::BinaryJoltTranscript;

use super::*;
use crate::device::encoding::limbs;

// keep: (c) placed DIV and REM must match the CPU prover with no Raw M table.
#[test]
#[ignore = "requires a CUDA device"]
#[expect(
    unsafe_code,
    reason = "the CUDA sparse test submits checked arena descriptors to the device launcher"
)]
fn native_bitz_mixed_sparse() -> Result<(), Box<dyn Error>> {
    use crate::bitz::aux_reduce::records_projection::{split_catalogue, PlacedM};
    use crate::bitz::compact::test_support::{B, SOURCE};
    use crate::bitz::compact::RecordMetadata;
    use crate::device::schedule::{cuda_memcpy_async, MEMCPY_DEVICE_TO_DEVICE, SUCCESS};
    use crate::device::Device;
    use binary_jolt_arith::{Addon, Configuration, Layout};
    use binary_jolt_integer::Modulus;
    use binary_jolt_prover::bitz::{piop::Witness, sparse::fixture_members};
    use binary_jolt_verifier::bitz::exponent::claims::{BitClaim, ClaimKind, TensorTerm};
    use binary_jolt_verifier::bitz::leaves::{compile, BoundPiece};
    use binary_jolt_verifier::bitz::piop::RecordCounts;
    use binary_jolt_verifier::bitz::plan::plan_bigint_records;
    use binary_jolt_verifier::bitz::prepared::PinnedArithmetic;
    use binary_jolt_verifier::bitz::sparse::{SparseGeometry, SparsePrologue};
    use jolt_transcript::{KeepChallenges, ScriptedTranscript, TranscriptEvent};

    let mut counts = RecordCounts::default();
    for (opcode, n) in [
        (MOpcode::DIV, 257),
        (MOpcode::DIVU, 1),
        (MOpcode::REM, 257),
        (MOpcode::REMW, 1),
    ] {
        counts[opcode as usize] = n;
    }
    let plan = plan_bigint_records(&counts, &B, 16)?.ok_or(BitzError::Shape)?;
    let integer = IntegerLayout::from_bigint_plan(&counts, &B, &plan.layout)?;
    let native = Layout::new_with_configuration(4, 5, 0, Configuration::RV64I.with(Addon::M))?;
    let placement = RecordPlacement::new(&native, 16, &counts, &[])?;
    let mut shape = Shape::new(16, 1, Vec::new());
    let metadata =
        Modulus::new((1 << 118) - 5)?.with_proof_prime(|fq| RecordMetadata::new(&fq, &integer))?;
    let pinned = PinnedArithmetic::from_layout(integer.clone(), plan.clone())?;
    let (windows, count) = split_catalogue(&integer, &plan)?;
    let catalogue = Catalogue {
        compact: CompactLayout::new(&integer)?,
        plan: &plan,
        classes: &pinned.leaves.combined_classes,
        windows: &windows,
    };
    let layout = FoldedRecordLayout::declare_placed(&mut shape, &metadata, count)?;
    let (advice, classes) = layout.placed_classes(&placement)?;
    let fields = layout.placed_slab_fields(SOURCE.trace_rows)?;
    let active = placement.live() as usize + 1;
    assert_eq!(
        fields * 16,
        advice + ((active - 1) * 8).next_multiple_of(256)
    );
    let mut slab = vec![0u64; fields * 2];
    let mut rows = vec![[0u64; 4]; active];
    let mut trace = [(); 4].map(|()| vec![0u64; active]);
    let mut witness = Witness::default();
    let mut first = 0;
    for &(opcode, live, pointer) in &classes {
        assert_eq!(live as u64, counts[opcode as usize]);
        let r = opcode.encode(12347, 71);
        witness.records[opcode as usize] = vec![r; live];
        let digit = |v: u8| (1_u64 << v) >> 1;
        for i in 0..live {
            let cycle = first + i + 1;
            rows[cycle][1] = digit(r.position & 7) << 2
                | digit(r.position >> 3) << 9
                | (u64::from(r.keys_differ) << 16);
            for (word, value) in trace.iter_mut().zip([r.rs1, r.rs2, 0xb, r.rd ^ 0xb]) {
                word[cycle] = value;
            }
            let slot = pointer + i * 4;
            slab[slot / 8] |= (cycle as u64) << (8 * (slot % 8));
            slab[advice / 8 + first + i] = r.advice;
        }
        first += live;
    }
    let (gpu, state, arena, native, native_fault, slab_ptr, rows_ptr) = {
        let mut words = vec![0u64; 8];
        let mut append = |data: &[u64]| {
            let start = words.len();
            words.extend_from_slice(data);
            start * size_of::<u64>()
        };
        let slab_at = append(&slab);
        let rows_at = append(rows.as_flattened());
        let trace_at = trace.each_ref().map(|v| append(v));
        words.resize(words.len().next_multiple_of(2), 0);
        let words = words
            .as_chunks::<2>()
            .0
            .iter()
            .copied()
            .map(from_limbs)
            .collect::<Vec<_>>();
        let id = shape.table(words.len(), OUTER..=OUTER)?;
        let arena = shape.table(1 << 20, OUTER..=OUTER)?;
        let gpu = Device::new(0, &shape)?.begin()?;
        let state = DeviceTable::from_host(&gpu, id, &words)?;
        let address = |at| state.device().wrapping_byte_add(at).addr() as u64;
        let fault = address(0);
        let native = PlacedM::new(
            address(slab_at),
            advice,
            address(rows_at),
            trace_at.map(address),
            [66, 73, 64, 65, 80],
            active,
            fault,
        )?;
        let ptrs = [address(slab_at), address(rows_at)];
        (gpu, state, arena, native, fault, ptrs[0], ptrs[1])
    };
    let mut terminal = Terminal::new(native_fault + 16, SOURCE)?;
    let point: [[u64; 2]; MAX_ROUNDS] = std::array::from_fn(|i| [i as u64 + 3, 7]);
    let level = plan.schedule.levels.first().ok_or(BitzError::Shape)?;
    let tensor = TensorTerm {
        table: 0,
        rows: (0..level.rows())
            .map(|i| F128::from_raw((i as u128 + 17).pow(3)))
            .collect(),
        columns: (0..level.column_log())
            .map(|i| F128::from_raw(u128::from(i) + 43))
            .collect(),
    };
    let claim = BitClaim {
        kind: ClaimKind::LeftLeaf,
        level: 0,
        terms: vec![tensor.clone()],
        value: F128::default(),
    };
    let oracle = compile(&integer, &plan.schedule.levels, &[claim])?;
    let pieces: Vec<_> = oracle.claims()[0]
        .pieces()
        .iter()
        .filter(|p| matches!(p.class, PieceClass::Quotient(_) | PieceClass::Gap(_)))
        .enumerate()
        .map(|(i, piece)| BoundPiece {
            piece: piece.clone(),
            value: F128::from_raw(i as u128 + 7),
        })
        .collect();
    let geometry = SparseGeometry::new(&integer, pieces.len(), None)?;
    let mut transcript = ScriptedTranscript::scripted_by(
        BinaryJoltTranscript::new_with_seed(&[0; 32].into(), &0_u64, [0; 32]),
        KeepChallenges,
    );
    let prologue = SparsePrologue::draw(&integer, &geometry, pieces.iter(), &mut transcript)?;
    let source: Vec<_> = transcript
        .events()
        .iter()
        .flat_map(|event| match event {
            TranscriptEvent::Challenges(values) => values.as_slice(),
            _ => &[],
        })
        .copied()
        .collect();
    assert_eq!(source.len(), geometry.prologue_draws(None));
    let mut ranges = geometry.member_draws();
    let mut first = 0;
    let cpu_members = fixture_members(&prologue, &witness)?;
    assert_eq!(prologue.members().len(), classes.len());
    for (ordinal, ((spec, &(opcode, live, pointer)), mut cpu)) in prologue
        .members()
        .iter()
        .zip(&classes)
        .zip(cpu_members)
        .enumerate()
    {
        assert_eq!(spec.opcode(), opcode);
        assert!(native.contains_class(slab_ptr, fields, first, pointer as u64, live as u64));
        let (shape, range) = ranges.next().ok_or(BitzError::Shape)?;
        let member = descriptor(shape)?;
        let factors = FactorPlan::new(ordinal, opcode, member, &catalogue)?;
        let pieces: Vec<_> = pieces.iter().filter(|p| {
            matches!(p.piece.class, PieceClass::Quotient(op) | PieceClass::Gap(op) if op == opcode)
        }).collect();
        let draws = &source[range];
        let mut input = vec![
            from_limbs([terminal.ticket, terminal.source]),
            from_limbs([terminal.generation, native_fault]),
            from_limbs([ordinal as u64, slab_ptr]),
            from_limbs([rows_ptr, draws.len() as u64]),
        ];
        input.extend_from_slice(draws);
        if !pieces.is_empty() {
            assert_eq!(pieces.len(), 2);
            input.push(from_limbs(factors.pieces));
            input.extend(pieces.iter().map(|p| p.value));
            input.extend_from_slice(&tensor.rows);
            input.extend_from_slice(&tensor.columns);
        }
        assert_eq!(input.len(), factors.input_len(member));
        let lengths = factors.lengths(member);
        let end = spec.degrees().len();
        let mut expected_replies = Vec::with_capacity(end + 1);
        let mut running_claim = cpu.input_claim();
        for (round, &degree) in spec.degrees().iter().enumerate() {
            let bind = (round > 0).then(|| from_limbs(point[round - 1]));
            let poly = cpu.prove_round(bind, round, running_claim)?;
            let mut reply = [F128::default(); NODES];
            for (i, slot) in reply[..=degree].iter_mut().enumerate() {
                *slot = poly.evaluate(F128::from_raw(i as u128));
            }
            expected_replies.push(reply);
            running_claim = poly.evaluate(from_limbs(point[round]));
        }
        cpu.finish_rounds(from_limbs(point[end - 1]))?;
        let mut finish_reply = [F128::default(); NODES];
        let cpu_endpoints = cpu.output_claims()?;
        finish_reply[..cpu_endpoints.len()].copy_from_slice(&cpu_endpoints);
        expected_replies.push(finish_reply);

        let reply_len = (end + 1) * NODES;
        let mut data = vec![F128::from_raw(u128::MAX); reply_len];
        let prologue_at = data.len();
        data.extend_from_slice(&input);
        let point_at = data.len();
        data.extend(point[..end].iter().copied().map(from_limbs));
        data.push(F128::default());
        data.extend((0..=end).map(|round| from_limbs([terminal.ticket, round as u64])));
        let offsets = lengths.map(|len| {
            let start = data.len();
            data.resize(start + len, F128::from_raw(u128::MAX));
            start
        });
        let scratch = DeviceTable::from_host(&gpu, arena, &data)?;
        let address = |index: usize| {
            scratch
                .device()
                .wrapping_byte_add(index * size_of::<F128>())
                .addr() as u64
        };
        let make_args = |round: u64, op: u64, work: usize| {
            let mut pointers = offsets.map(address);
            pointers[0] = address(point_at);
            pointers[7] = address(round as usize * NODES);
            let mut args = Args {
                pointers,
                member,
                tiles: work.div_ceil(THREADS) as u64,
                history: lengths[4] as u64,
                round,
                op,
                point,
                dummy: raw_record(if member[0] == 2 {
                    Record::default()
                } else {
                    opcode.dummy()
                }),
            };
            args.point[0] = [address(prologue_at), input.len() as u64];
            args.point[1] = [ordinal as u64, 0];
            args
        };
        let work = if member[0] == 2 { lengths[2] } else { live + 1 };
        let mut packets = vec![make_args(0, 4, 1), make_args(0, 0, work)];
        for (round, degree) in spec
            .degrees()
            .iter()
            .copied()
            .map(Some)
            .chain([None])
            .enumerate()
        {
            let _ = run_step(
                member,
                degree,
                spec.endpoint_shape().values().len(),
                round,
                |op, work| {
                    packets.push(make_args(round as u64, op, work));
                    Ok::<_, OuterError>(())
                },
            )?;
        }
        for args in &packets {
            gpu.launch(
                "BitZ placed sparse fixture",
                [&scratch, &state].into_iter(),
                |stream| {
                    // SAFETY: the arena spans the generated plans, one draw receipt per round and all reply slots.
                    unsafe {
                        let receipt = point_at + end;
                        let status = cuda_memcpy_async(
                            address(receipt) as *mut _,
                            address(receipt + 1 + args.round as usize) as *const _,
                            size_of::<F128>(),
                            MEMCPY_DEVICE_TO_DEVICE,
                            stream,
                        );
                        if status != SUCCESS {
                            return status;
                        }
                        joint::binary_jolt_launch_bitz_sparse_placed(
                            stream,
                            &raw const *args,
                            &raw const native,
                            first,
                            pointer as u64,
                            &raw const terminal,
                            &raw const factors,
                        )
                    }
                },
            )?;
        }
        let replies = scratch.read_prefix(reply_len)?;
        for args in packets.iter().filter(|args| matches!(args.op, 2 | 3)) {
            let at = args.round as usize * NODES;
            assert_eq!(
                &replies[at..at + NODES],
                &expected_replies[args.round as usize],
                "{opcode:?} {}",
                args.round
            );
        }
        let receipt = state
            .read_prefix(4)?
            .into_iter()
            .flat_map(limbs)
            .collect::<Vec<_>>();
        assert_eq!(receipt[0], 0);
        terminal.completed += 1;
        terminal.publish(ordinal + 1, native_fault, receipt[2..].try_into()?, ())?;
        first += live as u64;
    }
    assert!(ranges.next().is_none());
    Ok(())
}
