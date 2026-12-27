use super::super::mixed::{plans, Scenario};
use super::super::{ReplayColumns, TRACE_COLUMNS};
use super::*;
use crate::device::MEMORY_VALUE;
use std::error::Error;

#[expect(
    clippy::unwrap_used,
    reason = "test trace creates an authentic proof scope"
)]
fn fixture_identity() -> HistoryIdentity {
    use binary_jolt_prover::plane::WitnessTraceRef;
    use binary_jolt_prover::state::BinaryProofState;
    use binary_jolt_prover::test_programs::{program_fixture, Program};
    use binary_jolt_verifier::HashSuite;

    let (_, _, witness) = program_fixture(Program::CountingLoop, 6);
    let proof = match witness.trace() {
        WitnessTraceRef::Narrow(t) => BinaryProofState::for_witness(t).unwrap().proof_scope(),
        WitnessTraceRef::Wide(t) => BinaryProofState::for_witness(t).unwrap().proof_scope(),
    };
    HistoryIdentity {
        proof,
        cut: 1,
        generation: 1,
        statement: [1; 32],
        program: [2; 32],
        descriptor: [3; 32],
        suite: HashSuite::Sha3_256,
        incoming: [4; 32],
        lowest_address: 0,
        address_bits: 8,
        log_t: 9,
    }
}

// keep: (e) A packed last field does not determine how many incoming words were admitted.
#[test]
fn incoming_extent_is_part_of_the_image() -> Result<(), Box<dyn Error>> {
    let mut shape = Shape::new(9, 1, Vec::new());
    let a = shape.table(128, 0..=MEMORY_VALUE)?;
    let b = shape.table(128, 0..=MEMORY_VALUE)?;
    let ctx = ProofContext::unsubmitted(&shape)?;
    let table = ctx.reserve(a, 128)?;
    let even = IncomingImage::new(table.clone(), 256)?;
    assert!(even.matches(&even.clone()));
    assert!(!even.matches(&IncomingImage::new(table.clone(), 255)?));
    assert!(!even.matches(&IncomingImage::new(ctx.reserve(b, 128)?, 256)?));
    assert!(IncomingImage::new(table.clone(), 254).is_err());
    assert!(IncomingImage::new(table, 257).is_err());
    Ok(())
}

// keep: (e) Same-shaped replay attempts cannot exchange the index, raw delays or native columns.
#[test]
fn outer_checks_every_replay_lease() -> Result<(), Box<dyn Error>> {
    let mut shape = Shape::new(9, 1, Vec::new());
    let a = shape.table(512, 0..=MEMORY_VALUE)?;
    let b = shape.table(512, 0..=MEMORY_VALUE)?;
    let columns = (0..2 * TRACE_COLUMNS)
        .map(|_| shape.table::<u64>(512, 0..=MEMORY_VALUE))
        .collect::<Result<Vec<_>, _>>()?;
    let ctx = ProofContext::unsubmitted(&shape)?;
    let index = ctx.reserve(a, 512)?;
    let retry = ctx.reserve(b, 512)?;
    let words = columns
        .into_iter()
        .map(|id| ctx.reserve(id, 512))
        .collect::<Result<Vec<_>, _>>()?;
    let (original, other) = words.split_at(TRACE_COLUMNS);
    let first = ReplayColumns::capture(&index, original)?;
    let second = ReplayColumns::capture(&retry, other)?;
    assert!(first.matches(&index, original));
    assert!(second.matches(&retry, other));
    assert!(!first.matches(&retry, original));
    for i in 0..TRACE_COLUMNS {
        let mut swapped = original.to_vec();
        swapped[i] = other[i].clone();
        assert!(!first.matches(&index, &swapped));
    }
    Ok(())
}

// keep: (b) An unsubmitted retry can reclaim every stale address, never the prior invocation.
#[test]
fn reservation_reuse_before_scatter() -> Result<(), Box<dyn Error>> {
    let (_, plan) = plans(8, Scenario::Mixed)?;
    let mut shape = Shape::new(9, 1, Vec::new());
    let layout = plan.declare(&mut shape, MEMORY_VALUE + 1)?;
    let ctx = ProofContext::unsubmitted(&shape)?;
    let id = fixture_identity();
    let first = layout.reserve(&ctx, id)?;
    let addresses =
        |r: &ReplayTargets<'_>| r.scatter_tables().iter().map(address).collect::<Vec<_>>();
    let prior = addresses(&first);
    let token = first.invocation();
    let order = first.ordering();
    drop(first);
    assert!(layout.reserve(&ctx, id).is_err());
    drop(order);
    let retry = layout.reserve(&ctx, id)?;
    assert_eq!(addresses(&retry), prior);
    assert_ne!(retry.invocation(), token);
    Ok(())
}

// keep: (e) Matching proof metadata cannot authorize a different replay's receipt or payload.
#[test]
fn retries_cannot_exchange_receipts_or_same_width_keccak_tables() -> Result<(), Box<dyn Error>> {
    let mut shape = Shape::new(9, 1, Vec::new());
    let (_, plan) = plans(8, Scenario::Mixed)?;
    let a = plan.clone().declare(&mut shape, MEMORY_VALUE + 1)?;
    let b = plan.declare(&mut shape, MEMORY_VALUE + 1)?;
    let ctx = ProofContext::unsubmitted(&shape)?;
    let id = fixture_identity();
    let first = a.reserve(&ctx, id)?;
    let retry = b.reserve(&ctx, id)?;
    assert_ne!(first.receipt.invocation, retry.receipt.invocation);
    for (left, right) in first.families.iter().zip(&retry.families) {
        if let (FamilyHistory::Keccak(k), FamilyHistory::Keccak(other)) = (left, right) {
            let (h, p) = k.tables(id)?;
            let (other_h, other_p) = other.tables(id)?;
            assert_eq!((h.len(), p.len()), (other_h.len(), other_p.len()));
            k.check(&first.receipt, address(h), address(p))?;
            for (receipt, headers, words) in [
                (&retry.receipt, h, p),
                (&first.receipt, other_h, p),
                (&first.receipt, h, other_p),
            ] {
                assert!(k.check(receipt, address(headers), address(words)).is_err());
            }
            let other_id = HistoryIdentity {
                generation: 2,
                ..id
            };
            assert!(k.tables(other_id).is_err());
            let completion = &first.receipt.completion.lease;
            assert!(k.completion().lease.same_claim(completion));
            assert!(k.failure().lease.same_claim(&first.receipt.fault.lease));
        }
    }
    Ok(())
}

// keep: (b) empty and mixed Xbigint classes reserve logical-zero tables with backing leases, omit empty directory payloads, and evaluate z_link to zero
#[test]
fn empty_and_mixed_bigint_classes_reserve_and_attach() -> Result<(), Box<dyn Error>> {
    use crate::device::schedule::bigint::cycles::{
        eval_class_link_target, split_eq_fields, MAX_ROUND_BLOCKS,
    };
    use crate::device::schedule::bigint::view::ResidentBigintPortView;
    use binary_jolt_arith::family::capacity::{RecordEntries, RecordEntry, RecordType};
    use binary_jolt_arith::{Addon, Configuration};
    use binary_jolt_isa::BigintFlavour;
    use binary_jolt_prover::test_programs::{program_fixture_under, Program};
    use binary_jolt_verifier::bitz::bigint::BigintHeader;
    use binary_jolt_verifier::bitz::piop::BIGINT_CLASSES;
    use binary_jolt_verifier::program::ProgramMode;
    use binary_jolt_verifier::statement::CheckedInputs;
    use jolt_field::Zero;

    let (statement, pp, witness) = program_fixture_under(
        Program::CountingLoop,
        6,
        ProgramMode::Committed,
        Configuration::RV64I.with(Addon::Xbigint),
    );
    let log_t = u32::from(witness.trace_exponent()?.get());
    let bits = witness.layout().log_K_ram();
    let id = HistoryIdentity {
        log_t,
        address_bits: bits as u32,
        ..fixture_identity()
    };
    let mul = BigintFlavour::from_index(0).ok_or_else(invalid)?;
    let inv = BigintFlavour::from_index(1).ok_or_else(invalid)?;

    for case in [[(mul, 4u32, 2u32), (inv, 4, 0)], [(mul, 4, 0), (inv, 2, 0)]] {
        let mut counts = [0u64; BIGINT_CLASSES];
        for (fl, cap, _) in case {
            counts[usize::from(fl.index())] = u64::from(cap);
        }
        let entries = case
            .into_iter()
            .map(|(fl, cap, live)| RecordEntry::new(RecordType::Bigint(fl), cap, Some(live)))
            .collect::<Result<Vec<_>, _>>()?;
        let checked = CheckedInputs::of_statement(
            pp.verifier(),
            &statement,
            witness.trace_exponent()?,
            bits as u8,
            witness.final_pc(),
        )?
        .with_key_bigint_counts(BigintHeader {
            counts,
            integer_counts: Default::default(),
        })?
        .with_record_entries(RecordEntries::new(entries)?)?;
        let plan = checked.port_plan();
        let geometry = checked.port_families();
        let placed: Vec<_> = checked
            .families()
            .bigint_placement()
            .ok_or_else(invalid)?
            .ported()
            .collect();
        assert_eq!(placed.len(), 2);
        assert_eq!(plan.families().len(), 2);

        let mut populations = Vec::new();
        for (slot, (f, &(_, _, live))) in plan.families().iter().zip(&case).enumerate() {
            for flag in f.lowering.active_flavours() {
                populations.push(Population {
                    family: slot,
                    flag,
                    live: live as usize,
                });
            }
        }
        let replay = ReplayPlan::new(log_t, bits, plan, geometry, &populations)?;
        let mut shape = Shape::new(log_t, 1, Vec::new());
        let layout = replay.declare(&mut shape, MEMORY_VALUE + 1)?;
        let max_rec_log = placed
            .iter()
            .map(|c| c.ports().map_or(0, |t| t.capacity_log() as usize))
            .max()
            .unwrap_or(0);
        let id_rbit = shape.table::<F128>(6, 0..=0)?;
        let id_rlink = shape.table::<F128>(max_rec_log.max(1), 0..=0)?;
        let id_ralpha = shape.table::<F128>(3, 0..=0)?;
        let id_eq = shape.table::<F128>(split_eq_fields(max_rec_log), 0..=0)?;
        let id_part = shape.table::<F128>(MAX_ROUND_BLOCKS, 0..=0)?;
        let id_out = shape.table::<F128>(1, 0..=0)?;

        let ctx = ProofContext::backed(&shape)?;
        let targets = layout.reserve(&ctx, id)?;
        ctx.zero_table(&targets.failure_latch())?;
        assert_eq!(targets.families.len(), placed.len());
        let r_bit = DeviceTable::from_host(&ctx, id_rbit, &[F128::from_raw(3); 6])?;

        for (slot, (class, family)) in placed.iter().zip(&targets.families).enumerate() {
            let live = class.live() as usize;
            let tiles = class.ports().ok_or_else(invalid)?;
            let FamilyHistory::Bigint {
                headers,
                old,
                deltas,
            } = family
            else {
                return Err(invalid().into());
            };
            assert_eq!(headers.len(), 4 * live);
            assert_eq!(old.len(), live * tiles.bases().len() * tiles.words());
            assert_eq!(deltas.len(), live * tiles.words());
            assert_eq!(targets.directory.leases[slot].is_some(), live != 0);
            let row = targets.directory.streams.families[slot];
            assert_eq!(row.live, live as u32);
            if live == 0 {
                assert_eq!((row.headers, row.old, row.deltas), (0, 0, 0));
            }
            let view = ResidentBigintPortView::from_history(
                id,
                targets.invocation(),
                class,
                family.clone(),
                targets.failure_latch(),
            )?;
            assert_eq!(view.live(), live);
            if live == 0 {
                let r_link = (view.record_log() != 0)
                    .then(|| {
                        DeviceTable::from_host(
                            &ctx,
                            id_rlink,
                            &vec![F128::from_raw(5); view.record_log()],
                        )
                    })
                    .transpose()?;
                let reg_alphas = DeviceTable::from_host(
                    &ctx,
                    id_ralpha,
                    &vec![F128::from_raw(7); view.port_count()],
                )?;
                let target = eval_class_link_target(
                    &ctx,
                    id,
                    targets.invocation(),
                    &view,
                    &r_bit,
                    r_link.as_ref(),
                    &reg_alphas,
                    id_eq,
                    id_part,
                    id_out,
                )?;
                assert_eq!(target, F128::zero());
            }
        }
    }
    Ok(())
}
