use super::{occupied, proof, strict_shape_for, HashSuite, Occupied};
use crate::backend::{ProofBinding, ProofExecution};
use crate::device::schedule::bigint::{stage_resident_bigint_slots, BigintPortLayout};
use crate::device::{GpuError, OpError, ProofContext};
use crate::CudaBackend;
use binary_jolt_prover::prover::bigint::admit_advised_for_test;
use binary_jolt_prover::prover::ProvingBackend;
use binary_jolt_prover::state::ProofScope;
use binary_jolt_verifier::verifier::{verify, VerifyRequest};
use std::sync::{Arc, PoisonError};

pub(super) fn check(suite: HashSuite) {
    let advice_bytes = [0u8; 8];
    let Occupied {
        pre,
        statement,
        witness,
        cpu_proof,
        plan,
    } = occupied(suite);
    let checked = proof::inspect_checked(&cpu_proof, pre.verifier(), &statement).unwrap();
    let shape = plan.shape();
    let bitz_layouts = shape.bitz_layouts_for(checked.families()).unwrap();
    assert!(bitz_layouts.fault_slot().is_some());
    let bigint_ports = shape.bigint_ports_for(checked.families()).unwrap();
    let ported_count = checked
        .families()
        .bigint_placement()
        .unwrap()
        .ported()
        .count();
    assert!(!bigint_ports.staged_views.is_empty());
    let cycles_layout = bigint_ports.cycles.as_ref().unwrap();
    assert_eq!(cycles_layout.num_classes, ported_count);
    let single_shape = strict_shape_for(&pre, &checked, true).unwrap();
    let single_ports = single_shape.bigint_ports_for(checked.families()).unwrap();
    assert!(!single_ports.staged_views.is_empty());
    assert_eq!(
        single_ports.cycles.as_ref().unwrap().num_classes,
        ported_count
    );
    let mem_layouts = shape.memory_layouts_for(checked.families());
    assert!(mem_layouts.covers_hosted_ports(&checked));
    assert!(mem_layouts.declared_records());
    assert!(!checked.port_links().flags.is_empty() && !checked.port_links().classes.is_empty());
    assert!(shape
        .router_layouts_for(checked.families())
        .cycles
        .is_some());

    let backend = CudaBackend::backed(shape).unwrap();
    let session = plan.session(&backend).unwrap();
    assert!(session.stage_image(&pre));

    let (checked, witness_admission) =
        admit_advised_for_test(&pre, &statement, &witness, &advice_bytes).unwrap();
    let (family_witness, _) = witness_admission.family_for_test().unwrap();
    let proof_scope = ProofScope::fixture().unwrap();
    let _ = session
        .begin_strict_release_cut(checked.families().clone())
        .unwrap();
    assert!(ProvingBackend::promote_bigint_resident(
        &session,
        &checked,
        proof_scope,
        family_witness,
    )
    .is_err());
    drop(session);
    let reopened = plan.session(&backend).unwrap();
    drop(reopened);

    let _ = verify(VerifyRequest::required_bytes(
        pre.verifier(),
        &statement,
        &cpu_proof,
    ))
    .unwrap();
}

pub(super) fn check_staged_views_release_while_promoted_is_held() {
    let Occupied {
        pre,
        statement,
        witness,
        plan,
        ..
    } = occupied(HashSuite::Sha3_256);
    let (checked, witness_admission) =
        admit_advised_for_test(&pre, &statement, &witness, &[0u8; 8]).unwrap();
    let (family_witness, admitted_rows) = witness_admission.family_for_test().unwrap();
    let shape = plan.shape();
    let bigint_ports = shape.bigint_ports_for(checked.families()).unwrap();
    assert!(!bigint_ports.staged_views.is_empty());

    let backend = CudaBackend::backed(shape).unwrap();
    let session = plan.session(&backend).unwrap();
    let proof_scope = ProofScope::fixture().unwrap();
    let _ = session
        .begin_strict_release_cut(checked.families().clone())
        .unwrap();
    let binding = Arc::new(ProofBinding {
        ram_ports: Default::default(),
        compact_ports: Default::default(),
        proof: 0,
        diagnostic: session.diagnostic(),
        admission: Arc::downgrade(checked.shared_io()),
        rows: Some(Arc::downgrade(admitted_rows)),
        thread: std::thread::current().id(),
        program: *checked.preprocessing().program().binding_digest(),
        history: Arc::downgrade(&session.proofs),
    });
    {
        let mut history = session
            .proofs
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        history.proofs.push(ProofExecution {
            session: session.session_id(),
            proof: 0,
            cut: None,
            scope: None,
            integer: true,
            image: false,
            diagnostic: binding.diagnostic,
            events: Vec::new(),
        });
        history.bindings.push(Arc::downgrade(&binding));
    }
    assert!(session
        .stage_host_bigint_views(&checked, proof_scope, family_witness)
        .unwrap()
        .is_some());
    let promoted =
        ProvingBackend::promote_bigint_resident(&session, &checked, proof_scope, family_witness)
            .unwrap()
            .unwrap();
    let held_session = session.resident_bigint_session(proof_scope).unwrap();

    // Before memory.bytecode releases resident bigint views, every staged view table is still held.
    let ctx = session.context();
    let fields = ctx.reserve(bigint_ports.prefix_fields, 1).unwrap();
    stage_resident_bigint_slots(&session, proof_scope, fields, 0, 1, 0).unwrap();
    session.clear_attached_bigint(Some(ProofScope::fixture().unwrap()));
    assert!(matches!(
        ctx.reserve(bigint_ports.prefix_fields, 1),
        Err(GpuError::Op(OpError::Taken { .. }))
    ));
    for slot in &bigint_ports.staged_views {
        assert!(matches!(
            ctx.reserve(slot.headers, 1),
            Err(GpuError::Op(OpError::Taken { .. }))
        ));
    }

    // Releasing resident bigint at the end of memory.bytecode must free all four staged view
    // tables even while both the promoted ResidentBigintSource and a strong session Arc remain alive.
    session.clear_resident_bigint();
    assert!(held_session.views().is_empty());
    drop(ctx.reserve(bigint_ports.prefix_fields, 1).unwrap());
    reserve_staged_views(ctx, bigint_ports);
    drop((promoted, held_session, binding));
}

fn reserve_staged_views(ctx: &ProofContext, bigint_ports: &BigintPortLayout) {
    assert!(!bigint_ports.staged_views.is_empty());
    for slot in &bigint_ports.staged_views {
        let headers = ctx.reserve(slot.headers, 1).unwrap();
        let old = ctx.reserve(slot.old, 1).unwrap();
        let deltas = ctx.reserve(slot.deltas, 1).unwrap();
        let fault = ctx.reserve(slot.fault, 1).unwrap();
        drop((headers, old, deltas, fault));
    }
}
