#![expect(
    clippy::unwrap_used,
    reason = "the pinned guest fixture and witness admission must succeed"
)]

#[expect(dead_code, reason = "the shared fixture supports other guest programs")]
mod fixture {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/support/keccak.rs"
    ));
}

use crate::{
    prover::WitnessAdmission,
    stages::link::keccak::{
        framework::KeccakChain,
        port_link::{CpuShards, PortPartition},
    },
    witness_fixtures::asm,
};
use binary_jolt_arith::{Addon, Configuration, KeccakCall};
use binary_jolt_verifier::{
    admission::{descriptor::rows, Admission, DescriptorPolicy},
    chains::Chains,
    grinding::{PhaseSite, VectorProver},
    program::ProgramMode,
    transcript::BinaryJoltTranscript,
    whir::WhirBits,
};

// keep: (b) KeccakChain::resident_layers completes all 12 GKR layers before prove_ticked_tail and fails closed on unstepped ticked layers.
#[test]
fn resident_ticked_keccak_completes_all_layers_before_tail() {
    let config = Configuration::RV64I.with(Addon::M).with(Addon::Xkeccak);
    let row = rows::fixture(config, 2).unwrap();
    let p = fixture::prepare_with_scheme::<WhirBits>(
        &fixture::literal_guest(config, KeccakCall::Sha3_256_64),
        config,
        ProgramMode::Committed,
        &[],
        Some(12),
        (),
        &Admission::admit(DescriptorPolicy::experimental(), &row.encode()).unwrap(),
    );
    let (checked, admission) =
        WitnessAdmission::new(&p.preprocessing, &p.statement, &p.witness).unwrap();
    let (family, _) = admission.family_for_test().unwrap();
    let geometry = checked.keccak_link_geometry().unwrap();
    let partitions: Vec<_> = checked
        .families()
        .keccak_ports()
        .iter()
        .zip(&geometry)
        .map(|(table, geometry)| PortPartition {
            shape: &table.shape,
            geometry,
            records: family.keccak_port_records(table.shape.partition()).unwrap(),
        })
        .collect();
    let keccak_phases: Vec<_> = checked
        .phase_plan()
        .unwrap()
        .iter()
        .filter(|phase| phase.site() == PhaseSite::KeccakLow)
        .cloned()
        .collect();

    let events = p.witness.view().ram_port_events();
    let mut unshared =
        KeccakChain::new(partitions.clone(), events, Chains::new(None, None)).unwrap();
    let mut t = BinaryJoltTranscript::new_with_seed(&[9; 32].into(), &0_u64, [0; 32]);
    let mut vecs = VectorProver::for_statement(keccak_phases.clone());
    let mut saw_depth = 0usize;
    unshared
        .resident_layers((&mut t, &mut vecs), None, CpuShards, |t, driver| {
            saw_depth = driver.depth();
            assert_eq!(driver.layer(), 0);
            driver.prove_layer(t)?;
            assert_eq!(driver.layer(), 1);
            Ok(())
        })
        .unwrap();
    assert_eq!(saw_depth, 12);
    assert!(unshared.split_field_count().unwrap() > 0);

    let shared_plan = checked.chains().unwrap();
    assert_ne!(shared_plan.ticked_keccak(), 0);
    let mut shared = KeccakChain::new(partitions, events, shared_plan).unwrap();
    let mut t_fail = BinaryJoltTranscript::new_with_seed(&[9; 32].into(), &0_u64, [0; 32]);
    let mut vecs_fail = VectorProver::for_statement(keccak_phases);
    let err = shared
        .resident_layers(
            (&mut t_fail, &mut vecs_fail),
            None,
            CpuShards,
            |_, _| Ok(()),
        )
        .unwrap_err();
    assert!(
        format!("{err}").contains("incomplete before tail"),
        "unexpected error: {err}"
    );
    assert!(shared.split_field_count().is_none());
}
