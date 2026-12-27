use crate::{
    asm,
    fixtures::{prepared, prove_fixture, sha256, INPUT_LOOP},
    keccak_family::fixture as keccak,
};
use binary_jolt_arith::{Addon, Configuration, CycleFacts, KeccakCall, TraceExponent};
use binary_jolt_isa::{BigintFlavour, DecodeMode};
use binary_jolt_planner::catalogue::write_changed;
use binary_jolt_prover::{plane::BinaryJoltWitness, prover::ProverPreprocessing};
use binary_jolt_verifier::{
    admission::{descriptor::rows, Admission, DescriptorPolicy},
    advice::AdvicePolicy,
    preprocessing::VerifierPreprocessing,
    program::ProgramMode,
    statement::{CheckedInputs, Statement},
    test_utils::merkle_roots::Recorded,
    verifier::{replay_bytes, replay_chunk_bytes, ByteAdmission, Chunk, Single, VerifyRequest},
    whir::{params::ParameterSet, WhirBits},
};
use jolt_program::execution::TraceInputs;
use jolt_transcript::ClearDomain;
use jolt_transcript::TranscriptEvent;
use std::{fmt::Write, io::Write as _, num::NonZeroUsize, time::Instant};
use tracer::emulator::elf_analyzer::test_elf::{build_elf64, StrtabOrder};

#[path = "../support/advised_trace.rs"]
mod advised_trace;
#[path = "../support/certify.rs"]
mod certificates;
use certificates::certify;
use committed::Fixture as AdviceFixture;
#[expect(
    dead_code,
    clippy::panic,
    reason = "the shared BitZ helpers include unused guests and panic on fixture errors"
)]
#[path = "../support/bitz/mod.rs"]
mod bitz;
#[expect(dead_code, reason = "only the MUL guest is used here")]
#[path = "../e2e/advice/committed.rs"]
mod committed;
#[expect(
    dead_code,
    reason = "the binary fixture also supports transparent proofs"
)]
#[path = "../support/binary_multiply.rs"]
mod fixture;

fn row(v: &VerifierPreprocessing<WhirBits>, proof: &[u8], session: Recorded) -> String {
    let descriptor = v.admission().selected_row();
    let key = v
        .key()
        .map_or_else(|| "-".to_owned(), |k| sha256(&k.to_bytes()));
    let prefix = sha256(session.phases().first().unwrap());
    let draws: Vec<_> = session
        .transcript
        .events()
        .iter()
        .filter_map(|event| match event {
            TranscriptEvent::Challenges(values) => Some(values),
            _ => None,
        })
        .flatten()
        .take(2)
        .flat_map(|x| x.to_raw().to_le_bytes())
        .collect();
    assert_eq!(draws.len(), 32);
    format!(
        "{} {key} {} {} {} {prefix} {}",
        sha256(proof),
        hex::encode(v.program().binding_digest()),
        sha256(&descriptor.encode()),
        hex::encode(descriptor.digest().0),
        sha256(&draws)
    )
}

fn single(
    p: &ProverPreprocessing<WhirBits>,
    statement: &Statement,
    proof: &[u8],
    role: Single,
) -> String {
    let v = p.verifier();
    let request = VerifyRequest::bytes(v, statement, proof, ByteAdmission::Execution, role);
    let session = Recorded::record(|| replay_bytes(request)).unwrap();
    row(v, proof, session)
}

const NODE_ADVICE: [u8; 8] = [0; 8];

fn node_fixture(log: TraceExponent) -> AdviceFixture {
    let (config, _) = committed::mul_program();
    let words = [asm::addi(6, 0, 3), 0x0263_03b3, asm::jolt_success()];
    let elf = build_elf64(&words, &[], StrtabOrder::GnuLd);
    let descriptor = rows::node().unwrap();
    let admission = Admission::admit(DescriptorPolicy::release(), &descriptor.encode()).unwrap();
    let (p, guest) = ProverPreprocessing::new_advice_descriptor(
        &elf,
        config,
        DecodeMode::Strict,
        (),
        false,
        descriptor.fields().configuration,
        &admission,
    )
    .unwrap();
    let output = advised_trace::trace_advised_source(
        elf,
        TraceInputs::new(vec![], NODE_ADVICE.to_vec(), vec![], guest.memory_config()),
        &p,
        guest.image().entry_address,
        NonZeroUsize::new(4).unwrap(),
    );
    let mut device = output.device;
    device.untrusted_advice.clear();
    let statement = Statement {
        device,
        continuation: None,
    };
    let mut trace = output.trace;
    let checked =
        CheckedInputs::of_statement(&p, &statement, log, trace.log_K_ram, trace.final_pc())
            .unwrap();
    trace.facts.resize(
        log.cycles(),
        CycleFacts::stall(p.bytecode(), trace.final_pc()).unwrap(),
    );
    let witness = BinaryJoltWitness::from_facts_with_ports(
        checked.layout().clone(),
        p.shared_bytecode().clone(),
        &trace.facts,
        p.initial_ram(&checked),
        &statement.device.memory_layout,
        &trace.ports,
        &trace.straddles,
    )
    .unwrap();
    AdviceFixture {
        preprocessing: p,
        statement,
        witness,
    }
}

fn advised(f: AdviceFixture, advice: &[u8]) -> String {
    single(
        &f.preprocessing,
        &f.statement,
        &f.proof(advice),
        Single(AdvicePolicy::Require),
    )
}

fn continuation() -> String {
    use bitz::{
        chunks::{one_record_per_chunk, Fixture},
        RV64IM,
    };
    let f = Fixture::new(&one_record_per_chunk(), RV64IM, ProgramMode::Committed, 5);
    let run = f.prove();
    let v = f.preprocessing.verifier();
    assert_eq!(run.chunks.len(), 3);
    let mut table = String::new();
    for chunk in &run.chunks {
        let request =
            VerifyRequest::chunk_bytes(v, &chunk.statement, &chunk.proof, Chunk::default());
        let session = Recorded::record(|| replay_chunk_bytes(request, &mut ClearDomain)).unwrap();
        let role = chunk.statement.continuation.as_ref().unwrap().role();
        writeln!(table, "{role:?} {}", row(v, &chunk.proof, session)).unwrap();
    }
    table
}

fn family(addon: Addon) -> String {
    let c = Configuration::RV64I.with(addon);
    let mode = ProgramMode::Committed;
    if c.xkeccak() {
        let admission = bitz::fixture_admission(c, mode);
        let elf = keccak::literal_guest_with_prelude(
            c,
            KeccakCall::Sha3_256_64,
            &[KeccakCall::KeccakF.word()],
        );
        let f = keccak::prepare_with_scheme::<WhirBits>(&elf, c, mode, &[], None, (), &admission);
        return single(
            &f.preprocessing,
            &f.statement,
            &f.prove().unwrap(),
            Single::default(),
        );
    }
    let f = if c.xbigint() {
        bitz::guest::prepare(
            &[
                asm::auipc(10, 1),
                asm::addi(11, 10, 64),
                asm::addi(12, 10, 128),
                asm::addi(2, 0, 2),
                asm::addi(4, 0, 7),
                asm::sd(10, 2, 0),
                asm::sd(11, 4, 0),
                BigintFlavour::from_slot(0, false).unwrap().word(),
                asm::jolt_success(),
            ],
            c,
            mode,
        )
    } else {
        bitz::guest::prepare(&fixture::guest_words(c), c, mode)
    };
    single(
        &f.preprocessing,
        &f.statement,
        &bitz::prove(&f),
        Single::default(),
    )
}

// keep: (d) freeze registered execution bytes and the first field draws for each proof route
#[test]
fn registered_bytes() {
    let mut table =
        String::from("fixture proof key binding descriptor registration prefix draws\n");
    let mut record = |name: &str, run: &dyn Fn() -> String| {
        let start = Instant::now();
        writeln!(table, "{name} {}", run()).unwrap();
        writeln!(std::io::stderr(), "{name} {:?}", start.elapsed()).unwrap();
    };
    for mode in [ProgramMode::Public, ProgramMode::Committed] {
        record(&format!("{mode:?}"), &|| {
            let f = prepared::<WhirBits>(&INPUT_LOOP, mode);
            single(
                &f.preprocessing,
                &f.statement,
                &prove_fixture(&f, &ParameterSet::default()),
                Single::default(),
            )
        });
    }
    let log = TraceExponent::literal::<7>();
    record("Advice", &|| {
        advised(
            committed::committed_m_advice_fixture(log),
            &23_u64.to_le_bytes(),
        )
    });
    for addon in [
        Addon::Zbc,
        Addon::Xgf128,
        Addon::Zicclsm,
        Addon::Xkeccak,
        Addon::M,
        Addon::Xbigint,
    ] {
        record(&format!("{addon:?}"), &|| family(addon));
    }
    record("Node", &|| advised(node_fixture(log), &NODE_ADVICE));
    let start = Instant::now();
    table.push_str(&continuation());
    writeln!(std::io::stderr(), "Continuation {:?}", start.elapsed()).unwrap();
    if std::env::var("UPDATE_REGISTERED_GOLDEN").as_deref() == Ok("1") {
        let _ = write_changed("tests/proof_golden/compatibility.golden", &table).unwrap();
    } else {
        let expected = include_str!("compatibility.golden");
        assert_eq!(expected.lines().count(), table.lines().count());
        for (saved, actual) in expected.lines().zip(table.lines()) {
            assert_eq!(saved, actual);
        }
    }
}
