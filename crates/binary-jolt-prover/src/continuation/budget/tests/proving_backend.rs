use super::*;
#[cfg(feature = "test-utils")]
use crate::continuation::ChunkSealer;
use crate::prover::{ClearSends, CpuBackend, ProvingBackend, TraceRows};
use crate::{backend::BinaryJoltBackend, commitment::BitsCommitmentProver};
use crate::{continuation::ProvenChunk, error::BinaryJoltProverError};
use binary_jolt_verifier::{commitment::BitsCommitmentScheme as Scheme, statement::CheckedInputs};
use std::cell::Cell;

// keep: (b) the by-value CPU path skipped WHIR codeword deferral for continuation chunks
#[test]
fn cpu_defers_whir_once_per_continuation_commit() {
    use crate::commitment::whir::TRACE_DEFERRALS;
    use crate::continuation::chunk_execution;
    use crate::prover::{prove, prove_owned};

    let cfg = Configuration::RV64I.with(Addon::M);
    let mut words = vec![asm::addi(0, 0, 0); 35];
    words.push(asm::jolt_success());
    let (prep, stmt, facts) = committed_program(&words, cfg, Some(&rows::fixture(cfg, 2).unwrap()));
    let params = prep.registered_parameters().unwrap();
    let kernels = BinaryJoltBackend::optimized();
    for (log_t, count) in [
        (TraceExponent::literal::<5>(), 2),
        (TraceExponent::literal::<6>(), 1),
    ] {
        let run =
            chunk_execution(&prep, &stmt, log_t, &facts[..words.len()], None, &params).unwrap();
        assert_eq!(run.chunks.len(), count);
        for chunk in run.chunks {
            let statement = &chunk.statement;
            let expected = usize::from(count > 1);
            TRACE_DEFERRALS.set(0);
            let ordinary = prove(&prep, statement, &chunk.witness, &kernels).unwrap();
            assert_eq!(TRACE_DEFERRALS.replace(0), expected);
            let explicit = prove_owned(
                &prep,
                statement,
                chunk.witness,
                &kernels,
                &CpuBackend,
                |_| {},
            )
            .unwrap();
            assert_eq!(TRACE_DEFERRALS.replace(0), expected);
            assert_eq!(ordinary, explicit);
        }
    }
}

type State<S> = <S as BitsCommitmentProver>::DispatchState;
type Ingress<'a> = Result<TraceRows<'a>, BinaryJoltProverError>;
struct CountingBackend(Cell<(usize, usize)>);

impl ProvingBackend for CountingBackend {
    type Sink = ClearSends;
    type Oracle<S: BitsCommitmentProver> = State<S>;
    type Resident = ();

    #[rustfmt::skip]
    fn from_host_state<S: BitsCommitmentProver>(state: State<S>) -> State<S> { state }
    #[rustfmt::skip]
    fn host_state<S: BitsCommitmentProver>(state: State<S>) -> Result<State<S>, State<S>> { Ok(state) }

    fn ingress<'a, S: Scheme>(&self, _: &CheckedInputs<'_, S>, rows: TraceRows<'a>) -> Ingress<'a> {
        self.0.update(|(ingress, deferred)| (ingress + 1, deferred));
        Ok(rows)
    }

    fn defer_trace<S: BitsCommitmentProver>(&self, oracle: State<S>) -> State<S> {
        self.0.update(|(ingress, deferred)| (ingress, deferred + 1));
        CpuBackend.defer_trace::<S>(oracle)
    }
}

// keep: (d) a borrowed proving backend preserves RV64IM chunk, certificate and seal bytes
#[test]
fn rv64im_stream_uses_backend_for_every_chunk_and_preserves_wire() {
    let cfg = Configuration::RV64I.with(Addon::M);
    let mut words = vec![asm::addi(5, 0, 3), mul(6, 5, 5)];
    words.resize(62, asm::addi(0, 0, 0));
    words.extend([mul(6, 6, 5), asm::jolt_success()]);
    let (prep, stmt, facts) = committed_program(&words, cfg, Some(&rows::fixture(cfg, 2).unwrap()));
    let parameters = Default::default();
    let kernels = BinaryJoltBackend::optimized();
    let proving = CountingBackend(Cell::default());
    let builder = || {
        ChunkBuilder::new(
            &prep,
            &stmt,
            TraceExponent::literal::<5>(),
            None,
            &parameters,
        )
        .unwrap()
    };
    let mut cpu = builder().into_prover(&kernels);
    let mut counted = builder()
        .into_prover_with_backend(&kernels, &proving)
        .unwrap();

    let vp = prep.verifier();
    let wire = |mut proved: ProvenChunk, finished| {
        let seal = proved.verify_receipt(vp, None).unwrap().seal().unwrap();
        let certificate = proved.take_certificate_wire().unwrap().map(|w| w.bytes);
        assert_eq!(certificate.is_some(), finished > 1);
        let statement = proved.chunk.statement;
        let bytes = proved.chunk.proof;
        (statement, bytes, certificate, seal)
    };
    let assert_parity = |expected, actual, finished| {
        assert_eq!(proving.0.get(), (finished, finished));
        assert_eq!(wire(actual, finished), wire(expected, finished));
    };
    let mut cuts = facts[..words.len()].iter().filter_map(|&fact| {
        let (expected, actual) = (cpu.push(fact).unwrap(), counted.push(fact).unwrap());
        assert_eq!(actual.is_some(), expected.is_some());
        expected.zip(actual)
    });
    let (expected, actual) = cuts.next().unwrap();
    assert_parity(expected, actual, 1);
    assert!(cuts.next().is_none());
    assert_parity(cpu.finish().unwrap(), counted.finish().unwrap(), 2);
    #[cfg(feature = "test-utils")]
    let _method = ChunkSealer::<WhirBits>::sharing_advice_of;
}
