use super::*;
use crate::stages::engine::Decoded;
use crate::stages::router::cycles::ports::{FlagLink, FlagLinkValues};
use crate::stages::router::cycles::straddle::StraddleValues;
use binary_jolt_isa::{KeccakCall, PortCall};
use jolt_sumcheck::CompressedSumcheckProof;
use std::cell::Cell;

// keep: (e) structured values with one flag weight too few, or with a
// straddle family the key lacks, are refused before the link draw
#[test]
#[expect(clippy::unwrap_used, reason = "fixed RV64I fixture with one flag link")]
fn structured_cycles_check_their_values_before_drawing() {
    let (families, inputs) = cycle_inputs(Configuration::RV64I);
    let calls = [PortCall::Keccak(KeccakCall::from_index(0).unwrap())];
    let mut links = PortLinks::default();
    links.flags.push(FlagLink::new(512, &calls, 1).unwrap());
    let shape = || CyclesShape::new(&inputs.batch, &families, &links, Configuration::RV64I, None);
    let shape = || shape().unwrap();
    let zero = F128::default();
    let cells = vec![zero; shape().native_sent()];
    let originals = output_claims(&inputs.batch, &cells).unwrap();
    let link_shape = (&PortLinks::default(), shape().presence, shape().exit);
    let (mut valid, _) = read_links(&mut cells.iter(), link_shape, (&[], [None, None])).unwrap();
    valid.ports.flags.push(FlagLinkValues {
        z_link: zero,
        weights: vec![zero],
        count: zero,
    });
    valid.ports.inc_link = Some(zero);
    let mut short = valid.clone();
    for flag in &mut short.ports.flags {
        flag.weights.clear();
    }
    let mut straddle = valid.clone();
    straddle.straddle = Some(StraddleValues {
        cells: Some([zero; 2]),
        families: [None, None],
    });
    let (rounds, r_bit) = (CompressedSumcheckProof::default(), [zero; 6]);
    let cases = [(&valid, "Truncated"), (&short, "router.cycles:ports")];
    for (values, refusal) in cases.into_iter().chain([(&straddle, "ProofShape")]) {
        let mut transcript = recorded_fixture(b"structured-preflight");
        let mut evidence = Decoded::hosted(STAGE, &mut transcript, &rounds, Vec::new());
        let drawn = Cell::new(false);
        let draw =
            |_: &mut _| Err(ProofDecodeError::Truncated.into()).inspect_err(|_| drawn.set(true));
        let (_, fresh) = cycle_inputs(Configuration::RV64I);
        let (upstream, domain) = ((fresh, shape(), (&originals, values)), &mut ClearDomain);
        let refused = verify_cycles(upstream, draw, (&families, &r_bit), &mut evidence, domain);
        let refused = format!("{:?}", refused.err());
        assert!(refused.contains(refusal), "{refused}");
        assert_eq!(drawn.get(), refusal == "Truncated");
    }
}
