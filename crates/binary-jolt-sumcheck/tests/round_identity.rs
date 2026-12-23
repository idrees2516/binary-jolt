use binary_jolt_sumcheck::accumulator::EqMulMember;
use binary_jolt_sumcheck::layout::Layout;
use binary_jolt_sumcheck::member::SumcheckMember;
use jolt_field::{Field, One, Zero, F128};
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

/// Round-by-round identity check on a single member, both layouts:
/// each round's message must satisfy P(0) + P(1) = the claim entering the
/// round, and the bound claim must equal P(c).
#[test]
fn round_identities_hold_both_layouts() {
    for layout in [Layout::Msb, Layout::Lsb] {
        let n = 3;
        let mut rng = ChaCha8Rng::seed_from_u64(0xD1A6);
        let tau: Vec<F128> = (0..n).map(|_| F128::random(&mut rng)).collect();
        let table: Vec<F128> = (0..(1 << n)).map(|_| F128::random(&mut rng)).collect();
        let mut member = EqMulMember::new(layout, &tau, vec![table]);

        let mut claim = member.claim();
        for round in 0..n {
            let message = member.round_message();
            let p0 = message[0];
            let p1 = message.iter().fold(F128::zero(), |acc, v| acc + *v);
            assert_eq!(p0 + p1, claim, "round {round} identity, layout {layout:?}");
            let c = F128::random(&mut rng);
            let bound = message
                .iter()
                .enumerate()
                .fold(F128::zero(), |acc, (power, value)| {
                    let mut out = F128::one();
                    let mut base = c;
                    let mut power = power as u64;
                    while power > 0 {
                        if power & 1 == 1 {
                            out = out * base;
                        }
                        base = base * base;
                        power >>= 1;
                    }
                    acc + out * *value
                });
            member.bind(c);
            claim = bound;
        }
        assert_eq!(member.finish(), claim, "finish, layout {layout:?}");
    }
}
