use binary_jolt_omelette::field::F128;
use std::time::Instant;

#[test]
fn mul_rate() {
    use rand::SeedableRng;
    let mut rng = rand_chacha::ChaCha20Rng::seed_from_u64(9);
    use rand::RngCore;
    let n = 1 << 20;
    let xs: Vec<F128> = (0..n).map(|_| F128((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64))).collect();
    let ys: Vec<F128> = (0..n).map(|_| F128((rng.next_u64() as u128) | ((rng.next_u64() as u128) << 64))).collect();
    // Dependent chain benchmark: z = z*xi style.
    let t0 = Instant::now();
    let mut acc = F128(1);
    let mut total = 0u128;
    for i in 0..n {
        acc = acc.mul(xs[i]);
        total ^= acc.0;
    }
    let d1 = t0.elapsed().as_secs_f64();
    eprintln!("chain: {} muls in {:.3}s = {:.1} M/s (check {:x})", n, d1, n as f64 / d1 / 1e6, total);
    // Independent benchmark: dot products.
    let t1 = Instant::now();
    let mut s = F128::ZERO;
    for i in 0..n {
        s = s.add(xs[i].mul(ys[i]));
    }
    let d2 = t1.elapsed().as_secs_f64();
    eprintln!("dot: {} muls in {:.3}s = {:.1} M/s (check {:x})", n, d2, n as f64 / d2 / 1e6, s.0);
}
