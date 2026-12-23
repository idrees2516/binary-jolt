// The kernel against the SHA-256 netlist: isolates kernel parameterization bugs.
#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use binary_jolt_precompile_gkr::netlist::{Form, Gate, Layer, Netlist as KNetlist, Term};
use binary_jolt_precompile_gkr::sumcheck as kernel;
use binary_jolt_precompile_gkr::{Boundary, Challenger, HonestWitness, TestChallenger, F128};
use binary_jolt_sha256_gkr::sha256::{compress, netlist as sha256_netlist, IV};
use binary_jolt_sha256_gkr::sha256::BOUNDARY_WORDS;

/// Convert the SHA-256 crate's netlist to the kernel's structurally identical one.
fn convert(net: &binary_jolt_sha256_gkr::netlist::Netlist) -> KNetlist {
    let term = |t: &binary_jolt_sha256_gkr::netlist::Term| match *t {
        binary_jolt_sha256_gkr::netlist::Term::Boundary { word, bit } => Term::Boundary { word, bit },
        binary_jolt_sha256_gkr::netlist::Term::Wire { layer, slot } => Term::Wire { layer, slot },
    };
    KNetlist {
        boundary_words: net.boundary_words,
        layers: net
            .layers
            .iter()
            .map(|l| Layer {
                gates: l
                    .gates
                    .iter()
                    .map(|g| Gate {
                        layer: g.layer,
                        a: Form { terms: g.a.terms.iter().map(term).collect(), flip: g.a.flip },
                        b: Form { terms: g.b.terms.iter().map(term).collect(), flip: g.b.flip },
                        c: Form { terms: g.c.terms.iter().map(term).collect(), flip: g.c.flip },
                        out: g.out,
                    })
                    .collect(),
                wires: l.wires,
            })
            .collect(),
    }
}

fn fold(table: &[F128], r: F128) -> Vec<F128> {
    table.chunks(2).map(|p| p[0] + r * (p[0] + p[1])).collect()
}

/// The extension of a table at a point, first `skip` coordinates high.
fn evaluate_extension(table: &[F128], point: &[F128], skip: usize) -> F128 {
    let mut folded = table.to_vec();
    for r in &point[skip..] {
        folded = fold(&folded, *r);
    }
    for r in &point[..skip] {
        folded = fold(&folded, *r);
    }
    assert_eq!(folded.len(), 1);
    folded[0]
}

#[test]
fn kernel_reproduces_sha256_round_trip() {
    let net = convert(&sha256_netlist());
    let log_instances = 1;
    let cv = IV;
    let block = [0u32; 16];
    let trace = compress(&cv, &block);
    let mut row = vec![0u32; BOUNDARY_WORDS];
    row[..8].copy_from_slice(&cv);
    row[8..24].copy_from_slice(&block);
    row[24..88].copy_from_slice(&trace.a);
    row[88..152].copy_from_slice(&trace.e);
    row[152..200].copy_from_slice(&trace.w[16..64]);
    row[200..208].copy_from_slice(&trace.out);
    let witness = HonestWitness {
        boundary: Boundary {
            words: vec![row.clone(), row.clone()],
        },
    };
    let mut prover = TestChallenger::new();
    prover.observe_bytes(b"digest");
    let proof = kernel::prove(&mut prover, &net, b"test-domain", log_instances, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    verifier.observe_bytes(b"digest");
    let opening = kernel::verify(&net, b"test-domain", log_instances, &proof, &mut verifier).unwrap();
    // authenticate
    let table = witness.boundary.bit_table(log_instances);
    assert_eq!(opening.point.len(), log_instances + binary_jolt_precompile_gkr::BOUNDARY_COORDS);
    let evaluated = evaluate_extension(&table, &opening.point, log_instances);
    assert_eq!(evaluated, opening.value, "the opening is authentic");
}

/// A minimal netlist: one check gate forcing boundary bit (0, 0) to zero.
#[test]
fn kernel_minimal_netlist_round_trip() {
    use binary_jolt_precompile_gkr::netlist::{Form, Gate, Layer, Netlist, Term};
    let gates = (0..16)
        .map(|_| Gate {
            layer: 1,
            a: Form::bit(0, 0),
            b: Form::constant(true),
            c: Form::constant(false),
            out: None,
        })
        .collect();
    let net = Netlist {
        boundary_words: 1,
        layers: vec![Layer { gates, wires: 0 }],
    };
    let witness = HonestWitness {
        boundary: Boundary {
            words: vec![vec![0u32], vec![0u32]],
        },
    };
    let mut prover = TestChallenger::new();
    let proof = kernel::prove(&mut prover, &net, b"min", 1, &witness).unwrap();
    let mut verifier = TestChallenger::new();
    let opening = kernel::verify(&net, b"min", 1, &proof, &mut verifier).unwrap();
    let table = witness.boundary.bit_table(1);
    let evaluated = evaluate_extension(&table, &opening.point, 1);
    assert_eq!(evaluated, opening.value);
}


/// The modular-multiplication netlist over two limbs (64-bit operands): the
/// honest step accepted, the tampered product rejected.
#[test]
fn kernel_mod_mul_netlist() {
    use binary_jolt_precompile_gkr::mul_netlist::{mod_mul_netlist, ModMulLayout};
    let layout = ModMulLayout::new(2);
    let net = mod_mul_netlist(2);
    assert_eq!(net.boundary_words, layout.words());
    // 3 · 5 mod 7 = 1: P = 15, Q = 2, R = 1.
    let a: u64 = 3;
    let b: u64 = 5;
    let m: u64 = 7;
    let p: u128 = 15;
    let q: u64 = 2;
    let r: u64 = 1;
    let row: Vec<u32> = {
        let mut words = vec![0u32; layout.words()];
        for (k, v) in [a, b, m].iter().enumerate() {
            words[layout.a + k] = *v as u32;
            words[layout.b + k] = (*v >> 32) as u32;
            words[layout.m + k] = 0;
        }
        // write properly: each operand is two limbs little-endian
        let put = |words: &mut [u32], base: usize, v: u64| {
            words[base] = v as u32;
            words[base + 1] = (v >> 32) as u32;
        };
        let mut words = vec![0u32; layout.words()];
        put(&mut words, layout.a, a);
        put(&mut words, layout.b, b);
        put(&mut words, layout.m, m);
        put(&mut words, layout.q, q);
        put(&mut words, layout.r, r);
        words[layout.p] = p as u32;
        words[layout.p + 1] = (p >> 32) as u32;
        words[layout.p + 2] = (p >> 64) as u32;
        words[layout.p + 3] = (p >> 96) as u32;
        words
    };
    let mut bits = Vec::new();
    for word in &row {
        for bit in 0..32 {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    let (_, checks) = net.evaluate(&bits);
    let failures: usize = checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum();
    assert_eq!(failures, 0, "every check gate accepts the honest step");
    // A tampered product: one flipped bit breaks a check.
    let mut bad = row.clone();
    bad[layout.p] ^= 1;
    let mut bits = Vec::new();
    for word in &bad {
        for bit in 0..32 {
            bits.push((word >> bit) & 1 == 1);
        }
    }
    let (_, checks) = net.evaluate(&bits);
    let failures: usize = checks
        .iter()
        .map(|c| c.iter().filter(|v| **v).count())
        .sum();
    assert!(failures > 0, "one flipped product bit breaks a check gate");
}
