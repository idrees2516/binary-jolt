//! The Keccak-f[1600] Boolean netlist: twenty-four rounds of one thousand six
//! hundred AND gates each, over the fifty-word boundary.
//!
//! The permutation is the flat-constraint model's own shape: every round is
//! one layer whose gates compute the χ step's AND — `t0 ⊕ (¬t1)·t2` per bit,
//! with the three `t` values affine forms over the previous round's wires
//! (the boundary for the first round) — and the linear steps ride the forms:
//! θ's column parities and the rotated neighbour, ρ's rotation and π's lane
//! shuffle all fold into each gate's three affine forms, eleven terms each.
//! ι's round constant XORs into lane zero's `c` form. The layer's bus is the
//! round's permuted state, so the final layer's bus is the permutation's
//! output, and there are no check gates: the permutation is fully determined
//! by its ANDs and linear steps, so the flat table's own bits are the
//! statement.
//!
//! One instance's boundary is the 1,600-bit state as fifty words: lane `i`
//! low word `2·i`, high word `2·i + 1`, least significant bit first. The
//! wire slot of lane `i`, bit `z` is `i·64 + z`, so the gate order is the
//! slot order.
//!
//! # Security
//!
//! The netlist is a fixed circuit, not a protocol: soundness of a proof over
//! it is the flat reduction's, whose analysis lives in [`crate::flock`].

use binary_jolt_sha256_gkr::netlist::{Form, Gate, Layer, Netlist, Term};

/// Lanes of the Keccak-f[1600] state.
pub const LANES: usize = 25;

/// Bits per lane.
pub const LANE_BITS: usize = 64;

/// Boundary words of one permutation instance: two per lane, fifty.
pub const KECCAK_BOUNDARY_WORDS: usize = 2 * LANES;

/// Rounds of the permutation.
pub const ROUNDS: usize = 24;

/// Gates per round: the χ ANDs, one per state bit.
pub const GATES_PER_ROUND: usize = 1600;

/// The ι round constants of Keccak-f[1600].
#[rustfmt::skip]
pub const RC: [u64; ROUNDS] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808a, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808b, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008a, 0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000a,
    0x0000_0000_8000_808b, 0x8000_0000_0000_008b, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800a, 0x8000_0000_8000_000a,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

/// The ρ rotation offsets, `RHO[x][y]`, one per lane.
#[rustfmt::skip]
const RHO: [[usize; 5]; 5] = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
];

/// The lane index of coordinates `(x, y)`.
const fn lane(x: usize, y: usize) -> usize {
    x + 5 * y
}

/// The source lane `(x, y)` whose ρπ-rotated θ output feeds target `(x, y)`:
/// π sends source `(x, y)` to target `(y, (2x + 3y) mod 5)`.
fn source_of(x: usize, y: usize) -> (usize, usize) {
    let mut source = [(0usize, 0usize); 25];
    for sx in 0..5 {
        for sy in 0..5 {
            let target = (sy, (2 * sx + 3 * sy) % 5);
            source[lane(target.0, target.1)] = (sx, sy);
        }
    }
    source[lane(x, y)]
}

/// One input bit of round `round`: the boundary for the first round, the
/// previous round's wires after.
fn input_term(round: usize, x: usize, y: usize, z: usize) -> Term {
    let index = lane(x, y);
    if round == 0 {
        if z < 32 {
            Term::Boundary {
                word: 2 * index,
                bit: z,
            }
        } else {
            Term::Boundary {
                word: 2 * index + 1,
                bit: z - 32,
            }
        }
    } else {
        Term::Wire {
            layer: round,
            slot: index * LANE_BITS + z,
        }
    }
}

/// The ρπ-rotated θ output feeding target `(x, y)`'s bit `z`: the source
/// lane's bit `(z − ρ) mod 64`, itself XORed with the two rotated column
/// parities of its neighbourhood — eleven terms, built once at their exact
/// capacity.
///
/// The eleven terms are distinct — the source lane, the left neighbour's
/// five lanes and the right neighbour's five — so the XOR of the terms is
/// the terms themselves.
#[must_use]
fn theta_form(round: usize, x: usize, y: usize, z: usize) -> Form {
    let (sx, sy) = source_of(x, y);
    let w = (z + LANE_BITS - RHO[sx][sy]) % LANE_BITS;
    let mut terms = Vec::with_capacity(11);
    // The source lane's own bit.
    terms.push(input_term(round, sx, sy, w));
    // C[x−1, w]: the column parity of the lane's left neighbour.
    for y_prime in 0..5 {
        terms.push(input_term(round, (sx + 4) % 5, y_prime, w));
    }
    // C[x+1, w−1]: the rotated column parity of the right neighbour.
    for y_prime in 0..5 {
        terms.push(input_term(
            round,
            (sx + 1) % 5,
            y_prime,
            (w + LANE_BITS - 1) % LANE_BITS,
        ));
    }
    Form { terms, flip: false }
}

/// Build the fixed Keccak-f[1600] Boolean netlist: twenty-four layers of
/// 1,600 χ AND gates, boundary of fifty words.
#[must_use]
pub fn netlist() -> Netlist {
    let mut layers = Vec::with_capacity(ROUNDS);
    for (round, rc) in RC.into_iter().enumerate() {
        // The round's pre-χ values, one form per state bit at the wire slot
        // it feeds: built once, then cloned into the gates' three forms —
        // χ reads the lane's own value and its two neighbours'.
        let mut values = Vec::with_capacity(GATES_PER_ROUND);
        for y in 0..5 {
            for x in 0..5 {
                for z in 0..LANE_BITS {
                    values.push(theta_form(round, x, y, z));
                }
            }
        }
        let value = |x: usize, y: usize, z: usize| &values[lane(x, y) * LANE_BITS + z];
        let mut gates = Vec::with_capacity(GATES_PER_ROUND);
        for y in 0..5 {
            for x in 0..5 {
                for z in 0..LANE_BITS {
                    // χ: out = t0 ⊕ (¬t1)·t2, with t0 the lane's own bit,
                    // t1 and t2 the following lanes' — and ι's constant on
                    // lane zero.
                    let slot = lane(x, y) * LANE_BITS + z;
                    let mut a = value((x + 1) % 5, y, z).clone();
                    a.flip ^= true;
                    let b = value((x + 2) % 5, y, z).clone();
                    let mut c = value(x, y, z).clone();
                    if x == 0 && y == 0 {
                        c.flip ^= (rc >> z) & 1 == 1;
                    }
                    gates.push(Gate {
                        layer: round + 1,
                        a,
                        b,
                        c,
                        out: Some(slot),
                    });
                }
            }
        }
        layers.push(Layer {
            gates,
            wires: GATES_PER_ROUND,
        });
    }
    Netlist {
        boundary_words: KECCAK_BOUNDARY_WORDS,
        layers,
    }
}

/// One Keccak-f[1600] permutation call: the 25-lane state to permute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakF1600 {
    /// The input state, lane `x + 5y` at index `x + 5y`.
    pub state: [u64; LANES],
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "a test fails by panicking")]
mod tests {
    use super::*;

    // keep: (a) The Boolean netlist's shape: the rounds' layers, the gate
    // and wire counts, and the form widths.
    #[test]
    fn keccak_netlist_shape() {
        let net = netlist();
        assert_eq!(net.boundary_words, KECCAK_BOUNDARY_WORDS);
        assert_eq!(net.depth(), ROUNDS);
        for layer in &net.layers {
            assert_eq!(layer.gates.len(), GATES_PER_ROUND);
            assert_eq!(layer.wires, GATES_PER_ROUND);
        }
        assert_eq!(net.and_count(), ROUNDS * GATES_PER_ROUND);
        let terms: usize = net
            .layers
            .iter()
            .flat_map(|layer| layer.gates.iter())
            .map(|gate| gate.a.terms.len() + gate.b.terms.len() + gate.c.terms.len())
            .sum();
        assert_eq!(
            terms,
            ROUNDS * GATES_PER_ROUND * 33,
            "each gate's three forms carry eleven terms"
        );
    }

    // keep: (a) The netlist permutes honestly: its evaluation matches the
    // reference Keccak-f[1600] on random states.
    #[test]
    fn keccak_netlist_matches_the_reference() {
        let net = netlist();
        let mut state = [0x0123_4567_89ab_cdefu64; LANES];
        for i in 0..LANES {
            state[i] = state[0]
                .wrapping_mul(i as u64 + 1)
                .rotate_left(13 * i as u32);
        }
        let mut expected = state;
        binary_jolt_keccak_f::permute_one(&mut expected);
        let mut boundary = vec![false; KECCAK_BOUNDARY_WORDS * 32];
        for (i, lane) in state.iter().enumerate() {
            for z in 0..32 {
                boundary[(2 * i) * 32 + z] = (lane >> z) & 1 == 1;
                boundary[(2 * i + 1) * 32 + z] = (lane >> (32 + z)) & 1 == 1;
            }
        }
        let (buses, checks) = net.evaluate(&boundary);
        assert!(checks.iter().all(|c| c.is_empty()), "no check gates");
        let last = buses.last().unwrap();
        for i in 0..LANES {
            let permuted: u64 =
                (0..LANE_BITS).fold(0u64, |acc, z| acc | u64::from(last[i * LANE_BITS + z]) << z);
            assert_eq!(permuted, expected[i], "lane {i} of the permutation");
        }
    }

    // keep: (a) The zero state permutes to the zero-constant's own image.
    #[test]
    fn keccak_zero_state_is_honest_padding() {
        let net = netlist();
        let boundary = vec![false; KECCAK_BOUNDARY_WORDS * 32];
        let (buses, _) = net.evaluate(&boundary);
        let last = buses.last().unwrap();
        let mut expected = [0u64; LANES];
        binary_jolt_keccak_f::permute_one(&mut expected);
        for i in 0..LANES {
            let permuted: u64 =
                (0..LANE_BITS).fold(0u64, |acc, z| acc | u64::from(last[i * LANE_BITS + z]) << z);
            assert_eq!(permuted, expected[i]);
        }
    }
}
