//! The BLAKE2F reference: EIP-152's compression function at address 0x09,
//! over sixty-four-bit words with a variable round count.
//!
//! EIP-152's `F(h, m, t_0, t_1, f, rounds)` initialises the working state as
//! `h` above the IV, folds the counter's halves into slots twelve and
//! thirteen and the final-block indicator into slot fourteen, runs `rounds`
//! rounds of eight G calls with the message permutation row `r mod 12`, and
//! feeds forward `h' = h ⊕ v[0..8] ⊕ v[8..16]`.
//!
//! The proving object is the **single-round row**: one netlist per round
//! variant (twelve, one per `σ` row) whose boundary carries the state entering
//! the round, the block, the round's thirty-two committed G sums and the
//! state leaving it, so a call of `rounds` rounds chains `rounds` rows through
//! the port-call ABI — an arbitrary EIP-152 round count costs rows linear in
//! the count instead of one worst-case circuit. The initialization and the
//! feedforward are linear and stay in the lincheck; [`f`] is the honest host
//! composition.

use crate::params::{blake2f_round_params, IV64};

/// The EIP-152 input length in bytes.
pub const EIP152_INPUT_LEN: usize = 213;

/// One round's input: the state entering it and the message block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundInput {
    /// The working state entering the round, sixteen words.
    pub v_in: [u64; 16],
    /// The message block, sixteen little-endian words.
    pub block: [u64; 16],
    /// The round's position in the call, `σ` row `round mod 12`.
    pub round: usize,
}

/// The honest trace of one round: the G sums in call order and the leaving
/// state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundTrace {
    /// Eight G traces.
    pub gs: Vec<GTrace64>,
    /// The state after the round.
    pub v_out: [u64; 16],
}

/// The four sums of one sixty-four-bit G call.
pub type GTrace64 = GTraceU64;

/// The G sums of one sixty-four-bit G call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GTraceU64 {
    /// `v[a] + v[b] + x`.
    pub s1: u64,
    /// `v[c] + d1`.
    pub s2: u64,
    /// `s1 + b1 + y`.
    pub s3: u64,
    /// `s2 + d2`.
    pub s4: u64,
}

/// The G mixing function over mutable sixty-four-bit words, with the
/// BLAKE2b rotations (32, 24, 16, 63).
fn g64(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) -> GTraceU64 {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    let s1 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(32);
    v[c] = v[c].wrapping_add(v[d]);
    let s2 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(24);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    let s3 = v[a];
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    let s4 = v[c];
    v[b] = (v[b] ^ v[c]).rotate_right(63);
    GTraceU64 { s1, s2, s3, s4 }
}

/// One round of the compression: the state leaving it, given the state and
/// block entering it, under `σ` row `round mod 12`.
#[must_use]
pub fn round(v_in: &[u64; 16], block: &[u64; 16], round_index: usize) -> [u64; 16] {
    round_traced(v_in, block, round_index).v_out
}

/// One round of the compression, recording the G sums.
#[must_use]
pub fn round_traced(v_in: &[u64; 16], block: &[u64; 16], round_index: usize) -> RoundTrace {
    let params = blake2f_round_params(round_index);
    let sigma = params.sigma[0];
    let mut v = *v_in;
    let mut gs = Vec::with_capacity(8);
    for (j, &[a, b, c, d]) in crate::params::G_INDICES.iter().enumerate() {
        let x = block[sigma[2 * j]];
        let y = block[sigma[2 * j + 1]];
        gs.push(g64(&mut v, a, b, c, d, x, y));
    }
    RoundTrace { gs, v_out: v }
}

/// EIP-152's initialisation: `h` above the IV, the counter's halves folded
/// into slots twelve and thirteen, the final-block indicator complementing
/// slot fourteen.
#[must_use]
pub fn init_state(h: &[u64; 8], t0: u64, t1: u64, f: bool) -> [u64; 16] {
    let mut v = [0u64; 16];
    v[..8].copy_from_slice(h);
    v[8..16].copy_from_slice(&IV64);
    v[12] ^= t0;
    v[13] ^= t1;
    if f {
        v[14] = !v[14];
    }
    v
}

/// EIP-152's `F`: the initialisation, `rounds` rounds, the feedforward.
///
/// `rounds` may be any value the caller passes — the precompile's ABI allows
/// arbitrary round counts, and the chained single-round rows keep the circuit
/// linear in the count.
#[must_use]
pub fn f(h: &[u64; 8], m: &[u64; 16], t0: u64, t1: u64, f_flag: bool, rounds: u32) -> [u64; 8] {
    let mut v = init_state(h, t0, t1, f_flag);
    for r in 0..rounds as usize {
        v = round(&v, m, r);
    }
    let mut out = [0u64; 8];
    for i in 0..8 {
        out[i] = h[i] ^ v[i] ^ v[i + 8];
    }
    out
}

/// The EIP-152 `F` call decoded from its 213-byte wire form: a big-endian
/// `rounds` word, `h`, `m`, `t_0`, `t_1` as little-endian words and the
/// final-block byte.
///
/// The final-block byte is `0` or `1`; every other value is an invalid
/// encoding, as EIP-152's test vector 3 records.
///
/// # Errors
/// Returns [`crate::error::FamilyError::Eip152Length`] unless the input is
/// exactly 213 bytes and [`crate::error::FamilyError::Eip152Flag`] when the
/// final-block byte is neither `0` nor `1`.
pub fn f_from_bytes(input: &[u8]) -> Result<[u64; 8], crate::error::FamilyError> {
    if input.len() != EIP152_INPUT_LEN {
        return Err(crate::error::FamilyError::Eip152Length);
    }
    if input[212] > 1 {
        return Err(crate::error::FamilyError::Eip152Flag);
    }
    let mut rounds_bytes = [0u8; 4];
    rounds_bytes.copy_from_slice(&input[..4]);
    let rounds = u32::from_be_bytes(rounds_bytes);
    let mut h = [0u64; 8];
    for (i, word) in h.iter_mut().enumerate() {
        let mut bytes = [0u8; 8];
        bytes.copy_from_slice(&input[4 + 8 * i..4 + 8 * i + 8]);
        *word = u64::from_le_bytes(bytes);
    }
    let mut m = [0u64; 16];
    for (i, word) in m.iter_mut().enumerate() {
        let mut bytes = [0u8; 8];
        bytes.copy_from_slice(&input[68 + 8 * i..68 + 8 * i + 8]);
        *word = u64::from_le_bytes(bytes);
    }
    let mut t0_bytes = [0u8; 8];
    t0_bytes.copy_from_slice(&input[196..204]);
    let t0 = u64::from_le_bytes(t0_bytes);
    let mut t1_bytes = [0u8; 8];
    t1_bytes.copy_from_slice(&input[204..212]);
    let t1 = u64::from_le_bytes(t1_bytes);
    let f_flag = input[212] == 1;
    Ok(f(&h, &m, t0, t1, f_flag, rounds))
}

/// The BLAKE2b-64 digest of a message, the host composition of [`f`]: the
/// standard twelve rounds, the parameter block's first word folded into the
/// initial state, the blocks chained with the final-block flag on the last.
///
/// The EIP-152 precompile exposes the compression; this composition is the
/// cross-check against the `blake2` crate's reference and the model for the
/// guest's multi-block port calls — the state never leaves the precompile
/// table.
#[must_use]
pub fn digest(message: &[u8]) -> [u8; 64] {
    let mut h = IV64;
    // No key, digest length sixty-four: the parameter block's first word.
    h[0] ^= 0x0101_0000 ^ 64;
    let mut blocks: Vec<&[u8]> = Vec::new();
    let mut rest = message;
    while rest.len() > 128 {
        blocks.push(&rest[..128]);
        rest = &rest[128..];
    }
    blocks.push(rest);
    let count = blocks.len();
    let mut fed = 0u64;
    let mut words = [0u64; 16];
    for (i, block) in blocks.iter().enumerate() {
        let last = i + 1 == count;
        fed += u64::try_from(block.len()).unwrap_or(0);
        let mut bytes = [0u8; 128];
        bytes[..block.len().min(128)].copy_from_slice(&block[..block.len().min(128)]);
        for (j, word) in words.iter_mut().enumerate() {
            let mut eight = [0u8; 8];
            eight.copy_from_slice(&bytes[8 * j..8 * j + 8]);
            *word = u64::from_le_bytes(eight);
        }
        h = f(&h, &words, fed, 0, last, 12);
    }
    let mut out = [0u8; 64];
    for (j, word) in h.iter().enumerate() {
        out[8 * j..8 * j + 8].copy_from_slice(&word.to_le_bytes());
    }
    out
}
