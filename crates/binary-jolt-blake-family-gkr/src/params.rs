//! The BLAKE family's shared constants and the parameter record the netlist
//! builder takes.
//!
//! The three members share one G mixing function at word level — the same
//! four modular sums, the same XOR rotations at different amounts — and differ
//! in the word width, the round count, the message schedule and the state
//! initialization and finalization. [`FamilyParams`] records those differences;
//! the builder and the Lean composition proof read only the record.
//!
//! | Member | Word | Rounds | Rotations | Use |
//! |---|---|---|---|---|
//! | BLAKE2s | 32 | 10 | 16, 12, 8, 7 | guest and recursion hash |
//! | BLAKE3 | 32 | 7 | 16, 12, 8, 7 | guest and recursion hash |
//! | BLAKE2b / BLAKE2F | 64 | variable (12 standard) | 32, 24, 16, 63 | EIP-152 precompile 0x09 |

/// The BLAKE2s initialisation vector, RFC 7693 (the SHA-256 IV).
#[rustfmt::skip]
pub const IV32: [u32; 8] = [
    0x6a09_e667, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a,
    0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19,
];

/// The BLAKE2b initialisation vector, RFC 7693.
#[rustfmt::skip]
pub const IV64: [u64; 8] = [
    0x6a09_e667_f3bc_c908, 0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b, 0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1, 0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b, 0x5be0_cd19_137e_2179,
];

/// The ten-round message permutation of BLAKE2s, RFC 7693. BLAKE2b's twelve
/// rounds read rows `r mod 12` of the same table.
#[rustfmt::skip]
pub const SIGMA: [[usize; 16]; 12] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

/// BLAKE3's message permutation, the reference implementation's
/// `MSG_PERMUTATION`: applied once per round after the first, so round `r`
/// reads slot `i` of the block permuted `r` times.
pub const BLAKE3_PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// BLAKE3's seven-round schedule: row `r` holds the original block index
/// slot `i` reads at round `r`, the permutation composed `r` times.
#[must_use]
pub fn blake3_sigma() -> [[usize; 16]; 7] {
    let mut sigma = [[0usize; 16]; 7];
    let mut current: [usize; 16] = std::array::from_fn(|i| i);
    for row in &mut sigma {
        *row = current;
        let next: [usize; 16] = std::array::from_fn(|i| current[BLAKE3_PERM[i]]);
        current = next;
    }
    sigma
}

/// BLAKE3's block flags: the first and last blocks of a chunk, the parent
/// nodes, and the root call.
pub const CHUNK_START: u32 = 1 << 0;
/// See [`CHUNK_START`].
pub const CHUNK_END: u32 = 1 << 1;
/// See [`CHUNK_START`].
pub const PARENT: u32 = 1 << 2;
/// See [`CHUNK_START`].
pub const ROOT: u32 = 1 << 3;

/// The G-index quadruples of one round's eight G calls, shared by every
/// member: four column calls then four diagonal calls.
#[rustfmt::skip]
pub const G_INDICES: [[usize; 4]; 8] = [
    [0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15],
    [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14],
];

/// The differences between the family's members the netlist builder reads.
///
/// One family record drives [`crate::build`] for every member: the word width
/// and round count fix the netlist's shape, the rotations and the message
/// schedule fix the G calls, the chaining-value feedforward mode fixes the
/// output checks, and the caller's init closure fixes the working state's
/// entry values.
#[derive(Clone, Debug)]
pub struct FamilyParams {
    /// Bits per word: thirty-two or sixty-four.
    pub word_bits: usize,
    /// Compression rounds: ten for BLAKE2s, seven for BLAKE3, one for a
    /// BLAKE2F round row.
    pub rounds: usize,
    /// The G function's four rotation amounts.
    pub rotations: [usize; 4],
    /// The message schedule, one row of sixteen block-word indices per round.
    pub sigma: Vec<[usize; 16]>,
    /// Whether the feedforward XORs the chaining value into the output
    /// (`cv ⊕ v ⊕ v'`, BLAKE2s) or not (`v ⊕ v'`, BLAKE3's chaining value;
    /// the root output's second half `v' ⊕ cv` stays in the lincheck).
    pub chaining_xor: bool,
}

/// The BLAKE2s record: thirty-two-bit words, ten rounds, the XOR feedforward.
#[must_use]
pub fn blake2s_params() -> FamilyParams {
    FamilyParams {
        word_bits: 32,
        rounds: 10,
        rotations: [16, 12, 8, 7],
        sigma: SIGMA[..10].to_vec(),
        chaining_xor: true,
    }
}

/// The BLAKE3 record: thirty-two-bit words, seven rounds, the composed
/// message permutation, the plain feedforward.
#[must_use]
pub fn blake3_params() -> FamilyParams {
    FamilyParams {
        word_bits: 32,
        rounds: 7,
        rotations: [16, 12, 8, 7],
        sigma: blake3_sigma().to_vec(),
        chaining_xor: false,
    }
}

/// The BLAKE2F single-round record for one round of the EIP-152 compression:
/// sixty-four-bit words, the four slots' rotations, the round's message
/// permutation.
///
/// A full BLAKE2F call chains `rounds` rows through the port-call ABI, the
/// round's `sigma` row `r mod 12` of [`SIGMA`].
#[must_use]
pub fn blake2f_round_params(round: usize) -> FamilyParams {
    FamilyParams {
        word_bits: 64,
        rounds: 1,
        rotations: [32, 24, 16, 63],
        sigma: vec![SIGMA[round % 12]],
        chaining_xor: true,
    }
}
