//! The seed-streamed expansion of the flat matrices: one 32-byte seed, AES-CTR
//! and shake256 streams behind one trait, and the ring-element columns they
//! produce inside cache.
//!
//! The paper's engineering law: recomputation in L2 cache beats DRAM bandwidth
//! — Talon expands its flat matrices from a 32-byte seed via AES-CTR (vaes)
//! rather than streaming 10–120 MiB of keys from DRAM, on the observation the
//! paper itself notes is the same bet our architecture already makes for
//! virtual trace columns. The flat lanes hold zero-byte commitment keys: the
//! matrix `A` is never materialized, its columns recomputed band-by-band as
//! the committing pass touches them.
//!
//! [`AesCtr128`] is a self-contained AES-128 counter stream (the FIPS-197
//! cipher in CTR mode, verified against the standard's test vectors in the
//! tests below); [`ShakeStream`] is the shake256 XOF of our stack. Both are
//! deterministic functions of the 32-byte seed and the domain label, so the
//! verifier recomputes exactly the columns the prover committed under.

/// A deterministic byte stream expanded from a 32-byte seed: the flat
/// matrices' only key material.
pub trait SeedStream {
    /// Fills `out` with the next bytes of the stream.
    fn fill(&mut self, out: &mut [u8]);

    /// The stream's seed, for domain-separated re-derivation.
    fn seed(&self) -> [u8; 32];
}

/// An AES-128 counter-mode stream over a 32-byte seed: the key is the seed's
/// low half, the initial counter block the high half, big-endian, with the
/// last 32 bits as the incrementing counter word.
#[derive(Clone)]
pub struct AesCtr128 {
    seed: [u8; 32],
    round_keys: [[u8; 16]; 11],
    counter_block: [u8; 16],
    keystream: [u8; 16],
    used: usize,
}

impl AesCtr128 {
    /// The stream of `seed`, domain-separated by `label`.
    #[must_use]
    pub fn new(label: &[u8], seed: [u8; 32]) -> Self {
        // The domain separation: the label is absorbed into the seed through
        // one shake256 squeeze, so distinct lanes expand distinct matrices.
        use shake::digest::{ExtendableOutput, Update, XofReader};
        let mut sponge = shake::Shake256::default();
        sponge.update(label);
        sponge.update(&seed);
        let mut reader = sponge.finalize_xof();
        let mut material = [0_u8; 32];
        reader.read(&mut material);
        let mut key = [0_u8; 16];
        key.copy_from_slice(&material[..16]);
        let mut counter = [0_u8; 16];
        counter.copy_from_slice(&material[16..32]);
        counter[12..].fill(0);
        Self {
            seed,
            round_keys: key_schedule(&key),
            counter_block: counter,
            keystream: [0; 16],
            used: 16,
        }
    }

    /// The stream from pre-derived key material — the flat columns' cached
    /// derivation: the label/seed separation ran once, the counter seeks
    /// per column.
    #[must_use]
    pub fn from_material(key: [u8; 16], counter: [u8; 16], start_block: u64) -> Self {
        let mut counter_block = counter;
        let word = (start_block & 0xffff_ffff) as u32;
        counter_block[12..].copy_from_slice(&word.to_be_bytes());
        Self {
            seed: [0; 32],
            round_keys: key_schedule(&key),
            counter_block,
            keystream: [0; 16],
            used: 16,
        }
    }

    /// The stream of `seed` domain-separated by `label`, its counter
    /// seeked to `start_block` — the random-access derivation the flat
    /// matrices' per-column expansion rides (the paper's counter-derivation
    /// shape: each column an independent function of the index).
    #[must_use]
    pub fn new_at(label: &[u8], seed: [u8; 32], start_block: u64) -> Self {
        let mut stream = Self::new(label, seed);
        // The counter word is the last 32 bits, big-endian; the seek wraps
        // exactly the 32-bit counter's own wrap.
        let word = (start_block & 0xffff_ffff) as u32;
        stream.counter_block[12..].copy_from_slice(&word.to_be_bytes());
        // The keystream buffer is empty at the new position.
        stream.used = 16;
        stream
    }

    /// One block of keystream, advancing the counter.
    fn next_block(&mut self) -> [u8; 16] {
        let encrypted = encrypt_block(&self.counter_block, &self.round_keys);
        // The last 32 bits increment, big-endian, wrapping.
        let mut word = u32::from_be_bytes([
            self.counter_block[12],
            self.counter_block[13],
            self.counter_block[14],
            self.counter_block[15],
        ]);
        word = word.wrapping_add(1);
        self.counter_block[12..].copy_from_slice(&word.to_be_bytes());
        encrypted
    }
}

impl AesCtr128 {
    /// The software fill: one byte at a time through the FIPS-197 core —
    /// the reference lane the hardware path is differentially tested against.
    pub(crate) fn fill_software(&mut self, out: &mut [u8]) {
        for byte in out.iter_mut() {
            if self.used == 16 {
                self.keystream = self.next_block();
                self.used = 0;
            }
            *byte = self.keystream[self.used];
            self.used += 1;
        }
    }
}

impl SeedStream for AesCtr128 {
    fn fill(&mut self, out: &mut [u8]) {
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("aes") {
            self.fill_hw(out);
            return;
        }
        self.fill_software(out);
    }

    fn seed(&self) -> [u8; 32] {
        self.seed
    }
}

/// The hardware AES expansion: AES-NI single blocks, VAES-512 four-block
/// chains — the paper's `vaes` backend (its Appendix B.3 Table 12), producing
/// the byte-identical CTR keystream as the software FIPS-197 core.
#[cfg(target_arch = "x86_64")]
impl AesCtr128 {
    /// Whether the host runs the VAES-512 pipeline.
    fn vaes512_supported() -> bool {
        static SUPPORTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *SUPPORTED.get_or_init(|| {
            std::arch::is_x86_feature_detected!("vaes") && std::arch::is_x86_feature_detected!("avx512f")
        })
    }

    /// The stream's derived key and initial counter block — the cached
    /// material for [`Self::from_material`].
    #[must_use]
    pub fn material(&self) -> ([u8; 16], [u8; 16]) {
        let mut counter = self.counter_block;
        counter[12..].fill(0);
        (self.round_keys[0], counter)
    }

    /// The counter word as big-endian `u32`, and its increment.
    fn counter_word(&self) -> u32 {
        u32::from_be_bytes([
            self.counter_block[12],
            self.counter_block[13],
            self.counter_block[14],
            self.counter_block[15],
        ])
    }

    /// Writes the counter word back, big-endian.
    fn set_counter_word(&mut self, word: u32) {
        self.counter_block[12..].copy_from_slice(&word.to_be_bytes());
    }

    /// The hardware fill: drains the buffered block, then runs whole blocks
    /// through the pipeline, VAES-512 four at a time when the host carries it.
    fn fill_hw(&mut self, out: &mut [u8]) {
        let mut written = 0;
        // Drain the buffered keystream first.
        if self.used < 16 {
            let take = (16 - self.used).min(out.len());
            out[..take].copy_from_slice(&self.keystream[self.used..self.used + take]);
            written = take;
            self.used += take;
            if written == out.len() {
                return;
            }
        }
        debug_assert_eq!(self.used, 16);
        let vaes = Self::vaes512_supported();
        let mut keys = [unsafe { core::mem::zeroed() }; 11];
        for (wide, bytes) in keys.iter_mut().zip(self.round_keys.iter()) {
            *wide = unsafe { core::arch::x86_64::_mm_loadu_si128(bytes.as_ptr().cast()) };
        }
        // The widened key schedule hoists once per fill: the kernel round
        // cut — the per-chunk rebuild paid eleven broadcasts for every
        // sixty-four keystream bytes, the very overhead the paper's
        // register-resident discipline never pays.
        let mut keys512 = [unsafe { core::arch::x86_64::_mm512_setzero_si512() }; 11];
        if vaes {
            for (wide, narrow) in keys512.iter_mut().zip(keys.iter()) {
                *wide = unsafe { core::arch::x86_64::_mm512_broadcast_i32x4(*narrow) };
            }
        }
        while out.len() - written >= 16 {
            let room = out.len() - written;
            if vaes && room >= 64 {
                // Four counter blocks through the VAES-512 chain.
                let base = self.counter_word();
                let mut blocks = [[0_u8; 16]; 4];
                for (lane, block) in blocks.iter_mut().enumerate() {
                    *block = self.counter_block;
                    let word = base.wrapping_add(lane as u32);
                    block[12..].copy_from_slice(&word.to_be_bytes());
                }
                let counters = unsafe {
                    core::arch::x86_64::_mm512_loadu_si512(blocks.as_ptr().cast())
                };
                let stream = unsafe { hw::blocks_vaes(counters, &keys512) };
                let mut bytes = [0_u8; 64];
                unsafe { core::arch::x86_64::_mm512_storeu_si512(bytes.as_mut_ptr().cast(), stream) };
                out[written..written + 64].copy_from_slice(&bytes);
                written += 64;
                self.set_counter_word(base.wrapping_add(4));
            } else {
                // One counter block through the AES-NI chain.
                let counter =
                    unsafe { core::arch::x86_64::_mm_loadu_si128(self.counter_block.as_ptr().cast()) };
                let block = unsafe { hw::block_aesni(counter, &keys) };
                let mut bytes = [0_u8; 16];
                unsafe { core::arch::x86_64::_mm_storeu_si128(bytes.as_mut_ptr().cast(), block) };
                out[written..written + 16].copy_from_slice(&bytes);
                written += 16;
                self.set_counter_word(self.counter_word().wrapping_add(1));
            }
        }
        // A trailing partial block runs one more block through the pipeline.
        if written < out.len() {
            let counter =
                unsafe { core::arch::x86_64::_mm_loadu_si128(self.counter_block.as_ptr().cast()) };
            let block = unsafe { hw::block_aesni(counter, &keys) };
            unsafe { core::arch::x86_64::_mm_storeu_si128(self.keystream.as_mut_ptr().cast(), block) };
            self.set_counter_word(self.counter_word().wrapping_add(1));
            let take = out.len() - written;
            out[written..].copy_from_slice(&self.keystream[..take]);
            self.used = take;
        }
    }
}

/// The hardware AES round pipelines.
#[cfg(target_arch = "x86_64")]
mod hw {
    /// One AES-128 block through the AES-NI round chain.
    #[target_feature(enable = "aes")]
    pub(crate) unsafe fn block_aesni(
        counter: core::arch::x86_64::__m128i,
        keys: &[core::arch::x86_64::__m128i; 11],
    ) -> core::arch::x86_64::__m128i {
        let mut state = unsafe { core::arch::x86_64::_mm_xor_si128(counter, keys[0]) };
        for key in keys.iter().take(10).skip(1) {
            state = unsafe { core::arch::x86_64::_mm_aesenc_si128(state, *key) };
        }
        unsafe { core::arch::x86_64::_mm_aesenclast_si128(state, keys[10]) }
    }

    /// Four AES-128 blocks through the VAES-512 round chain — the paper's
    /// four-blocks-per-register expansion shape.
    #[target_feature(enable = "vaes,avx512f")]
    pub(crate) unsafe fn blocks_vaes(
        counters: core::arch::x86_64::__m512i,
        keys: &[core::arch::x86_64::__m512i; 11],
    ) -> core::arch::x86_64::__m512i {
        let mut state = unsafe { core::arch::x86_64::_mm512_xor_si512(counters, keys[0]) };
        for key in keys.iter().take(10).skip(1) {
            state = unsafe { core::arch::x86_64::_mm512_aesenc_epi128(state, *key) };
        }
        unsafe { core::arch::x86_64::_mm512_aesenclast_epi128(state, keys[10]) }
    }
}

/// A shake256 XOF stream: the paper's ROM hash, the stream of our stack.
#[derive(Clone)]
pub struct ShakeStream {
    seed: [u8; 32],
    label: Vec<u8>,
    state: shake::Shake256Reader,
}

impl ShakeStream {
    /// The stream of `seed`, domain-separated by `label`.
    #[must_use]
    pub fn new(label: &[u8], seed: [u8; 32]) -> Self {
        use shake::digest::{ExtendableOutput, Update};
        let mut sponge = shake::Shake256::default();
        sponge.update(label);
        sponge.update(&seed);
        Self {
            seed,
            label: label.to_vec(),
            state: sponge.finalize_xof(),
        }
    }

    /// The stream's label, for callers that re-derive.
    #[must_use]
    pub fn label(&self) -> &[u8] {
        &self.label
    }
}

impl SeedStream for ShakeStream {
    fn fill(&mut self, out: &mut [u8]) {
        use shake::digest::XofReader;
        self.state.read(out);
    }

    fn seed(&self) -> [u8; 32] {
        self.seed
    }
}

/// The AES S-box.
const SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab,
    0x76, 0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4,
    0x72, 0xc0, 0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71,
    0xd8, 0x31, 0x15, 0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2,
    0xeb, 0x27, 0xb2, 0x75, 0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6,
    0xb3, 0x29, 0xe3, 0x2f, 0x84, 0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb,
    0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf, 0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45,
    0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8, 0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5,
    0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2, 0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44,
    0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73, 0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a,
    0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb, 0xe0, 0x32, 0x3a, 0x0a, 0x49,
    0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79, 0xe7, 0xc8, 0x37, 0x6d,
    0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08, 0xba, 0x78, 0x25,
    0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a, 0x70, 0x3e,
    0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e, 0xe1,
    0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb,
    0x16,
];

/// The round constant words.
const RCON: [u8; 11] = [
    0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36,
];

/// The AES-128 key schedule: ten round keys after the master key.
fn key_schedule(key: &[u8; 16]) -> [[u8; 16]; 11] {
    let mut words = [[0_u8; 4]; 44];
    for (index, chunk) in key.chunks(4).enumerate() {
        words[index].copy_from_slice(chunk);
    }
    for round in 4..44 {
        let mut temp = words[round - 1];
        if round % 4 == 0 {
            temp.rotate_left(1);
            for byte in temp.iter_mut() {
                *byte = SBOX[usize::from(*byte)];
            }
            temp[0] ^= RCON[round / 4];
        }
        for (index, byte) in temp.iter_mut().enumerate() {
            *byte ^= words[round - 4][index];
        }
        words[round] = temp;
    }
    let mut keys = [[0_u8; 16]; 11];
    for (round, key) in keys.iter_mut().enumerate() {
        for word in 0..4 {
            key[word * 4..word * 4 + 4].copy_from_slice(&words[round * 4 + word]);
        }
    }
    keys
}

/// One AES-128 block encryption (FIPS-197).
fn encrypt_block(block: &[u8; 16], round_keys: &[[u8; 16]; 11]) -> [u8; 16] {
    let mut state = *block;
    xor_round_key(&mut state, &round_keys[0]);
    for round in 1..10 {
        sub_bytes(&mut state);
        shift_rows(&mut state);
        mix_columns(&mut state);
        xor_round_key(&mut state, &round_keys[round]);
    }
    sub_bytes(&mut state);
    shift_rows(&mut state);
    xor_round_key(&mut state, &round_keys[10]);
    state
}

fn sub_bytes(state: &mut [u8; 16]) {
    for byte in state.iter_mut() {
        *byte = SBOX[usize::from(*byte)];
    }
}

fn shift_rows(state: &mut [u8; 16]) {
    // Column-major state: row r is state[r], state[4+r], state[8+r], state[12+r].
    let original = *state;
    for (target, source) in SHIFT_MAP.iter().enumerate() {
        state[target] = original[*source];
    }
}

const SHIFT_MAP: [usize; 16] = [
    0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11,
];

fn mix_columns(state: &mut [u8; 16]) {
    for column in state.chunks_exact_mut(4) {
        let mixed = mix_column(column[0], column[1], column[2], column[3]);
        column.copy_from_slice(&mixed);
    }
}

/// MixColumns of one column.
fn mix_column(a0: u8, a1: u8, a2: u8, a3: u8) -> [u8; 4] {
    [
        xtime(a0) ^ xtime(a1) ^ a1 ^ a2 ^ a3,
        xtime(a1) ^ xtime(a2) ^ a2 ^ a3 ^ a0,
        xtime(a2) ^ xtime(a3) ^ a3 ^ a0 ^ a1,
        xtime(a3) ^ xtime(a0) ^ a0 ^ a1 ^ a2,
    ]
}

fn xtime(byte: u8) -> u8 {
    // The reduction triggers on the byte's high bit, carried out of the shift.
    let doubled = byte << 1;
    doubled ^ (u8::from(byte & 0x80 != 0) * 0x1b)
}

fn xor_round_key(state: &mut [u8; 16], key: &[u8; 16]) {
    for (byte, round) in state.iter_mut().zip(key) {
        *byte ^= round;
    }
}

#[cfg(test)]
mod tests {
    use super::{AesCtr128, SeedStream, ShakeStream};

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    // keep: (a) the AES-128 core matches FIPS-197's appendix C.1 vector
    #[test]
    fn aes_core_matches_fips_197() {
        // The direct vector: the private core under test encrypts the
        // appendix C.1 plaintext under the C.1 key to the C.1 ciphertext.
        assert_eq!(hex(&super_encrypt_probe()), "69c4e0d86a7b0430d8cdb78070b4c55a");
    }

    /// The FIPS-197 C.1 vector, run through the private core.
    fn super_encrypt_probe() -> [u8; 16] {
        let key: [u8; 16] = [
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c,
            0x0d, 0x0e, 0x0f,
        ];
        let block: [u8; 16] = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc,
            0xdd, 0xee, 0xff,
        ];
        super::encrypt_block(&block, &super::key_schedule(&key))
    }

    // keep: (b) the CTR stream matches the NIST CTR example's first block
    #[test]
    fn ctr_stream_matches_nist_ctr_example() {
        // The NIST Block Cipher Modes of Operation CTR example: key
        // 2b7e151628aed2a6abf7158809cf4f3c, initial counter
        // f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff; Block #1's OutputBlock — the
        // keystream — is ec8cdf7398607cb0f2d21675ea9ea1e4.
        let keystream = super_ctr_probe();
        assert_eq!(hex(&keystream), "ec8cdf7398607cb0f2d21675ea9ea1e4");
    }

    /// The first CTR keystream block from the standard's key and counter.
    fn super_ctr_probe() -> [u8; 16] {
        let key: [u8; 16] = [
            0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09,
            0xcf, 0x4f, 0x3c,
        ];
        let counter: [u8; 16] = [
            0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa, 0xfb, 0xfc,
            0xfd, 0xfe, 0xff,
        ];
        super::encrypt_block(&counter, &super::key_schedule(&key))
    }

    // keep: (c) both streams are deterministic and domain-separated
    #[test]
    fn streams_are_deterministic_and_separated() {
        let seed = [7_u8; 32];
        let mut first = AesCtr128::new(b"lane/a", seed);
        let mut second = AesCtr128::new(b"lane/a", seed);
        let mut other = AesCtr128::new(b"lane/b", seed);
        let mut left = [0_u8; 64];
        let mut right = [0_u8; 64];
        let mut third = [0_u8; 64];
        first.fill(&mut left);
        second.fill(&mut right);
        other.fill(&mut third);
        assert_eq!(left, right, "deterministic");
        assert_ne!(left, third, "labels domain-separate");

        let mut shake_first = ShakeStream::new(b"lane/a", seed);
        let mut shake_second = ShakeStream::new(b"lane/a", seed);
        let mut shake_other = ShakeStream::new(b"lane/b", seed);
        let mut s_left = [0_u8; 64];
        let mut s_right = [0_u8; 64];
        let mut s_third = [0_u8; 64];
        shake_first.fill(&mut s_left);
        shake_second.fill(&mut s_right);
        shake_other.fill(&mut s_third);
        assert_eq!(s_left, s_right);
        assert_ne!(s_left, s_third);
        // The two stream families differ on the same label.
        assert_ne!(left, s_left);

        assert_eq!(shake_first.seed(), seed);
        assert_eq!(first.seed(), seed);
    }
}

#[cfg(test)]
mod hw_tests {
    use super::{AesCtr128, SeedStream};

    // keep: the hardware pipeline is byte-identical to the FIPS-197 core
    // across whole four-block chains, single blocks, and partial blocks.
    #[test]
    fn hardware_stream_matches_software_core() {
        #[cfg(target_arch = "x86_64")]
        {
            if !std::arch::is_x86_feature_detected!("aes") {
                return;
            }
            let seed = [0x42_u8; 32];
            // The lengths sweep whole 64-byte VAES chains, 16-byte AES-NI
            // blocks, and every partial residue.
            for len in [
                64_usize, 128, 192, 16, 17, 63, 65, 100, 1000, 1027,
            ] {
                let mut hardware = AesCtr128::new(b"lane/hw-diff", seed);
                let mut software = AesCtr128::new(b"lane/hw-diff", seed);
                let mut hw_out = vec![0_u8; len];
                hardware.fill(&mut hw_out);
                // The software path: block-by-block through the FIPS-197
                // core, one byte at a time.
                let mut sw_out = vec![0_u8; len];
                for byte in sw_out.iter_mut() {
                    let mut one = [0_u8; 1];
                    software.fill_software(&mut one);
                    *byte = one[0];
                }
                assert_eq!(hw_out, sw_out, "hardware and software agree at len {len}");
            }
        }
    }
}
