//! The witness packing: member tables into kestrel ring elements, and the
//! stacked flat-lattice layout all members commit under.
//!
//! One F₂₁₂₈ cell packs as four little-endian 32-bit words, so every
//! coefficient the kestrel lane streams is below `2^32` — the declared
//! witness bound selects the narrow RNS regime, and no coefficient ever
//! needs the ring's modulus reduction. One ring element (`128` u64
//! coefficients) carries `32` cells; a table of `2^k` cells is `2^(k−5)`
//! ring elements, `k ≥ 5`.
//!
//! The stacked witness is member-major: all members' ring elements in
//! member order, reshaped into the flat lane's `rows × columns` layout
//! balanced around `⌈√(total)⌉`, the last column zero-padded to the row
//! count. The same packing runs on both sides — the prover's commit and
//! the revealed mode's recompute — so the binding holds for the packed
//! witness as committed, whatever the tables' bytes.

use binary_jolt_kestrel::ring::RingElt;
use binary_jolt_kestrel::{AjtaiParams, OwnedColumns};
use jolt_field::F128;

/// The F₂₁₂₈ cells one ring element carries: `128` coefficients at four
/// words per cell.
pub const CELLS_PER_RING: usize = 32;

/// The smallest table the lane commits: one full ring element.
pub const MIN_CELLS_LOG: usize = 5;

/// The ring's coefficient count: `R_q = Z_q[Y]/(Y^128 + 1)`.
const RING_COEFFICIENTS: usize = 128;

/// The packed-witness bound every coefficient sits below: four 32-bit
/// words per cell.
const WITNESS_BOUND: u64 = 1 << 32;

/// One cell's four 32-bit little-endian words.
fn cell_words(value: &F128) -> [u32; 4] {
    let raw = value.to_raw().to_le_bytes();
    [
        u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]),
        u32::from_le_bytes([raw[4], raw[5], raw[6], raw[7]]),
        u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]),
        u32::from_le_bytes([raw[12], raw[13], raw[14], raw[15]]),
    ]
}

/// Packs one member table into ring elements, cell-major: cell `i`'s four
/// words land at coefficients `4·(i mod 32) .. 4·(i mod 32) + 4` of ring
/// `i / 32`.
///
/// The table's cell count must be a multiple of [`CELLS_PER_RING`] — every
/// cube the lane admits (`2^k`, `k ≥ 5`) is.
///
/// # Panics
/// Panics when the cell count is not a multiple of 32 — the aggregate
/// module's shape checks reject such tables before packing.
#[must_use]
pub fn pack_table(table: &[F128]) -> Vec<RingElt> {
    table
        .chunks(CELLS_PER_RING)
        .map(|chunk| {
            let mut coefficients = [0_u64; RING_COEFFICIENTS];
            for (index, words) in chunk.iter().map(cell_words).enumerate() {
                let base = index * 4;
                coefficients[base] = u64::from(words[0]);
                coefficients[base + 1] = u64::from(words[1]);
                coefficients[base + 2] = u64::from(words[2]);
                coefficients[base + 3] = u64::from(words[3]);
            }
            RingElt::from_coefficients(coefficients)
        })
        .collect()
}

/// The stacked witness of `members` tables of `2^cells_log` cells: the
/// members' ring elements member-major, reshaped into the flat lane's
/// balanced `rows × columns` layout, the last column zero-padded to the
/// row count, with the parameters that layout commits under.
#[must_use]
pub fn stacked_witness(
    kappa: usize,
    cells_log: usize,
    members: usize,
    seed: [u8; 32],
    tables: &[&[F128]],
) -> (AjtaiParams, OwnedColumns) {
    let mut rings = Vec::new();
    for table in tables {
        rings.extend(pack_table(table));
    }
    let rows = rings.len().isqrt().max(1);
    let columns = rings.len().div_ceil(rows).max(1);
    let mut witness: Vec<Vec<RingElt>> = Vec::with_capacity(columns);
    for column in rings.chunks(rows) {
        let mut full = column.to_vec();
        full.resize(rows, RingElt::zero());
        witness.push(full);
    }
    let params = AjtaiParams {
        kappa,
        rows,
        columns,
        seed,
        witness_bound: WITNESS_BOUND,
    };
    (params, OwnedColumns::new(witness))
}

/// The ring count one member of `2^cells_log` cells packs into.
#[must_use]
pub fn rings_per_member(cells_log: usize) -> usize {
    1_usize << (cells_log - MIN_CELLS_LOG)
}
