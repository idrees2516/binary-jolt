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

/// One ring element from the next [`CELLS_PER_RING`] cells: cell `i`'s four
/// words at coefficients `4·i .. 4·i + 4`.
fn pack_ring(cells: &[F128]) -> RingElt {
    let mut coefficients = [0_u64; RING_COEFFICIENTS];
    for (index, words) in cells
        .iter()
        .take(CELLS_PER_RING)
        .map(cell_words)
        .enumerate()
    {
        let base = index * 4;
        coefficients[base..base + 4].copy_from_slice(&words.map(u64::from));
    }
    RingElt::from_coefficients(coefficients)
}

/// Packs one member table into ring elements, cell-major.
///
/// The table's cell count must be a multiple of [`CELLS_PER_RING`] — every
/// cube the lane admits (`2^k`, `k ≥ 5`) is.
///
/// # Panics
/// Panics when the cell count is not a multiple of 32 — the aggregate
/// module's shape checks reject such tables before packing.
#[must_use]
pub fn pack_table(table: &[F128]) -> Vec<RingElt> {
    assert!(
        table.len().is_multiple_of(CELLS_PER_RING),
        "the table is a whole number of rings"
    );
    table.chunks(CELLS_PER_RING).map(pack_ring).collect()
}

/// The stacked witness of `tables`: their ring elements table-major,
/// reshaped into the flat lane's balanced `rows × columns` layout, the
/// last column zero-padded to the row count, with the parameters that
/// layout commits under.
///
/// One pass, in place: every ring slot of the layout is written once,
/// straight from the cells it packs, the columns split across the pool —
/// no per-table allocation, no second copy of the witness.
#[must_use]
pub fn stacked_witness(
    kappa: usize,
    seed: [u8; 32],
    tables: &[&[F128]],
) -> (AjtaiParams, OwnedColumns) {
    use rayon::prelude::*;
    // Where each table's rings start in the member-major sequence.
    let mut total = 0_usize;
    let starts: Vec<usize> = tables
        .iter()
        .map(|table| {
            let start = total;
            total += table.len() / CELLS_PER_RING;
            start
        })
        .collect();
    let rows = total.isqrt().max(1);
    let columns = total.div_ceil(rows).max(1);
    let mut witness: Vec<Vec<RingElt>> = (0..columns)
        .into_par_iter()
        .map(|_| vec![RingElt::zero(); rows])
        .collect();
    witness
        .par_iter_mut()
        .enumerate()
        .for_each(|(column, slots)| {
            for (row, slot) in slots.iter_mut().enumerate() {
                let index = column * rows + row;
                if index >= total {
                    return;
                }
                let table = starts.partition_point(|&start| start <= index) - 1;
                let ring = index - starts[table];
                *slot = pack_ring(&tables[table][ring * CELLS_PER_RING..]);
            }
        });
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
