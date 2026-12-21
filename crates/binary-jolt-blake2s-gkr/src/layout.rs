//! The GPU-friendly witness layout: flat, structure-of-arrays,
//! power-of-two padded.
//!
//! The honest witness arrives as rows — `Vec<Vec<u32>>`, one row per
//! compression, each row the family's word count (355 for BLAKE2s, 260 for
//! BLAKE3's chunk, 515 for the carry-hint rows). That shape chases a pointer
//! per row and pads nothing: a GPU fed it would gather per row and stall on
//! ragged lengths. The device layout here is the opposite: **one flat
//! backing buffer** of `u32` words with a fixed table of plane descriptors
//! — every plane a contiguous, power-of-two-strided slice of the backing
//! buffer, no interior pointers, the whole witness one `memcpy` to the
//! device.
//!
//! The planes mirror the record's own partitions, each lifted out of the
//! interleaved rows into its own stream — the structure-of-arrays shape the
//! kernels consume directly:
//!
//! ```text
//!     boundary   instances × boundary_pad_words   the whole padded row
//!     cv         instances × 8                    the chaining value
//!     block      instances × 16                   the message block
//!     folds      instances × folds_pad            the fold words
//!     advice     instances × advice_pad           the committed sums
//!     out        instances × 8                    the outputs
//! ```
//!
//! Every stride is a power of two (the folds and advice planes pad their
//! word counts up), every plane's length is a power of two times its
//! stride, and the planes are disjoint and contiguous — the layout's
//! [`Plane`] descriptors carry the offsets, so the device side can stage
//! the backing buffer once and slice the planes by descriptor, the same
//! arena pattern `binary-jolt-cuda`'s `DeviceTable`/`Region` machinery
//! uses for the Keccak GKR. The leaf continuation chunks and the Merkle
//! commitments then ride the planes in parallel on the GPU while the
//! control flow — the layer pipeline, the challenger — stays on the CPU.

use crate::blake2s::Family;

/// One plane of the device layout: a contiguous, power-of-two-strided slice
/// of the backing buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plane {
    /// The plane's offset in the backing buffer, in words.
    pub offset: usize,
    /// The plane's length in words, `instances × stride`.
    pub len: usize,
    /// The plane's stride in words, one instance's share, a power of two.
    pub stride: usize,
}

impl Plane {
    /// The instance `i`, word `j` of the plane, as an offset in the backing
    /// buffer.
    #[must_use]
    pub fn at(&self, instance: usize, word: usize) -> usize {
        self.offset + instance * self.stride + word
    }
}

/// The device layout of one family's batched witness: the flat backing
/// buffer and the plane descriptors.
///
/// The boundary plane carries the padded rows the commitment table `Q`
/// reads; the column planes carry the record's own partitions as separate
/// streams. Both views are exact: the column planes are the boundary rows
/// re-partitioned, and [`rows`](GpuLayout::rows) recovers the witness from
/// the boundary plane alone.
#[derive(Clone, Debug)]
pub struct GpuLayout {
    /// The instances of the batch, a power of two.
    pub instances: usize,
    /// The witness's unpadded row length, the family's word count.
    pub row_words: usize,
    /// The padded row length, the boundary table's word width, a power of
    /// two at least the row length.
    pub boundary_pad_words: usize,
    /// The flat backing buffer: every plane a contiguous slice of it.
    pub backing: Vec<u32>,
    /// The boundary plane, the padded rows in batch order.
    pub boundary: Plane,
    /// The chaining-value plane.
    pub cv: Plane,
    /// The message-block plane.
    pub block: Plane,
    /// The fold-words plane, power-of-two padded past the family's fold
    /// count.
    pub folds: Plane,
    /// The advice plane, the committed sums, power-of-two padded.
    pub advice: Plane,
    /// The output plane.
    pub out: Plane,
}

/// The power of two at or above `n`.
fn pow2_at_least(n: usize) -> usize {
    n.max(1).next_power_of_two()
}

impl GpuLayout {
    /// Lay a family's batched rows out for the device.
    ///
    /// The rows are the witness's — one per instance, each the family's word
    /// count (with the carry-hint words appended when hinted) — and the pad
    /// is the boundary table's word width, at least the row length and a
    /// power of two (512 for BLAKE2s and BLAKE3, 1,024 for the hinted
    /// BLAKE2s rows).
    ///
    /// # Panics
    /// Panics when the pad is not a power of two at least the row length, or
    /// when the rows' lengths disagree.
    pub fn new(fam: &Family, rows: &[Vec<u32>], boundary_pad_words: usize) -> Self {
        let row_words = rows.first().map_or(0, Vec::len);
        assert!(row_words <= boundary_pad_words, "the pad covers the row");
        assert!(
            boundary_pad_words.is_power_of_two(),
            "the pad is a power of two"
        );
        let instances = rows.len();
        let folds_pad = pow2_at_least(fam.folds.len());
        let advice_pad = pow2_at_least(fam.advice_words());

        // The column planes read the row's own partitions; the folds and
        // advice planes pad their strides, so a padding instance's words
        // stay zero.
        let boundary = Plane {
            offset: 0,
            len: instances * boundary_pad_words,
            stride: boundary_pad_words,
        };
        let cv = Plane {
            offset: boundary.offset + boundary.len,
            len: instances * 8,
            stride: 8,
        };
        let block = Plane {
            offset: cv.offset + cv.len,
            len: instances * 16,
            stride: 16,
        };
        let folds = Plane {
            offset: block.offset + block.len,
            len: instances * folds_pad,
            stride: folds_pad,
        };
        let advice = Plane {
            offset: folds.offset + folds.len,
            len: instances * advice_pad,
            stride: advice_pad,
        };
        let out = Plane {
            offset: advice.offset + advice.len,
            len: instances * 8,
            stride: 8,
        };

        let total = out.offset + out.len;
        let mut backing = vec![0u32; total];
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(row.len(), row_words, "every row the same word count");
            backing[boundary.at(i, 0)..boundary.at(i, 0) + row_words].copy_from_slice(row);
            backing[cv.at(i, 0)..cv.at(i, 0) + 8].copy_from_slice(&row[0..8]);
            backing[block.at(i, 0)..block.at(i, 0) + 16].copy_from_slice(&row[8..24]);
            let folds_at = 24 + fam.folds.len();
            backing[folds.at(i, 0)..folds.at(i, 0) + fam.folds.len()]
                .copy_from_slice(&row[24..folds_at]);
            let advice_words = fam.advice_words();
            backing[advice.at(i, 0)..advice.at(i, 0) + advice_words]
                .copy_from_slice(&row[folds_at..folds_at + advice_words]);
            let out_at = fam.out();
            backing[out.at(i, 0)..out.at(i, 0) + 8].copy_from_slice(&row[out_at..out_at + 8]);
        }

        Self {
            instances,
            row_words,
            boundary_pad_words,
            backing,
            boundary,
            cv,
            block,
            folds,
            advice,
            out,
        }
    }

    /// The backing buffer's size in bytes — the one `memcpy` the device
    /// takes.
    #[must_use]
    pub fn bytes(&self) -> usize {
        self.backing.len() * 4
    }

    /// The witness's rows, recovered from the boundary plane: the padded
    /// rows truncated to the row length. The round trip back through the
    /// layout is the identity on the rows.
    #[must_use]
    pub fn rows(&self) -> Vec<Vec<u32>> {
        (0..self.instances)
            .map(|i| {
                let base = self.boundary.at(i, 0);
                self.backing[base..base + self.row_words].to_vec()
            })
            .collect()
    }

    /// The layout's invariants, checked: every plane's stride and length a
    /// power-of-two multiple, the planes disjoint and covering the backing
    /// buffer contiguously.
    #[must_use]
    pub fn invariants_hold(&self) -> bool {
        let planes = [
            self.boundary,
            self.cv,
            self.block,
            self.folds,
            self.advice,
            self.out,
        ];
        let mut expected_offset = 0usize;
        for plane in planes {
            if !plane.stride.is_power_of_two() || plane.len != self.instances * plane.stride {
                return false;
            }
            if plane.offset != expected_offset {
                return false;
            }
            expected_offset += plane.len;
        }
        expected_offset == self.backing.len() && self.instances.is_power_of_two()
    }
}

#[cfg(test)]
mod tests {
    #![expect(clippy::unwrap_used, reason = "a test fails by panicking")]
    use super::*;
    use crate::witness::{generate_honest, CompressInput};

    fn one_batch(log: usize) -> Vec<Vec<u32>> {
        let inputs: Vec<CompressInput> = (0..(1usize << log).min(6))
            .map(|i| CompressInput {
                cv: [u32::from(u16::try_from(i).unwrap_or(0)); 8],
                block: std::array::from_fn(|w| u32::from(u16::try_from(i).unwrap_or(0)) << 16 | w as u32),
                t: 64 * u64::try_from(i + 1).unwrap_or(0),
                last: i % 2 == 0,
            })
            .collect();
        generate_honest(log, &inputs).unwrap().boundary.words
    }

    /// (c) The layout's own invariants: power-of-two strides, disjoint
    /// contiguous planes, the backing buffer one flat upload.
    #[test]
    fn planes_are_flat_pow2_and_disjoint() {
        for log in [2usize, 3] {
            let rows = one_batch(log);
            let layout = GpuLayout::new(&Family::BLAKE2S, &rows, 512);
            assert!(layout.invariants_hold());
            assert_eq!(layout.boundary_pad_words, 512);
            assert_eq!(layout.folds.stride, 4, "three folds padded to four");
            assert_eq!(layout.advice.stride, 512, "320 advice words padded");
            assert_eq!(layout.bytes(), layout.backing.len() * 4);
        }
    }

    /// (a) The layout is an exact view: the rows round-trip through the
    /// boundary plane, and the column planes carry the row's partitions.
    #[test]
    fn rows_round_trip_through_the_boundary_plane() {
        let rows = one_batch(3);
        let layout = GpuLayout::new(&Family::BLAKE2S, &rows, 512);
        assert_eq!(layout.rows(), rows);
        for (i, row) in rows.iter().enumerate() {
            let cv: Vec<u32> = (0..8).map(|w| layout.backing[layout.cv.at(i, w)]).collect();
            assert_eq!(cv, row[0..8]);
            let block: Vec<u32> = (0..16).map(|w| layout.backing[layout.block.at(i, w)]).collect();
            assert_eq!(block, row[8..24]);
            let out: Vec<u32> = (0..8).map(|w| layout.backing[layout.out.at(i, w)]).collect();
            assert_eq!(out, row[347..355]);
        }
    }

    /// (c) The BLAKE3 chunk family lays out through the same planes, its
    /// four folds already a power of two.
    #[test]
    fn blake3_chunks_lay_out_the_same() {
        let inputs: Vec<crate::blake3::CompressInput> = (0..4)
            .map(|i| crate::blake3::CompressInput {
                cv: [u32::from(u16::try_from(i).unwrap_or(0)); 8],
                block: std::array::from_fn(|w| w as u32 + u32::from(u16::try_from(i).unwrap_or(0))),
                t: u64::try_from(i).unwrap_or(0),
                len: 64,
                flags: crate::blake3::CHUNK_END,
            })
            .collect();
        let rows = crate::witness::generate_honest_blake3_chunk(2, &inputs)
            .unwrap()
            .boundary
            .words;
        let layout = GpuLayout::new(&crate::blake3::CHUNK, &rows, 512);
        assert!(layout.invariants_hold());
        assert_eq!(layout.folds.stride, 4, "four folds are their own pad");
        assert_eq!(layout.advice.stride, 256, "224 advice words padded");
        assert_eq!(layout.rows(), rows);
    }
}
