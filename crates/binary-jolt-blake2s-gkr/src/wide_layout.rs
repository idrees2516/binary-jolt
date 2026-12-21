//! The GPU-friendly witness layout of the wide family: flat planes over
//! u64 words.
//!
//! The u64 arm of [`crate::layout`]: the wide family's honest witness
//! arrives as u64 rows — `Vec<Vec<u64>>`, one row per compression, each
//! row 419 u64 words for the record and 611 for the carry-hint rows — and
//! the device layout is the same structure-of-arrays shape over them: one
//! flat backing buffer of u64 words with a fixed table of plane
//! descriptors, every plane a contiguous, power-of-two-strided slice, the
//! whole witness one `memcpy` to the device. The boundary plane carries
//! the padded rows the commitment table `Q` reads — padded in u64 words,
//! 512 for the record's 419 and 1,024 for the hinted 611 — with the
//! paired-table-words view the reduction's `bit_table` derives at
//! commitment time.
//!
//! The planes mirror the record's own partitions, lifted out of the
//! interleaved rows:
//!
//! ```text
//!     boundary   instances × boundary_pad_u64   the whole padded row
//!     cv         instances × 8                   the chaining value
//!     block      instances × 16                  the message block
//!     folds      instances × folds_pad          the counter and flag words
//!     advice     instances × advice_pad          the committed sums
//!     out        instances × 8                   the outputs
//! ```

use crate::wide::WideFamily;

/// One plane of the wide device layout: a contiguous, power-of-two-strided
/// slice of the backing buffer, in u64 words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plane {
    /// The plane's offset in the backing buffer, in u64 words.
    pub offset: usize,
    /// The plane's length in u64 words, `instances × stride`.
    pub len: usize,
    /// The plane's stride in u64 words, one instance's share, a power of
    /// two.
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

/// The device layout of one wide family's batched witness: the flat backing
/// buffer of u64 words and the plane descriptors.
///
/// The boundary plane carries the padded rows the commitment table `Q`
/// reads; the column planes carry the record's own partitions as separate
/// streams. Both views are exact: the column planes are the boundary rows
/// re-partitioned, and [`rows`](WideGpuLayout::rows) recovers the witness
/// from the boundary plane alone.
#[derive(Clone, Debug)]
pub struct WideGpuLayout {
    /// The instances of the batch, a power of two.
    pub instances: usize,
    /// The witness's unpadded row length, in u64 words.
    pub row_words: usize,
    /// The padded row length, the boundary plane's stride in u64 words, a
    /// power of two at least the row length.
    pub boundary_pad_words: usize,
    /// The flat backing buffer of u64 words: every plane a contiguous
    /// slice of it.
    pub backing: Vec<u64>,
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

/// The power of two at or above `n`, in u64 words.
fn pow2_at_least(n: usize) -> usize {
    n.max(1).next_power_of_two()
}

impl WideGpuLayout {
    /// Lay a wide family's batched u64 rows out for the device.
    ///
    /// The rows are the witness's — one per instance, each the family's
    /// u64 word count (with the carry-hint words appended when hinted) —
    /// and the pad is the boundary plane's stride in u64 words, at least
    /// the row length and a power of two: 512 for the record's 419-word
    /// rows, 1,024 for the hinted 611-word rows.
    ///
    /// # Panics
    /// Panics when the pad is not a power of two at least the row length,
    /// or when the rows' lengths disagree.
    pub fn new(fam: &WideFamily, rows: &[Vec<u64>], boundary_pad_words: usize) -> Self {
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
        let mut backing = vec![0u64; total];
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
        self.backing.len() * 8
    }

    /// The witness's u64 rows, recovered from the boundary plane: the
    /// padded rows truncated to the row length. The round trip back through
    /// the layout is the identity on the rows.
    #[must_use]
    pub fn rows(&self) -> Vec<Vec<u64>> {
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
    use crate::witness::{generate_honest_wide, generate_honest_wide_carry_hint};

    /// A tiny deterministic generator for test inputs.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            self.0 ^ self.0 >> 31
        }
    }

    fn one_batch(log: usize, hinted: bool) -> Vec<Vec<u64>> {
        let rng = &mut Rng(41);
        let inputs: Vec<crate::wide::CompressInput> = (0..(1usize << log).min(6))
            .map(|i| crate::wide::CompressInput {
                cv: std::array::from_fn(|w| rng.next().wrapping_add(u64::try_from(w).unwrap_or(0))),
                block: std::array::from_fn(|w| rng.next().wrapping_add(u64::try_from(w * 0x100 + i).unwrap_or(0))),
                t: 128 * u128::try_from(i + 1).unwrap_or(0),
                last: i % 2 == 0,
            })
            .collect();
        if hinted {
            generate_honest_wide_carry_hint(log, &inputs).unwrap().rows
        } else {
            generate_honest_wide(log, &inputs).unwrap().rows
        }
    }

    /// (c) The layout's own invariants: power-of-two strides, disjoint
    /// contiguous planes, the backing buffer one flat upload.
    #[test]
    fn planes_are_flat_pow2_and_disjoint() {
        for log in [2usize, 3] {
            let rows = one_batch(log, false);
            let layout = WideGpuLayout::new(&WideFamily::BLAKE2B, &rows, 512);
            assert!(layout.invariants_hold());
            assert_eq!(layout.boundary_pad_words, 512, "419 u64 words pad to 512");
            assert_eq!(layout.folds.stride, 4, "three folds padded to four");
            assert_eq!(layout.advice.stride, 512, "384 advice words padded");
            assert_eq!(layout.bytes(), layout.backing.len() * 8);
        }
    }

    /// (a) The layout is an exact view: the u64 rows round-trip through
    /// the boundary plane, and the column planes carry the row's partitions.
    #[test]
    fn rows_round_trip_through_the_boundary_plane() {
        let rows = one_batch(3, false);
        let layout = WideGpuLayout::new(&WideFamily::BLAKE2B, &rows, 512);
        assert_eq!(layout.rows(), rows);
        for (i, row) in rows.iter().enumerate() {
            let cv: Vec<u64> = (0..8).map(|w| layout.backing[layout.cv.at(i, w)]).collect();
            assert_eq!(cv, row[0..8]);
            let block: Vec<u64> =
                (0..16).map(|w| layout.backing[layout.block.at(i, w)]).collect();
            assert_eq!(block, row[8..24]);
            let out: Vec<u64> = (0..8).map(|w| layout.backing[layout.out.at(i, w)]).collect();
            assert_eq!(out, row[411..419]);
        }
    }

    /// (c) The carry-hint rows lay out through the same planes, the 611
    /// u64 words padding to the 1,024-word plane.
    #[test]
    fn carry_hint_rows_lay_out_the_same() {
        let rows = one_batch(3, true);
        let layout = WideGpuLayout::new(&WideFamily::BLAKE2B, &rows, 1024);
        assert!(layout.invariants_hold());
        assert_eq!(layout.boundary_pad_words, 1024);
        assert_eq!(layout.row_words, 611);
        assert_eq!(layout.rows(), rows);
    }
}
