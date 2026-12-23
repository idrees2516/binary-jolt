//! The aligned-subcube placement for MosaicPCS.

/// One component's placement: its subcube inside the packed hypercube.
///
/// The subcube is *aligned*: its offset is a multiple of `2^log_len`, so
/// the component's local coordinates are the low bits of the global index
/// and the suffix selects the high bits. That alignment is exactly what
/// lets a claim on the component lift to a claim on `G` by appending
/// fixed Boolean coordinates (Magnetar §5.2, Equation (4)).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placement {
    /// The component's index in the layout.
    pub component: usize,
    /// The log of the component's length (its number of variables).
    pub log_len: usize,
    /// The subcube's offset: a multiple of `2^log_len`.
    pub offset: usize,
    /// The packed hypercube's log length, fixed at build time.
    log_total: usize,
}

impl Placement {
    /// The Boolean suffix selecting this subcube, in coordinate order
    /// (coordinate `log_len + j` is entry `j`).
    pub fn suffix_bits(&self) -> Vec<bool> {
        let value = self.offset >> self.log_len;
        (0..self.suffix_width())
            .map(|j| (value >> j) & 1 == 1)
            .collect()
    }

    /// The number of suffix coordinates: `log_total - log_len`.
    pub fn suffix_width(&self) -> usize {
        self.log_total - self.log_len
    }

    /// The suffix as field elements, in coordinate order.
    pub fn suffix_fields(&self) -> Vec<jolt_field::F128> {
        self.suffix_bits().into_iter().map(bool_field).collect()
    }
}

/// A field element for a Boolean suffix coordinate.
fn bool_field(bit: bool) -> jolt_field::F128 {
    use jolt_field::{One, Zero};
    if bit {
        jolt_field::F128::one()
    } else {
        jolt_field::F128::zero()
    }
}

/// The full placement of every component on one hypercube.
#[derive(Clone, Debug)]
pub struct SubcubeLayout {
    log_total: usize,
    placements: Vec<Placement>,
}

impl SubcubeLayout {
    /// The packed hypercube's log length.
    pub fn log_total(&self) -> usize {
        self.log_total
    }

    /// The placements, in component order.
    pub fn placements(&self) -> impl Iterator<Item = &Placement> {
        self.placements.iter()
    }

    /// Checks that each component table has exactly its reserved length.
    ///
    /// A length that is not a power of two at all is reported as
    /// [`NotPowerOfTwo`](super::Error::NotPowerOfTwo); a power of two that
    /// disagrees with the placement is a [`LengthMismatch`].
    pub fn check_components(
        &self,
        components: &[Vec<jolt_field::F128>],
    ) -> Result<(), super::Error> {
        for (placement, table) in self.placements.iter().zip(components) {
            if !table.len().is_power_of_two() {
                return Err(super::Error::NotPowerOfTwo {
                    index: placement.component,
                    length: table.len(),
                });
            }
            if table.len() != 1 << placement.log_len {
                return Err(super::Error::LengthMismatch {
                    index: placement.component,
                    actual: table.len(),
                    expected: 1 << placement.log_len,
                });
            }
        }
        Ok(())
    }
}

/// Builds a [`SubcubeLayout`] one component at a time.
///
/// Components are placed in arrival order at the lowest aligned free
/// offset, growing the hypercube (doubling `log_total`) when nothing fits.
/// The strategy is deterministic; callers that care about packing density
/// (the gaps cost zero-padding in `G`) can sort by descending length
/// before building — the placement invariants hold either way.
#[derive(Default)]
pub struct SubcubeLayoutBuilder {
    log_total: usize,
    placements: Vec<Placement>,
}

impl SubcubeLayoutBuilder {
    /// An empty builder.
    pub fn new() -> Self {
        Self {
            log_total: 0,
            placements: Vec::new(),
        }
    }

    /// Adds a component with the given log length.
    pub fn add(&mut self, log_len: usize) -> &mut Self {
        let component = self.placements.len();
        let mut log_total = self.log_total.max(log_len);
        let offset = loop {
            let candidate = self.free_offset(log_len, 1 << log_total);
            if let Some(offset) = candidate {
                break offset;
            }
            log_total += 1;
        };
        self.log_total = log_total;
        self.placements.push(Placement {
            component,
            log_len,
            offset,
            log_total: 0,
        });
        self
    }

    /// Adds every log length in the iterator, in order.
    pub fn extend(mut self, log_lens: impl IntoIterator<Item = usize>) -> Self {
        for log_len in log_lens {
            let _ = self.add(log_len);
        }
        self
    }

    /// Freezes the layout, fixing every placement's suffix width.
    pub fn build(self) -> SubcubeLayout {
        let log_total = self.log_total;
        let placements = self
            .placements
            .into_iter()
            .map(|mut placement| {
                placement.log_total = log_total;
                placement
            })
            .collect();
        SubcubeLayout {
            log_total,
            placements,
        }
    }

    /// The lowest aligned offset of size `2^log_len` that does not collide
    /// with a placed subcube, within the cube of size `2^limit`.
    fn free_offset(&self, log_len: usize, limit: usize) -> Option<usize> {
        let size = 1 << log_len;
        let mut offset = 0;
        while offset + size <= limit {
            let collision = self.placements.iter().any(|placed| {
                let placed_size = 1 << placed.log_len;
                offset < placed.offset + placed_size
                    && placed.offset < offset + size
            });
            if !collision {
                return Some(offset);
            }
            offset += size;
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::SubcubeLayoutBuilder;

    #[test]
    fn subcubes_are_disjoint_aligned_and_covered() {
        let log_lens = [3usize, 3, 2, 1, 4, 0];
        let layout = SubcubeLayoutBuilder::new().extend(log_lens).build();
        let placements: Vec<_> = layout.placements().cloned().collect();
        // Alignment: every offset is a multiple of the component's size.
        for placed in &placements {
            assert_eq!(placed.offset % (1 << placed.log_len), 0);
            assert_eq!(placed.offset >> placed.log_len >> placed.suffix_width(), 0);
        }
        // Disjointness: pairwise non-overlapping intervals.
        for (i, a) in placements.iter().enumerate() {
            for b in placements.iter().skip(i + 1) {
                let a_size = 1usize << a.log_len;
                let b_size = 1usize << b.log_len;
                assert!(
                    a.offset + a_size <= b.offset || b.offset + b_size <= a.offset,
                    "components {a:?} and {b:?} overlap"
                );
            }
        }
        // Every placement sits inside the hypercube.
        for placed in &placements {
            assert!(placed.offset + (1 << placed.log_len) <= 1 << layout.log_total());
        }
    }

    #[test]
    fn builder_grows_the_cube_when_needed() {
        // Two 2^3 components fit in a 2^4 cube; a third forces 2^5.
        let layout = SubcubeLayoutBuilder::new().extend([3usize, 3]).build();
        assert_eq!(layout.log_total(), 4);
        let layout = SubcubeLayoutBuilder::new().extend([3usize, 3, 3]).build();
        assert_eq!(layout.log_total(), 5);
    }

    #[test]
    fn suffix_bits_select_the_offset() {
        let layout = SubcubeLayoutBuilder::new().extend([1usize, 2]).build();
        let placements: Vec<_> = layout.placements().cloned().collect();
        for placed in placements {
            let bits = placed.suffix_bits();
            let rebuilt: usize = bits
                .iter()
                .enumerate()
                .map(|(j, &bit)| if bit { 1usize << j } else { 0 })
                .sum::<usize>()
                << placed.log_len;
            assert_eq!(rebuilt, placed.offset);
        }
    }
}
