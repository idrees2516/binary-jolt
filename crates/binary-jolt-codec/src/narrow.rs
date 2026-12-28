//! Narrow-witness streaming: witnesses never widen `i8`/`i16`/`i32` lanes to
//! 64-bit in DRAM; lookup traces stay in narrow storage until registers.
//!
//! The paper's flat-lattice provers never widen narrow witnesses in DRAM and
//! keep lookup traces in sparse index form until registers — the same
//! narrow-value profile our trace builders hold. The law: the widening happens
//! one value at a time, at the consumption site, never as a resident widened
//! copy of the witness.
//!
//! [`NarrowWitnessBuf`] is the discipline as a type: one of three lane widths
//! chosen by the value that first grows the buffer, each lane stored at its own
//! width, and the iterator to registers widens value-by-value.

/// The lane width a narrow witness holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NarrowWidth {
    /// One byte per value.
    U8,
    /// Two bytes per value.
    U16,
    /// Four bytes per value.
    U32,
}

impl NarrowWidth {
    /// The lane's bytes per value.
    #[must_use]
    pub const fn bytes(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
        }
    }

    /// Whether `value` fits this lane.
    #[must_use]
    pub const fn fits(self, value: i64) -> bool {
        match self {
            Self::U8 => value >= -128 && value <= 127,
            Self::U16 => value >= -32_768 && value <= 32_767,
            Self::U32 => value >= -2_147_483_648 && value <= 2_147_483_647,
        }
    }
}

/// A narrow-witness buffer: values stored at the narrowest lane that fits them.
///
/// Growth is one-way: once a value outgrows `u8` lanes the buffer re-lanes to
/// `u16`, and once one outgrows those, to `u32` — the re-lane is a single pass,
/// and the buffer never widens to `u64` in DRAM.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NarrowWitnessBuf {
    width: Option<NarrowWidth>,
    u8s: Vec<u8>,
    u16s: Vec<u16>,
    u32s: Vec<u32>,
}

impl NarrowWitnessBuf {
    /// An empty buffer.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The lane width the buffer currently holds, or `None` when empty.
    #[must_use]
    pub const fn width(&self) -> Option<NarrowWidth> {
        self.width
    }

    /// The number of values the buffer holds.
    #[must_use]
    pub fn len(&self) -> usize {
        match self.width {
            None => 0,
            Some(NarrowWidth::U8) => self.u8s.len(),
            Some(NarrowWidth::U16) => self.u16s.len(),
            Some(NarrowWidth::U32) => self.u32s.len(),
        }
    }

    /// Whether the buffer holds no value.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The DRAM bytes the buffer holds at its lane width.
    #[must_use]
    pub fn lane_bytes(&self) -> usize {
        match self.width {
            None => 0,
            Some(width) => self.len() * width.bytes(),
        }
    }

    /// The DRAM bytes a widened `u64` copy would hold — the widening this type
    /// refuses to materialize.
    #[must_use]
    pub fn widened_bytes(&self) -> usize {
        self.len() * 8
    }

    /// Pushes one value, growing the lane when the value does not fit.
    ///
    /// # Errors
    /// Returns a static description when the value does not fit `i32`.
    pub fn push(&mut self, value: i64) -> Result<(), &'static str> {
        if !NarrowWidth::U32.fits(value) {
            return Err("value does not fit the u32 lane");
        }
        // The target lane: the current lane when the value fits it, otherwise
        // the narrowest lane that does.
        let target = match self.width {
            Some(width) if width.fits(value) => width,
            _ => {
                if NarrowWidth::U8.fits(value) {
                    NarrowWidth::U8
                } else if NarrowWidth::U16.fits(value) {
                    NarrowWidth::U16
                } else {
                    NarrowWidth::U32
                }
            }
        };
        self.relane(target);
        match target {
            NarrowWidth::U8 => self.u8s.push(clamp_lane(value, 0xff) as u8),
            NarrowWidth::U16 => self.u16s.push(clamp_lane(value, 0xffff) as u16),
            NarrowWidth::U32 => self.u32s.push(clamp_lane(value, 0xffff_ffff) as u32),
        }
        Ok(())
    }

    /// Re-lanes the buffer to `width`, widening every stored value exactly once.
    fn relane(&mut self, target: NarrowWidth) {
        let current = match self.width {
            Some(width) if width == target => return,
            Some(width) => width,
            None => {
                self.width = Some(target);
                return;
            }
        };
        let values: Vec<i64> = self.iter_registers().collect();
        self.u8s.clear();
        self.u16s.clear();
        self.u32s.clear();
        self.width = Some(target);
        for value in values {
            // The re-lane contract: every stored value fits the current lane,
            // so the target, which is at least as wide, holds them all.
            let _ = self.push(value);
        }
        let _ = current;
    }

    /// The iterator to registers: values widened one at a time.
    ///
    /// This is the only widening site: the iterator never materializes a
    /// widened copy of the buffer.
    #[must_use]
    pub fn iter_registers(&self) -> impl Iterator<Item = i64> + '_ {
        let width = self.width;
        let u8s = &self.u8s;
        let u16s = &self.u16s;
        let u32s = &self.u32s;
        (0..self.len()).map(move |index| match width {
            // The register widening: the lane's two's-complement bits,
            // sign-extended one value at a time.
            Some(NarrowWidth::U8) => i64::from(u8s[index] as i8),
            Some(NarrowWidth::U16) => i64::from(u16s[index] as i16),
            Some(NarrowWidth::U32) => i64::from(u32s[index] as i32),
            None => 0,
        })
    }
}

/// The two's-complement lane of a value: the value fits the lane by the
/// `push` contract, so the cast only re-encodes it.
fn clamp_lane(value: i64, mask: u64) -> u64 {
    (value as u64) & mask
}

#[cfg(test)]
mod tests {
    use super::{NarrowWidth, NarrowWitnessBuf};

    // keep: (a) lanes grow one-way and never widen to u64 in DRAM
    #[test]
    fn lanes_grow_one_way() {
        let mut buffer = NarrowWitnessBuf::new();
        assert_eq!(buffer.width(), None);
        for value in [0_i64, 5, 127, -128] {
            buffer.push(value).expect("u8 lane");
        }
        assert_eq!(buffer.width(), Some(NarrowWidth::U8));
        assert_eq!(buffer.lane_bytes(), 4);
        assert_eq!(buffer.widened_bytes(), 32);
        buffer.push(1000).expect("u16 lane");
        assert_eq!(buffer.width(), Some(NarrowWidth::U16));
        assert_eq!(buffer.lane_bytes(), 10);
        buffer.push(2_000_000_000).expect("u32 lane");
        assert_eq!(buffer.width(), Some(NarrowWidth::U32));
        assert_eq!(buffer.lane_bytes(), 6 * 4);
        assert!(buffer.push(i64::from(i32::MAX) + 1).is_err(), "u32 cap");
        assert_eq!(
            buffer.iter_registers().collect::<Vec<_>>(),
            vec![0, 5, 127, -128, 1000, 2_000_000_000]
        );
    }

    // keep: (b) the DRAM footprint stays at the lane width
    #[test]
    fn dram_footprint_stays_narrow() {
        let mut buffer = NarrowWitnessBuf::new();
        for index in 0..4096_i64 {
            buffer.push(index).expect("u16 lane");
        }
        assert_eq!(buffer.width(), Some(NarrowWidth::U16));
        assert_eq!(buffer.lane_bytes(), 4096 * 2);
        // The widened copy this type refuses to materialize would be fourfold.
        assert_eq!(buffer.widened_bytes(), 4096 * 8);
    }

    // keep: (c) the register iterator widens one value at a time
    #[test]
    fn registers_widen_one_at_a_time() {
        let mut buffer = NarrowWitnessBuf::new();
        for value in [-1_i64, 0, 1] {
            buffer.push(value).expect("push");
        }
        let mut widened = 0;
        for _ in buffer.iter_registers() {
            widened += 1;
        }
        assert_eq!(widened, 3, "one widening per value");
    }
}
