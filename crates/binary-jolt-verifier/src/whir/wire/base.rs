//! The bytes of the base close at the last private level (`specs/zk-whir.md`,
//! "Opening event order", step 6): every length and the nonce's presence come
//! from the schedule.

use super::*;

impl BaseClose {
    /// Checks the close against the last level of a private `schedule`: its
    /// `k` overflow fields, `D` fields of `m*`, and the nonce of its base
    /// site.
    pub(crate) fn validate(&self, schedule: &Schedule) -> Result<(), WhirError> {
        let (i, level, lanes) = schedule.last_private()?;
        validate_overflow(level, &self.overflow)?;
        let bits = schedule.base_grind_bits();
        validate_nonce(bits, self.nonce, WhirPhase::Batch, i + 1, 0)?;
        let coefficients = lanes.coefficients();
        WhirCommitment::check_length(WhirPart::FinalValues, coefficients, self.masked.len())
    }

    /// Writes the overflow, `[μ_star, e_star]`, the nonce at a positive base
    /// difficulty of `schedule`, `m*` and `h_star`, each field raw.
    pub(crate) fn write(&self, out: &mut Vec<u8>, schedule: &Schedule) {
        write_elements(out, &self.overflow);
        write_elements(out, &self.scalars);
        write_nonce(out, schedule.base_grind_bits(), self.nonce);
        write_elements(out, &self.masked);
        write_elements(out, &[self.h]);
    }

    /// The number `D` of `m*` coefficients at the last level of a private
    /// `schedule`.
    pub(crate) fn coefficients(schedule: &Schedule) -> Option<usize> {
        Some(schedule.last_private().ok()?.2.coefficients())
    }

    /// Skips [`Self::write`]'s fields without allocating, reading the nonce.
    pub(super) fn skip(reader: &mut Reader<'_>, schedule: &Schedule) -> Option<()> {
        let (_, level, lanes) = schedule.last_private().ok()?;
        reader.skip(16usize.checked_mul(level.overflow_len().checked_add(2)?)?)?;
        let _ = reader.optional_nonce(schedule.base_grind_bits())?;
        reader.skip(16usize.checked_mul(lanes.coefficients().checked_add(1)?)?)
    }

    /// Reads [`Self::write`]'s fields at the lengths of a private `schedule`.
    pub(in crate::whir) fn read(reader: &mut Reader<'_>, schedule: &Schedule) -> Option<Self> {
        let (_, level, lanes) = schedule.last_private().ok()?;
        Some(Self {
            overflow: reader.elements(WhirPart::Overflow, level.overflow_len())?,
            scalars: reader.pair()?,
            nonce: reader.optional_nonce(schedule.base_grind_bits())?.value(),
            masked: reader.elements(WhirPart::FinalValues, lanes.coefficients())?,
            h: reader.element()?,
        })
    }
}

#[cfg(all(test, feature = "test-utils"))]
#[expect(clippy::unwrap_used, reason = "a panic is how a test fails")]
mod tests {
    use super::*;
    use crate::commitment::BitsGeometry;

    // keep: (d) the base close sends the overflow, the scalar pair, the base
    // site's nonce, `m*` and `h_star` in that order, and validation refuses a
    // missing nonce or a vector of another length
    #[test]
    fn base_close_bytes_follow_the_schedule() {
        let level = [(3, 2, 6, Queries::Count(1), None)];
        let schedule = Schedule::from_levels(BitsGeometry { log_rows: 4 }, &level).unwrap();
        let schedule = schedule.with_johnson_level(0).unwrap();
        let schedule = schedule.with_private_lanes(1).unwrap();
        let schedule = schedule.with_base_grind_bits(GrindBits::new(3));
        let e = OpeningElement::from_raw;
        let mut base = BaseClose {
            overflow: (1..4).map(e).collect(),
            scalars: [e(4), e(5)],
            nonce: Some(6),
            masked: (7..47).map(e).collect(),
            h: e(47),
        };
        assert_eq!(base.validate(&schedule), Ok(()));
        let mut bytes = Vec::new();
        base.write(&mut bytes, &schedule);
        let mut expected: Vec<u8> = (1..6u128).flat_map(u128::to_le_bytes).collect();
        expected.extend(6u64.to_le_bytes());
        expected.extend((7..48u128).flat_map(u128::to_le_bytes));
        assert_eq!(bytes, expected);
        let mut reader = Reader::new(&bytes);
        assert_eq!(BaseClose::read(&mut reader, &schedule), Some(base.clone()));
        assert!(reader.finished());
        base.nonce = None;
        assert!(base.validate(&schedule).is_err());
        base.nonce = Some(6);
        let _ = base.masked.pop();
        let short = base.validate(&schedule);
        assert!(matches!(
            short,
            Err(WhirError::Shape {
                part: WhirPart::FinalValues,
                ..
            })
        ));
    }
}
