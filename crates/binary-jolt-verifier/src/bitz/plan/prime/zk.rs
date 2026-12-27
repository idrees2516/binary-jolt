//! The zero-knowledge prime sites and their exact charge `G` (`specs/zk-bitz.md`, "Planner
//! and admission", step 3).

use std::cmp::Ordering;

use num_bigint::BigUint;

use super::super::arith::ceil_shift;
use super::{fixed_charge, minimum_modulus, FqSites, PlanError, PrimeSource, Site};

impl Site {
    /// The least modulus whose grind is at most `g`, or `None` above `u128::MAX`.
    fn threshold(self, g: u8) -> Option<u128> {
        let c = u128::from(self.loss);
        let support = match 128u32.checked_sub(u32::from(g)) {
            Some(_) => minimum_modulus(c, u32::from(g))?,
            None => ceil_shift(c, u32::from(g) - 128),
        };
        support.checked_add(if self.reduced { 2 } else { 0 })
    }

    /// `count * sum 2^g(q)` over every integer `q` in `[low, high)`. The grind does not
    /// increase with `q`, so the walk runs down from the top of the interval.
    fn interval_work(self, low: u128, high: u128) -> Result<BigUint, PlanError> {
        let last = high
            .checked_sub(1)
            .filter(|&q| q >= low)
            .ok_or(PlanError::Overflow)?;
        let (mut g, mut top, mut total) = (self.grind(last)?, high, BigUint::ZERO);
        while top > low {
            let start = self.threshold(g).map_or(top, |t| t.clamp(low, top));
            total += BigUint::from(top - start) << usize::from(g);
            top = start;
            g = g.checked_add(1).ok_or(PlanError::Overflow)?;
        }
        Ok(total * self.count)
    }
}

/// The zero-knowledge challenge sites of `specs/zk-bitz.md` ("Prime-field events"): P4's
/// sites, then the residual rounds, whose challenges exclude zero and one, and the
/// degree-four batch draw `theta`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::bitz::plan) struct ZkSites(pub FqSites);

impl ZkSites {
    /// Rounds of the four-coordinate residual sum-check, each sending one quadratic pair.
    pub const RESIDUAL_ROUNDS: u64 = 4;
    /// Elements of the batch send `(a, d)`.
    pub const BATCH_SENDS: u64 = 2;

    fn list(self) -> [Site; 6] {
        let [joint, outer, lambda, inner] = self.0.list();
        let residual = Site {
            reduced: true,
            ..Site::new(2, Self::RESIDUAL_ROUNDS)
        };
        [joint, outer, lambda, inner, residual, Site::new(4, 1)]
    }
}

/// An exact nonnegative rational with an unbounded numerator, ordered by value. The
/// sampled charge `G` needs it: the residual support `q - 2` moves its grind thresholds off
/// the power-of-two grid that lets [`FqSites::expected_work`] fit a `u128`.
#[derive(Clone, Debug)]
pub struct Charge {
    num: BigUint,
    den: u128,
}

impl Charge {
    fn integer(value: u128) -> Self {
        Self {
            num: value.into(),
            den: 1,
        }
    }

    /// The mean of `sum count * 2^g(q)` over every integer `q` in `[low, high)`, plus `extra`.
    fn mean(
        sites: impl IntoIterator<Item = Site>,
        low: u128,
        high: u128,
        extra: u128,
    ) -> Result<Self, PlanError> {
        let den = high
            .checked_sub(low)
            .filter(|&d| d != 0)
            .ok_or(PlanError::Overflow)?;
        let mut num = BigUint::from(extra) * den;
        for site in sites {
            num += site.interval_work(low, high)?;
        }
        Ok(Self { num, den })
    }
}

impl Ord for Charge {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * other.den).cmp(&(&other.num * self.den))
    }
}

impl PartialOrd for Charge {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Charge {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Charge {}

impl PrimeSource {
    /// Step 3 of `specs/zk-bitz.md`: P3's choice over the zero-knowledge sites with the
    /// charge `G`, or `None` when a site or the projection exceeds the grind limit.
    pub(in crate::bitz::plan) fn choose_zk(
        defect_bits: u32,
        r_max: u8,
        sites: ZkSites,
    ) -> Result<Option<(Self, Charge)>, PlanError> {
        let (source, charge) = Self::choose_by(
            defect_bits,
            r_max,
            |q0| Ok(Charge::integer(fixed_charge(sites.list(), q0)?)),
            |_, low, high, projection| Charge::mean(sites.list(), low, high, projection),
        )?;
        Ok(source.admits(sites.list())?.then_some((source, charge)))
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigUint;

    use super::{Charge, FqSites, ZkSites};
    use crate::bitz::plan::tables::INTERVAL_EIGHTHS;

    // keep: (c) The exact charge equals P3's unit-scaled mean on the clear sites, and a direct
    // sum over every integer of small intervals, including the reduced residual support.
    #[test]
    #[expect(clippy::unwrap_used, reason = "every tested interval has a grind")]
    fn zk_charge_is_the_mean_over_every_integer() {
        for r in 1..=12u8 {
            for eighths in INTERVAL_EIGHTHS {
                for (m, n, guards) in [(0, 1, false), (1, 10, true), (26, 36, true)] {
                    let sites = FqSites::new(m, n, guards);
                    let high = 1u128 << (128 - u32::from(r));
                    let low = high / 8 * u128::from(eighths);
                    let ratio = sites.expected_work(r, eighths).unwrap();
                    let exact = Charge {
                        num: ratio.numerator().into(),
                        den: ratio.denominator(),
                    };
                    assert_eq!(Charge::mean(sites.list(), low, high, 0), Ok(exact));
                }
            }
        }
        let grind = |c: u64, support: u128| {
            let target = BigUint::from(c) << 128;
            (0..=256)
                .find(|&g| BigUint::from(support) << g >= target)
                .unwrap()
        };
        // m = 3 with guards and n = 9: (loss, count, support offset) of the joint, outer,
        // lambda and inner draws, the residual rounds on q - 2 and the batch draw.
        let literal = [
            (4u64, 1u32, 0u128),
            (2, 3, 0),
            (1, 1, 0),
            (2, 9, 0),
            (2, 4, 2),
            (4, 1, 0),
        ];
        let sites = ZkSites(FqSites::new(3, 9, true));
        for (low, high) in [
            (3, 200),
            ((1 << 100) - 5, (1 << 100) + 40),
            (u128::MAX - 70, u128::MAX),
        ] {
            let mut num = BigUint::from(7u8) * (high - low);
            for q in low..high {
                for (loss, count, offset) in literal {
                    num += BigUint::from(count) << grind(loss, q - offset);
                }
            }
            let exact = Charge {
                num,
                den: high - low,
            };
            assert_eq!(Charge::mean(sites.list(), low, high, 7), Ok(exact));
        }
    }
}
