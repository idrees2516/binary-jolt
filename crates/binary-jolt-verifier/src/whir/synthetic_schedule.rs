//! Explicit schedules for nonproduction tests, carrying no soundness claim.

use super::{Lanes, Level, LevelKind, OpeningParameters, Queries, Schedule};
use crate::commitment::BitsGeometry;
use crate::grinding::GrindBits;
use crate::whir::error::{try_vec, WhirError, WhirPart};
use crate::whir::join_schedule::JoinSchedule;
use crate::whir::lanes::{FinalizerSites, JoinSites, PrivateJoin};

fn cap_grinding(site: Option<GrindBits>, cap: GrindBits) -> Option<GrindBits> {
    site.map(|bits| if bits.get() > cap.get() { cap } else { bits })
}

impl Schedule {
    /// Test schedule with the same geometry and grind sites at lower difficulty.
    pub fn with_grinding_cap(mut self, cap: GrindBits) -> Self {
        for level in &mut self.levels {
            level.grind_bits = cap_grinding(level.grind_bits, cap);
            level.next_batch_grind_bits = cap_grinding(level.next_batch_grind_bits, cap);
            for bits in &mut level.fold_grind_bits {
                *bits = cap_grinding(*bits, cap);
            }
        }
        self.parameters.bridge_grind_bits = cap_grinding(self.parameters.bridge_grind_bits, cap);
        if let Lanes::Private { entry, base, .. } = &mut self.lanes {
            *entry = cap_grinding(*entry, cap);
            *base = cap_grinding(*base, cap);
        }
        for bits in &mut self.parameters.closing_grind_bits {
            *bits = cap_grinding(*bits, cap);
        }
        self
    }

    /// Explicit test schedule with chain validation, carrying no soundness claim.
    /// Dimensions, rates and query counts may differ from production parameters;
    /// leaf sizes and allocation lengths must still be representable.
    pub fn from_levels(
        geometry: BitsGeometry,
        levels: &[(usize, usize, usize, Queries, Option<GrindBits>)],
    ) -> Result<Self, WhirError> {
        if levels.is_empty() {
            return Err(WhirError::Shape {
                part: WhirPart::Levels,
                expected: 1,
                actual: 0,
            });
        }
        let mu = geometry
            .log_rows
            .checked_add(1)
            .ok_or(WhirError::LengthOverflow {
                part: WhirPart::Rounds,
            })?;
        let mut remaining = mu;
        let mut result = try_vec(WhirPart::Levels, levels.len())?;
        for &(k, c, d, queries, grind_bits) in levels {
            let actual = k.checked_add(c).ok_or(WhirError::LengthOverflow {
                part: WhirPart::Rounds,
            })?;
            if actual != remaining {
                return Err(WhirError::Shape {
                    part: WhirPart::Rounds,
                    expected: remaining,
                    actual,
                });
            }
            result.push(Level::new(k, c, d, queries, grind_bits, 16)?);
            if let Some(level) = result.last_mut() {
                level.fold_grind_bits = vec![None; k];
            }
            remaining = c;
        }
        Ok(Self {
            mu,
            res: remaining,
            levels: result,
            parameters: OpeningParameters {
                bridge_grind_bits: None,
                closing_grind_bits: vec![None; remaining],
            },
            lanes: Lanes::Clear,
        })
    }

    /// The same synthetic schedule with bridge difficulty `bits`.
    pub fn with_bridge_grind_bits(mut self, bits: Option<GrindBits>) -> Self {
        self.parameters.bridge_grind_bits = bits;
        self
    }

    /// Sets protected sites on a synthetic schedule after checking round counts.
    pub fn with_level_grinding(
        mut self,
        index: usize,
        fold_bits: Vec<Option<GrindBits>>,
        batch_bits: Option<GrindBits>,
    ) -> Result<Self, WhirError> {
        let level = self
            .levels
            .get_mut(index)
            .ok_or(WhirError::InvalidSchedule { level: index })?;
        if fold_bits.len() != level.k {
            return Err(WhirError::Shape {
                part: WhirPart::Rounds,
                expected: level.k,
                actual: fold_bits.len(),
            });
        }
        level.fold_grind_bits = fold_bits;
        level.next_batch_grind_bits = batch_bits;
        Ok(self)
    }

    /// Makes a synthetic level Johnson: affine folds and `k` overflow
    /// coefficients, with the Johnson geometry `k ≤ K` and `K + k < n`.
    pub fn with_johnson_level(mut self, index: usize) -> Result<Self, WhirError> {
        let level = self
            .levels
            .get_mut(index)
            .ok_or(WhirError::InvalidSchedule { level: index })?;
        let fits = level.c < usize::BITS as usize
            && level.d < usize::BITS as usize
            && level.k <= 1 << level.c
            && (1usize << level.c) + level.k < 1 << level.d;
        if !fits {
            return Err(WhirError::InvalidSchedule { level: index });
        }
        level.kind = LevelKind::Johnson;
        Ok(self)
    }

    /// Synthetic configuration for nonproduction sampling and phase tests.
    pub fn from_levels_with_parameters(
        geometry: BitsGeometry,
        levels: &[(usize, usize, usize, Queries, Option<GrindBits>)],
        parameters: OpeningParameters,
    ) -> Result<Self, WhirError> {
        let mut schedule = Self::from_levels(geometry, levels)?;
        if parameters.closing_grind_bits.len() != schedule.res {
            return Err(WhirError::Shape {
                part: WhirPart::Rounds,
                expected: schedule.res,
                actual: parameters.closing_grind_bits.len(),
            });
        }
        schedule.parameters = parameters;
        Ok(schedule)
    }
}

impl Schedule {
    /// The join that the experimental policy gives a private trace on this schedule and a
    /// key's static table of `mu_s ≥ 5` variables, both at the trace's width, carrying no
    /// soundness claim: the tail takes this schedule's later levels and sites on the least
    /// power of two of main rows over both messages, and the static table enters with the
    /// trace's level-0 query count when it fits, every position otherwise.
    ///
    /// An `advice` source enters third, after the static table, and the tail carries its
    /// extra rows after the trace's.
    pub fn committed_join(
        &self,
        mu_s: usize,
        advice: Option<&Schedule>,
    ) -> Result<PrivateJoin, WhirError> {
        let invalid = WhirError::InvalidSchedule { level: 0 };
        let (Lanes::Private { entry, base, .. }, Some((first, later))) =
            (self.lanes, self.levels.split_first())
        else {
            return Err(invalid);
        };
        let lanes = self.private_level(0)?.ok_or(invalid.clone())?;
        let advised = advice.map(|advice| advice.private_level(0)).transpose()?;
        let advised = advised
            .map(|lanes| lanes.ok_or(invalid.clone()))
            .transpose()?;
        let static_c = mu_s.checked_sub(first.k).ok_or(invalid.clone())?;
        let messages = (1usize << first.c).checked_add(1 << static_c);
        let message = advised.map_or(0, |advice| advice.coefficients() - advice.extra());
        let messages = messages.and_then(|m| m.checked_add(message));
        let main = messages.and_then(usize::checked_next_power_of_two);
        let top = main.ok_or(invalid.clone())?.trailing_zeros() as usize;
        let mut mu = top;
        let mut levels = try_vec(WhirPart::Levels, later.len())?;
        for at in later {
            mu = mu.checked_sub(at.k).ok_or(invalid.clone())?;
            let d = mu + at.d.saturating_sub(at.c);
            let level = Level {
                c: mu,
                d,
                ..at.clone()
            };
            levels.push(level);
        }
        let ends = &self.parameters.closing_grind_bits;
        let (head, last) = (
            ends.first().copied().flatten(),
            ends.last().copied().flatten(),
        );
        let mut closing = vec![head; mu.saturating_sub(1)];
        closing.push(last);
        let carry = lanes.extra() + advised.map_or(0, |advice| advice.extra());
        let finalizer = FinalizerSites::default();
        let tail = Self {
            mu: top,
            res: mu,
            levels,
            parameters: OpeningParameters {
                bridge_grind_bits: None,
                closing_grind_bits: closing,
            },
            // The tail's entry is the first transition, so its sites are the
            // trace's later sites (`specs/zk-whir.md`, "Private join").
            lanes: Lanes::Private {
                carry,
                entry: first.next_batch_grind_bits,
                base,
                finalizer,
            },
        };
        tail.check_lanes()?;
        let queries = match first.queries {
            Queries::Count(q) if u64::from(q) < 1 << (static_c + 3) => first.queries,
            Queries::Count(_) | Queries::All => Queries::All,
        };
        let statics = Self::static_entrance(mu_s, first.k, queries, None)?;
        let sites = JoinSites {
            bridge: self.parameters.bridge_grind_bits,
            entry,
            rounds: first.fold_grind_bits.clone(),
        };
        let sources = [self.clone(), statics].into_iter().chain(advice.cloned());
        PrivateJoin::new(sources.collect(), sites, tail)
    }

    /// The private advice source that the experimental policy joins to this trace
    /// schedule, carrying no soundness claim: [`Self::ADVICE_MU`] packed variables in two
    /// Johnson levels, the first folding the trace's level-0 `k` with its queries.
    pub fn private_advice(&self) -> Result<Self, WhirError> {
        let first = self.levels.first();
        let first = first.ok_or(WhirError::InvalidSchedule { level: 0 })?;
        let c = Self::ADVICE_MU.checked_sub(first.k + 3);
        let c = c.ok_or(WhirError::InvalidSchedule { level: 0 })?;
        let geometry = BitsGeometry {
            log_rows: Self::ADVICE_MU - 1,
        };
        let levels = [
            (first.k, c + 3, c + 7, first.queries, None),
            (3, c, c + 6, Queries::Count(64), None),
        ];
        let mut schedule = Self::from_levels(geometry, &levels)?
            .with_johnson_level(0)?
            .with_johnson_level(1)?;
        schedule.lanes = Lanes::Private {
            carry: 0,
            entry: None,
            base: None,
            finalizer: FinalizerSites::default(),
        };
        schedule.check_lanes()?;
        Ok(schedule)
    }
}

impl JoinSchedule {
    /// Test join with the same entrances, tail geometry and grind sites.
    pub fn with_grinding_cap(mut self, cap: GrindBits) -> Self {
        self.trace = self.trace.with_grinding_cap(cap);
        self.tail = self.tail.with_grinding_cap(cap);
        self.bridge = cap_grinding(self.bridge, cap);
        self.gq = cap_grinding(self.gq, cap);
        self.gb = cap_grinding(self.gb, cap);
        self
    }
}
