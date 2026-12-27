//! The transitions and masked close of a private walk (`specs/zk-whir.md`,
//! "Opening event order" and "Affine base case and closing"): each nonfinal
//! level's next root and padded samples, the base case at the last level,
//! the tagged positions and the scalar close over the main rows of `m*`.

use super::*;
use crate::points::eq_index;
use crate::whir::base::{bind_scalars, bind_vector, draw_pair, BaseClose};
use crate::whir::code::coordinates;
use crate::whir::merkle::TreeTag;
use crate::whir::private_leaves::{private_leaf_values, BaseCase, LevelFold, TaggedRoot};
use crate::whir::wire::WhirLevelMessage;
use std::borrow::Borrow;

/// Level `i` of `schedule`.
#[derive(Clone, Copy)]
pub(in crate::whir::verify) struct At<'a> {
    pub(super) schedule: &'a Schedule,
    pub(super) level: &'a Level,
    pub(super) i: usize,
}

/// A round's record and its nonce.
pub(super) type Round = (RoundRecord, Option<u32>);

/// The packing claim a private opening starts from (`specs/zk-whir.md`,
/// "Affine opening at a private level"): its target `σ`, level 0's weights on
/// its carried fields and `main`, the multilinear evaluation of its weight on
/// level 0's main coordinates.
pub struct PrivateClaim<'a, M> {
    pub sigma: OpeningElement,
    pub carried: &'a [OpeningElement],
    pub main: M,
}

/// A private opening's evidence in transcript order, as each reader holds it.
pub(in crate::whir::verify) trait Private {
    type Message: Borrow<WhirLevelMessage>;

    /// Enters the level and reads its folds, then its message.
    fn level<T: FieldTranscript<F128>>(
        &mut self,
        walk: &mut Walk,
        at: At<'_>,
        transcript: &mut T,
    ) -> Result<Self::Message, WhirError>;

    /// Checks the level's positions site, draws its positions and reads
    /// their opened tuples.
    fn queries<T: FieldTranscript<F128>>(
        &mut self,
        transcript: &mut T,
        at: At<'_>,
    ) -> Result<LevelQueries<'_>, WhirError>;

    /// Closing round `j`'s record and nonce.
    fn closing(&mut self, j: usize, bits: Option<GrindBits>) -> Result<Round, WhirError>;

    /// Reads clear level `i` and its queries, and returns the final values at
    /// the last level.
    fn complete<T: FieldTranscript<F128>>(
        &mut self,
        walk: &mut Walk,
        schedule: &Schedule,
        level: &Level,
        i: usize,
        transcript: &mut T,
        scratch: &mut MerkleScratch,
    ) -> Result<Option<Vec<OpeningElement>>, WhirError>
    where
        Self: Private<Message = WhirLevelMessage>,
    {
        let at = At { schedule, level, i };
        let message = self.level(walk, at, transcript)?;
        walk.complete(transcript, level, i, &message, scratch, move |transcript| {
            self.queries(transcript, at)
        })?;
        Ok(match message {
            WhirLevelMessage::Final { values, .. } => Some(values),
            WhirLevelMessage::Intermediate { .. } | WhirLevelMessage::Base(_) => None,
        })
    }
}

fn owned(proof: &WhirOpeningProof, i: usize) -> Result<&WhirLevelProof, WhirError> {
    proof
        .levels
        .get(i)
        .ok_or(WhirError::InvalidSchedule { level: i })
}

impl<'p> Private for &'p WhirOpeningProof {
    type Message = &'p WhirLevelMessage;

    fn level<T: FieldTranscript<F128>>(
        &mut self,
        walk: &mut Walk,
        at: At<'_>,
        transcript: &mut T,
    ) -> Result<&'p WhirLevelMessage, WhirError> {
        let evidence = owned(self, at.i)?;
        let (mask, nonce) = (evidence.mask, evidence.batch_nonce);
        walk.enter(transcript, at.schedule, at.i, mask, nonce)?;
        let (rounds, nonces) = (&evidence.rounds, &evidence.round_nonces);
        walk.fold(transcript, at.level, at.i, rounds, nonces)?;
        Ok(&evidence.message)
    }

    fn queries<T: FieldTranscript<F128>>(
        &mut self,
        transcript: &mut T,
        at: At<'_>,
    ) -> Result<LevelQueries<'_>, WhirError> {
        let evidence = owned(self, at.i)?;
        let positions = Walk::positions(transcript, at.level, at.i, evidence.nonce)?;
        Ok((positions, (evidence.leaves.view(), &evidence.digests)))
    }

    fn closing(&mut self, j: usize, _bits: Option<GrindBits>) -> Result<Round, WhirError> {
        let round = self.closing_rounds.get(j).zip(self.closing_nonces.get(j));
        let (&record, &nonce) = round.ok_or(WhirError::JoinFormatMismatch)?;
        Ok((RoundRecord::Scalar(record), nonce))
    }
}

impl OpeningBody<'_, '_> {
    /// Walks a private opening from level 0's folds under one tag per tree.
    pub(in crate::whir::verify) fn run_private<T, M>(
        self,
        transcript: &mut T,
        entry: Entry,
        claim: PrivateClaim<'_, M>,
        tags: &[TreeTag],
    ) -> Result<(), WhirError>
    where
        T: FieldTranscript<F128>,
        M: FnOnce(&[OpeningElement]) -> Result<OpeningElement, WhirError>,
    {
        let schedule = self.schedule;
        let mut walk = Walk::new(self.state, schedule, entry, claim.sigma)?;
        let hints = HintScratch::default();
        match self.proof {
            Evidence::Owned(mut proof) => {
                walk.private(transcript, schedule, &mut proof, claim, tags)
            }
            Evidence::Stream(input) => {
                let mut messages = Messages { input, hints };
                walk.private(transcript, schedule, &mut messages, claim, tags)
            }
            Evidence::Borrowed(bytes) => {
                let mut reader = OpeningReader::network(bytes, schedule, hints)?;
                walk.private(transcript, schedule, &mut reader, claim, tags)?;
                let finished = reader.messages.finished();
                finished.then_some(()).ok_or(WhirError::JoinFormatMismatch)
            }
        }
    }
}

impl Walk {
    fn private<T, M, P>(
        &mut self,
        transcript: &mut T,
        schedule: &Schedule,
        proof: &mut P,
        claim: PrivateClaim<'_, M>,
        tags: &[TreeTag],
    ) -> Result<(), WhirError>
    where
        T: FieldTranscript<F128>,
        M: FnOnce(&[OpeningElement]) -> Result<OpeningElement, WhirError>,
        P: Private,
    {
        let invalid = WhirError::InvalidSchedule { level: 0 };
        for (i, (level, tag)) in schedule.levels().iter().zip(tags).enumerate() {
            let at = At { schedule, level, i };
            let message = proof.level(self, at, transcript)?;
            match Borrow::<WhirLevelMessage>::borrow(&message) {
                WhirLevelMessage::Intermediate {
                    root,
                    overflow,
                    values,
                } => {
                    let &[y1, y2] = values.as_slice() else {
                        return Err(invalid);
                    };
                    self.transition(transcript, at, tag, (*root, overflow, [y1, y2]), proof)?;
                }
                WhirLevelMessage::Base(base) => {
                    return self.close_masked(transcript, at, tag, base, claim, proof);
                }
                WhirLevelMessage::Final { .. } => break,
            }
        }
        Err(invalid)
    }

    /// Opens the level's tree under `tag` at its drawn positions and folds
    /// each opened leaf, with the masks of `base` at the last level.
    fn open<T: FieldTranscript<F128>>(
        &self,
        transcript: &mut T,
        (at, tag): (At<'_>, &TreeTag),
        overflow: &[OpeningElement],
        proof: &mut impl Private,
        base: Option<&BaseCase<'_>>,
    ) -> Result<(Vec<usize>, Vec<OpeningElement>), WhirError> {
        let (positions, (leaves, digests)) = proof.queries(transcript, at)?;
        let root = TaggedRoot {
            suite: self.suite,
            root: &self.root,
            depth: at.level.d,
            tag,
            level: at.i,
        };
        let fold = LevelFold {
            rounds: &self.lane_rounds,
            coefficients: self.lanes(at.i)?.coefficients(),
            domain: self.domain,
            overflow,
        };
        let values = private_leaf_values(&root, &positions, (leaves.lanes, digests), &fold, base)?;
        Ok((positions, values))
    }

    /// Leaves private level `i` after its folds: binds the next root and the
    /// overflow, draws the next root's points and pad matrix, binds its
    /// answers, then opens level `i`'s tree and defers the query claims with
    /// the padded samples to the next level's entry.
    fn transition<T: FieldTranscript<F128>>(
        &mut self,
        transcript: &mut T,
        at: At<'_>,
        tag: &TreeTag,
        (root, overflow, answers): (Digest, &[OpeningElement], [OpeningElement; 2]),
        proof: &mut impl Private,
    ) -> Result<(), WhirError> {
        let next = *self.lanes(at.i + 1)?;
        absorb(transcript, &Digest256(root));
        absorbed_root!(&root);
        append_elements(transcript, overflow)?;
        let pads = PaddedSamples::draw(transcript, next.prefix())?;
        append_elements(transcript, &answers)?;
        let samples = pads.points().into_iter().zip(answers).collect();
        let queries = self.open(transcript, (at, tag), overflow, proof, None)?;
        self.defer(at.level, root, samples, queries, Some(Box::new(pads)));
        Ok(())
    }

    /// `w_f` on the last level's rows `rows..rows + len`: every weight past its
    /// level's `2^c` main coordinates, through the folds from that level. These
    /// are level 0's initial weights on its carried fields, root `j`'s samples
    /// over its carry and pads, from `j = 1` level `j − 1`'s queries, and every
    /// mask.
    fn suffix(
        &self,
        carried: &[OpeningElement],
        rows: usize,
        len: usize,
    ) -> Result<Vec<OpeningElement>, WhirError> {
        let mut suffix = try_vec(WhirPart::FinalValues, len)?;
        suffix.resize(len, OpeningElement::zero());
        let fold = |offset: usize| {
            self.q
                .get(offset..)
                .ok_or(WhirError::ClosingIdentityMismatch)
        };
        let carry = self.lanes(0)?.carry();
        if carried.len() != carry {
            return Err(WhirError::Shape {
                part: WhirPart::LaneValues,
                expected: carry,
                actual: carried.len(),
            });
        }
        for (j, (lambda, gamma, claims)) in self.batches.iter().enumerate() {
            let (fold, main) = (fold(claims.offset)?, 1usize << claims.c);
            if let Some(i) = j.checked_sub(1) {
                let queries = (*lambda, claims.positions.as_slice());
                add_queries(
                    &mut suffix,
                    (fold, rows),
                    self.domain,
                    queries,
                    (main, self.lanes(i)?),
                )?;
            } else {
                for (t, &w) in (main..).zip(carried) {
                    add_tail(&mut suffix, fold, rows, t, w)?;
                }
            }
            let Some(pads) = &claims.pads else {
                continue;
            };
            let mut scale = *gamma;
            for sample in 0..2 {
                for t in main as u64..pads.prefix() + 2 {
                    let value = scale * pads.weight(sample, t);
                    add_tail(&mut suffix, fold, rows, t as usize, value)?;
                }
                scale *= *gamma;
            }
        }
        for &(offset, epsilon, mask) in &self.masks {
            for (t, omega) in mask.entries() {
                add_tail(&mut suffix, fold(offset)?, rows, t, epsilon * omega)?;
            }
        }
        Ok(suffix)
    }

    /// Closes a private walk after its last level's folds, with the claim's
    /// `main` as the main weight of the initial claim.
    fn close_masked<T, M>(
        &mut self,
        transcript: &mut T,
        at: At<'_>,
        tag: &TreeTag,
        base: &BaseClose,
        claim: PrivateClaim<'_, M>,
        proof: &mut impl Private,
    ) -> Result<(), WhirError>
    where
        T: FieldTranscript<F128>,
        M: FnOnce(&[OpeningElement]) -> Result<OpeningElement, WhirError>,
    {
        let (level, i) = (at.level, at.i);
        let lanes = *self.lanes(i)?;
        let closing = &at.schedule.parameters().closing_grind_bits;
        WhirCommitment::check_length(WhirPart::Rounds, level.c, closing.len())?;
        let BaseClose {
            overflow,
            scalars: [mu, e],
            nonce,
            masked,
            h,
        } = base;
        bind_scalars(transcript, overflow, [*mu, *e])?;
        let bits = at.schedule.base_grind_bits();
        check_site(transcript, bits, *nonce, WhirPhase::Batch, i + 1, 0)?;
        let [a, b] = draw_pair(transcript, &lanes, level.d, &self.lane_rounds)?;
        bind_vector(transcript, masked, *h);
        let case = BaseCase {
            a,
            b,
            masked,
            h: *h,
        };
        let _opened = self.open(transcript, (at, tag), overflow, proof, Some(&case))?;
        let rows = 1usize << level.c;
        let (main, extra) = masked
            .split_at_checked(rows)
            .ok_or(WhirError::ClosingIdentityMismatch)?;
        let suffix = self.suffix(claim.carried, rows, extra.len())?;
        let extra: OpeningElement = extra.iter().zip(&suffix).map(|(&m, &w)| m * w).sum();
        self.sigma = (OpeningElement::one() + a) * self.sigma + a * *mu + b * *e - extra;
        let site = RoundSite {
            phase: WhirPhase::Closing,
            level: at.schedule.levels().len(),
        };
        for (j, &bits) in closing.iter().enumerate() {
            let (record, nonce) = proof.closing(j, bits)?;
            let _challenge = self.round(record, nonce, bits, transcript, &site, j)?;
        }
        let point = self
            .q
            .get(self.q.len().saturating_sub(level.c)..)
            .ok_or(WhirError::ClosingIdentityMismatch)?;
        let expected = evaluate(main, point)? * ((claim.main)(&self.q)? + self.weight(&self.q)?);
        record!(fields("whir.closing", &[self.sigma, expected]));
        if self.sigma != expected {
            return Err(WhirError::ClosingIdentityMismatch);
        }
        Ok(())
    }
}

/// Adds `λ^h·X_t(x_h)` for the positions `x_h` of a level with `queried`'s
/// lanes on its next level's coordinates `main ≤ t < D`.
fn add_queries(
    suffix: &mut [OpeningElement],
    (fold, rows): (&[OpeningElement], usize),
    domain: Domain,
    (lambda, positions): (OpeningElement, &[usize]),
    (main, queried): (usize, &LaneDimensions),
) -> Result<(), WhirError> {
    let mut scale = lambda;
    for &x in positions {
        let mut w = [OpeningElement::zero(); 32];
        let w = w
            .get_mut(..queried.transform_log())
            .ok_or(WhirError::ClosingIdentityMismatch)?;
        coordinates(domain, x, w)?;
        for t in main..queried.coefficients() {
            let set = w.iter().enumerate().filter(|&(l, _)| t >> l & 1 == 1);
            add_tail(
                suffix,
                fold,
                rows,
                t,
                set.fold(scale, |product, (_, &w)| product * w),
            )?;
        }
        scale *= lambda;
    }
    Ok(())
}

/// Adds `value·eq(fold, t mod 2^|fold|)` to row `t >> |fold|`, counted from
/// `rows`, of `suffix`: flat coordinate `t` of a level after the folds of it
/// and every later level.
fn add_tail(
    suffix: &mut [OpeningElement],
    fold: &[OpeningElement],
    rows: usize,
    t: usize,
    value: OpeningElement,
) -> Result<(), WhirError> {
    let bits = u32::try_from(fold.len()).unwrap_or(u32::MAX);
    let row = t.checked_shr(bits).unwrap_or(0);
    let low = t ^ row.checked_shl(bits).unwrap_or(0);
    let slot = row.checked_sub(rows).and_then(|row| suffix.get_mut(row));
    let slot = slot.ok_or(WhirError::ClosingIdentityMismatch)?;
    *slot += value * eq_index(fold, low).map_err(WhirError::PointEvaluation)?;
    Ok(())
}

#[cfg(all(test, feature = "test-utils"))]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]
mod tests {
    use super::*;
    use crate::commitment::BitsGeometry;
    use crate::whir::params::Queries;

    // keep: (c) level 0's query weights land on level 1's suffix as the dense
    // weight vector folded by level 1's challenges
    #[test]
    fn query_weights_fold_into_the_suffix() {
        let levels = [(5, 7, 8), (3, 4, 7)].map(|(k, c, d)| (k, c, d, Queries::Count(4), None));
        let schedule = Schedule::from_levels(BitsGeometry { log_rows: 11 }, &levels).unwrap();
        let schedule = (0..2).fold(schedule, |s, i| s.with_johnson_level(i).unwrap());
        let lanes = schedule
            .with_private_lanes(5)
            .unwrap()
            .private_lanes()
            .unwrap()
            .unwrap();
        let e = OpeningElement::from_raw;
        let (zero, lambda, fold) = (OpeningElement::zero(), e(3), [e(7), e(8), e(9)]);
        let (main, rows, positions) = (1 << 7, 1 << 4, [1, 6]);
        let mut suffix = vec![zero; lanes[1].coefficients() - rows];
        let queries = (lambda, &positions[..]);
        let span = (main, &lanes[0]);
        add_queries(&mut suffix, (&fold, rows), Domain::Shifted, queries, span).unwrap();
        let mut dense = vec![zero; lanes[1].values()];
        for (h, &x) in positions.iter().enumerate() {
            let mut w = [zero; 8];
            coordinates(Domain::Shifted, x, &mut w).unwrap();
            for (t, value) in dense
                .iter_mut()
                .enumerate()
                .take(lanes[0].coefficients())
                .skip(main)
            {
                let set = (0..8).filter(|&l| t >> l & 1 == 1).map(|l| w[l]);
                *value += (0..=h).fold(set.product(), |product, _| product * lambda);
            }
        }
        for a in fold {
            dense = dense
                .chunks(2)
                .map(|p| (OpeningElement::one() + a) * p[0] + a * p[1])
                .collect();
        }
        assert_eq!(suffix, dense[rows..]);
        assert_eq!(suffix.iter().filter(|&&w| w != zero).count(), 10);
        assert_eq!(suffix[0], e(0x1375_4617_f666_ec95_e3df_702f_b101_41e2));
    }
}
