//! The position check of a private tree: each opened leaf folds to the
//! projected evaluation `v_bar(x)`, the last tree's leaves regain their
//! reconstructed mask evaluation `g(x')`, and the tagged tuple authenticates.

use super::code::{final_code, Domain};
use super::error::{checked_product, try_vec, WhirError, WhirPart};
use super::field::OpeningElement;
use super::fold::{FoldChallenges, FoldForm, LeafFold};
use super::merkle::{Digest, DigestLanes, LeafView, Leaves, MerkleScratch, TreeTag};
use super::projection::overflow_correction;
use crate::hash_suite::HashSuite;
use jolt_field::{Field, One, Zero};

/// A private tree's commitment: its suite, root, depth, tag and level.
pub struct TaggedRoot<'a> {
    pub suite: HashSuite,
    pub root: &'a Digest,
    pub depth: usize,
    pub tag: &'a TreeTag,
    pub level: usize,
}

/// A private level's fold: its round challenges, the lane length `D`, the
/// domain and the overflow `h_0, …, h_(k−1)`.
pub struct LevelFold<'a> {
    pub rounds: &'a [FoldChallenges],
    pub coefficients: usize,
    pub domain: Domain,
    pub overflow: &'a [OpeningElement],
}

/// The base case at the last private tree: the pair `(a_star, b_star)`, the
/// masked final vector `m*` of `D` coefficients and `h_star`.
pub struct BaseCase<'a> {
    pub a: OpeningElement,
    pub b: OpeningElement,
    pub masked: &'a [OpeningElement],
    pub h: OpeningElement,
}

impl BaseCase<'_> {
    /// `g(x') = (P_(m*)(x') + b_star h_star X_D(x') + (1+a_star) v_bar(x))
    /// / (a_star + b_star x')` at each position, which inverts the base fold
    /// `m* = (1+a_star) m_f + (a_star I + b_star N_D) m_star`. A zero
    /// denominator rejects its position. `values` holds one value per position.
    fn masks(
        &self,
        fold: &LevelFold<'_>,
        depth: usize,
        positions: &[usize],
        values: &[OpeningElement],
    ) -> Result<Vec<OpeningElement>, WhirError> {
        let (coefficients, domain) = (fold.coefficients, fold.domain);
        if self.masked.len() != coefficients {
            return Err(WhirError::Shape {
                part: WhirPart::FinalValues,
                expected: coefficients,
                actual: self.masked.len(),
            });
        }
        let span = coefficients.next_power_of_two();
        let mut padded = try_vec(WhirPart::FinalValues, span)?;
        padded.extend_from_slice(self.masked);
        padded.resize(span, OpeningElement::zero());
        let encoded = final_code(span.ilog2() as usize, depth, domain, positions, &padded)?;
        let one = [OpeningElement::one()];
        let terms = positions.iter().zip(encoded).zip(values);
        terms
            .map(|((&position, encoded), &value)| {
                let top = overflow_correction(coefficients, &one, domain, position)?;
                let point: OpeningElement = domain.point(position)?;
                let numerator =
                    encoded + self.b * self.h * top + (OpeningElement::one() + self.a) * value;
                let inverse = (self.a + self.b * point).inverse();
                inverse
                    .map(|inverse| numerator * inverse)
                    .ok_or(WhirError::FinalCodeMismatch { position })
            })
            .collect()
    }
}

/// Folds each opened leaf of `tree` to `v_bar(x)`, appends the reconstructed
/// `g(x')` when `base` is the last tree's base case, and authenticates the
/// tuples. Returns the `v_bar(x)` in position order.
pub fn private_leaf_values(
    tree: &TaggedRoot<'_>,
    positions: &[usize],
    (lanes, digests): (&[u64], &[DigestLanes]),
    fold: &LevelFold<'_>,
    base: Option<&BaseCase<'_>>,
) -> Result<Vec<OpeningElement>, WhirError> {
    let words = u32::try_from(fold.rounds.len())
        .ok()
        .and_then(|k| 1usize.checked_shl(k)?.checked_mul(2))
        .ok_or(WhirError::LengthOverflow {
            part: WhirPart::Leaves,
        })?;
    let expected = checked_product(WhirPart::Leaves, &[words, positions.len()])?;
    let leaves = LeafView::new(lanes, words, positions.len()).ok_or(WhirError::Shape {
        part: WhirPart::Leaves,
        expected,
        actual: lanes.len(),
    })?;
    if let Some(round) = fold
        .rounds
        .iter()
        .find(|round| round.form() != FoldForm::Affine)
    {
        return Err(WhirError::Shape {
            part: WhirPart::Rounds,
            expected: FoldForm::Affine.slots(),
            actual: round.form().slots(),
        });
    }
    if fold.overflow.len() != fold.rounds.len() {
        return Err(WhirError::Shape {
            part: WhirPart::Overflow,
            expected: fold.rounds.len(),
            actual: fold.overflow.len(),
        });
    }
    let values = LeafFold::default().folded_leaf_view(
        fold.rounds,
        positions,
        leaves,
        fold.coefficients,
        fold.domain,
        fold.overflow,
    )?;
    let TaggedRoot {
        suite,
        root,
        depth,
        tag,
        level,
    } = *tree;
    let tuples = base
        .map(|base| {
            let masks = base.masks(fold, depth, positions, &values)?;
            let width = words.checked_add(2).ok_or(WhirError::LengthOverflow {
                part: WhirPart::Leaves,
            })?;
            let mut lanes = try_vec(
                WhirPart::Leaves,
                checked_product(WhirPart::Leaves, &[width, masks.len()])?,
            )?;
            for (leaf, mask) in leaves.iter().zip(&masks) {
                let raw = mask.to_raw();
                lanes.extend(leaf.iter().copied().chain([raw as u64, (raw >> 64) as u64]));
            }
            Leaves::new(lanes, width).ok_or(WhirError::LengthOverflow {
                part: WhirPart::Leaves,
            })
        })
        .transpose()?;
    let opened = tuples.as_ref().map_or(leaves, Leaves::view);
    let bytes = checked_product(WhirPart::Leaves, &[opened.width, 8])?;
    let hints = (opened, digests);
    MerkleScratch::default().verify_multiproof_view(
        suite,
        root,
        depth,
        bytes,
        positions,
        hints,
        level,
        Some(tag),
    )?;
    Ok(values)
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "tests index fixed-length vectors"
)]
mod tests {
    use super::{private_leaf_values, BaseCase, LevelFold, TaggedRoot};
    use crate::hash_suite::HashSuite;
    use crate::whir::code::{Domain, DomainTable};
    use crate::whir::error::{WhirError, WhirPart};
    use crate::whir::field::OpeningElement as F;
    use crate::whir::fold::FoldChallenges;
    use crate::whir::merkle::{Leaves, TreeTag};
    use crate::whir::projection::Projection;
    use jolt_field::{One, Zero};

    fn element(seed: u128) -> F {
        F::from_raw(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835) ^ (seed << 64))
    }

    // keep: (c) the reconstructed mask inverts the base fold
    // `m* = (1+a)m_f + (aI + bN_D)m_star` at every position, from the basis
    // by definition, and a zero denominator rejects its position
    #[test]
    fn masks_invert_the_base_fold() {
        let (d, domain, positions) = (40, Domain::Shifted, [0, 5, 17, 63]);
        let table = DomainTable::<F>::for_domain(domain, 6, 6).unwrap();
        let evaluate = |v: &[F], x: usize| -> F {
            let basis = |t: usize| (0..6).filter(move |l| t >> l & 1 == 1);
            let term = |t: usize| {
                basis(t)
                    .map(|l| table.coordinate(l, x as u32))
                    .product::<F>()
            };
            v.iter().enumerate().map(|(t, &c)| c * term(t)).sum()
        };
        let folded: Vec<_> = (0..d as u128).map(|i| element(i + 1)).collect();
        let mask: Vec<_> = (0..d as u128).map(|i| element(i + 100)).collect();
        let projection = Projection::<F>::new(d).unwrap();
        let shifted = (0..d).map(|s| {
            projection.gather(s).map_or(F::zero(), |g| {
                g.scale * (mask[g.previous] + mask.get(g.partner).copied().unwrap_or_else(F::zero))
            })
        });
        let (a, b) = (element(7), element(9));
        let one = F::one();
        let masked: Vec<_> = folded
            .iter()
            .zip(&mask)
            .zip(shifted)
            .map(|((&m, &r), n)| (one + a) * m + a * r + b * n)
            .collect();
        let h = projection.carry() * mask[d - 1];
        let fold = LevelFold {
            rounds: &[],
            coefficients: d,
            domain,
            overflow: &[],
        };
        let values: Vec<_> = positions.iter().map(|&x| evaluate(&folded, x)).collect();
        let base = |a| BaseCase {
            a,
            b,
            masked: &masked,
            h,
        };
        let expected: Vec<_> = positions.iter().map(|&x| evaluate(&mask, x)).collect();
        assert_eq!(base(a).masks(&fold, 6, &positions, &values), Ok(expected));
        let pole = b * domain.point::<F>(17).unwrap();
        let rejected = base(pole).masks(&fold, 6, &positions, &values);
        assert_eq!(rejected, Err(WhirError::FinalCodeMismatch { position: 17 }));
    }

    // keep: (e) a leaf wider than its level's `2·2^k` words, missing
    // overflow, a scalar round and a missing leaf all reject
    #[test]
    fn private_leaves_reject_malformed_openings() {
        let (tag, root) = (TreeTag([0; 11]), [0; 32]);
        let tree = TaggedRoot {
            suite: HashSuite::Sha3_256,
            root: &root,
            depth: 6,
            tag: &tag,
            level: 0,
        };
        let rounds = [FoldChallenges::Affine {
            a: element(1),
            b: element(2),
        }; 5];
        let fold = |rounds, overflow| LevelFold {
            rounds,
            coefficients: 40,
            domain: Domain::Shifted,
            overflow,
        };
        let check = |positions: &[usize], leaves: Leaves, fold: &LevelFold<'_>, base| {
            private_leaf_values(&tree, positions, (leaves.lanes(), &[]), fold, base)
        };
        let shape = |part, expected, actual| {
            Err(WhirError::Shape {
                part,
                expected,
                actual,
            })
        };
        let overflow = [F::zero(); 5];
        let full = fold(&rounds, &overflow);
        let wide = Leaves::new(vec![0; 65], 65).unwrap();
        assert_eq!(
            check(&[17], wide, &full, None),
            shape(WhirPart::Leaves, 64, 65)
        );
        let leaf = Leaves::new(vec![0; 64], 64).unwrap();
        let missing = check(&[17], leaf, &fold(&rounds, &[]), None);
        assert_eq!(missing, shape(WhirPart::Overflow, 5, 0));
        let mut mixed = rounds;
        mixed[2] = FoldChallenges::Scalar { a: element(3) };
        let leaf = Leaves::new(vec![0; 64], 64).unwrap();
        let scalar = check(&[17], leaf, &fold(&mixed, &overflow[..4]), None);
        assert_eq!(scalar, shape(WhirPart::Rounds, 4, 2));
        let pole = BaseCase {
            a: F::zero(),
            b: F::zero(),
            masked: &[F::zero(); 40],
            h: F::zero(),
        };
        let empty = Leaves::new(Vec::new(), 2).unwrap();
        let unmatched = check(&[17], empty, &fold(&[], &[]), Some(&pole));
        assert_eq!(unmatched, shape(WhirPart::Leaves, 2, 0));
    }
}
