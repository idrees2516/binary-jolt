//! Public Fq coefficient tensors of the recursive BitZ levels.

use super::{piop::IntegerPads, plan::PARTIAL_ROW_LOG};
use binary_jolt_integer::{ProofPrime, Residue};
use std::ops::Range;

/// `head[s mod |head|] prod_v factors[v][bit_v(s / |head|)]` at index s,
/// coordinate 0 lowest, where an empty head is the entry one. The first
/// level's tensor is `eq_Fq(r, .)`; each later level's comes from
/// [`Self::next_level`], so the verifier never trusts a later row structure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoefficientTensor<'q> {
    head: Vec<Residue<'q>>,
    factors: Vec<[Residue<'q>; 2]>,
}

impl<'q> CoefficientTensor<'q> {
    pub fn new(factors: Vec<[Residue<'q>; 2]>) -> Self {
        Self {
            head: Vec::new(),
            factors,
        }
    }

    /// The explicit table `head` on the low coordinates; none unless its
    /// length is a power of two of at least two.
    pub(super) fn with_head(
        head: Vec<Residue<'q>>,
        factors: Vec<[Residue<'q>; 2]>,
    ) -> Option<Self> {
        (head.len() >= 2 && head.len().is_power_of_two()).then_some(Self { head, factors })
    }

    /// The pad block of `specs/zk-bitz.md` ("Reduction to one column"): the
    /// pad weights `lambda_i`, zero-extended over the pad-index coordinates
    /// of [`IntegerPads::block_logs`], on the low axis and `2^j mod q` for
    /// the bit position j on the high axis. None unless `lambda` has one
    /// weight per pad.
    pub fn pads(
        prime: &ProofPrime<'q>,
        lambda: &[Residue<'q>],
        pads: &IntegerPads,
    ) -> Option<Self> {
        let [pad_log, bit_log] = pads.block_logs();
        let len = 1usize.checked_shl(pad_log.into())?;
        let mut head = lambda.to_vec();
        (head.len() == pads.residues()).then(|| head.resize(len, prime.zero()))?;
        let mut factors = Vec::with_capacity(bit_log.into());
        let mut power = prime.add(prime.one(), prime.one());
        for _ in 0..bit_log {
            factors.push([prime.one(), power]);
            power = prime.mul(power, power);
        }
        Self::with_head(head, factors)
    }

    fn head_log(&self) -> usize {
        self.head.len().checked_ilog2().unwrap_or(0) as usize
    }

    pub fn len_log(&self) -> usize {
        self.head_log() + self.factors.len()
    }

    /// Entries over the coordinates `range`, low coordinate first; an empty
    /// range gives the single entry one. A range from zero takes the whole
    /// head, and one that starts inside the head gives no entries. Without a
    /// head, the first factor supplies the first two entries. Each further factor `(1, f)` or `(1 - f, f)` costs one
    /// product per new entry.
    pub fn table(&self, prime: &ProofPrime<'q>, range: Range<usize>) -> Vec<Residue<'q>> {
        self.table_with(
            prime,
            range,
            |residue| residue,
            |left, right| prime.mul(left, right),
            |left, right| prime.sub(left, right),
        )
    }

    pub(super) fn canonical_table(&self, prime: &ProofPrime<'q>, range: Range<usize>) -> Vec<u128> {
        let q = prime.modulus().value();
        self.table_with(
            prime,
            range,
            |residue| prime.to_canonical(residue),
            |left, right| prime.mul_integer_to_canonical(left, right),
            |left, right| {
                if left >= right {
                    left - right
                } else {
                    q - (right - left)
                }
            },
        )
    }

    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        reason = "the loop splits the pre-allocated power-of-two table at each doubling step"
    )]
    fn table_with<R: Copy>(
        &self,
        prime: &ProofPrime<'q>,
        range: Range<usize>,
        lift: impl Fn(Residue<'q>) -> R,
        mul: impl Fn(R, Residue<'q>) -> R,
        sub: impl Fn(R, R) -> R,
    ) -> Vec<R> {
        let one = prime.one();
        let head = self.head_log();
        let end = range.end.max(range.start);
        let (mut table, mut len, factors);
        if range.start == 0 && head > 0 {
            factors = (self.factors)
                .get(..end.saturating_sub(head))
                .unwrap_or_default();
            table = vec![lift(prime.zero()); self.head.len() << factors.len()];
            for (entry, &value) in table.iter_mut().zip(&self.head) {
                *entry = lift(value);
            }
            len = self.head.len();
        } else if range.start < head {
            return Vec::new();
        } else {
            let all = (self.factors)
                .get(range.start - head..end - head)
                .unwrap_or_default();
            let Some((&first, remaining)) = all.split_first() else {
                return vec![lift(one)];
            };
            table = vec![lift(prime.zero()); 1 << all.len()];
            table[0] = lift(first[0]);
            table[1] = lift(first[1]);
            (len, factors) = (2, remaining);
        }
        for &[low, high] in factors {
            let (existing, next) = table[..2 * len].split_at_mut(len);
            if low == one {
                for (src, dst) in existing.iter().zip(next) {
                    *dst = mul(*src, high);
                }
            } else if prime.add(low, high) == one {
                for (src, dst) in existing.iter_mut().zip(next) {
                    let entry = *src;
                    let low_entry = mul(entry, low);
                    *src = low_entry;
                    *dst = sub(entry, low_entry);
                }
            } else {
                for (src, dst) in existing.iter_mut().zip(next) {
                    let entry = *src;
                    *src = mul(entry, low);
                    *dst = mul(entry, high);
                }
            }
            len *= 2;
        }
        table
    }

    /// `(1,2) (x) (1,2^2) (x) ... (x) (1,2^64) (x) c`: the coefficients of the
    /// partial bits `t_kj`, `T_j = sum_k 2^k t_kj`, of a level with row
    /// exponent `row_log`.
    pub fn next_level(&self, prime: &ProofPrime<'q>, row_log: usize) -> Self {
        let doubling =
            (0..PARTIAL_ROW_LOG).map(|v| [prime.one(), prime.reduce_u128(1u128 << (1u32 << v))]);
        let columns = (self.factors)
            .get(row_log.saturating_sub(self.head_log())..)
            .unwrap_or_default();
        Self::new(doubling.chain(columns.iter().copied()).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::CoefficientTensor;
    use binary_jolt_integer::with_modulus;

    // keep: (c) canonical tensor entries match the defining coordinate products
    #[test]
    #[expect(clippy::unwrap_used, reason = "the test uses a fixed odd modulus")]
    fn canonical_table_matches_coordinate_products() {
        let q = (1u128 << 64) + 13;
        let factors = [[3, 7], [1, 9], [q - 12, 13], [2, 5]];
        with_modulus(q, |prime| {
            let tensor = CoefficientTensor::new(
                factors
                    .into_iter()
                    .map(|factor| factor.map(|value| prime.reduce_u128(value)))
                    .collect(),
            );
            let table = tensor.canonical_table(&prime, 0..factors.len());
            assert_eq!(table.len(), 1 << factors.len());
            for (entry, value) in table.into_iter().enumerate() {
                let product = factors
                    .into_iter()
                    .enumerate()
                    .map(|(bit, [low, high])| if entry >> bit & 1 == 0 { low } else { high })
                    .product::<u128>();
                assert_eq!(value, product % q);
            }
            assert_eq!(tensor.canonical_table(&prime, 0..0), [1]);
        })
        .unwrap();
    }
}
