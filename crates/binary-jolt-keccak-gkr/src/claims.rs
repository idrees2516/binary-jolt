use crate::{
    keccak::{LANES, LANE_VARS, WORD_VARS},
    primitives::multilinear::eq_table,
    transcript::combine,
    Challenger, F128,
};
use jolt_field::{Field, One};
use jolt_transcript::ClaimDomain;
use std::sync::LazyLock;

/// An evaluation of a committed binary state table.
#[must_use = "authenticate every opening against the commitment before accepting"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening<V = F128> {
    /// LSB-first coordinates: instance, slot (lane then segment), bit within a word.
    pub point: Vec<F128>,
    /// Claimed multilinear evaluation at `point`.
    pub value: V,
}

/// The commitment obligations left by a successful reduction.
/// `middle` and `inputs` refer to `Q(instance, slot, bit)` on [`crate::Shape`].
/// `output` refers to the caller's output-state table with 32 lane slots.
/// Unused slots 25–31 and padded segments must be zero in the committed layout;
/// enforcing this is the commitment layer's responsibility, not this reduction's.
/// Discharge `middle` and `inputs` against `Q` to accept the permutation relation.
/// Separately discharge `output` against the caller's output-state bit table to
/// connect the supplied output lane evaluations to that table.
#[must_use = "authenticate every opening against the commitment before accepting"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claims<V = F128> {
    /// Middle-state contribution; absent for the single segment at depth 24.
    pub middle: Option<Opening<V>>,
    /// Input-state contribution after batching all 64 bit slices.
    pub inputs: Opening<V>,
    /// Output-state claim, with coordinates instance, five lane bits, six word bits.
    /// Authenticate against the caller's committed output-state bit table.
    pub output: Opening<V>,
}

impl<V> Claims<V> {
    /// The five LSB-first lane challenges in the output-state opening.
    #[must_use]
    pub fn lane_point(&self) -> &[F128] {
        let n = self.output.point.len() - LANE_VARS - WORD_VARS;
        &self.output.point[n..n + LANE_VARS]
    }
}

// These depend only on the fixed polynomial word basis, never on a challenge.
static WORD_TAIL: LazyLock<([F128; WORD_VARS], F128)> = LazyLock::new(|| {
    let mut gamma = F128::one();
    let point = std::array::from_fn(|k| {
        let xi = F128::from_raw(1 << (1 << k));
        let denominator = F128::one() + xi;
        gamma *= denominator;
        xi * denominator
            .inverse()
            .expect("one plus a nonconstant monomial")
    });
    (
        point,
        gamma.inverse().expect("product of nonzero denominators"),
    )
});

pub(crate) fn word_claim<D: ClaimDomain<F128>>(
    domain: &D,
    mut point: Vec<F128>,
    value: &D::Value,
) -> Opening<D::Value> {
    point.extend(WORD_TAIL.0);
    Opening {
        point,
        value: domain.scale(value, WORD_TAIL.1),
    }
}

/// The output-state opening at `instance` and `lane` of the output lanes `lanes`.
pub(crate) fn output_claim<D: ClaimDomain<F128>>(
    domain: &D,
    instance: &[F128],
    lane: &[F128],
    lanes: &[D::Value; LANES],
) -> Opening<D::Value> {
    let value = combine(domain, eq_table(lane).into_iter().take(LANES), lanes);
    word_claim(domain, [instance, lane].concat(), &value)
}

// The caller must have observed all 64 slices before entering this function.
pub(crate) fn slice_claim<D: ClaimDomain<F128>>(
    ch: &mut dyn Challenger,
    domain: &D,
    point: Vec<F128>,
    slices: &[D::Value],
) -> Opening<D::Value> {
    let rho: Vec<_> = (0..WORD_VARS).map(|_| ch.sample()).collect();
    slice_at(domain, point, slices, &rho)
}

pub(crate) fn slice_at<D: ClaimDomain<F128>>(
    domain: &D,
    mut point: Vec<F128>,
    slices: &[D::Value],
    rho: &[F128],
) -> Opening<D::Value> {
    let value = combine(domain, eq_table(rho), slices);
    point.extend(rho);
    Opening { point, value }
}
