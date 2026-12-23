//! Summand members and their batched claims.

use crate::Layout;
use jolt_field::F128;

/// One summand in a batched sum-check.
///
/// A member owns its own folded state. Each round the runner asks for the
/// round polynomial — the coefficients `a_0 .. a_d` of the univariate
/// `P(X) = Σ_{u ∈ {0,1}^{k-1}} g(bind(X, u))` where `g` is the member's
/// summand with the earlier rounds already bound — then hands back the
/// round's challenge, which the member folds into its state. When every
/// variable is bound, [`SumcheckMember::finish`] reports the summand's
/// value, which is what the final evaluation claims are built from.
///
/// Invariants every member must uphold (checked by the runner and the
/// property suites):
///
/// * `round_message` has exactly `degree + 1` coefficients while variables
///   remain, and one coefficient once the member is fully bound (a
///   constant summand).
/// * `P(0) + P(1)` equals the claim the member contributed at the start of
///   the round — folding is the only state transition.
/// * [`SumcheckMember::finish`] equals the summand evaluated at the bound
///   point, which the property tests check against a direct multilinear
///   evaluation.
pub trait SumcheckMember {
    /// The variable order this member folds in; must match the runner's.
    fn layout(&self) -> Layout;

    /// Number of variables in the summand (must be a round count the
    /// runner shares with every other member).
    fn num_vars(&self) -> usize;

    /// Maximum degree of the summand in any single variable; the round
    /// polynomial therefore has `degree + 1` coefficients.
    fn degree(&self) -> usize;

    /// The member's total claim `Σ_{x ∈ {0,1}^num_vars} g(x)`.
    fn claim(&self) -> F128;

    /// Coefficients of this round's univariate round polynomial.
    ///
    /// Called once per round before the challenge arrives, while variables
    /// remain; after the last bind the member returns its constant.
    fn round_message(&mut self) -> Vec<F128>;

    /// Fold the round's challenge into the member state.
    fn bind(&mut self, challenge: F128);

    /// The summand's value at the fully bound point.
    fn finish(&self) -> F128;
}

/// A weighted member claim: `weight · Σ_x g(x)` for one member.
///
/// The runner's combined claim is the sum of these; batching with
/// post-hoc-random weights is how Virtual Spartan folds six terminal values
/// (Magnetar §5.3) and how MosaicPCS batches lifted claims (§5.2).
#[derive(Clone, Debug)]
pub struct WeightedClaim {
    /// The member's own claim.
    pub claim: F128,
    /// The batch coefficient applied to it.
    pub weight: F128,
}

impl WeightedClaim {
    /// The weighted contribution to the combined claim.
    pub fn combined(&self) -> F128 {
        self.claim * self.weight
    }
}
