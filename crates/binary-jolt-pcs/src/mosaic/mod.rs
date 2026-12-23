//! MosaicPCS: aligned-subcube packing for the committed polynomials
//! (Magnetar §5.2, ePrint 2026/2423 Part 1E).
//!
//! Every reduction in the protocol stack ends with evaluation claims about
//! bit-valued polynomials of different sizes: the direct witness segments
//! and the auxiliary one-hot address components and increments. Committing
//! each separately costs one PCS evaluation argument — and with a
//! hash-based PCS the Merkle paths dominate the proof. MosaicPCS places
//! all components on disjoint **aligned subcubes** of one larger
//! hypercube `G`, commits once, and proves every claim with a single
//! evaluation argument.
//!
//! The aligned placement is what makes the lift free: a claim
//! `p̃_i(r_i) = v_i` lifts to `G̃(r_i ∥ s_i) = v_i` by appending the
//! fixed Boolean suffix `s_i` that selects `i`'s subcube — no adapter
//! sum-check (cf. JaggedPCS). The lifted claims then batch through one
//! degree-2 sum-check on the unified runner:
//!
//! `Σ_i α_i v_i = Σ_{x ∈ {0,1}^ℓ} (Σ_i α_i · eq(r_i ∥ s_i, x)) · G̃(x)`,
//!
//! which ends at one random point `r_G` with one value `v_G =
//! G̃(r_G)`; ring switching then hands `(cm_G, r_G, v_G)` to the single
//! PCS evaluation argument.
//!
//! Phase-0 scope: components are field-element tables over their cubes
//! (`2^ℓ_i` entries) and `G` is the length-`2^ℓ` table agreeing with each
//! component on its subcube and zero in the gaps. The bit-packing and
//! ring-switching seam (128 bits per field element) lives with the
//! commitment backend and lands with the Phase-1 wiring.
//!
//! Phase-1 optimization (documented seam): the batching members below
//! each hold a private fold of the shared `G` table; since all members see
//! the same per-round challenges, the folded state can be shared across
//! the batch and the per-member scans fused into one pass per round.

use crate::mosaic::layout::{Placement, SubcubeLayout};
use binary_jolt_sumcheck::accumulator::{eq_table, EqMulMember};
use binary_jolt_sumcheck::layout::Layout;
use binary_jolt_sumcheck::member::SumcheckMember;
use binary_jolt_sumcheck::runner::{drive, ChallengeSource, Error as RunnerError, NoHooks, Prover};
use jolt_field::{One, Zero, F128};

pub mod layout;
pub mod lift;

pub use lift::{BatchedClaim, MosaicClaim};

/// Everything the packing layer can fail on.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// A component length was not a power of two.
    #[error("component {index} has length {length}, not a power of two")]
    NotPowerOfTwo {
        /// The offending component's index.
        index: usize,
        /// Its length.
        length: usize,
    },
    /// A component table's length disagrees with the layout's placement.
    #[error("component {index} has {actual} entries, the layout reserved {expected}")]
    LengthMismatch {
        /// The offending component's index.
        index: usize,
        /// The entries supplied.
        actual: usize,
        /// The placement's reserved size.
        expected: usize,
    },
    /// The runner rejected the batching run.
    #[error("the batching sum-check failed: {0}")]
    Runner(#[from] RunnerError),
}

/// Packs the component tables into the MosaicPCS table `G`.
///
/// `G` has one entry per point of the layout's hypercube: `G(x ∥ s_i) =
/// p_i(x)` on component `i`'s subcube and zero in the gaps.
pub fn pack(layout: &SubcubeLayout, components: &[Vec<F128>]) -> Result<Vec<F128>, Error> {
    layout.check_components(components)?;
    let mut g = vec![F128::zero(); 1 << layout.log_total()];
    for (placement, table) in layout.placements().zip(components) {
        let base = placement.offset;
        for (local, value) in table.iter().enumerate() {
            g[base + local] = *value;
        }
    }
    Ok(g)
}

/// The free lift: `p̃_i(r)` becomes `G̃(r ∥ s_i)` by appending the
/// placement's Boolean suffix to the point.
///
/// This is Equation (4) of Magnetar §5.2: fixing the suffix variables of
/// `G̃` to the Boolean suffix `s_i` restricts `G̃` to the `i`'th subcube,
/// where it equals `p̃_i`.
pub fn lift(placement: &Placement, point: &[F128]) -> Vec<F128> {
    let suffix = placement.suffix_fields();
    let mut lifted = Vec::with_capacity(point.len() + suffix.len());
    lifted.extend_from_slice(point);
    lifted.extend(suffix);
    lifted
}

/// The multilinear extension of a length-`2^k` table at `point` (`k`
/// coordinates).
pub fn mle_at(table: &[F128], point: &[F128]) -> F128 {
    debug_assert_eq!(table.len(), 1 << point.len());
    eq_table(point)
        .iter()
        .zip(table)
        .map(|(e, v)| *e * *v)
        .fold(F128::zero(), |acc, term| acc + term)
}

/// Verifier-side consistency for the batch's endpoint: the sum-check's
/// terminal claim must equal `Σ_i α_i · eq(r_i ∥ s_i, r_G) · v_G`.
///
/// The prover sends the single value `v_G = G̃(r_G)` after the sum-check;
/// the verifier recomputes the eq factors (their points are public) and
/// checks this identity against the terminal claim it tracked before
/// handing `(cm_G, r_G, v_G)` to the PCS evaluation argument.
pub fn check_batch_endpoint(
    claims: &[MosaicClaim],
    alphas: &[F128],
    point: &[F128],
    v_g: F128,
    terminal_claim: F128,
) -> bool {
    let mut combined = F128::zero();
    for (claim, alpha) in claims.iter().zip(alphas) {
        let lifted = lift(&claim.placement, &claim.point);
        let eq_factor = eq_eval_lifted(&lifted, point);
        combined = combined + (*alpha * (eq_factor * v_g));
    }
    combined == terminal_claim
}

/// `eq(τ, point)` for already-lifted `τ`.
fn eq_eval_lifted(tau: &[F128], point: &[F128]) -> F128 {
    let one = F128::one();
    tau.iter()
        .zip(point)
        .map(|(t, p)| *t * *p + (one - *t) * (one - *p))
        .fold(one, |acc, term| acc * term)
}

/// `Σ_i α_i v_i`: the combined claim the batching sum-check proves.
fn claims_combined(claims: &[MosaicClaim], alphas: &[F128]) -> F128 {
    claims
        .iter()
        .zip(alphas)
        .map(|(claim, alpha)| *alpha * claim.value)
        .fold(F128::zero(), |acc, term| acc + term)
}

/// Drives the MosaicPCS batching sum-check over the unified runner.
///
/// Returns the verifier's final random point and the combined final claim
/// `Σ_i α_i · eq(r_i ∥ s_i, r_G) · G̃(r_G)`, together with the prover-run
/// evaluations. Callers then produce `v_G = G̃(r_G)` (the prover sends it)
/// and verify it with [`check_batch_endpoint`] before the single PCS
/// evaluation argument.
pub fn batch_reduce(
    g: &[F128],
    claims: Vec<MosaicClaim>,
    alphas: Vec<F128>,
    source: &mut dyn ChallengeSource,
    runner_layout: Layout,
) -> Result<(Vec<F128>, F128, Vec<F128>), Error> {
    let members: Vec<Box<dyn SumcheckMember>> = claims
        .iter()
        .map(|claim| {
            let tau = lift(&claim.placement, &claim.point);
            let member = EqMulMember::new(runner_layout, &tau, vec![g.to_vec()]);
            Box::new(member) as Box<dyn SumcheckMember>
        })
        .collect();
    let prover = Prover::new(runner_layout, members, alphas.clone())?;
    let (prover_run, verifier_run) = drive(prover, source, &mut NoHooks)?;
    Ok((
        verifier_run.point,
        verifier_run.final_claim,
        prover_run.evaluations,
    ))
}

#[cfg(test)]
mod tests {
    use super::{check_batch_endpoint, lift, mle_at, pack};
    use crate::mosaic::layout::SubcubeLayoutBuilder;
    use crate::mosaic::lift::MosaicClaim;
    use crate::mosaic::{batch_reduce, Error};
    use binary_jolt_sumcheck::layout::Layout;
    use binary_jolt_sumcheck::runner::ChallengeSource;
    use jolt_field::{Field, One, Ring, Zero, F128};
    use rand::SeedableRng;
    use rand_chacha::ChaCha8Rng;

    struct SeededSource {
        rng: ChaCha8Rng,
    }

    impl ChallengeSource for SeededSource {
        fn next_challenge(&mut self) -> F128 {
            F128::random(&mut self.rng)
        }
    }

    #[test]
    fn packed_table_lifts_every_component_for_free() {
        // The lift identity, Equation (4): G̃(r ∥ s_i) = p̃_i(r) for every
        // component at every point.
        let mut rng = ChaCha8Rng::seed_from_u64(0x11F7);
        let log_lens = [3usize, 3, 2, 1, 4];
        let tables: Vec<Vec<F128>> = log_lens
            .iter()
            .map(|&k| (0..(1usize << k)).map(|_| F128::random(&mut rng)).collect())
            .collect();
        let layout = SubcubeLayoutBuilder::new().extend(log_lens).build();
        let g = pack(&layout, &tables).unwrap();
        for (placement, table) in layout.placements().zip(&tables) {
            for _ in 0..4 {
                let r: Vec<F128> = (0..placement.log_len)
                    .map(|_| F128::random(&mut rng))
                    .collect();
                let lifted = lift(&placement.clone(), &r);
                assert_eq!(mle_at(&g, &lifted), mle_at(table, &r));
            }
        }
    }

    #[test]
    fn batched_claims_collapse_to_one_point_and_value() {
        let mut rng = ChaCha8Rng::seed_from_u64(0x5EED);
        let log_lens = [3usize, 3, 2, 4];
        let tables: Vec<Vec<F128>> = log_lens
            .iter()
            .map(|&k| (0..(1usize << k)).map(|_| F128::random(&mut rng)).collect())
            .collect();
        let layout = SubcubeLayoutBuilder::new().extend(log_lens).build();
        let g = pack(&layout, &tables).unwrap();
        let mut claims = Vec::new();
        for (placement, table) in layout.placements().zip(&tables) {
            let point: Vec<F128> = (0..placement.log_len)
                .map(|_| F128::random(&mut rng))
                .collect();
            let value = mle_at(table, &point);
            claims.push(MosaicClaim::new(placement.clone(), point, value));
        }
        let alphas: Vec<F128> = (0..claims.len()).map(|_| F128::random(&mut rng)).collect();
        let mut source = SeededSource {
            rng: ChaCha8Rng::seed_from_u64(0xAB1E),
        };
        let (point, final_claim, _evaluations) =
            batch_reduce(&g, claims.clone(), alphas.clone(), &mut source, Layout::Msb)
                .unwrap();
        // The honest v_G is G's MLE at the final point.
        let v_g = mle_at(&g, &point);
        assert!(check_batch_endpoint(&claims, &alphas, &point, v_g, final_claim));
        // A wrong v_G must fail the endpoint identity.
        assert!(!check_batch_endpoint(
            &claims,
            &alphas,
            &point,
            v_g + F128::one(),
            final_claim
        ));
        // A wrong terminal claim must fail it too.
        assert!(!check_batch_endpoint(
            &claims,
            &alphas,
            &point,
            v_g,
            final_claim + F128::one()
        ));
    }

    #[test]
    fn non_power_of_two_components_are_rejected() {
        let layout = SubcubeLayoutBuilder::new().extend([2usize, 3]).build();
        let tables = vec![vec![F128::zero(); 4], vec![F128::zero(); 4]];
        let error = pack(&layout, &tables).unwrap_err();
        assert!(matches!(
            error,
            Error::LengthMismatch {
                index: 1,
                actual: 4,
                expected: 8
            }
        ));
    }
}
