// Adapted from leanEthereum/leanVM at 5bd58de3; includes ec75957a, 4dc0f82a, 1d49da05.
// SPDX-License-Identifier: MIT OR Apache-2.0
//! Keccak, by GKR over its rounds: a claim on the permutation's output, `depth` layers down to openings of the
//! committed states.
//!
//! A claim is a weighted sum of the bits of one state per segment: the weight of bit `j` of instance `i` of pack `y`
//! in segment `m` is `eq(point, (y, m)) * weights[j] * mu[i]`. A pack is sixteen consecutive steps.

use crate::{
    claims::{output_claim, slice_claim, word_claim},
    keccak::{along, LANES, LANE_VARS, LOCAL_VARS, RC, ROUNDS, WORD_VARS},
    primitives::multilinear::{dot, eq_table, eq_table_into, multilinear_eval},
    transcript::{
        check_zero, combine, cursor, evaluate, product_point, require, sumcheck, Cursor, RoundForm,
        Transcript, Values,
    },
    Challenger, Claims, OutputClaim, Shape, VerifierError, F128,
};
use jolt_transcript::{ClaimDomain, ClearDomain};
use std::iter::Sum;
use weights::Weights;

mod weights;

const ONE: F128 = F128::from_raw(1);
const ZERO: F128 = F128::from_raw(0);
const K_BITS: usize = 1 << WORD_VARS;
const PACK: usize = 16;
const EMBED_BITS: usize = 24;
const PRODUCT_BITS: usize = 2 * EMBED_BITS - 1;

/// Sixteen bits embed in a binary polynomial of degree at most 23, and a product of two embeddings projects to the
/// AND of what they embed: each unit vector's embedding, and per bit of the projection the product coefficients it is
/// the parity of. These constants provide an independent oracle for the generated prover tables.
const RMFE_EMBED: [u32; PACK] = [
    0x40_c50b, 0x7f_79f2, 0x4b_4e0a, 0x72_740c, 0x53_57da, 0x1d_1c9e, 0x04_be6e, 0x78_5246,
    0x09_7cdc, 0x10_9e7e, 0x1f_1454, 0x21_3cfc, 0x4c_fcc8, 0x77_5770, 0x18_7386, 0x81_8a16,
];
const RMFE_PROJECT: [u64; PACK] = [
    0x1,
    0x7fff_ffff_ffff,
    0x274e_9d3a_74e9,
    0x1d3a_74e9_d3a7,
    0x65cb_972e_5cb9,
    0x5cb9_72e5_cb97,
    0x6690_aec7_cd21,
    0x5d8f_9a42_bb1f,
    0x7348_5763_e690,
    0x3750_967c_6ea1,
    0x12cf_8dd4_259f,
    0x1ba8_4b3e_3750,
    0x0ad0_c9f7_15a1,
    0x064f_b8ad_0c9f,
    0x4568_64fb_8ad0,
    0x4000_0000_0000,
];

struct Claim<V> {
    value: V,
    mu: [F128; PACK], // the weight of each instance of a pack
    point: Vec<F128>, // a pack index, then a segment index
    weights: Weights,
}

/// The instance weights of a claim made at the polynomial point `s`: each unit vector's embedding at `s`.
fn instance_weights(s: F128) -> [F128; PACK] {
    let mut powers = [ONE; EMBED_BITS];
    for b in 1..EMBED_BITS {
        powers[b] = powers[b - 1] * s;
    }
    RMFE_EMBED.map(|mut embedding| {
        let mut value = ZERO;
        while embedding != 0 {
            value += powers[embedding.trailing_zeros() as usize];
            embedding &= embedding - 1;
        }
        value
    })
}

/// Transpose the instance projection so each polynomial coefficient selects
/// its instance weights by mask.
const PROJECT_BY_COEFFICIENT: [u16; PRODUCT_BITS] = {
    let mut masks = [0; PRODUCT_BITS];
    let mut instance = 0;
    while instance < PACK {
        let mut bits = RMFE_PROJECT[instance];
        while bits != 0 {
            masks[bits.trailing_zeros() as usize] |= 1 << instance;
            bits &= bits - 1;
        }
        instance += 1;
    }
    masks
};

fn project_product<D: ClaimDomain<F128>>(
    domain: &D,
    weights: &[F128; PACK],
    product: &[D::Value],
) -> D::Value {
    let mut subsets = [[ZERO; 16]; 4];
    for (group, table) in weights.as_chunks::<4>().0.iter().zip(&mut subsets) {
        for (bit, weight) in group.iter().enumerate() {
            let (low, high) = table.split_at_mut(1 << bit);
            for (out, base) in high.iter_mut().zip(low) {
                *out = *base + *weight;
            }
        }
    }
    let [a, b, c, d] = &subsets;
    let weights = PROJECT_BY_COEFFICIENT.into_iter().map(|mask| {
        let [low, high] = mask.to_le_bytes();
        a[usize::from(low & 15)]
            + b[usize::from(low >> 4)]
            + c[usize::from(high & 15)]
            + d[usize::from(high >> 4)]
    });
    combine(domain, weights, product)
}

fn layer_prologue<D: Values>(
    transcript: &mut Transcript<'_, '_, '_, D>,
    shape: Shape,
    step: usize,
    claim: &Claim<D::Value>,
) -> Result<([F128; PACK], F128, D::Value), VerifierError> {
    // The product polynomial is the weighted sum of the packs' unprojected chi.
    transcript.with_scalars::<PRODUCT_BITS, _>(|ch, domain, product| {
        let projected = project_product(domain, &claim.mu, product);
        // iota flips known positions of lane 0 in every instance.
        let segment_point = &claim.point[shape.pack_vars()..];
        let mut segments = [ZERO; ROUNDS.next_power_of_two()];
        let segments = &mut segments[..1 << segment_point.len()];
        eq_table_into(segment_point, segments);
        let iota = claim.weights.iota(
            segments
                .iter()
                .copied()
                .take(shape.segments())
                .enumerate()
                .map(|(segment, weight)| (weight, RC[shape.depth * (segment + 1) - step - 1])),
        );
        let iota = domain.constant(iota * F128::sum(claim.mu.iter().copied()));
        let residual = domain.add(&domain.add(&projected, &iota), &claim.value);
        check_zero(domain, residual, VerifierError::KeccakProduct)?;

        // At the product point each pack is one field element.
        let s = product_point(ch).ok_or(VerifierError::SubfieldChallenge)?;
        let mu = instance_weights(s);
        let kappa = F128::sum(mu.iter().copied());
        Ok((mu, kappa, evaluate(domain, product, s)))
    })
}

fn layer_rounds<D: Values>(
    transcript: &mut Transcript<'_, '_, '_, D>,
    point: &mut [F128],
    mut value: D::Value,
) -> Result<([F128; LOCAL_VARS], D::Value), VerifierError> {
    for r in point {
        (*r, value) = transcript.sumcheck_round(3, &value, RoundForm::Equality(*r))?;
    }
    let mut local = [ZERO; LOCAL_VARS];
    let value = sumcheck(transcript, value, 4, &mut local)?;
    Ok((local, value))
}

fn layer_terminals<D: Values>(
    transcript: &mut Transcript<'_, '_, '_, D>,
) -> Result<[D::Value; 3], VerifierError> {
    transcript.with_scalars(|_, _, fields| Ok(fields.clone()))
}

fn layer_position(
    local: &[F128; LOCAL_VARS],
) -> Result<([F128; 1 << LANE_VARS], &[F128; WORD_VARS]), VerifierError> {
    let (bit_point, lane_point) = local.split_at(WORD_VARS);
    let bit_point = bit_point.try_into().map_err(|_| VerifierError::Shape)?;
    let mut lanes = [ZERO; 1 << LANE_VARS];
    eq_table_into(lane_point, &mut lanes);
    Ok((lanes, bit_point))
}

/// The terminal `w (κ t0 + (κ + t1) t2)` as `κ t0`, the pair `(κ + t1, t2)` and `w`.
pub type LayerTerm<V> = (V, (V, V), F128);

fn layer_term<D: ClaimDomain<F128>>(
    domain: &D,
    claim: &Claim<D::Value>,
    kappa: F128,
    [t0, t1, t2]: &[D::Value; 3],
    lanes: &[F128; 1 << LANE_VARS],
    bit_point: &[F128; WORD_VARS],
) -> LayerTerm<D::Value> {
    let pair = (domain.add(t1, &domain.constant(kappa)), t2.clone());
    let weight = claim.weights.at_point(lanes, bit_point);
    (domain.scale(t0, kappa), pair, weight)
}

fn layer_draw<D: Values>(
    transcript: &mut Transcript<'_, '_, '_, D>,
    claim: &mut Claim<D::Value>,
    mu: [F128; PACK],
    [t0, t1, t2]: [D::Value; 3],
    lanes: &[F128; 1 << LANE_VARS],
    bit_point: &[F128; WORD_VARS],
) {
    let beta = transcript.sample();
    // Chi changes the lane and keeps the bit coordinate, so all bits in a lane
    // share one Horner evaluation.
    let weights = std::array::from_fn(|lane| {
        let j = lane * K_BITS;
        lanes[lane] + beta * (lanes[along(j, 4) / K_BITS] + beta * lanes[along(j, 3) / K_BITS])
    });
    let domain = &*transcript.domain;
    let high = domain.add(&t1, &domain.scale(&t2, beta));
    claim.value = domain.add(&t0, &domain.scale(&high, beta));
    claim.mu = mu;
    claim.weights = Weights::after_linear(&weights, bit_point);
}

/// Slot coordinates are lane then state segment. The claim on segment `i`
/// uses state `first + i`, for `i < count`.
fn slot_weights(segment: &[F128], slot: &[F128], first: usize, count: usize) -> (Vec<F128>, F128) {
    let (lane_point, segment_point) = slot.split_at(LANE_VARS);
    let segments = eq_table(segment);
    let states = eq_table(segment_point);
    (
        eq_table(lane_point),
        dot(&segments[..count], &states[first..first + count]),
    )
}

fn slot_sumcheck<D: Values>(
    transcript: &mut Transcript<'_, '_, '_, D>,
    shape: Shape,
    value: D::Value,
) -> Result<(Vec<F128>, D::Value), VerifierError> {
    let mut point = vec![ZERO; shape.slot_log()];
    let value = sumcheck(transcript, value, 3, &mut point)?;
    Ok((point, value))
}

/// Verify the complete reduction message stream and return its commitment obligations.
/// Bind the commitment and the instance point (unless sampled from this challenger)
/// before calling. This function binds the domain, shape and 25 output lanes itself.
/// Discharge `middle` and `inputs` against the committed boundary bit table for the
/// permutation relation; discharge `output` against the caller's output-state bit
/// table to connect the supplied lanes to that table. See [`Claims`].
///
/// # Errors
/// Returns a typed error for wrong lengths, truncated/trailing messages, or a
/// failed algebraic check. Protocol admission is owned by [`Shape::new`].
pub fn verify(
    ch: &mut dyn Challenger,
    shape: Shape,
    output: &OutputClaim,
    messages: &[F128],
) -> Result<Claims, VerifierError> {
    let mut claim = verify_head(ch, shape, output, messages)?;
    for _ in 0..shape.depth() {
        claim.advance_layer(ch, &mut ClearDomain)?;
    }
    claim.verify_tail(ch, &mut ClearDomain)
}

/// The verifier's current layer claim and the remaining proof messages.
pub struct VerificationClaim<'a, V = F128> {
    shape: Shape,
    output: &'a OutputClaim,
    values: &'a [V; LANES],
    remaining: Cursor<'a>,
    segment: Vec<F128>,
    lane_point: Vec<F128>,
    lanes: Vec<F128>,
    committed: V,
    layer: usize,
    claim: Claim<V>,
}

/// Bind the GKR statement, draw the initial vector and read the first scalar.
///
/// # Errors
/// Returns a typed error for an invalid point or a missing first scalar.
pub fn verify_head<'a>(
    ch: &mut dyn Challenger,
    shape: Shape,
    output: &'a OutputClaim,
    messages: &'a [F128],
) -> Result<VerificationClaim<'a>, VerifierError> {
    start(
        ch,
        &mut ClearDomain,
        shape,
        output,
        &output.lanes,
        Some(messages),
    )
}

/// Start a reduction whose scalar payloads and grinds share the caller's stream.
/// `values` are the domain's values of the output lanes that `output` binds.
///
/// # Errors
/// Rejects an invalid point or a missing first scalar.
pub fn verify_head_stream<'a, D: Values>(
    ch: &mut dyn Challenger,
    domain: &mut D,
    shape: Shape,
    output: &'a OutputClaim,
    values: &'a [D::Value; LANES],
) -> Result<VerificationClaim<'a, D::Value>, VerifierError> {
    start(ch, domain, shape, output, values, None)
}

fn start<'a, D: Values>(
    ch: &mut dyn Challenger,
    domain: &mut D,
    shape: Shape,
    output: &'a OutputClaim,
    values: &'a [D::Value; LANES],
    messages: Option<&'a [F128]>,
) -> Result<VerificationClaim<'a, D::Value>, VerifierError> {
    let instance = &output.instance;
    require(instance.len() == shape.n_log(), VerifierError::Shape)?;
    crate::transcript::bind(ch, shape, &output.lanes);
    let mut transcript = Transcript::new(ch, domain, cursor(messages));
    let segment = transcript.samples(shape.seg_log());
    let point = [&instance[4..], &segment[..]].concat();
    // The first claim combines the output lanes as words: bit z of a word weighs x^z.
    let lane_point = transcript.samples(LANE_VARS);
    let lanes = eq_table(&lane_point);
    let weights = Weights::Output(
        lanes[..LANES]
            .try_into()
            .map_err(|_| VerifierError::Shape)?,
    );
    let domain = &*transcript.domain;
    let last = combine(domain, lanes[..LANES].iter().copied(), values);
    let last = domain.scale(&last, eq_table(&segment)[shape.segments() - 1]);
    let committed = if shape.segments() > 1 {
        transcript.next_scalar()?
    } else {
        transcript.domain.constant(ZERO)
    };
    let mut mu = [ZERO; PACK];
    eq_table_into(&instance[..4], &mut mu);
    let claim = Claim {
        value: transcript.domain.add(&committed, &last),
        mu,
        point,
        weights,
    };
    Ok(VerificationClaim {
        shape,
        output,
        values,
        remaining: transcript.remaining(),
        segment,
        lane_point,
        lanes,
        committed,
        layer: 0,
        claim,
    })
}

impl<V: Clone> VerificationClaim<'_, V> {
    /// Verify the next layer in protocol order.
    ///
    /// # Errors
    /// Returns a typed error at the end of the layer sequence or on a failed layer.
    pub fn verify_layer<D: Values<Value = V>>(
        mut self,
        ch: &mut dyn Challenger,
        domain: &mut D,
    ) -> Result<Self, VerifierError> {
        self.advance_layer(ch, domain)?;
        Ok(self)
    }

    fn advance_layer<D: Values<Value = V>>(
        &mut self,
        ch: &mut dyn Challenger,
        domain: &mut D,
    ) -> Result<(), VerifierError> {
        require(self.layer < self.shape.depth(), VerifierError::Shape)?;
        let mut transcript = Transcript::new(ch, domain, self.remaining);
        let (mu, kappa, value) =
            layer_prologue(&mut transcript, self.shape, self.layer, &self.claim)?;
        let (local, value) = layer_rounds(&mut transcript, &mut self.claim.point, value)?;
        let terminals = layer_terminals(&mut transcript)?;
        self.remaining = transcript.remaining();
        let (lanes, bit_point) = layer_position(&local)?;
        let domain = &mut *transcript.domain;
        let (affine, pair, weight) =
            layer_term(domain, &self.claim, kappa, &terminals, &lanes, bit_point);
        domain.terminal(affine, pair, weight, value, VerifierError::KeccakLayer)?;
        layer_draw(
            &mut transcript,
            &mut self.claim,
            mu,
            terminals,
            &lanes,
            bit_point,
        );
        self.layer += 1;
        Ok(())
    }

    /// The equality point for the pack and segment axes.
    #[must_use]
    pub fn pack_segment_point(&self) -> &[F128] {
        &self.claim.point
    }

    /// Advance the claim on a layer whose rounds ran in a tick.
    ///
    /// # Errors
    /// Rejects a point that does not match the number of pack and segment axes.
    pub fn set_pack_segment_point(&mut self, point: &[F128]) -> Result<(), VerifierError> {
        require(point.len() == self.shape.y_vars(), VerifierError::Shape)?;
        self.claim.point.copy_from_slice(point);
        Ok(())
    }

    /// Verify the boundary openings and finish consuming the proof.
    ///
    /// # Errors
    /// Returns a typed error if a layer remains, a check fails, or the proof has extra data.
    pub fn verify_tail<D: Values<Value = V>>(
        self,
        ch: &mut dyn Challenger,
        domain: &mut D,
    ) -> Result<Claims<V>, VerifierError> {
        let committed = self.committed.clone();
        self.verify_tail_inner(ch, domain, committed)
    }

    fn verify_tail_inner<D: Values<Value = V>>(
        &self,
        ch: &mut dyn Challenger,
        domain: &mut D,
        committed: V,
    ) -> Result<Claims<V>, VerifierError> {
        let Self {
            shape,
            output,
            values,
            remaining,
            segment,
            lane_point,
            lanes,
            committed: _,
            layer,
            claim,
        } = self;
        require(*layer == shape.depth(), VerifierError::Shape)?;
        let mut stream = Transcript::new(ch, domain, *remaining);
        let transcript = &mut stream;
        let instance = &output.instance;
        // The middle states, whose instance weights are an eq already: slice 0 holds the slot's weight, the others x^z times it.
        let mut middle = None;
        if shape.segments() > 1 {
            let (slot, value) = slot_sumcheck(transcript, *shape, committed)?;
            let (slot_lanes, segment) = slot_weights(segment, &slot, 1, shape.segments() - 1);
            let word = transcript.next_scalar()?;
            let domain = &mut *transcript.domain;
            let weight = segment * dot(&slot_lanes[..LANES], &lanes[..LANES]);
            let residual = domain.add(&domain.scale(&word, weight), &value);
            check_zero(domain, residual, VerifierError::KeccakMiddleOpening)?;
            middle = Some(word_claim(domain, [instance, &slot[..]].concat(), &word));
        }
        // The inputs: the instances of a pack first, then the slot.
        let mut low = [ZERO; 4];
        let value = sumcheck(transcript, claim.value.clone(), 3, &mut low)?;
        let (slot, value) = slot_sumcheck(transcript, *shape, value)?;
        let (slot_lanes, segment) = slot_weights(
            &claim.point[shape.pack_vars()..],
            &slot,
            0,
            shape.segments(),
        );
        let inputs = transcript.with_scalars::<K_BITS, _>(|ch, domain, slices| {
            let weight = multilinear_eval(&claim.mu, &low)? * segment;
            let opened = claim.weights.at_slices(domain, &slot_lanes, slices);
            let residual = domain.add(&domain.scale(&opened, weight), &value);
            check_zero(domain, residual, VerifierError::KeccakInputOpening)?;
            let point = [low.as_slice(), &claim.point[..shape.pack_vars()], &slot].concat();
            Ok(slice_claim(ch, domain, point, slices))
        })?;
        stream.finish()?;
        Ok(Claims {
            middle,
            inputs,
            output: output_claim(domain, instance, lane_point, values),
        })
    }
}

/// A tick runs the layers it shares with another relation.
impl<V: Clone> VerificationClaim<'_, V> {
    /// Absorb and check the product, then draw its filtered point.
    ///
    /// # Errors
    /// Rejects an exhausted layer sequence, a failed product or an exhausted point draw.
    pub fn layer_prologue<D: Values<Value = V>>(
        &mut self,
        ch: &mut dyn Challenger,
        domain: &mut D,
    ) -> Result<([F128; PACK], F128, V), VerifierError> {
        require(self.layer < self.shape.depth(), VerifierError::Shape)?;
        let mut transcript = Transcript::new(ch, domain, self.remaining);
        let result = layer_prologue(&mut transcript, self.shape, self.layer, &self.claim)?;
        self.remaining = transcript.remaining();
        Ok(result)
    }

    /// Absorb the three layer terminal openings.
    ///
    /// # Errors
    /// Rejects a truncated proof.
    pub fn layer_terminals<D: Values<Value = V>>(
        &mut self,
        ch: &mut dyn Challenger,
        domain: &mut D,
    ) -> Result<[V; 3], VerifierError> {
        let mut transcript = Transcript::new(ch, domain, self.remaining);
        let terminals = layer_terminals(&mut transcript)?;
        self.remaining = transcript.remaining();
        Ok(terminals)
    }

    /// The terminal as its affine part, pending pair and weight, and the
    /// position weights reused by the beta draw.
    ///
    /// # Errors
    /// Rejects an invalid local point layout.
    #[expect(
        clippy::type_complexity,
        reason = "the terminal's parts and the two position tables the beta draw reuses"
    )]
    pub fn layer_term<'p, D: Values<Value = V>>(
        &self,
        domain: &D,
        kappa: F128,
        terminals: &[V; 3],
        local: &'p [F128; LOCAL_VARS],
    ) -> Result<(LayerTerm<V>, [F128; 1 << LANE_VARS], &'p [F128; WORD_VARS]), VerifierError> {
        let (lanes, bit_point) = layer_position(local)?;
        let term = layer_term(domain, &self.claim, kappa, terminals, &lanes, bit_point);
        Ok((term, lanes, bit_point))
    }

    /// Draw beta after the layer's terminal identity has passed.
    pub fn layer_draw<D: Values<Value = V>>(
        &mut self,
        ch: &mut dyn Challenger,
        domain: &mut D,
        mu: [F128; PACK],
        terminals: [V; 3],
        lanes: &[F128; 1 << LANE_VARS],
        bit_point: &[F128; WORD_VARS],
    ) {
        let mut transcript = Transcript::new(ch, domain, self.remaining);
        layer_draw(
            &mut transcript,
            &mut self.claim,
            mu,
            terminals,
            lanes,
            bit_point,
        );
        self.layer += 1;
    }

    /// The first scalar captured before any layer, for middle-opening tests.
    #[cfg(any(test, feature = "test-utils"))]
    #[must_use]
    pub const fn committed(&self) -> &V {
        &self.committed
    }

    /// Try a different scalar at the middle opening.
    ///
    /// # Errors
    /// Returns a typed error if a layer remains, a check fails, or the proof has extra data.
    #[cfg(any(test, feature = "test-utils"))]
    pub fn verify_tail_with_committed<D: Values<Value = V>>(
        &self,
        ch: &mut dyn Challenger,
        domain: &mut D,
        committed: V,
    ) -> Result<Claims<V>, VerifierError> {
        self.verify_tail_inner(ch, domain, committed)
    }
}

// Wire offsets for adversarial tests, derived from the verifier's field counts.
#[cfg(all(test, feature = "prover"))]
pub(crate) struct ProofLayout(Shape);
#[cfg(all(test, feature = "prover"))]
impl ProofLayout {
    pub(crate) fn new(shape: Shape) -> Self {
        Self(shape)
    }
    pub(crate) fn product(&self, step: usize) -> usize {
        usize::from(self.0.segments() > 1) + step * self.0.layer_len()
    }
    pub(crate) fn position_terminal(&self, step: usize) -> usize {
        self.product(step) + PRODUCT_BITS + 2 * self.0.y_vars() + 3 * (LOCAL_VARS - 1)
    }
    pub(crate) fn middle_word(&self) -> usize {
        self.product(self.0.depth()) + 2 * self.0.slot_log()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transcript::test_challenger::TestChallenger;

    // keep: (c) the native buffer census counts no copies of product or slice payloads
    #[test]
    fn component_payloads_borrow_proof_storage() {
        let mut ch = TestChallenger::new(b"borrowed");
        let messages = [ZERO; PRODUCT_BITS + K_BITS];
        let mut clear = ClearDomain;
        let mut transcript = Transcript::new(&mut ch, &mut clear, cursor(Some(&messages)));
        transcript
            .with_scalars::<PRODUCT_BITS, _>(|_, _, fields| {
                assert_eq!(fields.as_ptr(), messages.as_ptr());
                Ok(())
            })
            .unwrap();
        transcript
            .with_scalars::<K_BITS, _>(|_, _, fields| {
                assert_eq!(fields.as_ptr(), messages[PRODUCT_BITS..].as_ptr());
                Ok(())
            })
            .unwrap();
        transcript.finish().unwrap();
    }

    // keep: (e) the GKR rejects malformed lengths before affecting its transcript
    #[test]
    fn malformed_lengths_reject_before_observing() {
        struct NoCalls;
        impl Challenger for NoCalls {
            fn observe_label(&mut self, _: &[u8]) {
                panic!("unexpected observation");
            }
            fn observe(&mut self, _: F128) {
                panic!("unexpected observation");
            }
            fn sample(&mut self) -> F128 {
                panic!("unexpected sample");
            }
            fn redraw(&mut self) -> F128 {
                panic!("unexpected redraw");
            }
        }
        let shape = Shape::new(9, 12).unwrap();
        assert_eq!(
            verify(
                &mut NoCalls,
                shape,
                &OutputClaim {
                    instance: vec![ZERO; 8],
                    lanes: [ZERO; 25]
                },
                &[]
            ),
            Err(VerifierError::Shape)
        );
        let large = Shape::new(20, 12).unwrap();
        assert_eq!(
            verify(
                &mut NoCalls,
                large,
                &OutputClaim {
                    instance: vec![ZERO; 19],
                    lanes: [ZERO; 25],
                },
                &vec![ZERO; large.proof_len()],
            ),
            Err(VerifierError::Shape)
        );
        let mut ch = TestChallenger::new(b"empty");
        assert_eq!(
            verify(
                &mut ch,
                shape,
                &OutputClaim {
                    instance: vec![ZERO; 9],
                    lanes: [ZERO; 25]
                },
                &[]
            ),
            Err(VerifierError::Truncated)
        );
    }

    #[cfg(feature = "prover")]
    #[test]
    fn derived_rmfe_tables_match_the_verifier_constants() {
        assert_eq!(crate::rmfe::RMFE.emb, RMFE_EMBED);
        assert_eq!(crate::rmfe::RMFE.proj, RMFE_PROJECT);
    }

    fn carryless(a: u64, b: u64) -> u64 {
        (0..64)
            .filter(|i| b >> i & 1 == 1)
            .fold(0, |acc, i| acc ^ a << i)
    }

    /// A product of two embeddings projects to the AND of the bits they embed.
    #[test]
    fn the_embedding_projects_products_to_and() {
        let embed = |a: u16| {
            (0..PACK)
                .filter(|i| a >> i & 1 == 1)
                .fold(0, |acc, i| acc ^ u64::from(RMFE_EMBED[i]))
        };
        let project = |p: u64| {
            (0..PACK).fold(0u16, |acc, i| {
                acc | (((p & RMFE_PROJECT[i]).count_ones() & 1) as u16) << i
            })
        };
        let mut x = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..1000 {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let (a, b) = ((x >> 16) as u16, (x >> 40) as u16);
            assert_eq!(
                project(carryless(embed(a), embed(b))),
                a & b,
                "{a:#x} {b:#x}"
            );
        }
    }
}
