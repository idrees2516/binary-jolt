//! The verifier's side of the bit query: the block weights and the
//! batched claim `v`. [`super::weight`] evaluates `W(r)` without a trace-sized
//! table.

use binary_jolt_arith::integer::MOpcode;
use binary_jolt_integer::{ProofPrime, Residue};

use super::claims::{block_constant, eq_at_index, recipe};
use super::layout::{Block, IntegerLayout};
use super::verify::require_lease;
use super::PiopError;
use crate::domain::PrimeDomain;

/// `eq(rho_high, offset >> log_capacity)`: the zerocheck point's weight on a
/// whole block, which the block's low coordinates sum away.
pub fn block_weight<'q>(fq: &ProofPrime<'q>, rho: &[Residue<'q>], block: &Block) -> Residue<'q> {
    let high = rho.get(block.log_capacity..).unwrap_or_default();
    eq_at_index(fq, high, block.offset >> block.log_capacity)
}

/// [`block_weight`] of every block in [`IntegerLayout::blocks`] order, `None`
/// for a block that fills every slot (an empty product): `m - c - 1`
/// products for a block of `2^c` slots below `2^m`.
pub fn block_weights<'q>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    rho: &[Residue<'q>],
) -> Vec<Option<Residue<'q>>> {
    if layout.shared_width().is_some() {
        let masses = shared_masses(fq, layout, rho, None);
        return layout
            .blocks()
            .iter()
            .map(|block| {
                block
                    .opcode()
                    .and_then(|opcode| masses.get(opcode as usize).copied())
            })
            .collect();
    }
    layout
        .blocks()
        .iter()
        .map(|block| (block.log_capacity < rho.len()).then(|| block_weight(fq, rho, block)))
        .collect()
}

/// The live share of each class, with an optional second equality factor.
pub(super) fn shared_masses<'q>(
    fq: &ProofPrime<'q>,
    layout: &IntegerLayout,
    rho: &[Residue<'q>],
    row: Option<&[Residue<'q>]>,
) -> [Residue<'q>; MOpcode::ALL.len()] {
    let mut free = vec![fq.one()];
    let fixed: Vec<_> = rho
        .iter()
        .enumerate()
        .map(|(bit, &one)| {
            let zero = fq.sub(fq.one(), one);
            let Some(&other) = row.and_then(|point| point.get(bit)) else {
                return [zero, one];
            };
            let zero = fq.mul(zero, fq.sub(fq.one(), other));
            let one = fq.mul(one, other);
            let prefix = free.last().copied().unwrap_or_else(|| fq.one());
            free.push(fq.mul(prefix, fq.add(zero, one)));
            [zero, one]
        })
        .collect();
    let mut suffix = vec![fq.one(); fixed.len() + 1];
    let mut previous = None;
    let mut masses = [fq.zero(); MOpcode::ALL.len()];
    for (_, tile) in layout.shared_record_ranges() {
        // Consecutive tiles reuse their path from the root up to the highest changed bit.
        let changed = previous.map_or(fixed.len(), |start: u64| {
            (start ^ tile.offset)
                .checked_ilog2()
                .map_or(0, |h| h as usize + 1)
        });
        let h = tile.log_capacity;
        for (bit, &[zero, one]) in fixed.iter().enumerate().take(changed).skip(h).rev() {
            let parent = suffix.get(bit + 1).copied().unwrap_or_else(|| fq.one());
            if let Some(slot) = suffix.get_mut(bit) {
                let factor = if tile.offset >> bit & 1 == 0 {
                    zero
                } else {
                    one
                };
                *slot = fq.mul(parent, factor);
            }
        }
        let high = suffix.get(h).copied().unwrap_or_else(|| fq.zero());
        let mass = free
            .get(h)
            .filter(|_| h != 0)
            .map_or(high, |&low| fq.mul(low, high));
        if let Some(total) = tile
            .opcode()
            .and_then(|opcode| masses.get_mut(opcode as usize))
        {
            *total = fq.add(*total, mass);
        }
        previous = Some(tile.offset);
    }
    masses
}

/// `a * weight`, or `a` for an empty weight.
pub(super) fn times<'q>(
    fq: &ProofPrime<'q>,
    a: Residue<'q>,
    weight: Option<Residue<'q>>,
) -> Residue<'q> {
    weight.map_or(a, |weight| fq.mul(a, weight))
}

/// `v = sum_f lambda_f (claim_f - const_f(rho))`, the bit query's input, with
/// `weights` from [`block_weights`]. Fails with [`PiopError::Lease`] unless the
/// thread leases `fq`'s modulus.
pub fn batched_claim<'q, P: PrimeDomain<'q>>(
    (fq, domain): (&ProofPrime<'q>, &P),
    layout: &IntegerLayout,
    weights: &[Option<Residue<'q>>],
    lambdas: &[Residue<'q>],
    claims: &[P::Value],
) -> Result<P::Value, PiopError> {
    require_lease(fq)?;
    let claimed =
        lambdas
            .iter()
            .zip(claims)
            .fold(domain.constant(fq.zero()), |sum, (&lambda, claim)| {
                recipe::accumulate(
                    sum,
                    lambda,
                    claim.clone(),
                    |l, x| domain.scale(&x, l),
                    |x, y| domain.add(&x, &y),
                )
            });
    Ok(layout
        .blocks()
        .iter()
        .zip(weights)
        .fold(claimed, |sum, (block, &weight)| {
            let constant = block_constant(fq, layout, block, lambdas);
            if constant.is_zero() {
                sum
            } else {
                recipe::correct(
                    sum,
                    constant,
                    weight,
                    |x, y| fq.mul(x, y),
                    |x, mass| domain.sub(&x, &domain.constant(mass)),
                )
            }
        }))
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "admitted test layout and prime")]
mod tests {
    use super::{batched_claim, shared_masses, IntegerLayout, MOpcode};
    use crate::bitz::piop::verify::verify_stream;
    use crate::bitz::piop::{eq_at_index, verify, OuterChallenges, PiopError, PiopProof};
    use crate::proof::stream::Stream;
    use binary_jolt_integer::{with_modulus, Modulus, ProofPrime, Residue};
    use binary_jolt_transcript::LaneKeccak;
    use jolt_transcript::{ClearDomain, FieldTranscript, ShapeTranscript};

    // keep: (e) The clear PIOP entry points fail closed unless the thread leases fq's modulus.
    #[test]
    fn clear_helpers_reject_a_missing_or_foreign_lease() {
        let layout = IntegerLayout::new_bigint(1).unwrap();
        let helpers = |fq: ProofPrime<'_>| {
            let ones = [fq.one(); 3];
            let challenges = OuterChallenges::new(&fq, vec![], 0);
            let residual = challenges.check_residual((&fq, &mut ClearDomain), 1, &ones, fq.zero());
            let claim = batched_claim((&fq, &ClearDomain), &layout, &[], &ones, &ones);
            let mut transcript = ShapeTranscript::<LaneKeccak>::new();
            let mut stream = Stream::new(&[0; 64], 0);
            let read = verify_stream(&fq, &layout, &mut stream, &mut transcript, &mut ClearDomain);
            let query = verify(&fq, &layout, &PiopProof::default(), &mut transcript);
            let results = [
                residual.map_err(PiopError::from),
                claim.map(drop),
                read.map(drop).map_err(PiopError::from),
                query.map(drop),
            ];
            (results, stream.position(), transcript)
        };
        let rejected = ([Err(PiopError::Lease); 4], 0);
        let (results, position, _) = with_modulus((1 << 118) - 5, helpers).unwrap();
        assert_eq!((results, position), rejected);
        let foreign = Modulus::new((1 << 127) - 1).unwrap();
        let leased = foreign.with_lease(|_| with_modulus((1 << 118) - 5, helpers));
        let (results, position, transcript) = leased.unwrap().unwrap();
        assert_eq!((results, position), rejected);
        let draws = foreign.with_lease(|_| {
            [transcript, ShapeTranscript::<LaneKeccak>::new()]
                .map(|mut t| FieldTranscript::<Residue>::challenge_vector(&mut t, 2).unwrap())
        });
        let [used, fresh] = draws.unwrap();
        assert_eq!(used, fresh);
    }

    // keep: (c) Interleaved classes have the explicit Boolean masses at points in and outside the cube
    #[test]
    fn shared_tile_masses_match_the_live_boolean_rows() {
        let counts = MOpcode::ALL.map(|opcode| {
            5 * u64::from(opcode == MOpcode::MUL) + 6 * u64::from(opcode == MOpcode::DIV)
        });
        let layout = IntegerLayout::from_shared(&counts, 4, 9).unwrap();
        with_modulus((1 << 118) - 5, |fq| {
            let row = [13, 17, 19, 23].map(|word| fq.from_u64(word));
            let probes =
                (0..16).map(|rank| std::array::from_fn(|bit| fq.from_u64(rank >> bit & 1)));
            for rho in probes.chain([[3, 5, 7, 11].map(|word| fq.from_u64(word))]) {
                for point in [None, Some(row.as_slice())] {
                    let masses = shared_masses(&fq, &layout, &rho, point);
                    for (opcode, records) in [
                        (MOpcode::MUL, &[0, 1, 2, 3, 10][..]),
                        (MOpcode::DIV, &[4, 5, 6, 7, 8, 9][..]),
                    ] {
                        let sum = records.iter().fold(fq.zero(), |sum, &record| {
                            let a = eq_at_index(&fq, &rho, record);
                            let term =
                                point.map_or(a, |row| fq.mul(a, eq_at_index(&fq, row, record)));
                            fq.add(sum, term)
                        });
                        assert_eq!(masses.get(opcode as usize), Some(&sum));
                    }
                }
            }
        })
        .unwrap();
    }

    // keep: (b) Rebinding must rebuild both selectors and origins without shrinking the cube.
    #[test]
    fn shared_rebind_changes_the_live_prefix_only() {
        let counts = |mul, div| {
            let mut counts = [0; MOpcode::ALL.len()];
            *counts.get_mut(MOpcode::MUL as usize).unwrap() = mul;
            *counts.get_mut(MOpcode::DIV as usize).unwrap() = div;
            counts
        };
        let mut layout = IntegerLayout::from_shared(&counts(4, 1), 3, 9).unwrap();
        with_modulus((1 << 118) - 5, |fq| {
            let rho = [3, 5, 7].map(|word| fq.from_u64(word));
            for (mul, div) in [(3, 1), (4, 1), (0, 0), (3, 1)] {
                layout
                    .bind_bigint_counts(&counts(mul, div), &Default::default())
                    .unwrap();
                assert_eq!(layout.log_slots(), 3);
                let masses = shared_masses(&fq, &layout, &rho, None);
                for (op, range) in [(MOpcode::MUL, 0..mul), (MOpcode::DIV, mul..mul + div)] {
                    let expected =
                        range.fold(fq.zero(), |sum, i| fq.add(sum, eq_at_index(&fq, &rho, i)));
                    assert_eq!(masses.get(op as usize), Some(&expected));
                }
            }
        })
        .unwrap();
    }
}
