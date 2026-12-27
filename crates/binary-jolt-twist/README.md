# binary-jolt-twist

The Frobenius folding algebra and the BinaryTwist/BinaryShout batched
checks over GF(2^128).

## The folding algebra

`frobenius` is the automorphism library: `σ_k(x) = x^(2^k)` as GF(2)-linear
maps with the composition table and the order facts. The identities are the
field's own — linearity, multiplicativity, the composition law — and the
tests check each directly, so the folding schedules the family builds read
exact facts, not assumptions.

## The checks

- **BinaryShout** (`shout`): the batched vanishing check. `m` residual
  tables over one cube are placed on the aligned subcubes of one combined
  cube — selector block first, member block after — and one degree-2
  sum-check walks the combined cube, leaving one opening of the placed
  table in place of `m` walks with `m` openings. The selector block binds
  first: the walk switches rings before it steps into the member cube.
- **BinaryTwist** (`twist`): the batched evaluation check. `m`
  multilinear evaluation claims at *distinct* points ride one degree-2
  sum-check that moves every claim to the walk's common bound point, and
  the second-stage fold gathers the moved claims into one opening of the
  challenge-weighted member combination. This is the shape the aggregate
  lane's leftover openings have.

## Security

The checks are completeness- and soundness-critical protocols without a
Fiat-Shamir analysis: the `Challenger` contracts are the caller's, as in
the Keccak and SHA-256 GKR crates. The openings the checks leave are
ordinary multilinear evaluations of the caller's tables; authenticate them
before accepting. No PCS is supplied.

## Running

```sh
cargo test -p binary-jolt-twist
```
