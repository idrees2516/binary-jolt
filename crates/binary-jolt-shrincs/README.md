# binary-jolt-shrincs

The SHRINCS/SHA-256 signature-aggregation benchmark: hash-based
one-time signatures and their quasi-aggregation through the compression
proofs.

## The signature layer

`ots` is the classic Winternitz structure over the one-compression
SHA-256: the chain function `H1` is the SHA-256 of a thirty-two-byte
string — exactly one compression of the fixed netlist, the initial
chaining value and the padded block — so every link of every chain is
one instance of the same compression the magnetar reduction proves.
`w = 4`: sixty-four nibble chunks of the digest plus four of the
checksum `Σ (15 − v)`, chains fifteen links deep. Keygen chains every
secret chunk fifteen times; signing reveals the prefix `15 − v` deep;
verification walks the remaining `v` links. The checksum keeps the
chunk values from lifting.

This is the benchmark's signature layer, not a reviewed production
scheme: no W-OTS+ address-keyed tweaks, the randomness is the caller's,
and the one-time discipline — one message per key — is the caller's to
enforce. The ROM view is the ordinary one.

## The aggregation lane (the quasi-integration)

Hash-based signatures have no algebraic aggregation — the bytes do not
combine — so what aggregates is the *verification work*: one Virtual
Spartan proof over the whole batch of chain links, plus one BinaryRouter
routing check whose sparse tensor

- routes each continuation link's block bits from its predecessor's
  output bits,
- reads the chain heads' block bits from the public signature chunks as
  extension constants,
- reads the chain ends' output bits from the public key chunks the same
  way, and
- carries the fixed pad tail as public constants,

with the digest relation public — one digest compression per message the
verifier does itself. The aggregate verification of `N` signatures then
costs the two sum-check walks plus the caller's authentications of the
openings, in place of `≈ 510·N` recomputed links. The trade is measured,
not promised: the proof-side work is the prover's recomputation of the
same links plus the reduction, and the verifier's two walks are heavier
than a small batch's plain verification — the benchmark reports where
the crossover sits.

## Security

The reductions are completeness- and soundness-critical protocols without
a Fiat-Shamir analysis: the `Challenger` contract is the caller's, as in
the Keccak and SHA-256 GKR crates. The openings are ordinary multilinear
evaluations the caller authenticates against its commitment; the tests
and the benchmark stand the flat boundary table in for the commitment
oracle. No PCS is supplied.

## Running

```sh
cargo test -p binary-jolt-shrincs
cargo run -p binary-jolt-shrincs --release --example throughput -- --json shrincs-throughput.json
```
