# Spec: The signature zoo on the Binary Jolt guests and netlists

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-22                    |
| Status | proposed |
| PR          |                                |

## Summary

The signature schemes a bridge or light client actually verifies, each
on its measured lane of the system, as the coverage map the signature
work converges on: Ed25519 (ZIP-215/216) as a guest statement with real
commonware fixtures, ECDSA-secp256k1 through the ecrecover guest and the
256-bit modular precompiles, and the Falcon-512 lattice signature as a
GKR netlist — the microlotus statement carried to the binary tower, its
ring identity checked in the negacyclic NTT domain with the norm bound.
The map names the lane of every scheme: guest statement, GKR netlist or
precompile, with the fixture discipline each takes.

## Intent

### Goal

Prove the signature schemes on one system, each on the lane its
arithmetic fits:

- **Ed25519** (RFC 8032, ZIP-215/216 semantics): the `cw-ed25519`
  guest of the commonware spec — GF(2^255-19) on five 51-bit limbs,
  the twisted Edwards curve, SHA-512, the cofactored equation — plain
  RV64IM code with the real implementation's fixtures.
- **ECDSA-secp256k1 recoverable signatures**: the ecrecover guest and
  the 256-bit modular arithmetic precompiles (`binary-jolt-secp256k1`,
  `binary-jolt-modexp-gkr`), the Ethereum lane.
- **Falcon-512** (the lattice finalist): the
  `binary-jolt-falcon-gkr` netlist — `s1 = t - h*s2` in
  `Z_12289[x]/(x^N + 1)` and `||s||^2 <= S`, checked in the NTT domain
  over GF(2^128) — the statement microlotus proves natively over
  `F_12289`, here on the binary tower's integer constraints.
- The **native tiny-field lane** — microlotus's odd-characteristic
  towers over `F_3`, `F_257`, `F_12289`, its BaseFold random foldable
  codes and its speedy Spartan — stays the research lane for lattice
  primitives: the direction `docs/research/beep-microlotus.md`
  records, with SWIFFT and Falcon's sampler as its own follow-ups.

### Non-Goals

- No BLS12-381 threshold certificates yet: a second curve and a
  pairing, postponed until the KZG/EIP-4844 lane lands (the commonware
  spec's own deferral).
- No ML-DSA, SLH-DSA-BLAKE3, FN-DSA or FAEST guests: the SHA-2/SHAKE
  families already have netlists or ports, each a follow-up guest on
  the commonware template.
- No Falcon sampler in-circuit: the statement proves verification, the
  hash-to-point arriving as the guest's public input; the sampler and
  its Gaussian tail are the tiny-field lane's problem, not the
  verification netlist's.

## Design

### The Falcon netlist

One instance's row (the layout of `binary-jolt-falcon-gkr`) commits the
four coefficient vectors, the twists and Cooley-Tukey layers of the
four NTT transforms, the pointwise products and corrections, and the
norm chain — every check an AND gate or a carry-checked sum on the
shared word-level builder:

- the twists and the butterflies' odd sides are `mulmod`-by-constant
  folds: the constant's partials are the operand shifted by its set
  bits (linear forms), the quotient side folds `q << j` masked by the
  committed quotient's bits, and the fold's running sums are committed
  words whose final lands on the product's own word;
- the butterflies' even sides check `a + b = t_e + eps q`, the
  correction bit forced by the layer's range check below `q`;
- the pointwise identity checks `P = N(h)_i · N(s2)_i` (the
  data-times-data schoolbook) and `P + N(s1)_i = N(t)_i + kappa q`;
- the norm chain accumulates the squares with top-bit-checked
  intermediates and closes with `sum + d = S`, `d`'s high bits checked
  zero, forcing `sum <= S` exactly.

The netlist is family-generic over the ring's log degree: the default
fixes Falcon-512's `N = 512` (about `4.8M` AND gates, depth 3, by the
measured scaling of the `N = 16` and `N = 32` instances — `259,024` and
`597,072` ANDs); the tests run `N = 16` and `N = 32` with the
`log_ring` parameter.

### The statement

The reference generator is microlotus's discipline: `h` uniform, `s1`
and `s2` from a small centered window so the norm bound holds, and
`t = s1 + h*s2` recomputed through the negacyclic convolution — the
hash-to-point's place taken by the seeded generator, the sampler's by
the window. The verifier `falcon::verify` checks a statement in the
clear: the NTT-domain identity and the norm bound.

## Open Items

- The Lean obligations `falcon_ntt_sound` and `falcon_norm_sound` (the
  NTT-domain decomposition and the norm chain's exactness) are in
  `BinaryJoltQed/owed-proofs.txt`.
- The Falcon-512 instance's measured four metrics (cycles, prover time,
  RAM, proof size) on a real batch, at the `N = 512` netlist, and the
  port-call ABI for a `falcon` precompile family, are the follow-ups.
