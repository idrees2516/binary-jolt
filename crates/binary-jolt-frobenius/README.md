# binary-jolt-frobenius

The Frobenius fold of the dual SIMD flavors: BinaryTwist and BinaryShout.

The crate holds Magnetar's folding on the fixed SHA-256 compression
netlist: the Frobenius powers on GF(2^128) and their exact identities, the
twist diagonal one challenge's orbit defines, and the shouted fold — the
Frobenius-folded zero-check of the dual flavors' word level.

## Model

The word level of the dual SIMD model packs one `u16` word with the same
coordinate's residual bit for the sixteen instances of a segment, and its
residual table — the packed residual, the projection of the packed product
through the RMFE kernel XOR the packed affine-output column — is the exact
packing of the sixteen bit residuals. The shouted fold runs the word
level's zero-check on a cube sixteen times smaller than the bit level's:
over the (segment, row) cube, the folded table
`T(s, r) = Σ_k γ_k · σ_k(R_word(s, r))` with `σ_k` the `k`-th Frobenius
power and `γ_k` the fold's public challenges — one power per packed cell,
sixteen of them, `σ_0 = id` the anchor. The claimed total is zero, the
weight is the public `eq(τ, ·)`, and the sum-check is of degree 2. The
proof at one segment: 49 field elements.

The twist ([`twist`]) is the fold's diagonal selector family: the table of
`β^{idx}` over a cube, built from the Frobenius orbit of one challenge
exactly as the equality table of a point is built. The orbit-keyed
compression the paper's twist describes — the sixteen fold challenges
replaced by one challenge's orbit — trades the anchor's `2^{-128}`
Schwartz-Zippel bound for the orbit's `2^{-113}` and is recorded here as
the open item.

## Security

The fold's soundness rests on the Frobenius identities — additive and
multiplicative, both exact over GF(2^128), both tested on random pairs —
and the `σ_0` anchor's Schwartz-Zippel bound of `2^{-128}` over the fold's
challenges: at any cell where the packed residual is nonzero, the cell's
folded value is a nontrivial linear form in the challenges. The folded
check therefore certifies the packed residual vanishes on the whole cube
with no packing error analysis at all — the word-level soundness open item
the magnetar crate records closes for the folded check — and the packed
residual vanishes exactly when the sixteen bit residuals do, so the fold's
statement is the bit level's statement on the word level's cube.

The sum-check leaves the folded value and the three packed columns' — `a`,
`b`, `c ⊕ o` — multilinear evaluations at the bound point; the caller
authenticates them against its word-level view before accepting,
recomputing the fold from the returned challenges. As with the Flock
kernel, the crate supplies the kernel, not the downstream authentication;
the production soundness anchor stays the bit level, the position the
magnetar README records. The `Challenger` contract is the caller's; no
Fiat-Shamir analysis here, and no PCS is supplied.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-frobenius
cargo run --profile build-fast -p binary-jolt-frobenius --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-frobenius --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```

The measurements land in `docs/reports/frobenius-fold-throughput.md`.
