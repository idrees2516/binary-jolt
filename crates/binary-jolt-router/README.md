# binary-jolt-router

The BinaryRouter of the Magnetar paper: the sparse routing tensors and
their routing checks over GF(2^128).

## The tensors

One routing tensor maps every target bit to where it reads from: a source
bit or a public extension constant. The two families are constructors of
the one shape:

- `R_sh`, the shift extension: the word rotations and shifts the fixed
  SHA-256 netlist's σ and Σ forms ride — `rotr 7`, `rotr 18`, `shr 3` of
  σ0, `rotr 17`, `rotr 19`, `shr 10` of σ1, `rotr 2`, `rotr 13`,
  `rotr 22` of Σ0, `rotr 6`, `rotr 11`, `rotr 25` of Σ1 — as one sparse
  map from each target bit to the source bit it reads, the shifted-out
  targets reading the extension constant. A rotation routes all bits; a
  zero-extension shift routes the width minus the amount.
- `R_st`, the sub-word store: the addressed word's stored span reads the
  store's data bits, the rest of the memory reads the old cell bits, and
  the store's address carries an `Inc` mark — one sixty-four-bit row per
  word, bit `t` set when the `t`-th store hit it — so a later store to the
  same word supersedes an earlier one and the routing stays keyed by the
  low address plus the mark. The mark row is the exact characteristic-two
  form of the counter; its popcount is the `Inc` counter, and the integer
  carry relation a numeric view would need stays the netlist's own job,
  its adders'.

## The routing check

One routing check proves a target bit table is the routing of a source
bit table, in two sum-checks of the Spartan family's shape:

- the outer zero-check over the target cube — the claimed total zero, the
  public equality weight, the degree-2 summand `eq(τ, ·)·(T ⊕ V)` with
  the routed table `V` the prover materializes — leaving the two claims
  `T(r)` and `V(r)` tied by `eq(τ, r)·(T(r) ⊕ V(r)) = 0`;
- the inner source fold over the source cube — the routed claim `V(r)`
  decomposes as the public fold weight times the source plus the public
  extension part — one degree-2 sum-check discharging it and ending in the
  ordinary multilinear opening of the source table, the caller's to
  authenticate.

The `Inc` marks advance one one-hot row at a time; the timeline's increment
check is one more degree-2 zero-check of the residual `marks' ⊕ marks ⊕
hit_row`, leaving the residual claim — zero — for the caller to
authenticate against the mark tables.

Both round-zero paths are exact without field multiplications: the
summands' non-`eq` factors are bits, so their products with the weight are
conditional adds in characteristic two.

## Counts on the fixed netlist

The SHA-256 netlist's rotation set, pinned by the tests: ten rotations
(each 32 routed targets of 32) and four zero-extension shifts (`shr 3`,
`shr 10` and their left-hand twins; 29 or 22 routed targets). The word
schedule and round functions route 16 words per compression through these
tensors; the store model routes one memory of the caller's word count.

## Security

The checks are completeness- and soundness-critical protocols without a
Fiat-Shamir analysis: the `Challenger` contract is the caller's, as in the
Keccak and SHA-256 GKR crates. The returned claims are ordinary
multilinear evaluations of the caller's tables — the target at the outer
point, the source at the fold point — and the increment residual's claim
is zero; authenticate them before accepting. No PCS is supplied.

## Running

```sh
cargo test -p binary-jolt-router
cargo run -p binary-jolt-router --release --example throughput -- --json router-throughput.json
```
