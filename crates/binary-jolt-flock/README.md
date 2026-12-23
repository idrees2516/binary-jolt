# binary-jolt-flock

Flock zero-check kernels and the flat reduction of the fixed netlists.

The crate holds the flat-constraint path of the book's precompile chapter:
`zerocheck` is the reusable kernel that proves a residual table vanishes on
its Boolean cube — the claimed sum zero, the weight the public equality
table `eq(τ, ·)`, degree-3 rounds with the round-zero products through the
RMFE-packed kernel, one field multiplication per sixteen cells — and `flock`
is the flat reduction of the fixed SHA-256 compression netlist built from it.

## Model

Five independent zero-checks — one per layer of the netlist — prove the
layer's residual table vanishes over the (instance, gate) cube: the residual
`a·b ⊕ c ⊕ o` with `o` the wire bit at wire gates and zero at check gates, so
each zero-check covers both kinds of gate's defining relation. No claim
pools, no layered recursion. The layers' gate rows are the flat constraint
model's own accounting: 24,864 rows against the flat-constraint row of the
book's comparison table (25,470–31,744 for the BitZ paper's accounting of
SHA-256).

Each zero-check leaves three claims at its bound point; the claims decompose
onto the flat table's coordinates — the 6,656 boundary bits and the 18,976
wire bits of the buses, 25,632 flat coordinates — and one final degree-2
sum-check over the (instance, flat coordinate) cube batches all fifteen of
them with challenge mixing and ends in a single ordinary multilinear
opening on the flat table, which the caller authenticates against its
commitment.

## Security

The reduction is a completeness- and soundness-critical protocol without a
Fiat-Shamir analysis; the `Challenger` contract is the caller's, as in the
Keccak and SHA-256 GKR crates. The flat table includes the wire bits, so the
caller commits about four times the bits the layered GKR's boundary does;
that is this design's own cost, and the report states it. No PCS is supplied.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-flock
cargo run --profile build-fast -p binary-jolt-flock --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-flock --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```

The measurements land in `docs/reports/flock-zerocheck-throughput.md`.
