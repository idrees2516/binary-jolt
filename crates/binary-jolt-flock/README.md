# binary-jolt-flock

Flock zero-check kernels and the flat reduction of the fixed netlists.

The crate holds the flat-constraint path of the book's precompile chapter:
`zerocheck` is the reusable kernel that proves a residual table vanishes on
its Boolean cube — the claimed sum zero, the weight the public equality
table `eq(τ, ·)`, degree-3 rounds with the round-zero products through the
RMFE-packed kernel, one field multiplication per sixteen cells — and `flock`
is the flat reduction of the netlist families built from it: SHA-256
compressions through `flock::prove`, Keccak-f[1600] permutations and
Merkle steps through `queue`'s backend.

## Model

Five independent zero-checks — one per layer of the netlist — prove the
layer's residual table vanishes over the (instance, gate) cube: the residual
`a·b ⊕ c ⊕ o` with `o` the wire bit at wire gates and zero at check gates.
Each zero-check leaves three claims at its bound point; the claims decompose
onto the flat table's coordinates and one final degree-2 sum-check over the
(instance, flat coordinate) cube batches all of them with challenge mixing
and ends in a single ordinary multilinear opening on the flat table. The
reduction is family-generic: `flock::prove_family` takes any netlist with its
family label bound into the transcript head.

The families: the SHA-256 compression netlist (24,552 ANDs at depth 5, 208
boundary words), the Keccak-f[1600] Boolean netlist (`keccak`, twenty-four
rounds of 1,600 χ ANDs over a fifty-word boundary, no check gates — the
permutation is fully determined), and the Merkle-step netlist
(`binary-jolt-sha256-gkr`'s `merkle`, two chained compressions with the
initial chaining value and the padding block folded into the forms, 384
boundary words).

## The queue backend

`queue` is the batch-Boolean proving backend behind the port-call queues: a
`PortCallQueue` collects the SHA-256 compressions, Keccak-f[1600]
permutations and Merkle steps a workload issues, and one `prove_queue` call
proves every family's calls as one flat reduction per family on one
challenger — repeated compressions, permutations and updates amortize the
per-run costs across the whole queue. The witnesses pad each family to the
batch dimension with its own honest padding. `stream` (the `stream-sumcheck`
feature) is the memory-bounded batch schedule: a byte budget fixes the
largest batch whose modelled peak fits, the queue splits into batches of at
most that dimension, and each batch's witness is generated, proved and
dropped before the next. A budget that admits no batch for a family — the
Keccak family's fixed claims material is the wide one — is an error the
schedule states, not a mode it degrades into.

## Security

The reduction is a completeness- and soundness-critical protocol without a
Fiat-Shamir analysis; the `Challenger` contract is the caller's, as in the
Keccak and SHA-256 GKR crates. The flat table includes the wire bits, so the
caller commits about four times the bits the layered GKR's boundary does;
that is this design's own cost, and the report states it. No PCS is supplied.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-flock
cargo nextest run --locked -p binary-jolt-flock --features stream-sumcheck
cargo run --profile build-fast -p binary-jolt-flock --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-flock --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
cargo run --profile build-fast -p binary-jolt-flock \
  --features test-utils,stream-sumcheck \
  --example queue-throughput -- --json=queue-throughput.json
```

The measurements land in `docs/reports/flock-zerocheck-throughput.md` and
`docs/reports/flock-queue-throughput.md`.
