# binary-jolt-router

The BinaryRouter's sparse routing tensors and the routed flat reduction.

The crate holds Magnetar's router on the fixed SHA-256 compression netlist:
the netlist's wiring as a sparse routing tensor, and the routed reduction
that proves the flat statement with the boundary table alone as the
committed table — the wire bits the flat paths commit become routed columns,
virtual, defined through the tensor, so the caller commits exactly the
6,656 boundary bits the layered GKR commits, not the 25,633 flat
coordinates the Virtual Spartan path commits.

## Model

The routing tensor has one entry per term of every gate form — 450,424
entries on this netlist — in two families that partition it:

- **`R_st`, the subword-storage family** (311,608 entries): the boundary
  terms. The source address is the boundary's low-order address
  `word·32 + bit`; the word level's packing keys the same address space by
  `Inc` — the low-order four bits select the subword, the increment walks
  them, carrying into the segment — and the packed kernel's round-zero
  products ride this addressing.
- **`R_sh`, the shift-extension family** (138,816 entries): the wire terms.
  The source address is the wire's flat coordinate — the boundary address
  extended by the layer's base, the bus widths of every shallower layer,
  plus the slot — so routing a wire is a fixed shift of the address space.

The routed reduction: the check stage proves every check gate's residual
`a·b ⊕ c` vanishes over the (instance, check-gate) cube — 5,888 check gates,
one zero-check of degree 3, round-zero products through the RMFE-packed
kernel. Every stage's three claims decompose through the tensor — each entry
weighted by the equality weight of its destination — onto the sources, the
boundary bits, and onto the shallower routed columns, with the forms' flips
carried as the public constant; the prover reveals each claim's value as it
is created, and the verifier checks each reveal against the stage's verified
combination. The layer stages — the four layers whose buses some gate reads,
deepest first; the fifth layer is all check gates and holds no wires —
certify the claims their buses received with one cubic sum-check each whose
weight is public on both sides. The final degree-2 sum-check over the
(instance, boundary-coordinate) cube batches every stage's source claim and
ends in one ordinary multilinear opening on the boundary table, which the
caller authenticates against its commitment. The proof at one segment:
410 field elements.

## Security

The reduction is completeness- and soundness-critical without a Fiat-Shamir
analysis; the `Challenger` contract is the caller's, as in the Keccak and
SHA-256 GKR crates. The routed statement is the netlist's own: an
assignment passing every check gate equals the honest compression — the
soundness argument the layered GKR rides, recorded in the SHA-256 crate's
README and left to the Lean development for proof. The reveals are
certified by the sum-checks that consume them, so a lying reveal fails the
next stage. The committed table is the boundary bits alone — one quarter
the flat paths' committed bits — and the stages' tables are host-only
memory, never serialized into the proof. No PCS is supplied.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-router
cargo run --profile build-fast -p binary-jolt-router --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-router --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
```

The measurements land in `docs/reports/binary-router-throughput.md`.
