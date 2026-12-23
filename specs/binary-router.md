# Spec: The BinaryRouter's sparse routing tensors and the routed flat reduction

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-23                    |
| Status | proposed |
| PR          |                                |

## Summary

The Magnetar paper's router lands as the new crate `binary-jolt-router`,
proved against the fixed SHA-256 compression netlist that
`binary-jolt-sha256-gkr` pins. The netlist's wiring becomes a sparse
routing tensor — one entry per term of every gate form — in two families:
`R_st`, the subword-storage entries routing the boundary terms by their
low-order address, keyed by `Inc` in the packed view, and `R_sh`, the
shift-extension entries routing the wire terms by the flat address the
layer bases extend. The routed reduction proves the flat statement with
the boundary table alone as the committed table: the check gates'
vanishing, the layer stages' certifications of the routed columns through
the tensor, and one final batching sum-check that ends in a single opening
on the boundary bits. The wire bits the flat paths commit — the recorded
four-times cost of the Virtual Spartan path — become routed columns, so
the caller commits exactly the layered GKR's own boundary. It changes no
proof bytes of the existing families; it is a new, self-contained
reduction whose measurements the book's open items ask for.

## Intent

### Goal

Give the flat statement a committed table the size of the layered GKR's:
the wiring as a first-class sparse object whose two families the reduction
consumes, the routed columns certified stage by stage through the tensor's
evaluation at each stage's bound point, and the whole statement folded to
one opening on the boundary table.

### Invariants

- The tensor partitions exactly: every entry is `R_st` (a boundary term,
  the source the low-order address `word·32 + bit` selects) or `R_sh` (a
  wire term, the source the shift-extended flat coordinate); the `Inc`
  walk of the low-order bits is the storage addressing the packed kernel's
  products ride.
- The check stage: one zero-check of degree 3 over the (instance,
  check-gate) cube, claimed total zero, public `eq(τ, ·)` weight,
  round-zero products through the RMFE-packed kernel.
- Every stage's claims decompose through the tensor — each entry weighted
  by `eq(r_row, ·)` at its destination, the forms' flips carried as the
  public constant — onto the sources and the shallower routed columns.
- The prover reveals each claim's value when the claim is created; the
  verifier checks each reveal against the stage's verified combination,
  and the next stage's sum-check certifies the revealed values.
- The layer stages run for the layers whose buses some gate reads, deepest
  first; a layer whose wires no gate reads has no stage.
- The final batching sum-check over the (instance, boundary-coordinate)
  cube ends in one ordinary multilinear opening on the boundary table,
  which the caller authenticates. The challenger contract is the caller's,
  as in the Keccak and SHA-256 GKR crates: no Fiat-Shamir analysis here.

### Non-Goals

- A polynomial commitment scheme: the crate reduces to one opening and
  hands it to the caller.
- Zero-knowledge; proofs remain transparent.
- Any change to the layered GKR crates, the port-call ABI, or the flat
  paths of the magnetar and flock crates.

## Evaluation

### Acceptance Criteria

- [ ] An honest SHA-256 compression batch proves and verifies end to end;
      the opening is authentic against the boundary table.
- [ ] A tampered witness fails to prove (the non-vanishing check rejects
      it before any message is sent), and tampered proofs — flipped
      messages, flipped claims, flipped reveals, truncated stages — are
      rejected by the verifier.
- [ ] The routing structure is pinned by tests: the tensor's entry count
      and its two families' counts, the stage schedule, and the reveal
      schedule.
- [ ] The `Inc` keying is pinned by tests: the subword walk enumerates the
      packed word's cells, and its storage view is the packed kernel's own
      packing.
- [ ] The throughput runner measures prove, verify, rate and proof size
      across the batch sweep with the repository's discipline: adaptive
      repetitions, medians with interquartile ranges, and exact
      multiplication counts under `mul-count`.

### Testing Strategy

Integration tests in `binary-jolt-router` keep the tags of the test
policy: `(a)` the round trip through the honest witness with the opening
authenticated, `(c)` the pinned counts of the tensor, the stages, the
reveals and the subword walk, and `(e)` tampered witnesses and tampered
proofs rejected. The crate rides the existing SHA-256 witness generation,
so no new fixtures appear.

### Performance

The runner `examples/throughput.rs` records the routed reduction against
the flat paths' published numbers on the same host class: the committed
table is one quarter the Virtual Spartan path's, the opening table one
quarter the size, and the stages' sum-checks replace the flat paths'
single outer — the measurement states the tradeoff, it does not promise a
win.

## Design

### Architecture

- **`tensor`**: the entry families `R_st` and `R_sh`, the `Inc`-keyed
  subword walk, the stage spaces (the check gates' cube and the wire
  gates' slot cubes), and the stage schedule.
- **`routed`**: the protocol — the check stage's zero-check, the layer
  stages' cubic sum-checks with public combined weights, the
  decompositions through the tensor, the reveals, and the final
  batching sum-check.
- **Packing**: reuses `binary-jolt-sha256-gkr`'s `packed` kernel for the
  round-zero products, and the honest padding of the witness generation
  covers batches below one segment.

### Alternatives Considered

- **The flat paths' committed wires**: one flat outer and one flat inner,
  but four times the committed bits. The routed structure exists to
  measure what the commitment costs.
- **The layered GKR's claim pools**: the same committed table, but the
  pools couple the layers. The routed stages keep each layer's check
  independent, in the flock crate's style.

## Documentation

The crate's README holds the model and the counts; the book's `In the code`
map gains the crate. The measurements land in
`docs/reports/binary-router-throughput.md` under the repository's method.

## Execution

The crate lands first with its tests and runner, then the report, then the
book row. The remaining Magnetar phase — the Frobenius folding — waits on
its own spec.

## References

- The fixed netlist and the RMFE kernel: `crates/binary-jolt-sha256-gkr`.
- The flat paths whose committed wires this crate routes away:
  `crates/binary-jolt-magnetar`, `crates/binary-jolt-flock`.
- The measurement discipline: `docs/reports/sha256-netlist-throughput.md`.
