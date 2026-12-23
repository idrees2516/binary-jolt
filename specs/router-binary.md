# Spec: The BinaryRouter's sparse routing tensors and routing checks

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-23                    |
| Status | proposed |
| PR          |                                |

## Summary

The Magnetar paper's router piece lands as the new crate
`binary-jolt-router`: the sparse routing tensors — every target bit's
single read, from a source bit or a public extension constant — with the
two families as constructors, the shift extension `R_sh` of the word
rotations and shifts the fixed SHA-256 netlist's σ and Σ forms ride, and
the sub-word store `R_st` with the low-address `Inc` marks keying the
store order. The routing check proves a target bit table is the routing
of a source bit table: one degree-2 zero-check over the target cube —
the claimed total zero, the public equality weight, round zero exact
with conditional adds only — followed by the degree-2 source fold that
discharges the routed claim through the public fold weight and ends in
the ordinary multilinear opening of the source table. The `Inc` marks
advance one one-hot row at a time; the timeline's increment check is one
more degree-2 zero-check of the residual `marks' ⊕ marks ⊕ hit_row`. It
changes no proof bytes of the existing families.

## Intent

### Goal

Give the flat lanes the router the Magnetar paper places between the
witness and the folding: one sparse, verifier-constructible tensor
shape covering both families, and one protocol shape — zero-check plus
fold — that any flat lane can ride, with the chaining of the signature
aggregation lane (the SHRINCS benchmark) as its first consumer.

### Invariants

- Every target bit reads exactly one source bit or one public constant;
  the routing is public and both sides build the same table.
- The outer zero-check's round-zero path is exact without field
  multiplications: the summand's non-`eq` factors are bits, so their
  products with the weight are conditional adds in characteristic two.
- The fold weight is the equality weights of the targets that read each
  source, plus the public extension part for the unrouted constants; the
  verifier recomputes both from the routing and the bound point.
- The `Inc` mark row is the XOR of the one-hot rows of the stores that
  hit the word — the exact characteristic-two form of the counter — and
  the integer carry relation a numeric view would need stays the
  netlist's own job.
- The challenger contract is the caller's, as in the Keccak and SHA-256
  GKR crates: no Fiat-Shamir analysis here, and the returned claims are
  ordinary multilinear evaluations to authenticate.

### Non-Goals

- The Frobenius folding of BinaryTwist/BinaryShout and MosaicPCS: later
  phases, separate specs.
- A polynomial commitment scheme: the checks reduce to openings and hand
  them to the caller.
- Any change to the layered GKR crates or the port-call ABI.

## Evaluation

### Acceptance Criteria

- [ ] The σ/Σ rotations of the fixed netlist route bit-exactly against
      the word reference, and the pinned counts hold — rotations route
      all bits, zero-extension shifts route the width minus the amount.
- [ ] The store routing writes the addressed span from the data bits and
      routes the rest through; the routing check round trips on it.
- [ ] The routing check round trips: honest target tables prove and
      verify, the openings are authentic, tampered targets fail to prove
      and tampered proofs are rejected.
- [ ] The increment check round trips; a tampered mark fails to prove.
- [ ] The throughput runner measures the routing and increment checks
      with the repository's discipline: adaptive repetitions, medians
      with interquartile ranges.

### Testing Strategy

Integration tests in `binary-jolt-router` keep the tags of the test
policy: `(c)` the pinned counts of the netlist's rotation set, `(a)` the
σ/Σ round trip against the word reference and the store round trip, and
`(e)` tampered targets, witnesses and proofs rejected. The crate changes
no proof bytes of the existing families, so no wire fixtures change.

## Design

### Architecture

- **`tensor`**: the sparse routing tensor — the target-to-read map, the
  `R_sh` shift/rotation constructors, the `R_st` store constructor, and
  the `Inc` timeline with its one-hot mark rows.
- **`routing`**: the routing check — the degree-2 zero-check with the
  equality weight, the degree-2 source fold with the public weight, and
  the increment check of the store timeline.

### Alternatives Considered

- **Numeric `Inc` counters checked as field sums**: characteristic two
  collapses the increments (`1 ⊕ 1 = 0`), so the mark rows — the XOR
  view — carry the sound relation and the counter stays a popcount
  derivation.
- **One routing family only**: the shift and store tensors share one
  sparse shape and one protocol; splitting them would duplicate the
  zero-check machinery.

## Documentation

The crate's README holds the model and the counts; the book's `In the
code` map gains the crate. The measurements land in
`docs/reports/router-throughput.md` under the repository's method. When
the later Magnetar phases land, this spec folds into the book's families
chapter and is retired.

## References

- The fixed netlist's rotation set: `crates/binary-jolt-sha256-gkr`.
- The flat lanes the router serves: `crates/binary-jolt-magnetar`,
  `crates/binary-jolt-flock`, and the aggregation lane
  `crates/binary-jolt-shrincs`.
