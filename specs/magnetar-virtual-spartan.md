# Spec: Magnetar's dual SIMD R1CS and Virtual Spartan on the fixed netlists

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-23                    |
| Status | proposed |
| PR          |                                |

## Summary

Magnetar's first two pieces — the dual SIMD R1CS and the Virtual Spartan
reduction — land as the new crate `binary-jolt-magnetar`, proved against the
fixed SHA-256 compression netlist that `binary-jolt-sha256-gkr` already pins.
The dual SIMD R1CS shares one bit-value witness between two flavors: the bit
level over GF(2), one row per netlist gate, and the word level over
GF(2^128), where power-of-two subcube segmentation packs sixteen instances of
the same coordinate into one field element through the reverse
multiplication-friendly embedding the SHA-256 crate already ships. Virtual
Spartan proves the flat statement with one outer sum-check — the shape of the
book's `spartan.outer` batch — over the (instance, row) cube, the row
variables binding first and the instance challenges `r_inst` drawn last, and
one inner sum-check over the shared flat witness table, which leaves a single
opening for the caller's commitment scheme to authenticate. The word level
rides the prover's data path — the packed columns and the round-zero products
through the RMFE kernel, exactly where the packing is exact on the bit tables
— and a sound word-level outer of its own needs the embedding's error
analysis, which this spec records as the crate's open item. It changes no
proof bytes of the existing families; it is a new, self-contained reduction
whose measurements the book's open items ask for.

## Intent

### Goal

Give the fixed netlists a flat alternative to the layered GKR reduction: the
netlist's gates as R1CS rows over the flat witness (boundary bits, wire bits
and the constant), the batch proven through the dual SIMD structure, and the
whole statement folded to one opening by a Spartan-shaped protocol, so the
book's `spartan.outer` batch — one zero-check over all rows, degree 3, claims
on virtual columns — has a working reference on the SHA-256 netlist.

### Invariants

- One R1CS row per netlist gate, wire and check alike: `a·b ⊕ c ⊕ o = 0`,
  where the bit-level `C` row is the `c` form plus the output wire coordinate,
  and constant-`b` gates ride the constant coordinate as their `B` row.
- The two flavors share the bit values: the word-level witness is the packing
  of the bit-level witness, sixteen instances per field element, through the
  exact RMFE projection, so the word-level residual vanishes exactly when the
  sixteen bit residuals do.
- One outer sum-check over the (instance, row) cube, the book's
  `spartan.outer`: claimed total zero, public `eq(τ, ·)` weight, degree 3,
  rows binding before instances so `r_inst` is drawn last; one inner
  sum-check over the flat witness table absorbs its claims and ends in one
  opening.
- The word level is the packing: the prover's round-zero products ride the
  RMFE kernel (sixteen cells per field multiplication) and the packed
  residual view of the tests is the exact packing of the bit residuals. A
  sound word-level outer of its own — the packing's error analysis on the
  deeper rounds — stays the recorded open item.
- The challenger contract is the caller's, as in the Keccak and SHA-256 GKR
  crates: no Fiat-Shamir analysis here, and the returned opening is an ordinary
  multilinear evaluation to authenticate.

### Non-Goals

- The BinaryRouter and the Frobenius folding of the Magnetar paper: later
  phases, separate specs.
- A polynomial commitment scheme: the crate reduces to one opening and hands
  it to the caller.
- Zero-knowledge; proofs remain transparent.
- Any change to the layered GKR crates or the port-call ABI.

## Evaluation

### Acceptance Criteria

- [ ] An honest SHA-256 compression batch proves and verifies end to end; the
      opening is authentic against the flat witness table.
- [ ] A tampered witness fails to prove (the non-vanishing check rejects it
      before any message is sent), and tampered proofs are rejected by the
      verifier.
- [ ] The dual structure is pinned by tests: the row and coordinate counts of
      the flat R1CS, the lockstep replay of the instance challenges, and the
      basis decomposition of the word-level claims.
- [ ] The throughput runner measures prove, verify, rate and proof size across
      the batch sweep with the repository's discipline: adaptive repetitions,
      medians with interquartile ranges, and exact multiplication counts under
      `mul-count`.

### Testing Strategy

Integration tests in `binary-jolt-magnetar` keep the tags of the test policy:
`(a)` the round trip against the `sha2` reference through the honest
witness, `(c)` the pinned counts of the flat R1CS, and `(e)` tampered
witnesses and tampered proofs rejected. The crate rides the existing SHA-256
witness generation, so no new fixtures appear.

### Performance

The runner `examples/throughput.rs` records the flat reduction against the
layered GKR's published numbers on the same host class: the word level's
outer cube is sixteen times smaller than the bit level's, its round-zero
products ride the same RMFE kernel, and the flat witness table is larger than
the boundary table the layered GKR commits — the measurement states the
tradeoff, it does not promise a win.

## Design

### Architecture

- **`r1cs`**: the flat coordinate layout (boundary bits, wire bits by layer,
  the constant last), the row forms from the netlist gates, the bit witness
  per instance, and the sixteen-instance packing of the word level.
- **`virtual_spartan`**: the protocol — the outer zero-check (degree 3, rows
  first, `r_inst` last), the claims' decomposition onto flat coordinates, and
  the inner sum-check (degree 2) over the flat witness table.
- **Packing**: reuses `binary-jolt-sha256-gkr`'s `packed` kernel: the
  round-zero products are the packed ANDs the kernel already exports, and
  the honest padding of the witness generation covers batches below one
  segment.

### Alternatives Considered

- **The layered GKR alone**: smaller committed table and a flat verifier, but
  the claim pools couple the layers; the flat structure exists to measure what
  the coupling costs.
- **One flavor only**: the bit level alone is the exact statement; the word
  level alone needs its own packing soundness note. The dual keeps the bit
  level as the soundness anchor and the word level as the accelerated data
  path, with the round-zero products riding the kernel where the packing is
  exact.

## Documentation

The crate's README holds the model and the counts; the book's `In the code`
map gains the crate. The measurements land in
`docs/reports/virtual-spartan-throughput.md` under the repository's method.
When the Magnetar phases after this one land, this spec folds into the book's
families chapter and is retired.

## Execution

The crate lands first with its tests and runner, then the report, then the
book row. The later Magnetar phases (the router, the folding) wait on their
own specs.

## References

- The fixed netlist and the RMFE kernel: `crates/binary-jolt-sha256-gkr`.
- The book's outer batch: `docs/book/src/protocol/piop.md` (`spartan.outer`).
- The measurement discipline: `docs/reports/sha256-netlist-throughput.md`.
