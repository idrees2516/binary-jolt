# Spec: Flock zero-check kernels on the SHA-256 throughput targets

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-23                    |
| Status | proposed |
| PR          |                                |

## Summary

The Flock-style zero-check kernel lands as the new crate
`binary-jolt-flock`, built for the SHA-256 throughput targets the book's
precompile chapter sets. A zero-check proves a residual table vanishes on its
Boolean cube: the claimed sum is zero, the weight is the public equality
table `eq(τ, ·)`, and the sum-check runs degree 3 with the round-zero
products through the RMFE-packed kernel the SHA-256 crate already ships. The
crate turns the fixed netlist's five layers into five independent zero-checks
over the flat table of boundary and wire bits — no claim pools, no layered
recursion — and batches every claim they leave into one final sum-check over
the flat table, which ends in a single opening for the caller's commitment
scheme. It changes no proof bytes of the existing families.

## Intent

### Goal

A flat, self-contained reduction of the fixed SHA-256 netlist whose
constraint accounting matches the flat-constraint row of the book's
precompile chapter (the BitZ comparison table's 25,470–31,744 range; this
netlist's own count is 24,864 gate rows), whose per-layer work is a pure
zero-check kernel with no absorbed-claim machinery, and whose end-to-end
numbers the throughput targets can be read against.

### Invariants

- One zero-check per layer over the (instance, gate) cube: the residual
  `a·b ⊕ c ⊕ o` vanishes, where `o` is the wire bit at wire gates and zero at
  check gates; the weight is `eq(τ, ·)`, public on both sides.
- Round-zero products ride the RMFE-packed kernel — one field multiplication
  per sixteen cells — exactly as the layered GKR's round zero does; the
  kernel is exported and tested on its own.
- Each zero-check leaves four claims (`a`, `b`, `c`, `o`) at its bound point;
  the verifier checks the final round against `eq(τ, r) · (A·B + C + O)`.
- Every claim decomposes onto the flat table's coordinates (boundary bits and
  wire bits); one final degree-2 sum-check over the flat table batches them
  with challenge mixing and leaves one opening.
- The challenger contract is the caller's; no Fiat-Shamir analysis here.
- The flat table the protocol opens contains the wire bits: the flat
  structure commits about four times the bits the layered GKR's boundary
  does. This is the design's own cost and the report states it.

### Non-Goals

- A polynomial commitment scheme; the crate reduces to one opening.
- Any change to the layered GKR crates, the port-call ABI or the netlist.
- CUDA kernels for the zero-checks.

## Evaluation

### Acceptance Criteria

- [ ] The zero-check kernel passes its own tests: vanishing tables accepted,
      non-vanishing tables rejected, tampered messages rejected, packed and
      scalar products agreeing.
- [ ] The flat reduction round-trips an honest SHA-256 batch against the
      `sha2` reference, and tampered witnesses and proofs are rejected.
- [ ] Pinned counts: five zero-checks with the layers' round counts, one
      final sum-check, the flat coordinate count, the proof size.
- [ ] The throughput runner records kernel rates at the standard widths and
      the end-to-end sweep with the repository's measurement discipline.

### Testing Strategy

Tests live in `binary-jolt-flock` under the policy's tags: `(a)` the round
trip, `(c)` the pinned counts, `(e)` the rejections, `(c)` the kernel parity
against the scalar products. The crate reuses the SHA-256 witness generation;
no new fixtures.

### Performance

`examples/throughput.rs` measures the kernel at `2^12`, `2^16` and `2^20`
cells against the scalar reference, and the flat reduction end to end across
the batch sweep, beside the layered GKR's published numbers on the same host
class. The flat table is four times the boundary table, so the final
sum-check and the verifier's weight table are the measurable costs; the
runner states them, whatever they turn out to be.

## Design

### Architecture

- **`zerocheck`**: the reusable kernel — prove and verify that a residual
  `(a·b ⊕ c ⊕ o)` table vanishes on a cube under `eq(τ, ·)` weighting, with
  the round-zero products through the packed kernel.
- **`flock`**: the reduction — the per-layer tables from the netlist, the
  five zero-checks, the claim decomposition onto flat coordinates, the final
  batching sum-check and the opening.

### Alternatives Considered

- **The layered GKR's claim pools**: smaller committed table; kept for the
  netlist's default path.
- **One zero-check over all layers stacked**: fewer sum-checks, but the
  layers' gate widths differ and the padding wastes the widest layer's cube;
  five independent checks keep every cube tight.

## Documentation

The crate's README holds the model and counts; the book's `In the code` map
gains the crate; the measurements land in
`docs/reports/flock-zerocheck-throughput.md`. The spec retires into the
precompile chapter when the flat path is folded there.

## Execution

The kernel and its tests land first, then the reduction, then the runner and
the report.

## References

- The flat-constraint row and the throughput targets:
  `docs/book/src/future/precompiles.md`.
- The netlist and kernel: `crates/binary-jolt-sha256-gkr`.
- The measurement discipline: `docs/reports/sha256-netlist-throughput.md`.
