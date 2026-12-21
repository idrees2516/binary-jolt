# Spec: The carry-hint zerocheck for the hash netlists

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-21                    |
| Status | current |
| PR          |                                |

## Summary

The SHA-256 and BLAKE2s netlists check every modular sum instead of computing
it, but their checked sums ride carry-save adders whose wire outputs ripple
through the layers: SHA-256's record-minimal circuit is depth 5, BLAKE2s'
depth 2. This spec records the depth-1 alternative now implemented in both
crates: commit the partial sums as non-deterministic carry hints — two extra
words per three-addend check, seven per SHA-256 round — so every checked sum
becomes a two-addend check between boundary words, no gate reads a wire, and
the whole circuit is one AND kernel plus its linear gates: the XOR and
rotation relations folded into the lincheck, exactly as they already were.
One cubic sumcheck replaces five (SHA-256) or two (BLAKE2s), at the price of
a larger committed table.

## Intent

### Goal

Depth-1 netlists for SHA-256 and BLAKE2s (and BLAKE3, riding the family
parameterization): every check gate reads boundary-linear forms only, the
wire buses vanish, and the reduction is one cubic layer sumcheck plus the
boundary sumcheck.

### Invariants

- The record's advice is unchanged: SHA-256's 176 words, BLAKE2s' 320,
  BLAKE3's 224. The hints are additional words the netlist itself checks.
- SHA-256: the boundary is 208 + 544 = 752 words, the table 1,024; the seven
  round hints are `t1 = h + Σ1(e)`, `t2 = t1 + Ch`, `t3 = t2 + K`,
  `t4 = t3 + W`, `Ch`, `Maj` and `p1 = t4 + Σ0(a)`; the schedule hints are
  `q1 = σ1 + W_{k-7}` and `q2 = q1 + σ0`; the `Ch` and `Maj` words carry
  their own AND checks (`add_and_check`).
- BLAKE2s: two hints per G call — `t1 = v[a] + v[b]`, `t3 = s1 + b1` — a 515
  -word boundary padding to the 1,024-word table.
- BLAKE3: 112 hint words, a 372-word boundary still inside the 512-word
  table.
- The AND counts are unchanged — 24,552 trimmed becomes 22,696 (the carry-save
  adders' ANDs replace one-for-one by the second two-addend check's), and
  BLAKE2s' 14,880 and BLAKE3's 10,416 carry over exactly — pinned by the
  crates' tests.
- The word equations the checks yield are the same as the record-minimal
  netlists': the Lean bridge `partialSum_threeAddend`
  (`BinaryJoltQed/Piop/Sha256/Proofs/Soundness.lean`) turns the two chained
  two-addend checks into the three-addend sum, so both compositions —
  SHA-256's and BLAKE2s's — cover the carry-hint netlists verbatim.
- Distinct transcript domain labels: `binary-jolt-sha256-gkr-hints-v1`,
  `binary-jolt-blake2s-gkr-hints-v1`, `binary-jolt-blake3-gkr-hints-v1`.

### Non-Goals

- Replacing the record-minimal netlists: they stay the default `prove`,
  `prove_timed` and `verify` bind; the carry-hint variants are parallel
  entry points (`prove_carry_hint` and kin) a caller picks per batch.
- Fiat-Shamir analysis; the Challenger contract is the caller's as before.
- CUDA kernels.

## Evaluation

### Acceptance Criteria

- [x] `netlist_carry_hint` in both crates: depth 1, no wires, AND counts
      pinned by tests (22,696 SHA-256, 14,880 BLAKE2s, 10,416 BLAKE3).
- [x] Honest hinted compressions accepted, tampered hints and sums rejected
      (`carry_hint_*` tests).
- [x] Prover and verifier round trips on the hinted reduction with the
      opening authenticated against the 1,024-word table.
- [x] The Lean bridge `partialSum_threeAddend` proved (compiles against the
      core-only subtree).
- [x] The throughput harness measures the variant end to end.

### Testing Strategy

`binary-jolt-sha256-gkr` and `binary-jolt-blake2s-gkr` tests, tags per the
policy: counts `(c)`, honest acceptance `(c)`, tamper rejection `(e)`, round
trips `(a)`. No proof bytes change for the existing families — the new
domains are additive — so the wire fixtures stand.

### Performance

The report's carry-hint section (`docs/reports/sha256-netlist-throughput.md`)
records the measured trade on the small host: the prove drops (one layer
sumcheck where five or two ran) while the committed table doubles for
SHA-256 and BLAKE2s; BLAKE3's stays inside the 512-word table. The batch
floor where the variant wins is the caller's choice per workload.

## Design

### Architecture

- `binary-jolt-sha256-gkr`: `builder::add_and_check` (a committed word's AND
  relation), `sha256::netlist_carry_hint` + `compress_with_hints`,
  `witness::generate_honest_carry_hint`, `sumcheck::{prove_carry_hint,
  prove_timed_carry_hint, verify_carry_hint}` under the hint domain.
- `binary-jolt-blake2s-gkr`: the family-generic
  `blake2s::{netlist_family_carry_hint, compress_family_with_hints}` with the
  BLAKE2S and CHUNK instances, and the crate-level wrappers.

### Alternatives Considered

- **Committing full carry chains instead of partial sums**: the four-bit
  carry majority is degree 3, needing two gate levels — worse than the
  partial-sum split, which stays at one AND per bit.
- **A lincheck matrix in place of the layer's linear gates**: the layered
  sumcheck already mixes the residual zero-tests of constant-`b` gates into
  the same round; the hints remove the wires, not the linear machinery.

## Documentation

The book's `More precompiles` chapter gains the variant's row when this
lands; the READMEs of both crates carry it now.

## References

- The netlists: `crates/binary-jolt-sha256-gkr/src/sha256.rs`,
  `crates/binary-jolt-blake2s-gkr/src/blake2s.rs`.
- The Lean bridge: `BinaryJoltQed/Piop/Sha256/Proofs/Soundness.lean`,
  `partialSum_threeAddend`.
- The report: `docs/reports/sha256-netlist-throughput.md`, the carry-hint
  sections.
