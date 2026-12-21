# Spec: BLAKE2s family on the Keccak port-call ABI

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-21                    |
| Status | proposed |
| PR          |                                |

## Summary

The BLAKE2s family joins the Keccak family's port-call ABI as a precompile, so a
guest hashes with one cycle per compression instead of a software loop. The design
is the book's `More precompiles` chapter, whose BLAKE2s row is the second after
SHA-256's; this spec covers the integration the chapter leaves open: the family
kinds and instruction encodings, the record layout with the committed G-call sums
in place of Keccak's checkpoint state, the transcript order over the present
batches, and the GKR reduction that the new `binary-jolt-blake2s-gkr` crate now
models — the second consumer of the family template whose boundary table forced
the shared reduction's generalization past the 256-word table to the 512-word
table. It changes proof and key bytes, so it starts as a spec rather than code.

## Intent

### Goal

Add BLAKE2s (full and truncated flavours) as precompile families on the existing
port-call ABI, each proved by its own layered GKR circuit over the committed
G-call sums, joining the verifier where Keccak and SHA-256 do: ADVICE code
blocks, coverage, the memory-port reduction and one GKR batch per family.

### Invariants

- One cycle per compression call; the record reads the chaining value, block,
  counter and final-block flag through read ports and writes the new chaining
  value through a write port.
- The record commits exactly the sums the netlist checks: the four sums of every
  G call (80 calls, 320 words, 10,240 advice bits), in place of Keccak's
  checkpoint state.
- The netlist's counts are fixed: depth 2 and 14,880 ANDs after the trim, 186 per
  G call, pinned by `binary-jolt-blake2s-gkr`'s tests
  (`crates/binary-jolt-blake2s-gkr`).
- The boundary holds 355 words — 8 chaining, 16 block, 2 counter, 1 flag, 320
  advice, 8 output — and the table `Q` zero-pads to the 512-word boundary table:
  fourteen word coordinates, the generalization past SHA-256's 256-word table
  the shared crate's reduction now serves.
- The lemma that an assignment passing every check equals the honest
  compression, and the composition lemma from record and ports to the
  compression on guest memory.
- The transcript order over every combination of present batches, with the batch
  skipped when a proof has no calls to the family.
- A soundness bound for each batch in the form of the Keccak batch's.
- Wire compatibility: `FORMAT_EPOCH` increments; fixtures regenerate.

### Non-Goals

- BLAKE2b and BLAKE3 circuits (later, on the same template; BLAKE2b first among
  them per the book's ordering).
- Zero-knowledge; proofs remain transparent.
- CUDA kernels for the new families.

## Evaluation

### Acceptance Criteria

- [ ] Guests calling BLAKE2s through the family verify end to end against the
      `blake2` reference, one cycle per compression.
- [ ] The netlist crate's tests pass pinned to the counts above, accepting honest
      compressions and rejecting tampered advice.
- [ ] The GKR batch reduces to claims the port reduction checks against RAM and the
      committed advice.
- [ ] Tamper tests: every mutated proof byte is rejected with the batch's error.
- [ ] The wire fixtures and the Lean fixture values regenerate under the new epoch.

### Testing Strategy

The netlist and reduction tests live in `binary-jolt-blake2s-gkr` (keep tags
`(a)`, `(c)`, `(e)` per the test policy): counts pinned against the design, honest
compression accepted against the `blake2` crate under RFC 7693, tampered advice and
tampered proofs rejected. Integration tests join the prover and verifier suites
(`verifier`, `wire`, `tamper`), and the CPU and port-call fixture checks gain a
BLAKE2s workload. The change alters proof and key bytes, so the wire fixtures must
be regenerated; CPU coverage first, CUDA kernels out of scope.

### Performance

Paired runs of `binary-jolt-bench-prod` on a hash-chain workload before and after:
no regression outside the new family's own cost. The family's targets: one record
of about 10,912 bits per compression, GKR work of 14,880 ANDs per call, and the
packing-bound round computation keeping the batch linear in calls — the shared
reduction's measurements (`docs/reports/sha256-netlist-throughput.md`, the BLAKE2s
section) record 83 – 84 compressions per prove-second on the small host with the
verifier flat at 0.051 s and 188 – 276-element proofs. The book's `Benchmarks`
chapter records the hosts and method.

## Design

### Architecture

- **Netlist**: `binary-jolt-blake2s-gkr` builds the fixed circuit through the
  family-generic `builder` of `binary-jolt-sha256-gkr`; the boundary's 355 words
  is why the shared reduction generalizes past the 256-word table, and its
  `512`-word table rides the same family-generic `prove_netlist` and
  `verify_netlist` entry points under its own domain label
  `binary-jolt-blake2s-gkr-v1`.
- **Family**: two add-on bits and new family kinds for the BLAKE2s gate; ADVICE
  code blocks and instruction encodings follow the Keccak family's registration
  path.
- **Record**: follows the Keccak record with the committed G-call sums in place
  of the checkpoint state; the counter's two halves and the final-block flag word
  ride the read ports, the flag folding the initialization's `v[14]` inversion
  into a boundary word; partitions per written width; the truncated flavour's
  record carries about 10,688 bits.
- **Reduction**: one circuit and one batch per family, skipped when absent; inputs
  from the read ports and midstates in RAM; little-endian words folded into the
  circuit's linear maps as a fixed bit permutation.
- **Transcript**: the GKR batches join in a fixed order among the present
  families, after the Keccak batch, before the outer sum-check.

### Alternatives Considered

- **Software with Zknh**: saves no cycles and about 40% of the committed bits.
- **Lookups on byte chunks**: about 200,000 committed bits per compression,
  against 10,240 advice plus 10,912 record bits.
- **Committing the working state instead of the sums**: the state is only word-
  deep but needs depth 10 or a re-encoding per round; the design recommends the
  depth-2 sums circuit under its cost model, the SHA-256 crate's own template.

## Documentation

The book's `More precompiles` chapter already holds the design; when this lands,
fold the record layout and transcript order into it at the book's level of
detail, note the new family kinds under `Configurations and proof profiles`, and
update `Formats and epochs` for the epoch bump. Delete this spec and its index row
once folded.

## Execution

The order of work: land the netlist crate (done in this branch), then the
family's admission and record layout, then the batch's reduction wired into the
prover's stage pipeline, then guests. The prover's round computation is the
shared crate's table-folding version with the RMFE kernel riding round zero; the
family's measurements are the report's BLAKE2s section.

## References

- The book's design: `docs/book/src/future/precompiles.md`.
- The Keccak family the ABI comes from: `docs/book/src/04-families.md` (port calls).
- The family template and its reduction: `crates/binary-jolt-sha256-gkr`, its
  `README.md`.
- The netlist and reduction crate: `crates/binary-jolt-blake2s-gkr`, its
  `README.md`.
- RFC 7693 for BLAKE2s.
