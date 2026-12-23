# Spec: SHA-256 family on the Keccak port-call ABI

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-20                    |
| Status | proposed |
| PR          |                                |

## Summary

The SHA-256 family joins the Keccak family's port-call ABI as a precompile, so a
guest hashes with one cycle per compression instead of about 3,166. The design is the
book's `More precompiles` chapter; this spec covers the integration the chapter
leaves open: the family kinds and instruction encodings, the record layout with the
committed sums in place of Keccak's checkpoint state, the transcript order over the
present batches, and the GKR reduction that the new
`binary-jolt-sha256-gkr` crate now models. It changes proof and key bytes, so it
starts as a spec rather than code.

## Intent

### Goal

Add SHA-256 (full and truncated flavours) as precompile families on the existing
port-call ABI, each proved by its own layered GKR circuit over the committed advice
words, joining the verifier where Keccak does: ADVICE code blocks, coverage, the
memory-port reduction and one GKR batch per family.

### Invariants

- One cycle per compression call; the record reads the chaining value and block
  through read ports and writes the new chaining value through a write port.
- The record commits exactly the sums the netlist checks: `a_1..a_64`,
  `e_1..e_64`, `W_16..W_63` (176 words, 5,632 advice bits), in place of Keccak's
  checkpoint state.
- The netlist's counts are fixed: depth 5 and 24,552 ANDs after the trim, pinned by
  `binary-jolt-sha256-gkr`'s tests (`crates/binary-jolt-sha256-gkr`).
- The lemma that an assignment passing every check equals the honest compression,
  and the composition lemma from record and ports to the compression on guest
  memory.
- The transcript order over every combination of present batches, with the batch
  skipped when a proof has no calls to the family.
- A soundness bound for each batch in the form of the Keccak batch's.
- Wire compatibility: `FORMAT_EPOCH` increments; fixtures regenerate.

### Non-Goals

- SHA-512, BLAKE2b and BLAKE3 circuits (later, on the same template; BLAKE2s
  moved to its own spec, `specs/blake2s-port-calls.md`, on the shared template).
- Zero-knowledge; proofs remain transparent.
- CUDA kernels for the new families.

## Evaluation

### Acceptance Criteria

- [ ] Guests calling SHA-256 through the family verify end to end against the
      `sha2` reference, one cycle per compression.
- [ ] The netlist crate's tests pass pinned to the counts above, accepting honest
      compressions and rejecting tampered advice.
- [ ] The GKR batch reduces to claims the port reduction checks against RAM and the
      committed advice.
- [ ] Tamper tests: every mutated proof byte is rejected with the batch's error.
- [ ] The wire fixtures and the Lean fixture values regenerate under the new epoch.

### Testing Strategy

The netlist and reduction tests live in `binary-jolt-sha256-gkr` (keep tags `(a)`,
`(c)`, `(e)` per the test policy): counts pinned against the design, honest
compression accepted against `sha2`, tampered advice and tampered proofs rejected.
Integration tests join the prover and verifier suites (`verifier`, `wire`,
`tamper`), and the CPU and port-call fixture checks gain a SHA-256 workload. The
change alters proof and key bytes, so the wire fixtures must be regenerated; CPU
coverage first, CUDA kernels out of scope.

### Performance

Paired runs of `binary-jolt-bench-prod` on a hash-chain workload before and after:
no regression outside the new family's own cost. The family's targets: one record
of about 6,224 bits per compression, GKR work of 24,552 ANDs per call, and the
packing-bound round computation keeping the batch linear in calls. The book's
`Benchmarks` chapter records the hosts and method.

## Design

### Architecture

- **Netlist**: `binary-jolt-sha256-gkr` defines the layered netlist of AND gates
  between GF(2)-affine maps and the fixed SHA-256 compression circuit; the general
  layered GKR there is the dependency the book names, and the SHA-256 family is its
  first consumer. The reduction is family-generic — the table width follows the
  netlist's `boundary_words` through `Netlist::boundary_pad`, so the same core
  serves the BLAKE2s family's 512-word table (`specs/blake2s-port-calls.md`), the
  generalization past this family's 256-word table the crate's README owed.
- **Family**: two add-on bits and new family kinds for the SHA-2 gate; ADVICE code
  blocks and instruction encodings follow the Keccak family's registration path.
- **Record**: follows the Keccak record with the committed sums in place of the
  checkpoint state; partitions per written width; the truncated flavour's record
  carries about 6,096 bits.
- **Reduction**: one circuit and one batch per family, skipped when absent; inputs
  from the read ports and midstates in RAM; big-endian words folded into the
  circuit's linear maps as a fixed bit permutation.
- **Transcript**: the GKR batches join in a fixed order among the present
  families, after the Keccak batch, before the outer sum-check.

### Alternatives Considered

- **Software with Zknh**: saves only about 40% of the committed bits and no cycles.
- **Lookups on byte chunks**: about 200,000 committed bits per compression, against
  5,632 advice plus 6,224 record bits.
- **BitZ integer constraints**: a 27% larger witness plus a prime-field proof.
- **Deriving `e` or the schedule in-circuit**: commits 30–40% fewer bits but needs
  depth 8 or 11 and carries more values between layers; the design recommends the
  trimmed depth-5 circuit under its cost model.

## Documentation

The book's `More precompiles` chapter already holds the design; when this lands,
fold the record layout and transcript order into it at the book's level of detail,
note the new family kinds under `Configurations and proof profiles`, and update
`Formats and epochs` for the epoch bump. Delete this spec and its index row once
folded.

## Execution

The order of work: land the netlist crate (done in this branch), then the family's
admission and record layout, then the batch's reduction wired into the prover's
stage pipeline, then guests. The prover's round computation keeps the clear
table-folding version until the packed round computation lands; `binary-jolt-sha256-gkr`'s
RMFE kernel and multiplication counts are the model and the measurement for that
step.

## References

- The book's design: `docs/book/src/future/precompiles.md`.
- The Keccak family the ABI comes from: `docs/book/src/04-families.md` (port calls).
- The netlist and reduction crate: `crates/binary-jolt-sha256-gkr`, its `README.md`.
- FIPS 180-4 for SHA-256.
