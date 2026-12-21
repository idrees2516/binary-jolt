# Spec: BLAKE family on the Keccak port-call ABI

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-21                    |
| Status | proposed |
| PR          |                                |

## Summary

The BLAKE family — BLAKE2s, BLAKE3 and BLAKE2b/BLAKE2F, the EIP-152 precompile at
`0x09` — joins the Keccak family's port-call ABI as precompiles, each proved by one
shared, parameterized carry-hint netlist over the committed advice words. The
`binary-jolt-blake-family-gkr` crate now models the circuits; this spec covers the
integration: the family kinds and instruction encodings, the record layout with the
committed G sums in place of Keccak's checkpoint state, the round-row chaining of
EIP-152's variable round count, the transcript order over the present batches, and
the GKR reduction. It changes proof and key bytes, so it starts as a spec rather
than code.

## Intent

### Goal

Add the BLAKE family as precompile families on the existing port-call ABI, every
member proved by the one shared layered GKR circuit the `binary-jolt-blake-family-gkr`
crate builds from its `FamilyParams` record: BLAKE2s (32-bit, ten rounds) for the
guest and the recursion hash, BLAKE3 (32-bit, seven rounds) for the guest and the
recursion hash, and BLAKE2F (64-bit, the EIP-152 compression at `0x09`) for
Ethereum L1 compatibility, joining the verifier where Keccak does: ADVICE code
blocks, coverage, the memory-port reduction and one GKR batch per family.

### Invariants

- One cycle per compression call for BLAKE2s and BLAKE3; one row per round for
  BLAKE2F, so EIP-152's variable round count costs rows linear in the count
  instead of one worst-case circuit.
- The record commits exactly the four sums of every G call the netlist checks
  — 320 words for BLAKE2s, 224 for BLAKE3, 32 per BLAKE2F round row — in place
  of Keccak's checkpoint state; the state's other words stay linear, folded into
  the lincheck.
- Every sum is checked, never computed: the depth-1 carry-hint zerocheck, the
  XORs and rotations affine and folded into the lincheck, depth two for every
  member.
- The netlist's counts are fixed: 14,880 ANDs for BLAKE2s, 10,416 for BLAKE3,
  3,024 per BLAKE2F round row, pinned by `binary-jolt-blake-family-gkr`'s tests
  against the `blake2`/`blake3` references and EIP-152's own vectors.
- The compression boundaries stay under the port table's 512-word bound: 356
  words for BLAKE2s, 260 for BLAKE3, 80 for a BLAKE2F round row.
- BLAKE3's finalization: the root output's first eight words are the committed
  chaining value; the second eight `v[i+8] ⊕ cv[i]` are linear and stay in the
  lincheck.
- The lemma that an assignment passing every check equals the honest
  compression, in the form of the Keccak development's, built from the SHA-256
  development's carry theorems.
- The transcript order over every combination of present batches, with each
  batch skipped when a proof has no calls to that member.
- A soundness bound for each batch in the form of the Keccak batch's.
- Wire compatibility: `FORMAT_EPOCH` increments; fixtures regenerate.

### Non-Goals

- RIPEMD-160, ModExp and KZG circuits (later, on the same template).
- Zero-knowledge; proofs remain transparent.
- CUDA kernels for the new families.

## Evaluation

### Acceptance Criteria

- [ ] Guests calling BLAKE2s, BLAKE3 and BLAKE2F through the family verify end
      to end against the `blake2`/`blake3` references and EIP-152's vectors, one
      cycle per compression or round row.
- [ ] The netlist crate's tests pass pinned to the counts above, accepting
      honest compressions and rejecting tampered advice.
- [ ] The prover and verifier round trip on the full reduction for every member,
      and tampered proofs are rejected.
- [ ] The Lean composition lemma chains the G-call theorem through the schedule
      and the feedforward, reusing the SHA-256 carry theorems.

### Benchmarks

The crate's `throughput` example measures the reduction end to end per member:
witness generation, prove, verify and the proof's field element count over a batch
sweep, with the JSON output for the reports.

## Deliverables

- The `binary-jolt-blake-family-gkr` crate: the shared `FamilyParams` record,
  the honest references (`blake2s`, `blake3`, `blake2b` with the EIP-152 wire
  form), the witness, the parameterized netlist builder and the transcript domain
  labels.
- The port-call ABI integration: family kinds, instruction encodings, the record
  with the committed sums, the round-row chaining of BLAKE2F's variable rounds.
- The Lean development: `BinaryJoltQed/Piop/Blake/`, the family record, the
  G-call theorem reusing the SHA-256 carry theorems, and the composition lemma.
