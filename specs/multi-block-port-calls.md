# Spec: Chained multi-block port calls

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-21                    |
| Status | proposed |
| PR          |                                |

## Summary

A single-block port call reads its chaining value from a read port and writes
the new one through a write port, so hashing a `K`-block message bounces
`h[0..7]` through RV64I RAM `2(K − 1)` times. This spec proposes the
multi-block ABI: one port call covering `K` consecutive compressions — only
the first block's chaining value read from RAM, only the last block's output
written back, the interior chaining values staying inside the precompile's
committed table under the same 512-word-per-row bound. The crate-level
machinery — the chain witness that lays the `K` rows with the link
`cv^{j+1} ⊕ out^j = 0`, and the chained reference — is implemented in
`binary-jolt-blake2s-gkr` (`src/chain.rs`, `witness::generate_honest_chain`);
the family admission and record layout follow the BLAKE2s spec's path.

## Intent

### Goal

One port call per multi-block message: `K` rows of the existing record in one
batch, linked linearly, with the port reduction checking the first read and
the last write against RAM and folding the interior links into its linear
checks.

### Invariants

- The record's row is unchanged: the 355-word BLAKE2s boundary (or the
  family's), 512-word table bound per row.
- The link `cv^{j+1}_i ⊕ out^j_i = 0` for `j = 0..K−2`, `i = 0..8` is a
  GF(2)-linear constraint the memory-port reduction absorbs; the GKR batch
  itself is untouched.
- Counters: the interior blocks advance by the block size from the chain's
  first counter, the final block carries its own byte count (a partial tail).
- Only `cv^0` is read and `out^{K−1}` written through ports: `2(K − 1)` port
  traversals of eight words each disappear per message.
- The witness generator's rows satisfy the link by construction; the tests
  pin it (`chained_witness_links_consecutive_rows`, `chained_rows_prove_and_verify`).

### Non-Goals

- The prover's family admission and record placement (the BLAKE2s spec's
  execution order carries them).
- SHA-256 multi-block chains (same shape, later; the BLAKE2s workload leads).
- Variable-length final blocks beyond BLAKE2s's own zero padding.

## Evaluation

### Acceptance Criteria

- [x] The chain witness links consecutive rows; the link is test-pinned.
- [x] The chained reference matches the `blake2` reference on multi-block
      messages (`chained_digest_matches_the_reference_implementation`).
- [x] One proof covers the chain's rows through the unchanged reduction.
- [ ] Guests hashing multi-block messages through one port call verify end to
      end against the `blake2` reference.

### Testing Strategy

`binary-jolt-blake2s-gkr` tests, tags: the link and digest `(c)`, the chain
rows' reduction `(a)`. The port-call integration tests join the prover and
verifier suites when the family lands.

### Performance

The throughput harness's chain section measures one proof per 16-block
chain; the port traffic saved is `2 × 15 × 8` words of RAM roundtrip per
chain.

## Design

### Architecture

`ChainInput` (the ABI's guest shape: initial chaining value, blocks, the
first and final counters, the final-block flag), `chained_compress` (the
reference), `message_chain` (RFC 7693's lazy buffering), and
`generate_honest_chain` (the rows). The link check rides the memory-port
reduction — a linear constraint over consecutive rows of the committed
table, the same mechanism that checks a row's words against the read ports.

### Alternatives Considered

- **One row per message**: a `K`-block row would commit `339K + 16` words,
  past the 512-word bound at `K = 2`; the per-compression row keeps the bound.
- **Chaining through RAM**: the status quo this spec removes.

## References

- The chain module: `crates/binary-jolt-blake2s-gkr/src/chain.rs`.
- The witness: `generate_honest_chain` in the same crate.
- The BLAKE2s family spec: `specs/blake2s-port-calls.md`.
