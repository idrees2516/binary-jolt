# Spec: The BLAKE3 chunk family on the BLAKE template

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-21                    |
| Status | current |
| PR          |                                |

## Summary

BLAKE3 reuses the BLAKE2s G mixing function with seven rounds instead of ten,
so the book's precompile design ("BLAKE on the same template") needed only a
netlist parameterized over round count, IV and the fold words. This spec
records that parameterization, now implemented: the shared `Family` —
rounds, IV, message permutation, fold words with their fold modes (BLAKE2s
XORs into the IV, BLAKE3 replaces four IV words), and the feedforward's shape
(BLAKE2s XORs the chaining value, BLAKE3 does not) — with BLAKE2s and
BLAKE3's chunk compression as the two instances. The BLAKE3 netlists (both
flavours: the record-minimal depth-2 and the carry-hint depth-1), the
single-chunk digest, and the reductions against the `blake3` reference crate
land with it.

## Intent

### Goal

One family-generic netlist builder serving every BLAKE flavour whose G is
BLAKE2s's: BLAKE2s today, BLAKE3's chunk compression now, BLAKE2b later
(wider words, a different template).

### Invariants

- BLAKE3's state: `v[0..8]` the chaining value, `v[8..16]` the IV with
  `v[12] = counter_lo`, `v[13] = counter_hi`, `v[14] = block_len`,
  `v[15] = flags` — replacing, not XORing (the reference's
  `compress_pre`).
- Seven rounds over BLAKE3's own seven-row `MSG_SCHEDULE` (distinct from
  BLAKE2s' SIGMA).
- Flags: `CHUNK_START = 1`, `CHUNK_END = 2`, `PARENT = 4`, `ROOT = 8`.
- The feedforward `h'_i = v_i ⊕ v_{i+8}` — the chaining value stays out.
- 56 G calls, 224 advice words (7,168 advice bits, the book's own BLAKE3
  row), 260-word boundary inside the 512-word table; the carry-hint variant
  372 words, still inside.
- The single-chunk digest (messages up to 1,024 bytes): the chunk's blocks
  with `t` the chunk counter, `CHUNK_START` on the first, `CHUNK_END | ROOT`
  and the valid byte count on the final block — matching the `blake3`
  reference crate, pinned by tests.
- Depth-2 AND count 10,416 (the book's "about 10,800" untrimmed), pinned.

### Non-Goals

- The tree above one chunk: parent nodes (`PARENT` flag) and extended output
  are future work the README records; the flags word already carries them.
- BLAKE2b (64-bit words) and keyed/derive-key modes.
- CUDA kernels.

## Evaluation

### Acceptance Criteria

- [x] The family refactor reproduces the BLAKE2s netlist's counts exactly.
- [x] The BLAKE3 digest matches the `blake3` reference crate on
      single-chunk messages of length 0 to 1,024.
- [x] The BLAKE3 netlist counts pinned (depth 2, 10,416 ANDs, 260/512 words;
      depth-1 variant 372/512).
- [x] Prover and verifier round trips through the family-generic reduction
      under the `binary-jolt-blake3-gkr-v1` domain.

### Testing Strategy

`binary-jolt-blake2s-gkr` tests, tags: counts and digest `(c)`, honest
acceptance `(c)`, round trips `(a)`. No existing proof bytes change — the
BLAKE2s netlist is rebuilt through the family but keeps its counts and domain.

### Performance

The throughput harness's BLAKE3 section measures the family end to end; the
book's BLAKE3 row (7,168 advice bits, depth 2, about 46 software-to-record)
carries the expectation.

## Design

### Architecture

`blake2s::Family` with `FoldMode` (`Xor`, `Replace`) and `FeedMode`
(`XorChainingValue`, `Plain`); `compress_family`, `netlist_family` and the
carry-hint twins as the family-generic core; `blake3.rs` holds the CHUNK
instance, flags, the chunk digest and the netlist entry points.

### Alternatives Considered

- **A separate crate per family**: the shared G, builder and reduction make
  one parameterized crate the smaller surface.
- **Round-count parameterization only**: the fold and feed modes are where
  BLAKE3 actually differs from BLAKE2s — the reference crate's source pinned
  them.

## References

- The family: `crates/binary-jolt-blake2s-gkr/src/blake2s.rs`.
- The BLAKE3 module: `crates/binary-jolt-blake2s-gkr/src/blake3.rs`.
- The book's BLAKE section: `docs/book/src/future/precompiles.md`.
- The reference: the `blake3` crate 1.8.9, `src/portable.rs` `compress_pre`.
