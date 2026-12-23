# Spec: The BLAKE2b/BLAKE2F family on the port-call ABI — the u64 arm

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-21                    |
| Status | current |
| PR          |                                |

## Summary

The BLAKE family's u64 arm — BLAKE2b (RFC 7693) and EIP-152's BLAKE2F —
joins the port-call ABI as the third instance of the BLAKE template and the
first over u64 words. `binary-jolt-blake2s-gkr`'s `wide` module now carries
it: the `WideFamily` parameterization (twelve rounds, the SHA-512 IV, the
same ten-row sigma taken round-robin, the counter's halves and final-block
flag XOR-folded into `v[12..15]`), the record and depth-1 carry-hint
netlists, the one-cycle vectorized memory port with its chained multi-block
ABI over 128-byte blocks, the GPU plane layout, and the EIP-152 precompile's
own 213-byte ABI decoded and verified against the EIP's test vectors.

## Intent

### Goal

BLAKE2b and BLAKE2F provable at native speed on the same machinery the u32
families ride: the port call performs one compression in one cycle, the
record commits the four sums of every G call and the shared GKR reduction
checks them, and EIP-152's precompile guests (Zcash's Equihash
verification, Filecoin, Handshake interop) verify end to end.

### Invariants

- One cycle per compression call; the record reads the chaining value,
  block, counter and final-block flag through read ports and writes the new
  chaining value through a write port.
- EIP-152's `F` is BLAKE2b's compression exactly: the precompile's `f` byte
  is the final-block flag `f0` XOR-folded into `v[14]`, the last-node flag
  `f1` is not an EIP-152 input and stays zero, and the feedforward is
  `h'_i = cv_i ⊕ v_i ⊕ v_{i+8}` for both.
- The record commits exactly the sums the netlist checks: the four sums of
  every G call (96 calls, 384 u64 words, 24,576 advice bits).
- The paired-word boundary: a u64 word rides two consecutive 32-bit table
  words — low half at `2w`, high at `2w+1` — so the shared reduction's
  boundary table, witness rows and opening coordinates serve the wide
  family unchanged and the relabeling is cost-exact: the record's 419 u64
  words are 838 table words padding to the 1,024-word table — 32,768
  boundary bits, fifteen word coordinates.
- The netlists' counts are fixed: the record at depth 2 with 36,288 ANDs
  (378 per G call: 126 per three-addend sum, 63 per two-addend sum), the
  carry-hint variant at depth 1 with the same 36,288 ANDs and 611-u64-word
  rows (1,222 table words padding to 2,048), pinned by the crate's tests.
- The 24-round BLAKE2F variant is the same parameterization at twenty-four
  rounds: its own fixed netlist (192 G calls, 72,576 ANDs, an 803-u64-word
  boundary padding to 2,048 table words), buildable through
  `WideFamily::blake2f(24)`.
- The EIP-152 ABI's decode: 213 bytes exactly — four of rounds big-endian,
  sixty-four of state and one hundred twenty-eight of message
  little-endian, sixteen of counters, one flag byte of 0 or 1 — with the
  length and flag errors the EIP's own vectors record.
- The chained multi-block ABI covers a whole BLAKE2b message with one call
  — `[cv ×8 | blocks ×16K | first_t ×2 | last_t ×2 | f | out ×8]` in u64
  words, 128-byte blocks — only the first chaining value read from RAM and
  only the last output written back.
- The software baseline the port replaces: 1,187 cycles per BLAKE2b
  compression (27 loads, 8 stores, 96 G calls of twelve ALU ops), a floor
  the port removes at 1,187×; a sixteen-block chain call replaces 19,104
  cycles at the same one cycle.
- The lemma that an assignment passing every check equals the honest
  compression, and the composition lemma from record and ports to the
  compression on guest memory — the u32 arm's Lean development mirrored
  over u64 widths, the obligations `owed-proofs.txt` records.

### Non-Goals

- Tree hashing above BLAKE2b's sequential mode (BLAKE2X, keyed and
  personalized modes are guest-side parameterizations of the same
  compression).
- Zero-knowledge; proofs remain transparent.
- CUDA kernels for the wide family (the plane layout is the device
  contract; the kernels are the Keccak GKR's path).

## Evaluation

### Acceptance Criteria

- [x] The netlist crate's tests pass pinned to the counts above, accepting
      honest compressions and rejecting tampered advice (record and
      carry-hint variants).
- [x] The BLAKE2b-512 digest matches the `blake2` reference implementation
      across empty, short, block-boundary and multi-block messages.
- [x] The EIP-152 vectors 4 (zero rounds), 5 (twelve rounds, f=1), 6
      (twelve rounds, f=0) and 7 (one round) verify exactly, and the
      malformed inputs 0, 1 and 3 return the decode errors.
- [x] The record and carry-hint reductions round trip prover to verifier,
      with tampered proofs rejected, on the paired boundary tables.
- [x] The 24-round BLAKE2F family builds and proves end to end.
- [x] The port call matches the family reference and the chained port call
      the chained reference; the span layout follows the family's fold
      count; the software baseline is the number the port removes.
- [x] The GPU plane layout's invariants hold and the u64 rows round trip
      through the boundary plane; packing the laid-out rows reproduces the
      boundary the reduction commits.
- [ ] Guests calling BLAKE2F through the family verify end to end in the
      prover and verifier suites (the family admission and record layout,
      the port-reduction integration — the u32 arm's own next steps).

### Testing Strategy

The netlist and reduction tests live in `binary-jolt-blake2s-gkr` (keep tags
`(a)`, `(c)`, `(e)` per the test policy): counts pinned against the design,
honest compression accepted against the EIP-152 vectors and the `blake2`
crate under RFC 7693, tampered advice and tampered proofs rejected. The
throughput example carries the u64 arm's sweeps — record and carry-hint —
and the four numbers per change. Integration into the prover's stage
pipeline follows the BLAKE2s family spec's execution order; wire
compatibility: `FORMAT_EPOCH` increments when the family joins a proof
profile.

### Performance

The measured numbers on the smoke host (this branch's throughput harness,
`build-fast`, one thread): the record netlist's prove medians over the
2^2/2^3/2^4/2^6 sweep — 0.227/0.316/0.498/1.589 s — and the carry-hint
variant's — 0.214/0.312/0.503/1.635 s, with 133–161-element proofs against
the record's 199–243 and verify medians 0.125–0.128 s against the record's
0.141–0.144 s. The full sweep lands in the optimization-patterns report's
Pattern-3 section and the BitZ-versus-carry-hint comparison's carry-hint
side (`docs/reports/bitz-vs-carry-hints.md`).

## Design

### Architecture

- **Netlist**: `binary-jolt-blake2s-gkr`'s `wide` module builds the fixed
  circuit through its own wide-word builder — the u64 twin of the shared
  crate's `builder`, with the carry relations' per-bit ANDs over 64-bit
  words: 63 per two-addend sum after the trim, 126 per three-addend sum
  (a u64 carry-save adder plus a two-addend check). The boundary relabels
  to paired 32-bit table words, so the shared family-generic
  `prove_netlist` and `verify_netlist` entry points serve it under its own
  domain labels `binary-jolt-blake2b-gkr-v1` and
  `binary-jolt-blake2b-gkr-hints-v1`.
- **Family**: EIP-152's rounds input is the reference's parameter; the
  fixed netlists are the twelve-round standard instance and the
  twenty-four-round variant.
- **Record**: follows the BLAKE2s record with the G-call sums in u64 words;
  the counter's halves and the final-block flag ride the read ports; the
  EIP-152 caller supplies `h`, `t` and `f` per call through the
  precompile's 213-byte window.
- **Witness**: the honest rows in u64 (`WideWitness::rows`, the device
  layout's input) paired into the 32-bit table-word boundary the
  reduction commits — the same witness in two views, pinned exact by the
  layout's round-trip tests.
- **Layout**: `wide_layout`'s planes over the u64 rows — boundary, cv,
  block, folds, advice, out — every plane contiguous and
  power-of-two-strided, the whole witness one memcpy of u64 words; the
  boundary plane pads in u64 words (512 the record's 419, 1,024 the
  hinted 611).
- **Transcript**: the wide family's GKR batches join in a fixed order among
  the present families, after the BLAKE2s and BLAKE3 batches.

### Alternatives Considered

- **A word-width-parameterized table**: relabeling the u64 words as paired
  32-bit table words is cost-exact — the same boundary bits, the same
  fifteen word coordinates, the same sumcheck rounds — and leaves the
  shared reduction, its packing kernel and its measurements untouched;
  parameterizing the table's word width instead would churn six crates'
  shared core for identical costs.
- **A separate BLAKE2F circuit**: EIP-152's `F` is BLAKE2b's compression
  exactly (the `f` byte is `f0`; `f1` stays zero), so one family serves
  both; only the ABI differs, and the EIP's 213-byte decode carries it.

## Documentation

The book's `More precompiles` chapter already holds the BLAKE2b row; when
the family joins a proof profile, fold the record layout and transcript
order into it, note the family kinds under `Configurations and proof
profiles`, and update `Formats and epochs` for the epoch bump. This spec
stays until then, recording the landed netlist contract.

## Execution

The netlist crate, the port call, the GPU layout and the measurements are
landed (this branch); the family's admission and record layout, then the
batch's reduction wired into the prover's stage pipeline, then guests —
the u32 arm's own execution order, mirrored.

## References

- The book's design: `docs/book/src/future/precompiles.md`.
- The u32 arm this mirrors: `specs/blake2s-port-calls.md`,
  `specs/blake3-chunk-family.md`, `specs/multi-block-port-calls.md`.
- The netlist and reduction crate: `crates/binary-jolt-blake2s-gkr`, its
  `README.md`, the `wide` and `wide_layout` modules.
- The Pattern-3 comparison this arm feeds:
  `docs/reports/bitz-vs-carry-hints.md`.
- RFC 7693 for BLAKE2b; EIP-152 for the BLAKE2F precompile.
