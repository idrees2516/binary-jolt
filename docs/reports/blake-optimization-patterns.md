# The optimization patterns: BLAKE ports, deep packing, GPU layout, zero-copy recursion

This report records the first landing of the extreme-optimization patterns the
original Binary Jolt repo stacks across its layers, applied to this tree's
BLAKE precompiles, their prover kernel and the recursion guest. Five of the
six patterns land with measured numbers; the sixth — the BitZ-versus-carry-hint
benchmark — landed its carry-hint half with the BLAKE2b u64 netlist this
branch adds and its BitZ half is scoped precisely as the next step, because
its honest execution (measure, don't guess) rides the family's integration
into the prover's BitZ. The comparison's own record is
`docs/reports/bitz-vs-carry-hints.md`.

## Pattern 1: one-cycle vectorized memory ports

The BLAKE family's port-call ABI is now guest-visible machinery
(`binary-jolt-blake2s-gkr`'s `portcall` module): the whole compression packed
into one contiguous RAM span — `[cv ×8 | block ×16 | folds ×F | out ×8]`,
family-generic through `Family` — and one port call reads the input words
through the vectorized memory ports, performs the compression and writes the
eight output words back, in `PORT_CYCLES = 1` cycle. The chained multi-block
ABI rides the same span: only the first chaining value read from RAM, only the
last output written, one cycle for the whole call.

The module carries the software baseline the port replaces — a single-issue
RV64I model of the guest loop (double-word loads and stores, twelve ALU ops
per G call) — so the removed cycle bloat is a number:

| Call | Port cycles | Software baseline | Ratio |
| --- | ---: | ---: | ---: |
| one BLAKE2s compression | 1 | 978 | 978× |
| one BLAKE3 chunk compression | 1 | 684 | 684× |
| one 16-block chain call | 1 | 15,888 | 15,888× |

The port call matches the family reference for BLAKE2s and BLAKE3's chunk
family, pinned by tests; the chained port call matches the chained reference
over a four-block message.

## Pattern 2: small-field packing past round zero

The zeroth round of every layer's sumcheck and of the boundary sumcheck — the
round over the full cube, the heaviest — is now multiplication-free in both
copies of the shared reduction (`binary-jolt-sha256-gkr` and
`binary-jolt-precompile-gkr`): the four bit products the cubic message needs
(`a0·b0`, `a0·db`, `da·b0`, `da·db`) arrive precomputed through the
RMFE-packed kernel, every weighted term adds the weight exactly when its bit
is set, and the bit tables fold through the four constants `{0, 1, r, 1+r}`
instead of the general fold's per-entry multiplication. Only the weight
table keeps its general fold.

Measured with the exact multiplication counters (deterministic across hosts,
on top of the earlier round-zero product kernel's own 37–40%):

| Batch | prove multiplications, before | after | Δ |
| ---: | ---: | ---: | ---: |
| 2^2 | 3,355,644 | 2,463,996 | −26.6% |
| 2^3 | 6,332,104 | 4,549,464 | −28.2% |
| 2^4 | 12,285,024 | 8,720,400 | −29.0% |

All sixty tests across the six precompile crates pass, tamper tests included;
the protocol, the proofs and the verifier are untouched. What remains of this
pattern is the deeper packing — the instance dimension riding packed elements
through the normalized-equality rounds, the Keccak GKR's own Four-Russians
machinery (`crates/binary-jolt-keccak-gkr/src/prover/products.rs`) — the next
step the throughput report records.

## Pattern 4: the GPU-friendly witness layout

The BLAKE family's honest witness laid out for the device
(`binary-jolt-blake2s-gkr`'s `layout` module): one flat backing buffer of
words with a fixed table of plane descriptors — boundary, cv, block, folds,
advice, out — every plane a contiguous, power-of-two-strided slice, the column
planes the record's own partitions lifted out of the interleaved rows
(structure-of-arrays). No interior pointers, no ragged lengths: the whole
witness is one memcpy to the device, the planes slice by descriptor — the same
arena pattern `binary-jolt-cuda`'s `DeviceTable`/`Region` machinery uses for
the Keccak GKR, so leaf continuation chunks and Merkle commitments ride the
planes in parallel on the GPU while the control flow stays on the CPU. Tests
pin the invariants (powers of two, disjoint contiguous planes, the backing
buffer exactly covered) and the exactness (rows round-trip through the
boundary plane) for both families.

## Pattern 5: the zero-copy recursion guest

The recursion guest's runtime is already bare-metal — no_std entry, a bump
arena, allocation counters, the input aperture handed to the program as
`&'static [u8]`. The child proofs ride that tape, and the one deserialization
copy that remained — the nonce stream's `to_vec` — is gone: `Proof<'a>`
carries its nonces as `Cow<'a, [u8]>`, `Cow::Borrowed` on the guest's parse,
`Cow::Owned` on the prover's emission, `Input<'a>` threading the tape's
lifetime. The test pins the contract at the wrapper level: a proof whose
nonce stream is borrowed from the very bytes it travels on verifies
identically to the owned one, at `k = 9` and `k = 14`
(`borrowed_nonce_streams_verify_like_owned_ones`). The full affected stack
passes: binary-jolt-keccak 11, binary-jolt-verifier 788, the prover and
recursion crates compile all-targets, the guest builds.

## Pattern 6: the four numbers per change

The BLAKE throughput example's closing section prints and writes to JSON the
four numbers every change now tracks:

1. **Guest cycles per call** — the port model's own invariant against the
   software baseline (978× per compression, 15,888× per sixteen-block chain).
2. **Prover time per compression** — the sweep's own medians.
3. **Peak prover RAM** — the process's `VmHWM` across the sweeps (100 MiB on
   the smoke host, well inside a GPU's VRAM).
4. **Proof size and verifier time** — the sweep's tables (180 – 191 field
   elements at the smoke batch sizes, verify flat at 0.026 s).

The `real_programs` bench of `binary-jolt-bench-prod` continues to carry the
whole-program versions of the same numbers (time, peak RSS, proof bytes,
verify time) on every profile; this section adds the precompile-local,
per-call versions, so a BLAKE-family change compares before and after on the
same four numbers in one run.

## Pattern 3, the next step: BitZ against the carry-hint, measured

The remaining benchmark the roadmap owes: for BLAKE2b's u64 additions and
ModExp's modular arithmetic, measure multi-level BitZ integer checks against
the depth-1 carry-hint zerocheck — witness bits × sumcheck cost, no guessing.

**The BLAKE2b u64 netlist this branch adds lands the carry-hint side**:
`binary-jolt-blake2s-gkr`'s `wide` module carries the family — BLAKE2b and
EIP-152's BLAKE2F are the same compression, the EIP's `f` byte the
final-block flag and the last-node flag not an input — with the record
netlist at depth 2 (36,288 ANDs, 378 per G call over u64 words), the
depth-1 carry-hint netlist (the same AND count, 611-u64-word rows), the
one-cycle port (1,187× the software baseline per compression), the chained
multi-block ABI over 128-byte blocks, the GPU plane layout, and the
EIP-152 vectors pinned (`specs/blake2b-port-calls.md`, the geometry and
the measurements in `docs/reports/bitz-vs-carry-hints.md`). The plan's
own steps, updated:

1. **The u64 family parameterization — landed.** The `WideFamily` beside
   `Family`, its boundary layout (419 u64 words per compression, the
   paired-word relabeling to the 32-bit table words that makes the shared
   reduction serve the wide family cost-exactly), its G sums at u64 and
   its netlists proved end to end, the EIP-152 ABI decoded against the
   EIP's vectors and the 24-round variant built through the same
   parameterization.
2. **The depth-1 carry-hint variant for the u64 adds — landed and
   measured** through the same throughput harness: the depth-1 netlist
   proves as fast as the record's depth-2 across the sweep (0.214 against
   0.227 s at 2^2, 0.312 against 0.316 s at 2^3, 1.635 against 1.589 s at
   2^6) with a third smaller proofs (133–161 against 199–243 field
   elements) and the verifier consistently faster (0.125–0.128 against
   0.141–0.144 s), at the price of 45.9% more committed bits per
   compression — 67.9 bits per u64 add all-in. The full tables ride the
   example's JSON and the comparison report.
3. **The BitZ side through the repo's own machinery — `binary-jolt-integer`
   and the verifier's bitz module, the `real_programs_bitz` target of the
   prover's bench — on the same add shape: the geometry is now written
   precisely** (the equation `A + B = O + 2^64 W`, one 64-bit advice word
   per add, the two F_q sum-checks, the multi-level machinery and the
   bridge, `docs/reports/bitz-vs-carry-hints.md`), and its live
   measurement rides the wide family's integration into the prover — a
   wide-add record class and a guest — the same integration the BLAKE2s
   family itself owes its spec, so the comparison is a run, not a build.
4. **The comparison sheet**: witness bits × measured sumcheck cost, both
   sides, at the same batch geometry, landing in the comparison report
   once item 3's wiring lands.

The decision the sheet decides: whether BLAKE2b's u64 adds and ModExp's
modular steps prove cheaper as carry-hinted depth-1 zerochecks (the depth-1
route BLAKE2s takes, now measured for the u64 arm) or as multi-level BitZ
integer checks (the route the original repo's 256-bit modular math takes).
Both are implemented in this tree for u64 shapes; the carry-hint side for
the wide family this branch, the BitZ side for its own classes; the u64
comparison is the measurement that picks, and its protocol is written.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-sha256-gkr
cargo nextest run --locked -p binary-jolt-blake2s-gkr
cargo run --profile build-fast -p binary-jolt-blake2s-gkr \
  --example throughput -- --json=blake-throughput.json
cargo run --profile build-fast -p binary-jolt-sha256-gkr --features test-utils,mul-count \
  --example throughput -- --quick --json=throughput-counts.json
cargo nextest run --locked -p binary-jolt-keccak --features prover
cargo nextest run --locked -p binary-jolt-verifier
```
