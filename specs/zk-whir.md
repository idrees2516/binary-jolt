# Spec: Hiding commitments and joint openings with ZkWhir

| Field | Value |
|---|---|
| Author(s) | An engineering reviewer (draft for review) |
| Created | 2026-12-22 |
| Status | proposed |
| PR | [#12](https://github.com/a16z/binary-jolt/pull/12) |

## Summary

A clear WHIR proof reveals samples of the witness, entire queried rows and the
last folded message. Hiding just the stage sends would leave these disclosures
intact. In zero-knowledge (ZK) mode, `ZkWhir` encodes the trace, pads and
opening randomness in one codeword. It authenticates all private reads in
one linear equation, keeps the affine combiner on every private level and
masks the final message. A separate planner catalogue determines which shapes
meet the security and resource bounds. This proposal (S3) enables no rows.

## Intent

### Goal

Implement a hiding commitment and one checked opening for each Binary Jolt
proof instance.

An **instance** is a single execution in version 1. A later chunk or cut
certificate also counts as an instance. A **source** is a committed table.
A **level** encodes several polynomials, called lanes, in one Merkle tree.
An opening folds lanes together until one vector remains. A **join** puts
the folded vectors of several sources into one new private level. The
**schedule** fixes the dimensions, draws, checks and costs for this process.

Use the binary field `F = GF(2^128)`, of size `q_F`. Reserve `q` for the
BitZ prime. The owner requires adaptive non-interactive zero knowledge with
hiding error at most `2^-128` in the [book's model](../docs/book/src/07-soundness.md),
and the existing 128-bit soundness target.
[S1, Combined hiding statement](zk-overview.md#combined-hiding-statement)
defines the game and budgets. Neither property follows from a successful
round trip.

### Invariants

| Invariant | Enforcement and evidence |
|---|---|
| Both parties compute the same layout before any private draw. No live count or secret selects a row. | The checked plan rejects arithmetic overflow, a missing certificate or mismatched geometry. Compare symbolic counts with recorded events and both sides' offset maps. |
| A private root binds the message and fresh randomness before its sample draws. Every opening authenticates all its sources together. | The session type retains the root, parameters, points, matrix and answers. The finalizer consumes the checked source list and obligations. Test omissions and substitutions under fixed draws. |
| Each private level folds at least three variables, samples fewer positions than it has leaves and uses no leaf salt. | The schedule checker rejects an exhaustive or underseeded level, including a join or a one-level proof. Test the first supported size and its predecessor. |
| The prover never reveals an unpadded summand, an unmasked final vector or the private length of advice. | Typed equations, the packing check and the final affine check replace clear endpoints. Compare each observable with the simulator interface under P2, P3 and P9 below. |
| A private commitment opens once. Only a certified S6 boundary copy may open twice. | Consume a role-specific opening permit. Test replay within a package and reject any additional permit. Freshness across independently produced proofs is a prover obligation. |
| The clear adapter reproduces today's bytes, including the zero-extra commitment and opening. | Run the proof goldens, registration and session vectors and generated-table comparisons, the clear compatibility goldens under [Testing Strategy](#testing-strategy) and S7. Never fall back to clear decoding. |

### Non-Goals

[S2](zk-pads-and-residual.md) defines binary sends and the residual check.
[S4](zk-hidden-shape.md) defines hidden execution shape.
[S5](zk-bitz.md) defines integer arithmetic and its planner.
[S6](zk-continuations.md) defines hand-offs and recursion.
[S7](zk-formats.md) alone assigns identifiers, tags, transcript encodings,
and byte layouts inside epoch 1. S3 specifies the opening event order,
content, dependencies and size inputs. It does not hide the registered
program, change clear admission or certify CUDA, continuations or recursion
in version 1.

## Evaluation

### Acceptance Criteria

- [ ] **(a, d) Downstream driver.** Keep
  `crates/binary-jolt-prover/tests/downstream/main.rs::downstream_rv64i` passing.
  It already proves a public and a committed counting loop through a downstream
  driver whose scheme delegates to clear WHIR. Run the same loop through the
  `ZkWhir` driver and build that verifier alone for host and guest.
  Check the dependency graph on normal, build and dev edges. Compare the
  zero-extra adapter with the clear prover byte for byte, from key generation
  through the last squeeze.
- [ ] **(c, e) Planning.** Regenerate both catalogues independently. Require an
  empty diff for clear manifests of schedules, Rust selections, unkeyed
  tables and Lean outputs. Rebuild every ZK row and its witnesses with the
  production planner. Reproduce the recertification experiment's ordinary and 8,192-pad
  controls (Reproduction targets below) at fixed geometry. Require the component comparison below. Reject
  hand-entered parameters and incomplete resource or error ledgers.
  Change only the recorded discrepancy degree in a valid fixture, then
  remove its reviewed rule in another. Require rejection in both cases.
- [ ] **(c, e) Layout.** Enumerate the supported geometry grid, including
  small inputs, capacity transitions, multiple sheets, the largest admitted
  reservations and each exception. Compare an independent bit-by-bit map
  with both implementations. Check every first and last bit, unaligned pad
  crossing, zero tail and one-past-end access. Exercise overflow, ties,
  no fit and a query count that changes the rounded seed count.
  Check the version 1 cutoff at `log_T` 11, 12, 15 and 16. Reject
  an unpadded small trace and any change to its logical execution length.
  Check both padding fixture IDs, weights, draw counts and the next
  squeeze. Reject application access to the unused high bit and mutations
  of either padding span.
- [ ] **(c, d, e) Static.** Compare independently encoded cells, leaf
  order and dense weights for unequal faces in both directions, an
  empty image and a present image without a request. Replay one key at
  two horizons using fixture rows with different query modes. Require
  identical key bytes, static identifier, geometry, entrance and root. Check the
  query count against each row. Reject a changed entrance width, padding
  or lane order, a wrong mode or count, or an omitted required face.
- [ ] **(c) Algebra.** Compare the shifted transform with direct evaluation,
  the projection with polynomial multiplication, and all folded weights,
  overflow corrections, reconstructed leaves and closing targets with
  dense reference arithmetic in `F`. Include non-power-of-two lengths,
  repeated positions, one level, multiple levels and a join. Compare direct
  bit reads with packed equations on both halves and on unaligned spans.
- [ ] **(a, c, d) Complete instances.** Freeze independent seeded proof,
  key, commitment, absorbed-byte and challenge vectors for both suites and
  every enabled route. Include S2's derived reads, S4's halt and advice,
  S5's worked MUL and quotient-only cases. Verify streamed and owned forms.
  Compare equal public shapes with different witnesses. Require identical
  schedules and bounds, and equal lengths at fixed draws and query sets.
  Vary the seed and check fresh roots and pads. Replay a seed exactly.
  For one level, two levels and a join with static and multiple private
  inputs, compare each event, frame length, overflow order, grind,
  squeeze and next challenge against an independent tape. Include
  repeated positions and matrix retries. Script S5 rejections at prime
  coordinates three and four and compare the ledger and next squeeze.
  Check every seed tuple and its output, including exactly `D` base
  mask draws at the creating event and none for the transmitted vector.
- [ ] **(e) Rejection.** With scripted draws, corrupt each target, pad
  mapping, packing message, sample, mask claim, round field, overflow,
  final coefficient, leaf tag, position, sibling and nonce in turn. Reject
  missing, duplicate, late or wrong-mode uses, forbidden challenges after
  retry exhaustion, wrong widths, crossed keys and trailing bytes. Check
  the failing relation directly when a changed transcript would fail earlier.
- [ ] **(c, d, e) Later profiles.** Before enabling S6, replay S7's spacing
  vector, both boundary variants and coincident and disjoint query sets.
  Check independent chunk and certificate cells, both allowed uses, a
  third-use rejection and the package byte ceiling. Compare First,
  both sides of Middle and Last against S4's maps, sends and weights.
  Verify the two disjoint `l p` mask ranges at each boundary's creation
  and exact replay without a second allocation. Price both variants
  including the role-specific hosts. Test the last-node profile separately.
- [ ] **(c, e) Release.** Require a machine check of every phase, the composed
  bounds and the measured budgets below. Require a human review record for
  P2, P3, P9 and their use in S1 for the exact catalogue, including P7 or P8
  where applicable. Test rejection of missing, stale and mismatched
  records (e) separately from recomputing the ledger (c).

### Testing Strategy

Use the keep classes above on each new test, with a specific reason.
Class (a) covers the public contract, (c) a ground-truth invariant, (d)
wire compatibility and (e) soundness rejection. Keep the clear verifier,
wire, tamper, planner and Lean drift suites green. Run the focused clear
baseline with `cargo nextest run --locked --cargo-quiet -p binary-jolt-prover --features test-utils --test proof_golden`.
`crates/binary-jolt-prover/tests/proof_golden/compatibility.rs::registered_bytes`
already pins 13 epoch-1 WHIR proofs from 11 fixtures by digest, with their
program binding, any serialized key, descriptor bytes, registration digest,
transcript prefix and first two field challenges. It regenerates the proofs
and keys and stores digests, not bytes, and the pull-request wire suite
selects it. Follow [S7, Compatibility](zk-formats.md#compatibility) for the
table hash, the check that the test actually runs and the timing variation.
Add separate ZK proof, key, descriptor and session fixtures. Never refresh a
clear digest to accommodate a new row.

For each control of the recertification experiment, compare the fixed inputs and outputs exactly.
Then generate a component diff against the production search by source,
level and site. Show old and new geometry, counts, degree, phase bounds,
grinds and prices. Include added and removed components with zero on
the absent side. Independently recompute both totals and require each
additive delta to equal the sum of its component deltas, including any
rounding. Recompose nonadditive bounds on both sides. Fail on a missing
component, mismatched result or unexplained remainder. Review the
rationale for each change manually.

Start on CPU. Before enabling a device path, test mock dispatch failures
(e) and compare actual device and CPU bytes, leaves, recomputed paths,
folds, draws and least winning nonces (d) across thread counts, including
resident and recomputed codewords. Run small-field rank and simulator
checks (c) on a coset offset outside the small domain's span, alongside
production-field tests of the `β_32` coset. These tests cannot establish
the security claims.

### Performance

At `log_T = 22` [S1, Performance](zk-overview.md#performance) sets whole-proof caps of **+10% bytes** (aim
+6.5%), **+10% prover time** and **+20% verifier time**. Compare each of
public RV64I, committed production and all families with its own clear
fixture. Pair runs on the same host with fixed capacities, suite and worker
count. Predeclare the seed set and aggregation rule. Report serialized
lengths and a reconciled section ledger, elapsed times, peak resident and
device memory, retained trees and verifier work. Require unchanged clear
bytes. Before comparing revisions, pin separate clear proving and
verification tolerances from unchanged paired runs under
[S7, Performance](zk-formats.md#performance). Fail the timing gate if
either tolerance is missing or exceeded. M5 measures the encoder and opening,
M5-9 the integrated first route and M8 the complete fixtures.

**Expected execution-stream bytes.** An unreviewed planner recertification
experiment, run on code outside this branch, computed the fixed sizes from
the verifier and estimated query bytes with the planner, rounding up
per level. These figures cover one public trace opening at the recorded
geometry. They exclude the common initial commitment and every other
proof section. The experiment measured no serialized ZK proof. “Ordinary” denotes
the counts in the layout table below. “Both” also covers 8,192 fields.

| `log_T` | Carried fields | Clear bytes | ZK bytes | Fixed increase | Query increase | Total increase |
|---:|---|---:|---:|---:|---:|---:|
| 20 | Ordinary | 241,814 | 248,546 | 2,088 | 4,644 | 6,732 |
| 20 | 8,192 | 241,814 | 250,005 | 2,088 | 6,103 | 8,191 |
| 22 | Both | 265,079 | 268,753 | 1,896 | 1,778 | 3,674 |
| 24 | Both | 292,691 | 296,479 | 1,784 | 2,004 | 3,788 |

At 22 the estimate exceeds the experiment's 3 KiB opening allowance by
602 bytes (computed in the experiment). Track that overrun separately from the whole-proof
percentage cap. Measure both on the integrated implementation.

**Clear comparison.** A fold-rule experiment computed expected trace opening sizes from source
of 241,663, 264,917 and 292,514 bytes at `log_T` 20, 22 and 24. At 22 the
affine extras account for 42 fields or 672 bytes. A mask-placement experiment estimated with the planner roughly
0–1,500 added bytes for first-level placement across the sweep, specifically
0 at fixed queries and 796 unsalted at the release cap at 22. That model
used only `Q+1` seeds at the first level. It omitted the later degree changes.
These planner prices include a variable nonce model. The execution stream
uses fixed-width nonces and inferred counts (computed from source in the
mask-placement experiment).

**Ordinary layout (unreviewed outside analysis).** The recertification experiment reproduced the table
below from the layout formulas and the planner's own bound functions.
The ordinary examples use the clear one-sheet main dimensions and
793, 829 and 865 public pads at `log_T` 20, 22 and 24, from the census
count `363 + 18 log_T` plus an assumed allowance of 70 residual cells.
With the 129 bridge fields of the level-zero layout they give
`carry_0` = 922, 958 and 994 before shape cells.
The recount of the public RV64I ZK front replaces that census count.
Its send pads are `G = (18 + D) log_T + 3 log_K_ram + 5 n_bc + 414`
and its intermediate slots are
`I = 17 + (n_bc − 2)⁺ + 5 (d_bc − 2)⁺ + 2 (d_ram − 2)⁺ + (n_bc − 1) + [d_bc ≥ 2]`,
where `d_bc` and `d_ram` are the layout's bytecode and RAM chunk counts and
`D = max(3, d_bc + 1, d_ram + 1)` is the degree of `reduce.cycles`.
Per stage, `G` takes the sum of round degrees of each clear batch
(`3(log_T + 6)` outer, 34 slots, `5 log_T` cycles, `3(log_T + log_K_ram)` read,
`4 log_T` value, `2 n_bc` bytecode, `D log_T` reduction), 294 output fields,
the `64 + n_bc + 1` endpoint vector, the `2 n_bc` endpoint lookup rounds and
the `3 log_T` stall rounds with their 3 exit fields. The halt stall check adds
the last two terms of `I`: the `n_bc − 1` products of `E(h, r)` and one product
of the private router fold with the chunk product of `reduce.cycles` when
`d_bc ≥ 2`.
Both are largest at the largest exponents that descriptor validation admits,
`n_bc = 28` and `log_K_ram = 32`, where `d_bc = d_ram = 9` and
`G + I = 770 + 28 log_T`. One row per `log_T` and program kind
prices every program of that kind at that maximum, and a smaller program zero-fills
the pads it does not use. A committed program's front adds at most
`515 + 2m + 4 [d_bc ≥ 2]` pads over `2^m` image words, exactly that many when
`n_bc ≥ 2` and one fewer otherwise, since the lookup then adds no product: the 256 columns of
each static face, the image batch's input claim and `2m` round fields, the
lookup's private `H(r)` with its product in the `E(h, r)` chain, and one
product of the chunk product of `reduce.cycles` with each of the four
bytecode folds that only a committed program keeps private; a committed row prices
it at `m = 26` and `d_bc = 9`, which gives 571, and a public row leaves it out. An advised genesis of capacity
`A = 2^a` bytes is priced at `A/128 + 6a + 251` cells. It uses the `A` bits of its `z`
prefix at the end of the shape stream, the advice host's `a` rounds of degree 3 and its
three exit lanes, and the advice reduction's claim, 256 columns and `max(5, a − 3)`
rounds of degree 2. At the 4 KiB cap that is 346 of the 355 priced cells, which leaves
9 spare. The public trace carry is
`ceil(W/128) + 770 + 28 log_T + 70 + 129 + crossing_pads(log_T)`, that is
`ceil(W/128) + 969 + 28 log_T + crossing_pads(log_T)`, a BitZ trace carry takes `ceil((W+J_bits)/128)`
shape cells with the `J_bits` allowance below, and the committed trace carry adds 571, with the crossing pads of
"Public layout and one offset function". Without the crossing pads the committed carry is 2,100, 2,156
and 2,212 fields before shape cells at `log_T` 20, 22 and 24 (computed from source and
checked against the plan of the real front at 40 shapes up to `n_bc = 24`), and the
crossing pads add 605, 681 and 727. The schedule also has one advised row per
`log_T`, which a single with advice of a committed program opens: it prices a 4 KiB cap (`a = 12`) and
carries 355 cells more than the committed row, and admission refuses a zero-knowledge advised row whose
`advice_bytes_max` exceeds the cap. Public and committed rows carry no advice cells, and
admission selects the row from the statement's program kind and advice route. The
`(n_bc, log_K_ram) = (2, 5)` case of the front's
one-instruction carry test uses 35 residual cells at `log_T = 1`; its
fixture caps differ from the full experimental mask. At the maximum, the
92 endpoint checks and 120 definitions alone need `k ≥ 8` residual rounds
and so at least 39 cells, which `R = 70` covers.
The 4,830 full-profile pads are the scaled `log_T = 26` census count plus
that allowance (4,760 + 70), reused as a proxy at every size. The census
inputs are in [S2, Send inventory](zk-pads-and-residual.md#send-inventory).
The experiment computed the same first seed offset through 7,166 carried fields at
entry. These examples exclude the complete S4 and S5 recount, packing,
additional sources and proof framing.

| `log_T` | Extra lane rows by level (% of main rows) | Fresh fields across levels | Extra position draws | Fixed extra opening bytes |
|---:|---|---:|---:|---:|
| 20 | 496 (0.76%), 192 (9.38%), 124 (48.44%) | 11,874 | 10 | 2,088 |
| 22 | 488 (0.19%), 192 (2.34%), 112 (21.88%) | 12,406 | 3 | 1,896 |
| 24 | 480 (0.05%), 192 (0.59%), 108 (5.27%), 104 (81.25%) | 12,592 | 4 | 1,784 |

The fixed estimate counts one mask claim per level, three base-case
scalars, `E_last` extra final fields and one positive grinding site
(unreviewed outside analysis). Changes to paths and other grinding
sites are separate.
Price the proof nonce once per instance under
[S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order)
and the packing transcript once under [S7, Opening sites](zk-formats.md#opening-sites).
Tags and salts add zero transmitted bytes.

**Work and storage.** For a level with `l` lanes, `n` positions and `D`
coefficients per lane, charge `16 l D` bytes for the lane input and
`16 l n` for a resident encoding. Add `16(D+n)` for a resident final mask
and its encoding and `32(2n−1)` for a full binary tree. These are storage
counts computed from the 16-byte field and 32-byte digest widths of the
clear commitment.
For the ordinary example at 22 the extended lane inputs total 23,552
extra fields or 376,832 bytes across all levels. Retaining the final
mask and its encoding adds 534,272 bytes for that level (computed
from the recertification experiment's dimensions). Neither sum predicts peak memory.
At fixed `n,l` the prover shifts the transform and extends the input,
hashes the tags and last mask, folds the suffix and grinds the new sites.
Count butterflies, hashes, field operations, scratch and overlapping
lifetimes, including all sources retained at the join. The verifier
authenticates the actual paths, evaluates the suffix weights and reconstructs
one extra field per distinct last leaf. Measure these costs separately.
No paired ZK timings or peak-memory measurements establish the caps yet.
[S1, Performance](zk-overview.md#performance) sets no percentage cap on memory. Enforce each registered byte
ceiling and publish the measured peaks.

## Design

### Architecture

The admitted descriptor selects the scheme. The prover cannot select a
different verifier by changing a proof byte.

```text
public shape + candidate geometry
    -> symbolic verifier -> counts -> checked layout and schedule
    -> static key replay if committed, fresh advice identity if advised
    -> trace root and answers -> optional BitZ prime and auxiliary root
    -> stage and residual checks -> ordered equations
    -> one joint draw -> packing -> affine folds -> masked close
    -> exact consumption and acceptance
```

- `binary-jolt-zk-common` defines the public plan, checked offsets, typed
  equations, source identities, catalogue, labelled randomness and error
  inputs. It takes plain shape data. Both verifier-side crates use the
  verifier's lint policy.
- `binary-jolt-zk-verifier` defines `ZkWhir` and implements
  `crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme`.
  Extend the checked streaming, owned, borrowed, static replay and preparse
  interfaces to accept the complete planned request. Expose a checked
  stage runner and opening operations. Keep role construction sealed.
  A caller cannot convert unfinished work into a verification result.
  The verifier builds for the guest without the prover, PCS or CUDA.
- `binary-jolt-zk-prover` supplies a local driver with associated
  `Scheme = ZkWhir`, witnesses, seed streams, encoding and opening.
  An integration experiment on code outside this branch tested a downstream
  driver whose scheme delegated to clear WHIR under the test-only backend
  ID 3. Public and committed counting-loop proofs verified under test
  admission, and both release admissions failed. There Rust rejected the
  foreign implementation of
  `crates/binary-jolt-prover/src/commitment/mod.rs::BitsCommitmentProver`.
  The existing prover now separates the driver from scheme identity through
  `crates/binary-jolt-prover/src/commitment/driver.rs::BitsCommitmentDriver`,
  and the seed streams exist as
  `crates/binary-jolt-zk-prover/src/seed.rs::Streams`. Check that the
  `ZkWhir` driver implements that trait without changes to preprocessing or
  the staged runner, keep the clear adapter, and expose any further shared
  row and backend operations through `binary-jolt-pcs`. No existing crate
  depends on a ZK crate.

Protocol dimensions below are design requirements unless labelled as
estimates or measurements. Existing widths and packing conventions come
from source. The affine construction and budget formulas come from an
unreviewed analysis by an outside model reviewer, marked below as
**unreviewed outside analysis**. They adapt ZOOK §§6, 9 and 11
to Binary Jolt's affine fold. ZOOK §12 supplies the separate residual
pattern used by S2. The joint entrance and repeated-use extension below
require additional arguments.

#### Public layout and one offset function

A **cell** holds one native field element or 128 packed bits. Number bits
from zero, least significant first. Let `T` be the cycle capacity and `P_C`
the committed sheet count after the clear placement rule. Keep the clear
trace prefix of `C = 2 T P_C` cells in global row order. A row contains
256 bit columns. Columns `128h+j` at global row `v` map to bit `j` of
cell `2v+h`. Preserve scheduled growth sheets. Append S4's witness bits
to the trace data, then the private randomness. Count the additional
witness separately from pad overhead. The private opening reads every
committed sheet (see "Committed sheets").

Implement one pure function `layout(shape, geometry, schedule)`. It returns
typed half-open **logical bit ranges**, the map to **field coefficients**
and the per-level spans below. Use checked addition, multiplication,
shifts, ceiling division, alignment and narrowing throughout. Fail with a
typed layout error on overflow or inconsistent dimensions. Never allocate
from an unchecked extent.

```text
cursor = 128 C
take(name, bits):
    start = cursor
    cursor = checked_add(start, bits)
    ranges[name] = [start, cursor)
fields(name, count) = take(name, checked_mul(128, count))

take(shape_bits, W)
fields(stage, G)
fields(intermediate, I)
fields(residual, R)
take(integer, J_bits)
fields(bridge, 129)
fields(opening_mask, l_0 p_0)
fields(sample_pad, 2)
fields(seed, l_0 r_0)
logical_end = cursor
end = align_up(logical_end, 128)
take(zero_tail, end - logical_end)
```

Import the following public inputs without reordering them. For any
relative bit offset `o` in a bit range use `range.start + o`. For relative
cell `i` in a field range use `range.start + 128 i`. Check the local
extent before converting.

- [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order)
  supplies `W` and the relative bit map for the admitted role (Single,
  First, Middle or Last). Use that same role's hosts, degrees, sends and
  weights in the count and replay. Distinguish stalls `p_j`, chunk padding
  `d_j` after the last active row and borrows `b`. Require the role's
  cut-edge, endpoint, genesis and PC, register or hash reads as applicable.
  Reject a missing role map. Never substitute Single for a chunk.
- [S2, Public layout and private coordinates](zk-pads-and-residual.md#public-layout-and-private-coordinates)
  supplies `G,I,R` and the relative field map for the entire binary
  subtotal. Add `128 i` to `stage.start` for subtotal cell `i`. Include
  every hosted S5 binary send once. Store pads here, never products that
  depend on later challenges.
- Import the exact bit count `J_bits` and relative bit map from
  [S5, Integer pads](zk-bitz.md#integer-pads). Without arithmetic the
  count is zero and the map is empty. Use the widened storage
  (unreviewed outside analysis, P6) without rounding individual pads.
- For the cut certificate substitute the send count and relative pad
  indices from [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate)
  for `G` and its map. Use `C=W=I=R=J_bits=0`. The physical main block
  is all extension. Both the certificate and the trace allocate the
  bridge below and the opening blocks. In each rectangular block vary
  the lane first, then the row.
- For advice, auxiliary and boundary sources put the packed data at main
  bit zero. Allocate only the opening blocks after the data, with the
  second mask below for a boundary. At later levels replace application
  ranges with the carried vector. The independent last-level base mask
  is a separate polynomial in the same tree with no logical read.

**One alignment, two index spaces.** No `take` inserts a gap. In particular
a native field after an odd bit count still has exactly 128 bits. Map whole
native fields as units. Never split one across coefficients or treat bit
extraction as field-linear. For the trace or cut certificate, enumerate the
following coefficient sequence after the main block.

- Collect the bits of `shape_bits` then `integer` into one stream. Give
  stream bit `j` bit `j mod 128` of flat cell `l_0 K_0 + floor(j/128)`.
  Use the single `zero_tail` for its unused high bits. Starting at
  `l_0 K_0 + ceil((W+J_bits)/128)` place the native binary subtotal
  then the bridge fields in logical order. Thus
  `carry_0 = ceil((W+J_bits)/128) + G + I + R + 129`. This gives
  `G+129` for the certificate. Advice, auxiliary and boundary sources
  have `carry_0=0`. A version 1 public Single without advice has
  `W = 64 + n_bc + T + (1+t) A_t`, and `J_bits = 0` without arithmetic, with `n_bc = log_K_bytecode`
  and the Classes allowance `A_t = max(2^(t−4), 64)`.
  The Classes range of `(1+t) A_t` bits follows the stall bits. It holds the columns
  `a, b_1, …, b_t` of `A_t` bits each, and the reserved Zicclsm crossing classes fill the
  first `Σ_c B_c` bits of each column in increasing global ID; the rest is zero. Until
  Xgf128 and Zbc classes join the records host, the sum `Σ_c B_c` runs over the crossing
  classes only.
  Every trace row prices this allowance; 64 is the least power of two that admits one
  record for each of the 37 crossing classes. The entry refuses a reservation with
  `Σ_c B_c > A_t` with a typed error before any payload, and Keccak capacities count toward
  `Σ_c B_c`. A configuration with Xkeccak takes its own private trace rows, keyed by
  carry mode, sheets and a Keccak flag, whose level-0 carry adds
  `crates/binary-jolt-verifier/src/whir/lanes.rs::keccak_pads(log_T)` to `G`: the pads of
  the host's two Keccak flag lanes, the GKR proof of one batch of `max(A_t, 2^9)`
  permutations, and `1100 + 16 log_T` cells for the other Keccak stages of both
  partitions. That last term bounds the counted plans of public fronts up to
  `log_T = 28` and `n_bc = 24`, with Keccak classes alone or beside every crossing class
  and full Zbc and Xgf128 classes, by at least 130 cells. The term depends only on the
  descriptor's configuration and `log_T`, and rows without Xkeccak keep their schedules. M and Xbigint classes take the BitZ route (`specs/zk-bitz.md`),
  which release admission refuses. It admits Xgf128 and Zbc classes, which stay
  outside the Classes range and the records host for now: their family stages read the
  capacity tiles, and the prover refuses a class whose live count is below its capacity
  with a typed error, since no neutral record fills it yet. Their pads are not in the
  carry law, so until they are, the shared plan refuses a front whose counted shape
  cells, pads, residual cells and bridge exceed the scheduled level-0 carry, with a typed
  error on both sides before any private draw or proof allocation. The committed front at
  `(log_T, n_bc, log_image_words, log_K_ram) = (16, 20, 16, 31)` with 8,192 records in
  each Xgf128 class, 2,048 in each Zbc class, 2,048 crossing loads and 1,024 crossing
  stores needs 3,540 of the 3,536 scheduled cells and is refused, and the same
  reservations on a public program at `n_bc = 20` need 2,989 of the public 2,965. The public front at
  `n_bc = 2` and `log_K_ram = 31` with `2^(t−3)` records in each Xgf128 class, `2^(t−5)`
  in each Zbc class and one crossing load and one store of about half the allowance each
  fits one sheet and the carry at `log_T` 16, 22 and 28; it is not a maximal front. Two
  full Xgf128 multiplies beside full crossing classes at `(log_T, n_bc, log_K_ram) =
  (6, 6, 20)` take a second sheet, and so do `2^(t−2)` records in each Xgf128 class at
  `log_T` 22 and 28; such fronts take the schedules of "Committed sheets". One records host covers the whole Classes
  range, so its pads do not depend on how many classes the front reserves. The trace rows add the
  most pads of the reserved crossing classes to `G`
  (`crates/binary-jolt-verifier/src/whir/lanes.rs::crossing_pads`): the host's exit of
  `2 + 3t` fields, three fields for each of its `log₂ A_t` rounds, and the growth of the family
  stages with both straddle kinds present, `13 d_c + 146 + t + (d_c + d_b) r + 2(r − 1)`
  with `d_c = ceil(t/4)` cycle digits, `d_b = 8` base digits at `log_K_ram = 32` and
  `r = log₂ A_t + 1` straddle table rounds, and 11 more for the straddle family hosts,
  which read the host's private activity in place of their public tiles. Every configuration outside BitZ and Xkeccak shares the RV64I
  row: without reservations, Xgf128 adds one send pad to `G`, which `R` covers.
  Every admitted `n_bc` gives the same `ceil(W/128)`, and the trace rows price the
  padding-bit run at `n_bc = 1`, its longest. With `G + I` at the RV64I
  maximum (see "Ordinary layout") plus 70 cells, which the extra Exit send, if
  present, and the residual share, one public and one committed row per `log_T` price the
  shape stream and the carry of every program of that kind without advice outside BitZ.
  An M or Xbigint configuration takes its own public and committed rows, which also carry
  a pricing allowance for `J_bits` at `log_T`
  (`crates/binary-jolt-verifier/src/whir/lanes.rs::bitz_pad_bits`): `L = 2t + 129` integer pads,
  from `2^(t+5)` records, 12 residual equations and `log_N = 36`, each of width 256 at the
  least split row exponent 8. No admitted front reaches it: admission caps the records of all
  classes at `2^t`, a class has at most four equations and no selected pad chain has
  `r_max < 9`, so `J_bits <= (2t+95)·255`. Their padding-bit run takes the maximum draws over
  every bit at which the integer pad bits may end: ending one bit into a cell leaves 127 unused
  bits. The verifier still refuses a proof whose carried fields overrun the row's carry.
- Scatter the two sample pads immediately after that carry, and the
  opening masks and seeds at their prescribed lane offsets below. This
  permutation reconciles the single checked offset function with the algebraic block order. Physical
  zero rows needed by the projection have no logical indices. They do
  count towards degree, storage and transform work.
- Reject any application term outside its named logical range, including
  access to the tail, a bit/field type mismatch or an alias across roles.
  Check exact use of allocated randomness. Initialize extension, alignment
  and unused packing positions to zero. Give them zero application weight.
  Only the verifier's physical padding equations below can address them.
  Physical gaps around the mask and seed blocks have zero entry weight.
  The transform extension beyond `D` is implicit in the degree bound.
  Never zero a folded carry just because its input slot was slack.

The three lengths are distinct. The logical length ends at `logical_end` before
the tail. The **transform span** is the next power of two above or equal
to the lane coefficient count `D`. The **code size** is `n` evaluations
per lane. The evaluation offset below is a field element, independent of
the bit offsets. In clear mode use the existing packed prefix with no
extra inputs, no shift, the old schedule, hashes and transcript. This
case bypasses the private layout entirely.

#### Sizing and schedule selection

Run the counting verifier of [S4, Pad region sizing](zk-hidden-shape.md#pad-region-sizing)
on each candidate geometry, before committing. Fix configuration, suite,
mode, role, program geometry, capacities, placement, model, arithmetic
chain and source geometry. Count after compression and alias elimination
and before evaluating any challenge. Keep structural zeros. Cache only
under the complete public inputs, geometry, catalogue and protocol versions.
A change to a host, width or schedule-dependent send requires a fresh count.

**Version 1 trace cutoff.** On the first ZK trace set use
`t_enc = max(log_T + log P_C, 16)` and `l_0 K_0 = 2 · 2^t_enc` packed cells.
Zero-extend the clear prefix to this capacity before scattering the
private coefficients. Keep the original row and sheet indices. The
tail after the last logical row has no execution semantics. The cutoff
follows the recertification experiment. For the
current domains that experiment computed that `D+k<n` fails at level zero for exponents 12–15 and fits
at every level for 16–28 at each of 829, 4,830 and 8,192 carried fields.
It computed a minimum margin of 1,372 positions at 16. Recheck each
actual layout. This includes the small inputs that would otherwise open
every leaf (unreviewed outside analysis, P9).

**Committed sheets.** A placement on `P_C = 2^s` committed sheets has `2^(t+s)` rows,
and its clear prefix fills `C = 2^(t+s+1)` cells. When `t + s ≤ 16`, the cutoff gives
the same main block as one sheet at `t`, so the front takes the one-sheet row at `t` with
its carry, schedule and bytes unchanged; that row's padding runs draw at least as much as
the smaller tail needs. Otherwise the catalogue holds one row for each `t ≥ 16` with
`s = 1` and `t + 1 ≤ 31`, for each carry mode, in tables of their own. The carry law
(`crates/binary-jolt-verifier/src/whir/lanes.rs::priced_padding_runs`) prices its padding
runs over the main block past `2^(t+2)` clear cells, and the certificate composes the row
with the public front ends at `t + s`, as it composes the clear row of that row exponent.
No row prices `s ≥ 2` with `t + s > 16`, and the entry refuses such a placement with a
typed error before any draw. For example, 2^15 Xbigint records at `log_T` 16 take four
sheets. In a measurement, `2^16` Xgf128 records at `log_T` 16 and 20 and a mixed Xgf128,
Zbc and crossing front at `log_T` 20 took at most two. `P_C` follows from the public
reservations through the clear placement rule, so both sides select the table from the
statement, as they select the carry mode. The opening reads the committed columns at a row
point of `t + s` variables, whose top `s` variables select the sheet. The increment, stall
and Classes reads stay at `t` variables, because the trace's own columns lie in sheet 0
and the shape stream does not depend on `P_C`. Pointer cells may lie in any committed sheet.

For other private sources try the smallest supported main capacity that holds
the logical data. Lift small private inputs to the first sampled capacity.
The following lower search limits come from the clear catalogue
(unreviewed outside analysis, P9). Write `μ = log2(l_0 K_0)` in packed
cells. For advice up to 4 KiB start at `μ = 9` and for small BitZ inputs
at `μ = 10` (bit capacity exponent 17). Take the maximum with the actual extent.
Apply the sampled-level test to every size, including multi-sheet traces,
later roots and joins. Keep logical domains, workload limits and placement
unchanged. Never enlarge the statement to fit the encoder.

For BitZ intersect the catalogue at each candidate capacity with
[S5, Planner and admission](zk-bitz.md#planner-and-admission). Import
its starting bit exponent, rate limits and initial symbol byte cap.
Count any extra mask lane against that cap. Reject a missing rate or
bound. Return the exact rational opening price, symbol bytes and unique
rank to S5.
S5 compares different arithmetic chains. S3 compares closings for a fixed
candidate.

**Private fraction.** For a trace report `l_0 E_0 / C` against the original
packed trace, including carried witness bits, slack and all first-level
randomness. Report `(l_0 K_0−C)/C` separately for main padding, and
`E_i/K_i` for each level. Also break out the logical pad and mask bits
divided by `128 C`. A small logical fraction can coexist with a large
last-level degree increase. For other private sources report absolute
counts and `E_i/K_i`. Apply the degree and fit checks below to all
private sources. Only traces use the ceilings relative to `C`.

For a proposed row define the maximum lane length allowed by the degree
and entry Johnson tests as

```text
D_limit = min(n−k−1, floor((A0²−1)/n)−k+1)
max_extra = align_down(D_limit, pow2ceil(k)) − K
```

Reject a negative result. The corresponding trace ceiling is
`l_0 max_extra_0 / C`. The catalogue must also publish a policy ceiling
as a rational per shape class. Take the lesser of the two and compare
by cross multiplication. The algebraic ceiling alone does not implement
the owner's “very small” requirement. No measured policy limit is available
yet. Until the sweep below fixes it, admit no release class without that
limit. **The sheet-doubling exception list starts empty.** The only
automatic size lift for a one-sheet trace is encoder padding below
`log_T = 16`. At 15 this doubles main capacity and below 15 it adds
more padding, always with the original logical sheet count. At or above
16 a failed fit rejects the row. A larger transform span alone never
doubles the trace.

Enumerate all feasible schedule records for a geometry, including coupled
query and seed choices. Reject uncertified dimensions, missing transitions
and excess work, storage, proof bytes or grinding before proof allocation.
Minimize the public capacity vector in source order, then expected serialized
opening bytes, then total positive grinding bits, then the lexicographic
sequence of all numeric row fields in catalogue order, including witnesses.
Within a fixed capacity try every legal degree and rate before growing it.
Only enumerate larger capacities where the role permits them. The
one-sheet cutoff above takes precedence over this search.
Deduplicate identical rows. Rank distinct records from zero in that order.
Publish the winner, the maximum sizes and the rank. Replay the same choice
on both sides. The proof cannot name a cheaper alternative.

A census of the clear wire format **measured** 3,317 and 3,250 binary sends on full clear proofs at
`log_T` 4 and 12. It **computed from source** 759 on public RV64I at 22
and 4,381 and 4,760 for scaled full profiles at 22 and 26. With the
70 residual cells as an assumed allowance, 4,096 fails and 8,192 holds all its
examples. [S2, Send inventory](zk-pads-and-residual.md#send-inventory)
gives the census fixtures and method. Neither is a bound. Sweep the actual ZK counts including
intermediates, S4 columns, BitZ bits, bridge, rounded seeds and all folds
over small traces, every placement transition and maximal capacities.
Publish the ratios, rejected shapes and least fitting schedules by role.

#### Lane geometry and encoding

Use the following geometry, including the rounded per-lane seed count
`r`, at each single-use private root (unreviewed outside analysis, P2
and P9). For a reused boundary apply the overrides in
[Flat continuations and a later root](#flat-continuations-and-a-later-root).
Omit the level index `i` in local formulas.
Let `k` be the number of low variables folded, `l = 2^k` the lane count,
`K = 2^c` the number of main rows per lane, `n = 2^d` the number of leaves
and `Q` the number of position draws with replacement. Let `up(x,a)` be
the least multiple of `a` at least `x` and `pow2ceil(x)` the least power
of two at least `x`. For a single use compute

```text
A_used = ceil((carry + 2)/l)
r_lo   = Q + [last]
r      = up(r_lo + k, pow2ceil(k))
if not last:
    p = pow2ceil(2(k+1))
    M = up(K + A_used, 2p)
    B = up(M + p, pow2ceil(r + k))
else:
    H = pow2ceil(max(r + k, 4(k+2)))
    p = H/2
    B = up(K + A_used + p, H)
    M = B − p
D = B + r
E = D − K
```

Require `3 ≤ k ≤ min(8,K)`, `c ≥ 2`, `d ≤ 32`, `0 < Q < n`,
`D+k < n` and `pow2ceil(k)` dividing `D`. Check the transform span
fits `n`. Check every flat sample index against the supported basis width,
including carries. The current sample evaluator supports 33 variables
(computed from `crates/binary-jolt-verifier/src/whir/sample.rs::sample_weight`).
Reject larger indices until both sides implement and certify them.
The sampled indices are `t < N = l K + carry`, so require `N ≤ 2^33`; a
private source with `l K = 2^33` exceeds this once it carries a field and is
outside this version.
A private layout has exactly the extra count `E` these formulas give, which is
never zero; only an explicitly synthetic test fixture puts `D = K` on the
shifted domain.
The commit-time verifier accepts a private commitment through its padded
samples. A private schedule opens only from its packing claim: an opening that
starts from a clear bits opening refuses it before its first draw.
Commitment compatibility compares the domain, `D` and the carry of level 0, so a
clear level is never compatible with a private level of the same
`(μ, kind, k, c, d)`, and two private levels whose carries share `D` but give
different `N` are not compatible either.
Level 0 keeps the clear initial leaf's cap `k ≤ 5` until the private leaf
format, which supports `3 ≤ k ≤ 8`, lands with the masked opening rounds.

At flat position `t = l s + u` use lane `u` and coefficient row `s`.
Fill the main block `[0,K)`, then `carry` fields starting at flat position
`l K`, then two fresh independent uniform sample pads **in total**. Leave
the rest below `M` zero. In each lane fill `[M,M+p)` with fresh independent
uniform mask fields `Z` and `[B,D)` with fresh independent uniform seed
fields. Leave `[M+p,B)` zero except for the second boundary mask.
For one use the first `r_lo` seeds cover the queries and the extra
last-level observation. Reserve the top `k` for overflow.
Fill the rounding interval with randomness too. Give seeds zero direct
weight. For a single use the prover samples `l(p+r)+2+[last]D` fresh
fields per level, excluding the application inputs. A seed field here
is a coefficient, distinct from the prover's secret seed for S7's
labelled streams.

For a single predecessor set `l_i K_i = K_(i−1)` and
`carry_i = E_(i−1)`. Reshape the **entire** folded vector in increasing
index order. The old masks and seeds become carried data. Draw independent
randomness for the new level. The join below generalizes this transition.

Use raw basis elements `β_j = 1 << j` and the span `S_d` of the first
`d` elements over the binary subfield. For position `x` let `β(x)` denote
its bit expansion in that basis. Use the book's normalized additive basis

```text
W_0(X) = X
W_(j+1)(X) = κ_j (W_j(X)² + W_j(X))
κ_j^−1 = W_j(β_(j+1)) (W_j(β_(j+1)) + 1)
X_t(X) = product of W_j(X) over set bits j of t
P_v(X) = Σ_(s<D) v[s] X_s(X)
```

Evaluate private lanes on `L_i = β_32 + S_d`, at `x' = β_32 + β(x)`.
This coset avoids `S_32`, including the zeros of the seed block factor
`X_B`. It exists only in a field of more than 32 binary bits, so private
lanes require one. The production field is GF(2^128). The domains need
not be pairwise disjoint. Zero-extend from `D` to the transform span and
evaluate on all `n` points. Shift the additive
number-theoretic transform (NTT) twiddles by `W_j(β_32)` at layer `j`.
Use the same shift for query weights, leaf folding and overflow. Leave the
coefficient basis itself unchanged.

#### Leaves, commitments and sessions

A private leaf contains `P_(m_u)(x')` in increasing lane order. At the
event that creates the last tree, before computing its root, sample
exactly `D` more independent uniform fields `m_star[0:D]` in coefficient
order, outside the `l p` ordinary mask fields. This includes a one-level
commitment. Append `g(x') = P_(m_star)(x')` to every leaf of that tree.
The masked final vector `m*` below consumes no further randomness
(unreviewed outside analysis, P2 and P9).

Hash the tuple under the component's admitted suite with the tag from
[S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves).
The tree tag is a fixed prefix of eleven 64-bit words: `Tag(leaf)` padded
to 32 bytes, the 16-byte nonce and the five words of `W`.
Require the original identity, nonce, role, level and position on replay.
The verifier binds a private trace commitment on the masked schedule of its
admitted row and exponent, which it builds once, and takes one tree tag per
level from the zero-knowledge layer, which builds each tag from the session nonce.
Use no salts (unreviewed outside analysis, P9). Separate leaf inputs from
node inputs. Retain ordered left and right child hashing. A path
authenticates the entire tuple.

Require fresh proof and independent commitment nonces before their first
squeezes (unreviewed outside analysis, P6). A reused boundary retains its
original nonce. Static keys contain no proof randomness. Use
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
for all send and tree randomness. Require disjoint streams for each
range, including the base mask and the second boundary mask.

**Private samples (unreviewed outside analysis, P2).** At every private
root, including advice, trace, auxiliary and joins, bind the root before
drawing two independent field points `z_1,z_2` and a uniform invertible
matrix `J` over `F` of size two by two. Draw four independent entries in
row order and retry the whole matrix on zero determinant. Keep the points
even on repetition or membership in the evaluation domain. Out-of-domain
(OOD) here denotes the full-field sampling rule. For `N = l K + carry`,
let `v[t]` be the main and carried fields. Send and absorb both answers
in point order before the next dependent draw.

```text
y_j = Σ_(t<N) X_t(z_j) v[t] + Σ_(h=1,2) J[j,h] R_h
```

Here `R_1,R_2` are the current sample pads, at flat positions `N` and
`N+1` in that order. Give their coordinates
weights `J[j,1],J[j,2]`. Exclude current masks, seeds, slack and
`m_star`. Retain the points, matrix and answers for the entry equations.
Never sample a clear polynomial first and reveal that value.

**Standalone commitments.** Use the standalone form of
[S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order)
and [S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
for the trace, advice, auxiliary, static, boundary and certificate
commitments. Supply the checked component set and the private sample
count above, zero for static. A replayed identity contributes its
completed answers without new draws. Require S7's checks of the component
against the plan and the session against the admitted trace set. Only
the transitions below create roots inside an opening.

Derive the expected widths, header end and body ceiling from the checked
shape before reading variable proof data. Require [S7, Admission matrix](zk-formats.md#admission-matrix)
and S7's header checks, including advice metadata and alignment.
Replay the committed static key in the static session under the checked
registration, program digest, suite, mode and static geometry.
Reject any key whose rate or geometry disagrees.
Use only trusted preprocessing derived from the fixed program. Bind a
fresh full-capacity advice identity even for repeated contents. The
identity contains no actual length.

Require the checked preamble and the trace commitment dependencies of
[S5, Commitments and draws](zk-bitz.md#commitments-and-draws).
S3 proposes at most four attempts per restricted draw (a matrix, a
nonzero mask coefficient or a base pair). Consume a fresh complete
candidate on each attempt. Accept the first allowed value and abort
proving or reject verification on exhaustion. Do not regrind or
silently change support. Charge every attempt and abort under S1.

#### BitZ and source selection

Use the following canonical source order for coefficient maps and joins.
Omit absent entries. The public program contributes locally computed
constants. The static source always stores both faces of the committed program.
Use the boundary source lists in
[S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate)
without permuting the identities.

| Route | Sources in order |
|---|---|
| Public single | Trace, then BitZ auxiliary if enabled |
| Committed single | Trace, static, advice if advised, then BitZ auxiliary if enabled |
| Later chunk | Trace, static where applicable, advice where S6 opens it, auxiliary if enabled, then S6's local objects |
| Later cut | Certificate codeword, then S6's cut identities |
| Later last node | Its own committed single schedule including private child input under the fixed S6 profile |

**Static input.** Reuse the checked geometry and row contents of
`crates/binary-jolt-prover/src/key.rs::fill_static_rows`.
For bytecode exponent `b_bc` and image word exponent `m_s` the two
logical lengths in rows are `2^b_bc` and `2^(m_s−2)`. Each face occupies
the larger length. Zero-fill the shorter face after its logical rows.
Use `crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::for_image_words`
even for an empty image. Keep its minimum region all zero. Map image
word `u` relative to the image start to row `floor(u/4)`, word `u mod 4`.
Absent words are zero. For either face let `o` be
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::face_offset`.
Put half `h` of row `i` in cell `2(o+i)+h` using the trace bit order.
An absent image **request** gives that face zero application weight.
It changes neither the key nor the stored image. Reject omission of a
required request.

At key creation take `μ_s` from
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::packed_variables`.
Use `μ_enc=max(5,μ_s)`, appending zero cells after both faces up to
`2^μ_enc`. This proposed minimum leaves room for the private entrance.
Commit the table at the private trace's width
(`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::private_static`),
not at the clear width of `Schedule::static_table`: fix `k=3`, `l=8`,
`K=D=2^(μ_enc−3)` and `n=8K`. A ZK key has its own static slot (S7), so
the clear static root and clear proofs keep their bytes. Neither the
trace horizon nor its schedule can change this width, and a trace row
whose level 0 does not fold 3 variables refuses a committed ZK key. Use cell `l s+u` as coefficient `s`
of lane `u`. At position `x` hash the evaluations at `β(x)` in
increasing lane order with the clear static leaf and node rules under
the key suite. Store leaves in increasing `x` order. Require the
trusted key to bind all padding.
No private tag, samples, overflow, mask or suffix applies.

For a face tensor use the coordinates of
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::embed`
on its logical dimensions. The packed point is the half coordinate,
the face row point, zero coordinates up to the common row width,
then the face selector (bytecode zero, image one). Append zero
coordinates to `μ_enc`. Multiply its cell equality weight by the low
column bit selector below. For a linear combination inject each
logical weight at its mapped cell and bit, zero elsewhere. Use S3's
packing reduction even for a single requested face.

The key fixes the static commitment identifier, geometry, entrance
(width, padding and lane order) and root. These must match at every
execution size and horizon. The planner selects the static query mode
and sampled count with the rest of the opening schedule. Both may
differ between rows. Search sampled counts `0<Q<n` and exhaustive
mode subject to certification and the size ranking above.
For exhaustive mode use `Q=n`, visit every position once in order
without a position grind or squeeze, and charge all leaves and no
siblings. Only this trusted source permits that mode.

**Arithmetic input.** Import presence and dependencies from
[S5, Commitments and draws](zk-bitz.md#commitments-and-draws).
Require complete trace answers before prime selection and complete
auxiliary answers after `theta` and before any exponent draw.
Use [S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening)
for the logical extent, relative offsets and hosted binary reads.
Authenticate even a quotient-only source. Put relative auxiliary bit
`o` in main cell `floor(o/128)` at bit `o mod 128`. Virtual zeros
need no opening.

Map S5's `X0` through the original record placement. For `P0` add
the relative pad bit offset to `integer.start` in logical space and
to `W` in the packed stream. Require the complete S5 binary inventory
in [S2, Send inventory](zk-pads-and-residual.md#send-inventory).
For an unaligned span at relative bit `o` use `Σ_i w_i eq(t,o+i)` at
the hosted point `t` with S5's piece scales. Extend by zero outside the
span. Here `eq(t,i)` is the product of `t_j` for set bits and `1+t_j`
for unset bits. Never apply a second binary pad to a prime endpoint.
Finish the binary residual before the one opening.

#### Checked equations and packing

`crates/binary-jolt-verifier/src/commitment.rs::LinearOpeningRequest`
already pairs `crates/binary-jolt-verifier/src/commitment.rs::OpeningRequest`
with an ordered list of equations,
`crates/binary-jolt-arith/src/linear.rs::LinearEquations`. Each equation has
a public target, and each term names a commitment, its domain and dense,
sparse or tensor weights. The clear scheme rejects a nonempty list. Check
that list against the following requirements and extend it where it falls
short. Each equation has an obligation ID, typed
terms and a public target in `F`. A term gives the commitment instance,
logical domain, coefficient layout (packed bits or native fields), span
and public weight evaluator. The evaluator supplies individual weights
and the matching multilinear extension at a folding point. Allow dense,
sparse and factored weights, including arbitrary native weights over the
application region. Derive the list from the checked replay. No indices
or weights come from an unchecked prover list.

Import the ordered list, including the entire residual suffix, from
[S2, Opening contract](zk-pads-and-residual.md#opening-contract).
For a cut import the equality list from
[S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate)
instead. Preserve derived terms, constants, pad coefficients and
structural zeros. Only the verifier appends the following checks.
An imported affine row with terms `a` and constant `b` is the equation
`⟨a, p⟩ + b = 0`, so its target is `b`. The stages register the trace's tensor
read as one stage obligation, produced by the last tape event when the stages
form the trace claim. A committed program's static reads are obligations too,
in stage order. The lookup obliges its private `H(r)` as a weighted read of the
bytecode face at its point `r`, with the halt table's lane coefficients, before
the stall host's exit. The face claims follow the trace read, bytecode before
image.

**Physical padding.** At each use enumerate the initial private sources
in source order. Use flat physical cell indices `t=l s+u` before folding.
Mark as padding the unoccupied part of each main block up to `l K`
and the unused high bits in the last cell of the combined shape and
integer stream. For advice count the capacity bits as occupied, even
when the logical word extent rounds up. For a boundary count its full
logical extent including constrained zeros. For the certificate mark
the entire main block. Exclude static preprocessing, virtual zeros,
projection gaps, transform extension and later folds and joins.
In particular the main padding interval in bits is `[b_main,128 l K)`.
Here `b_main` is `128 C` for trace or certificate, the advice capacity
in bits, or the imported logical bit extent for auxiliary or boundary.
Only the trace can have the additional interval. For `s=W+J_bits`
with `s mod 128 ≠ 0` it runs from bit `128 l K+s` inclusive to
`128(l K+ceil(s/128))` exclusive.

Partition the marked coordinates into maximal runs of whole cells and
maximal runs of bits within each partially filled cell. Skip empty runs.
Use a reserved verifier ID `Padding(source ordinal, unit, start, m)`
with the zero-based index in the full source list (including static),
unit Cell or Bit, length `m` in that unit and absolute start `t` or
`128t+j` respectively. Append one zero-target equation per run in
increasing physical bit address within each source. A user term
or ID cannot name these spans, even with zero weight. Reject overlap,
omission, splitting or a change of unit.

For each run use `h=ceil(log2 m)` fresh independent field draws `z`
in low-variable order. Give local index `i` weight `eq(z,i)` for
`0≤i<m` and extend by zero to `2^h`. A singleton has weight one and
no draws. Use a native field weight on a whole cell and a packed bit
weight on a partial cell. Charge `h/q_F` for the polynomial identity
and count the draws and weight evaluation.

**Padding fixture (computed from the layout).** Take a synthetic
one-sheet trace alone with `log_T=15` and `(W+J_bits) mod 128=127`. Write
`t*=2^17+floor((W+J_bits)/128)`. Require exactly these additional
equations and draws before the joint weights.

| ID | Coordinates and weights | Padding draws |
|---|---|---:|
| `Padding(0,Cell,2^16,2^16)` | Cell `2^16+i` has `eq(z,i)` for `0≤i<2^16` | 16 |
| `Padding(0,Bit,128t*+127,1)` | Bit 127 of cell `t*` has weight one | 0 |

Check planned IDs, source identities, modes, ranges, dimensions, term
order and counts before drawing. Bind all public targets, including
derived targets, under S7. The sole finalizer draws one vector of fresh
independent uniform field weights, one per equation, **once**. Apply
each coefficient to both sides. Keep zero coefficients. Combine by
coordinate without disclosing any partial sum. No stage draws this vector.
Later packing and level challenges serve different checks. Consume the
list and source permits on entry and issue a completion token only after
the last check. Reject unopened, repeated, reordered, unexpected or
unfinished obligations. Only the clear adapter accepts an empty list.

**Bit weights.** Use `β_j` to lift bit `j` of a word. Address each
Boolean coordinate before applying placement. The first seven column
variables select `j`, the eighth selects the half and higher variables
select the global row. For a tensor read with column point `c` and row
point `v` the coefficient at cell `2i+h`, bit `j` is

```text
eq(v,i) eq(c[0:7],j) ((1+c[7]) if h=0 else c[7]).
```

For a column claim use the corresponding selector. For a growth partial
fix the low column and retain the half factor. Include sheet selectors
and zero extensions before combining. Do not apply the clear bit
transpose to padded columns. Its linearity is only over the binary
subfield.

- Import the logical reads, shifts, constants and weights from
  [S4, Public weights and hidden products](zk-hidden-shape.md#public-weights-and-hidden-products)
  and [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order).
  Apply the physical map after evaluating the logical index. Keep
  hidden products in S2 and retain pads even on empty reads.
- For [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice)
  use the static linear combination in committed mode and local
  computation in public mode. Never open at a hidden bytecode index.
  Map full-capacity little-endian advice words from the scheduled
  initial RAM range to the start of the advice source. Give other
  words zero read weight. Require the private prefix and applicable
  guest checks.

**Packing reduction (P3).** Use *Sumcheck bit packing*, Figure 2 and §4.1 once on
the combined equation. Write it as
`Σ_(i,j) R[i,j] d_j(X_i) + p_Y = Y_hat`. The `X_i` are packed cells
across all sources, `d_j` extracts basis bit `j`, and `p_Y` is the
entire native linear form, including every pad term. Neither `p_Y` nor
the unpadded target is sent. Let `Tr` be the absolute binary trace.
Use the dual basis `Tr(α_j β_h) = [j=h]`, require `d_0(1)=1` and
take `ρ = α_0`, of trace one. The instance commits fresh uniform
`t_1,…,t_127,r_b` and `b_b = r_b²` in that order. Set
`t_0 = Σ_(j>0) β_j t_j` implicitly.

1. Put `Q[i,k] = Σ_j d_k(R[i,j]) α_j` and `c_k = d_k(Y_hat)`.
   Send and bind, for increasing `k` from 0 through 127,

   ```text
   U_k = Σ_i Q[i,k] X_i + α_k p_Y + ρ c_k + t_k² + t_k.
   ```

2. Reject unless `Tr(U_k)=0` for every `k`. Draw independent uniform
   `δ_k`, set `γ_k = δ_k²`, and bind `A = r_b + Σ_k δ_k t_k`.
3. Draw independent uniform `η` after `A`. Prove the second equation
   below plus `η` times the first as one field equation.

   ```text
   A = r_b + Σ_(k>0) (δ_k + δ_0 β_k) t_k
   Σ_k γ_k (U_k + ρ c_k) + A²
     = Σ_i (Σ_k γ_k Q[i,k]) X_i + (Σ_k γ_k α_k) p_Y
       + Σ_(k>0) (γ_k + γ_0 β_k) t_k + b_b
   ```

The final weight on a packed region at point `z` is
`Σ_i eq(z,i) Σ_k γ_k Q[i,k]` in its local embedding. Compute this
by summing the public tensor or tile contributions at their physical
indices. Keep the native term on its own coefficients. Never commute
`d_k` with a field-valued fold. Charge the actual evaluation algorithm,
including any dense scan. The verifier evaluates the main weight's extension
by a dense scan over level 0's main coordinates. P3 must justify the combined correlated forms
and the two-half and arbitrary-span implementation. The paper treats
a hidden target explicitly. Its independent-pad hiding hypothesis alone
does not establish this joint case. The proposed independent-challenge
loss is at most `2/q_F` before grinding (unreviewed outside analysis).
Check it for adversarial bridge cells, including `b_b ≠ r_b²`, and
charge the joint draw separately.

#### Opening event order

Use this order for the prover, both verifier paths and the planner.
A **site** runs its one scheduled grind immediately before its draw
group. A zero difficulty has no grinding action. Draw fresh independent
uniform field elements in the order written unless a restriction or
position rule applies. Complete retries within the draw, without
another grind. Use [S7, Opening sites](zk-formats.md#opening-sites)
for every event's encoding, label, window, nonce and absorb. No other
grind or draw occurs. Use the source order above even when commitments
were made in another order. A field whose length a draw fixes is
validated when it is read; the three proof forms (owned, counted and
ordered) may report different errors for the same malformed proof, and
each refuses before any transcript effect that follows the malformed
field.

1. **Submission.** Finish all binary residual checks or certificate
   equality messages. Validate the complete list and spans. For each
   padding run in list order use one site for its point if `h>0` and
   none otherwise. Then bind the complete target vector in list order
   under S7's opening event. Use one joint site for all equation
   weights in that order, including one per padding equation.
2. **Packing.** Bind the `U_k` vector in increasing index order and
   check `Tr(U_k)=0` for every `k`. Use one site for the `δ_k` vector
   in that order. Bind `A`, then use one site for `η`. Form the
   packing claim. The `η` site is the bridge grind.

   Every site of steps 1 and 2 takes the difficulty that the generated
   schedule gives it, and a positive site carries one nonce immediately
   before its draw. At `t = 1` the generated level-0 difficulties are 0
   for the samples, 5 for the cell padding, 3 for the bit padding, 0 for
   the joint weights, 1 for `δ`, 1 for `η` and 7 for the entry. The
   opening section of that row therefore holds the cell-padding nonce,
   the bit-padding nonce, `U`, the `δ` nonce, `A`, then the private
   opening, which starts with the `η` nonce.
3. **Entry.** Bind all current private `μ` claims in source order.
   Use one entry site for the entire group. At the initial entrance
   draw `γ` then nonzero `ε` separately for each private source in
   source order. Static contributes no claim or draw here. At each
   subsequent entry draw one `λ` for the entire predecessor list,
   then `γ` and nonzero `ε` for the new tree. Use every retained sample
   once per opening without drawing it again.
4. **Folds.** In each of the `k` rounds bind `(u_0,u_2,e_0,e_1)`,
   then use one site for `(a,b)`. Multiple sources share the aggregate
   record and pair as specified in Joint entrance. The static fold
   uses only `a`. Compute overflow now but send it only in step 5 or 6.
5. **Nonfinal transition.** Use exactly one of the transition forms
   below. Neither has a prefix or set word. Use
   [S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order)
   for their distinct frames. Bind fields in the following order
   (ordinary transition from the unreviewed outside analysis, P2).
   - **Ordinary.** Bind the next private root, then the predecessor's
     `h_0,…,h_(k−1)`.
   - **Joined.** Bind the single joined root, then one complete
     `h_0,…,h_(k−1)` vector per private predecessor in source order.
     Static contributes no overflow fields, even as placeholders.

   In either form draw `z_1,z_2` then `J` in row order with the matrix
   retry rule above. Bind `y_1,y_2`. These sample draws have no grind,
   as for a private standalone root. No positions intervene. Now run
   the position procedure below for each predecessor in source order,
   including static. Return to step 3 with the new tree.
6. **Final level.** Bind the last overflow in increasing index order,
   then `μ_star,e_star`. Use one site for the restricted pair
   `(a_star,b_star)`. Bind `m*` in increasing coefficient order,
   then `h_star`. Run the position procedure for this tree, including
   mask reconstruction. After authentication, close low variable first.
   In each scalar round bind `(u_0,u_2)` then use one site for `a`,
   including the terminal round. Check the final product and exact
   consumption before returning success. The owned and counted forms
   enforce exact consumption themselves; the ordered form reads exactly
   the opening's fields, and the verifier that holds the stream checks
   that its section ends there. A one-level proof goes directly from
   step 4 to step 6.

**Position procedure.** For each sampled tree use one site for one
call to `crates/binary-jolt-verifier/src/whir/challenge.rs::draw_positions`
with that tree's `Q`. Apply the position rule in
[S7, Opening sites](zk-formats.md#opening-sites).
Project each word onto its low `d` bits, sort and deduplicate only
after the full draw. For exhaustive static use the enumeration above.
Read the distinct leaves in ascending order and verify the canonical
multiproof before moving to the next source. Infer leaf and sibling
counts and reject discrepancies. Path hints never enter the transcript.
Use the same position order for the next entry's powers of `λ`.

#### Affine opening at a private level

The following single-source rules, including all mask weights and
challenge restrictions, come from the **unreviewed outside analysis** (P2). Start
with the packing equation, represented by a public target `σ` and a
weight vector `w` in coefficient order. Extend the input weights by zero
on new randomness. Maintain `σ = ⟨w,m⟩`. For a later level start with
the previous folded claim and reshape its weights exactly like its data.

**Entry.** Let `p = 2^a` and `par(u)` be the sum of the lane bits in
the binary subfield. In each lane the mask weight `ω` vanishes except at

```text
ω[u,M+p/2−1] = 1
ω[u,M+p−1]   = 1 + par(u) + [last] W_(a−1)(β_a).
```

Send and bind one `μ = ⟨Z,ω⟩` before the level entry draw. At level
zero do so after the stage and packing obligations are fixed. At later
levels first authenticate the predecessor queries. On the wire each `μ`
precedes its entry site's nonce. Where the format has a level-zero bridge
site, `μ` follows the bridge nonce. That site is the packing's `η` site: the
opening grinds it and draws `η`, and its caller forms the packing claim from
`η`, giving the verifier `σ`, the weights on level 0's carried fields and the
main weight's multilinear evaluation. At the scheduled entry site draw `λ`
if there are predecessor queries, `γ` for the samples and an independent
`ε` uniformly outside zero. Update both target and weight by the
following pairs, adding the same multiple on each side.

| Multiplier | Target | Weight |
|---|---|---|
| `λ^j`, distinct predecessor positions in ascending order from ordinal 1 | Corrected folded leaf at `x` | `X_t(x')` on predecessor vector coordinate `t < D_prev` in its new embedding |
| `γ, γ²` | `y_1, y_2` | The two private sample functionals |
| `ε` | `μ` | `ω` |

Do not charge duplicate query positions as new observations, but budget
seeds and soundness for the full draw count. Carry explicit weights on
the entire suffix alongside the main multilinear weight. In particular
the sample functional on a flat prefix is generally not a cube evaluation.

**Projection.** Put `C_z = ∏_(j<z) κ_j^−1` with `C_0=1`. Let `tz(s)`
count trailing zero bits for positive `s`. Define `N_D` by multiplication
by `X` in the novel basis and truncation at `D`.

```text
N_D(v)[0] = 0
N_D(v)[s] = C_z (v[s−1] + v[s−1+2^z]),   z = tz(s), 0 < s < D
carry(v)  = C_tz(D) v[D−1]
```

Treat a partner at or above `D` as zero. The carry multiplies `X_D`.
The projection for a non-power-of-two length cannot use `C_c` by default.

**One round.** Pair adjacent lanes low bit first. Let subscripts `e,o`
denote even and odd vectors, with projection applied separately per
remaining lane. Sum inner products over all pairs and rows. Bind four
fields before the round's grinding site and fresh uniform pair `(a,b)`.

```text
u_0 = ⟨m_e,w_e⟩                  u_2 = ⟨m_e+m_o,w_e+w_o⟩
e_0 = ⟨N_D(m_o),w_e⟩             e_1 = ⟨N_D(m_o),w_o⟩
m'  = (1+a)m_e + a m_o + b N_D(m_o)
w'  = (1+a)w_e + a w_o
σ'  = u_0 + (σ+u_2)a + u_2 a² + b((1+a)e_0 + a e_1)
```

The mask enters all four observations through `w`. Send no separate
unmasked round. Keep the high coefficients of the unprojected fold.
Equivalently start each lane with high polynomial `H=0` and update

```text
H' = (1+a)H_e + (a+bX)H_o + b carry(m_o) X_D.
```

After `k` rounds compute `h_0,…,h_(k−1)` in increasing order, where
`H(X) = X_D(X) Σ_(j<k) h_j X_j(X)`. The alignment of `D` is required
for that factorization. At a queried position fold the authenticated
lane values using `(1+a)v_e + (a+b x')v_o` in the same order. Add
`H(x')` to obtain `v_bar(x)`, the evaluation of the projected vector.
Compute `X_D` by its set bits, not a single basis factor.

**Switch.** Unless last, commit the reshaped folded message with fresh
blocks in the ordinary transition of [Opening event order](#opening-event-order).
Use the corrected predecessor evaluations at the next entry.

#### Joint entrance for several sources

Use one running claim from packing through closing. The clear
`crates/binary-jolt-verifier/src/whir/verify/join.rs::WhirBits::verify_committed`
keeps its selection between a two-source join and two recursions. The
following is a proposed synchronized entrance for M5, subject to P2 and
fresh certification. `crates/binary-jolt-verifier/src/whir/verify/private.rs::PrivateTrace::open`
and `crates/binary-jolt-pcs/src/open/private.rs::open_private` build it
for private sources and at most one trusted static table. A committed
row under the experimental policy joins its trace with its key's static
table, and release refuses it with `AdmissionError::JoinUncertified`
until a joint certificate covers it.

1. Require a common entrance width `k` for the sources. Each private
   source has its own `K,D,n,Q` and a nonfinal layout. Fix the static
   entrance from the trusted key independently of execution size. Use
   its unshifted domain and trusted scalar fold with the shared `a`,
   no sample pads or mask, and zero overflow. Reject an incompatible
   key or geometry. A source cannot terminate separately.
2. Use the shared entry site of [Opening event order](#opening-event-order).
   Add the weighted sample and mask equations to the **aggregate**
   packing equation. For each common round sum the four fields across
   all sources before sending them. Use zero for the static correction
   fields. Draw one pair and update the single claim and each source's
   local vectors. Never send a source's accumulated target.
3. Concatenate the folded main vectors in source order, zero-extend
   to the next supported power-of-two main capacity, and concatenate
   all folded suffixes in the same order as the new carry. Use the
   identical injection for old weights. Give the new padding zero
   inherited and predecessor-query weight. Include it in the new main
   sample. P2 must show that ignoring those slots on extraction preserves
   the source relation. The new root is private even
   when one input was static. Use the joined transition in step 5.
4. Authenticate each source's positions against its retained root.
   Correct each private query locally. For a static query use the scalar
   fold at its own unshifted point. Its query weight on embedded static
   coordinate `t<K` is `X_t(β(x))`, zero off that main vector.
   At the next entry enumerate query equations by source then distinct
   position, with one consecutive power sequence. Scatter each query
   weight only onto its source's main and suffix slots. Include the
   join's own sample and mask claims. Continue with the ordinary private
   recursion. A lone trace skips this entrance and uses its own schedule.

The implementation takes these readings. The supported main capacity
is the least power of two at or above the sources' message rows, and
`crates/binary-jolt-verifier/src/whir/lanes.rs::PrivateJoin::new`
refuses a tail of any other main size. A join has at least two sources
and at least one common round. The join's bridge, entry and round sites
come from its own `JoinSites`, and its tail has no bridge site. The
join's wire has the ordered stream form only, in the event order above,
followed by the tail's ordered opening. The static source's schedule is
`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::static_entrance`
of `μ_enc` variables at the trace's width under the row's query rule, and
the opening refuses a
key whose `μ_s` differs from it, so a key with `μ_s < 5` cannot enter until
the key carries the padded commitment. The static source sends no mask
claim, draws no `γ` or `ε`, and sends an empty overflow. It folds by each
common round's `a`, and its leaves authenticate under the clear rule at
level 0 with no tag.

Until generated joined-site records come with the joint certificate, a
committed row derives its join's sites from its trace schedule
(`crates/binary-jolt-verifier/src/whir/synthetic_schedule.rs::Schedule::committed_join`).
The join's bridge, entry and round sites are the trace's level-0 bridge,
entry and fold sites. The tail's entry is the trace's first transition, so
the tail's later sites are the trace's later sites. The experimental policy
admits a committed row only when every requested trace exponent has a
level-0 width of 3 and a second level
(`crates/binary-jolt-verifier/src/admission/descriptor/component_map.rs::joins`).
This derivation is experimental: release keeps refusing committed rows.

Require certification of shared challenges, including the simultaneous
candidate lists, static consistency, extra zero padding and all source
queries. Do not reuse a single-source error for a sum of records. If
no compatible certified join exists, reject that combination. This
restriction applies to a private auxiliary source even if it contains
only quotient bits.

#### Affine base case and closing

At the last private level use the following rule from the
**unreviewed outside analysis** (P2). Let `m_f,w_f,σ_f` be the folded vector, weight and
target. Bind the last overflow and two scalars
`μ_star = ⟨m_star,w_f⟩` and `e_star = ⟨N_D(m_star),w_f⟩`.
After the additional grinding site draw a uniform pair `(a_star,b_star)`
by rejection. Require `a_star ≠ 1`, `b_star ≠ 0` and

```text
a_star/b_star outside
    S_ceil(log2 D) ∪ L_last ∪ {1/b_j : a_j = 1 and b_j ≠ 0}.
```

Here `(a_j,b_j)` are the last level's ordinary fold pairs. This also
excludes `a_star = 0`. Bind the following vector and scalar before
drawing final positions.

```text
m* = (1+a_star)m_f + (a_star I + b_star N_D)m_star
h_star = C_tz(D) m_star[D−1]
```

For each distinct position read the ordinary lanes and compute `v_bar`.
Reconstruct the missing mask evaluation before verifying the **same**
leaf and path.

```text
g(x') = (P_(m*)(x') + b_star h_star X_D(x') + (1+a_star)v_bar(x))
        / (a_star + b_star x')
σ* = (1+a_star)σ_f + a_star μ_star + b_star e_star
```

Reject an invalid denominator or path. A zero denominator cannot occur
after the restricted draw of `(a_star, b_star)`, but the verifier still
rejects it with a typed error. No `g` evaluation travels on the
wire. Subtract `⟨m*[K:D],w_f[K:D]⟩` from `σ*`. Run the book's scalar
closing rounds over the `c` main variables of `m*`, sending only `u_0,u_2`
and using the round update with `b=0`. At the resulting point require
the final target to equal the product of the multilinear evaluations
of `m*[0:K]` and `w_f[0:K]`. Compute the weight from the entire recorded
fold history. A scalar close over the already masked vector is distinct
from folding a sampled private tree. Reject an unfinished stream.

#### Flat continuations and a later root

Version 1 rejects these roles. Restrict the first flat profile to
[S6, Certified continuation profiles](zk-continuations.md#certified-continuation-profiles).
Require the profile and binding checks in
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats).
Import the roles, table maps, local requests, seals, projected points,
identities and equality equations in the order specified by
[S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate).
Each chunk has fresh trace, pads, residual, bridge, opening randomness
and any auxiliary source. The static program key is reusable public
preprocessing. Put boundary bit `o` in cell `floor(o/128)` at bit
`o mod 128` of its own source. Compare logical data including required
zeros. Exclude physical extension and opening randomness from equality.

The **certificate is a fresh instance**. Use the layout above at the
smallest feasible sampled capacity. Require the independent standalone
commitment and complete answers in their own session before the first
equality challenge. Apply the same packing reduction and sole finalizer
to S6's ordered equations and the physical padding checks. The
certificate cannot access a chunk's pad region.

**Two permits.** Each boundary copy opens in its adjacent chunk and in
that cut's certificate only. Keep the original tag, nonce, root, matrix,
points and answers. Before computing the original boundary root, create
two independent first-level masks of `l p` fields each at that commitment
event. Its total is `l(2p+r)+2` fresh fields for both uses together.
The adjacent chunk consumes the first. The cut certificate consumes the
second. Use the disjoint mask streams in
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding).
Neither opening creates a replacement mask or new seed block
for this identity. For a candidate nonfinal entrance use the ordinary
`M,p` and put the second block at `M₂=up(M+p,2p)` in each lane.
Set `B=up(M₂+p,pow2ceil(r+k))`. Use the entry weight with the selected
block start in place of `M` and zero weight on the other block.
Use fresh packing cells in the respective instance, independent later
roots, masks, folds, entry and position draws under separate session
domains.

For pricing, reserve `r_lo = Q_local + Q_cut` low seeds and `2k`
high seeds per lane before rounding. Use `r = up(r_lo + 2k, pow2ceil(k))`,
with the same `k` and nonfinal entrance on both uses. Require
`Q_local + Q_cut < n`. Never deduct expected overlap. This is a proposed
lower search budget for the two-use proof, **not a certified seed count**.
P2, P7 and P9 must account jointly for the shared samples, both mask
claims, both affine projections and overflows, packing, query coincidences
and both tails. Keep this route disabled until the proof fixes the
sufficient count and layout.

Price both variants from [S6, Boundary PC and register choices](zk-continuations.md#boundary-pc-and-register-choices).
Include the digest, incremental Keccak, link and padding work for the
hash variant. Its private state salt is unrelated to WHIR leaves.
For WHIR state include the additional standalone identities, local
and certificate queries, masks, overflow and equality sends. Use S7's
package prices and include nonce and joint path changes.
Charge retained state until the second opening. For the later last-node
route use one fixed committed node profile over private clear children,
with its own bounds, certificate and P8 review.

#### Catalogue and certification

Use [S7, Identifiers and ownership](zk-formats.md#identifiers-and-ownership)
and [S7, Catalogue and generators](zk-formats.md#catalogue-and-generators).
Keep ZK rows disjoint inside the current epoch and leave reserved
sets disabled until certified. Pass explicit, disjoint ordered lists to
generators, searches, checkers and the auxiliary selector. An integration
experiment appended trace set 11 to the clear catalogue with set 5's rate
and shrink pair (1, 2) and left the checked-in tables unchanged. Lean
generation then failed on the unknown set, 10 of 42 planner tests failed,
and the schedule drift check rejected the old manifest. A fresh generation
into separate outputs succeeded and left all 5,376 committed selections
and every old trace slot unchanged. Verifier tests that compare against
hard-coded sets also failed.
Keep clear unkeyed static and snapshot tables separate too. Project only
checked ZK definitions into base admission and compare the projection
with the downstream catalogue. Keep source freshness hashes current.

**Search inputs.** A nominal rate `2^−r0` sets `d_0=c_0+r0`.
Ordinary shrink `s` sets `d_next=d−s`. The actual input rate is
`D/n`. Start with these rate families, derived from source and
S5. They are candidate inputs for new IDs, never permission
to use a clear ID.

| Role | Nominal rate and shrink to search | Entrance and transition |
|---|---|---|
| First trace set | `1/2, 2` | Private affine, ordinary switch or synchronized join |
| Trusted static | Fixed by Static input above | Key-fixed scalar entrance only, then private join |
| Advice | `1/8, 1` | Private affine to join |
| BitZ auxiliary | Import [S5, Planner and admission](zk-bitz.md#planner-and-admission) | Private affine to join even for quotient alone |
| Private join | Search the trace rate and shrink pairs in S7 as new ZK candidates | Reset the domain from the joined main capacity, then ordinary switches |
| Later boundary, certificate and last node | Search separate profiles over the same rate families, subject to S6 and the two-use bound | Boundary entrances join locally and at the cut. Certify the certificate and node tails separately. |

For every role, source size and transition publish a record with its ID,
suite, model, placement and schedule versions, logical and padded dimensions,
rate, shrink or reset, encoding and tag rule, `k,c,d,K,n,carry,A_used,M,p,B,r,D,E`,
fold form, sample count, `Q`, agreement thresholds, list bounds, interpolation
witnesses, all grinding bits and retry caps. Include closing rounds, permissible
predecessors and successors, source maps, byte ceilings, expected bytes,
work, memory and the error ledger. Store actual dimensions for each rate.
For set 128's single public RV64I trace, version 1 names a record by
`(set, role, mode, t, level)`, where the role is the opening role `trace`, the
mode is `general` or `advised` (the carry law's mode) and `t` is `log_T`, and lists its permissible predecessors and successors by these IDs.
Its logical and padded dimensions are `log_T+1` and `μ` variables at level 0
and `k+c` at a transition. Its level-0 carry is provisional: version 1 takes it from the
verifier's private trace carry law, which stays provisional until S4's hosts are
recounted, and the records are regenerated when that law is fixed. On Single
bits `[64+n_bc, 64+n_bc+T)` of the logical shape stream hold the stall column `p`, and the
Classes range of `(1+t) A_t` bits follows them. Until S4's other shape columns exist, the rest
of the shape cells is zero, and the carried fields past the listed contents are zero. It writes
the encoding `coset-32` (lanes on `β_32 + S_d`), the tag rule `leaf-trace`
(the private leaf tag with the trace object and side zero), the fold form
`affine`, or `affine-base` where the level draws the base pair, and the
model `none` for a row without integer extensions.
A record has two tiers of fields, checked at different points.
**Shape fields** (identity, suites, versions, dimensions, rate or shrink,
encoding, tag rule, fold form, lane values, sample counts, grinding bits and
neighbours) are complete and checked before any route, the experimental one
included. **Resource fields** (retry caps, source maps, byte ceilings, expected
bytes, work, memory and the error ledger) are complete and checked before the
release entry accepts a proof body, and before any release route.
Until the resource fields exist, the release entry refuses before it reads
the body. The experimental route serves tests: there the entry reads and
verifies the whole body
([S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order)). An unassigned record, or one whose shape
fields are incomplete, fails admission. Require the component
map in [S7, Catalogue and generators](zk-formats.md#catalogue-and-generators)
to return the fixed fields in [BitZ and source selection](#bitz-and-source-selection)
at key creation and the static query mode and count from the selected
opening row. Reject a mismatch with either source. In the numeric tie
rule compare the static query mode immediately before its query count,
sampled before exhaustive.

**Search and replay.** Enumerate candidate widths and domain sizes.
For ordinary transitions enforce `c_next+k_next=c`, `d_next<d` and
`d_next+k_next<d+k`. Validate a join reset independently against all
source spans. Search the agreement grid and bounded integer query counts
together. Version 1 searches every root width `3 ≤ k_0 ≤ 5` and ranks
by opening bytes, then grinding bits; prover time enters only through a
work ceiling, which version 1 does not set. The query bound is `2Q*`
for the least fixed point `Q*` of each candidate; the certificate
replays any chosen count, so the bound affects which row wins, never
soundness. Each `Q` changes `r,D` and the carry at the next level.
Recompute the whole suffix when one changes. Retain only simultaneous
solutions of the layout, query and security inequalities. Enumerate
rounding intervals or all counts when iteration is inconclusive. Never
accept the last iterate on a cycle. Recompute the selected witness in
exact arithmetic independent of the search.

**Affine combiner hypotheses.**
[Affine Combiners, §§1 and 3](https://opencryptology.org/2026/2863.pdf#page=3)
fix an arbitrary size-`n` subset of the field and an integer degree bound
`1 ≤ d_p < n`. Neither the evaluation set nor the degree needs a
power-of-two structure. [Theorem 4.10](https://opencryptology.org/2026/2863.pdf#page=24)
bounds mutual correlated agreement (MCA), the recovery of agreeing parent
polynomials from an agreeing affine combination, with one coordinate of
agreement loss. The normalized combination is `f+(α+βX)g` with uniform
coefficients and parent degree bounds `d_p` and `d_p−1`. This covers the
set and degree choices of the unreviewed outside analysis. It does not establish hiding or the
conditioned base-case bound.

Use `ρ=d_p/n`, `0<η<1−sqrt(ρ)`, `A=ceil((sqrt(ρ)+η)n)`.
For positive integers `m,D_int` set
`M_int=min(D_int,floor((mA−D_int−1)/d_p))` as in (4.1). Require
`M_int ≥ 1`, the strict interpolation inequality (4.5) and
`B_int² > n(d_p+1)`. The paper defines the intermediate threshold
`B_int=ceil((sqrt(ρ)+η/2)n)−1`. The book's [opening argument](../docs/book/src/security/proofs.md)
also allows a free threshold. For that version check
`d_p+1 < B_int < A` and the same strict square inequality. Record which
argument applies. Do not attribute a free threshold to the theorem's
literal statement. Replay (4.13) with
`crates/binary-jolt-planner/src/bounds.rs::affine_mca_at`.

**Phase checks.** Keep the existing clear certificate unchanged.
Reuse its Johnson list formula, finite MCA calculation, position sampling
law, scalar closing checks and book composition rule where their hypotheses
hold. Rebuild all ZK phase errors and the complete proof certificate.
The private opening charges below come from the **unreviewed outside analysis**. P2 must justify them before release.

- At an ordinary affine level use `d_p=D+k−1` and
  `A0²>n d_p`. Require `A0+k<n` and room for the additional last
  threshold. For round `j` from zero set `A=A0+j+1`. Charge
  `MCA(n,d_p,A)+(1+2 L(n,d_p,A−1))/q_F`. Here
  `L(n,d_p,t)=floor(n(t−d_p)/(t²−n d_p))` under the strict Johnson
  test. Include the exceptional normalization line `1+a=0` and the
  claim residuals.
- At the base case use an additional affine check at degree `D` and
  agreement `A0+k+1`. Account for the exceptional line and the claim
  and overflow residuals, `1 + 2L` units, as at an ordinary level.
  Multiply the unrestricted error bound by `q_F² / |U_star|`, where
  `U_star` is the allowed pair set above.
  Compute its size or a conservative lower bound including the whole
  forbidden union. Do not round the factor to one.
- The far-agreement threshold is `F_far=A0+k−1+[last]`. Charge
  `(F_far/n)^Q` for sampled positions. For sampled static set
  `F_far=K−1`. Exhaustive static checks every position and has no
  sampling miss. Require the trusted consistency proof in either mode.
  Price shared rounds against all branches.
- For separation of the sampled main, carry and pad tuples use
  `choose(ℓ,2) max(((N−1)/q_F)²,1/(q_F²−1))` for a list of size
  `ℓ`. Require the applicable unground sample bound, including the
  stricter `2^-176` canonical commit-session bound where used
  (computed from `crates/binary-jolt-planner/src/phases.rs::COMMIT_SAMPLE_ERROR_BITS`).
  Prove that ambiguity on unsampled mask and seed coordinates cannot
  change the extracted relation.
- For a single-source entry with discrepancy degree `ν` check the
  proposed `max(ν+2(ℓ−1),2ℓ)/q_F` bound including nonzero `ε`.
  Do not assume it covers the joint entrance. Charge equation batching,
  packing, padding, every sample and query batch, the joined list and
  the static contribution under the actual challenge sharing.
- For every phase require `error × 2^−g ≤ 2^−128` within the site caps.
  Recompute the composition at the certified query and verifier-work
  endpoints, including terminal grinding. Require at least 127.133 bits
  average security as in the book. These
  are soundness checks, separate from the hiding account.

**Per-site certificate.** Generate a record for each draw group in
[Opening event order](#opening-event-order), including unground samples
at standalone commitments, and for each exhaustive static check. Key
it by catalogue revision, role, session, source group, level, phase and
round or run ordinal. Require exactly one record per occurrence. Include
the following inputs and outputs.

| Record part | Required evidence |
|---|---|
| Relation and draws | Ordered source and predecessor maps, requested spans, equation IDs, packing and entry terms, powers, support and retry rule per draw. Identify which branches share the same draw or grind. Include static mode and all applicable use counts. |
| Discrepancy | Name the checked relation, challenge variable or group and reviewed rule for the discrepancy degree `ν`. Record that rule's inputs, degree and any separate residual or mask error units. Include the packed bit and native forms, padding lengths, sample powers, predecessor query powers and joined injection wherever used. |
| Candidate lists | Per source record the code length, actual degree bound, agreement threshold, strict Johnson test, list rule and size `ℓ`, plus applicable interpolation or trusted-static witnesses. For shared draws include the reviewed simultaneous list rule and result. Distinguish parent, entry and base lists. |
| Error and resources | Record the conditional support size or certified lower bound, forbidden sets and overlaps bound, trial limits, phase formula, unground error, difficulty, site cap, adjusted error, composition inputs and work ceilings. Include the base-pair restriction, nonzero mask draw and invertible matrix where used. |

The checker reconstructs the event list and inputs from public shape,
layout and ordered equations. It uses worst-case public counts including
all predecessor draws, never a proof's realized collisions. It reruns
the specified Johnson, interpolation and phase checks with exact
arithmetic, checks the caps against the admitted policy and recomputes
the composed bound. For any tighter bound require an independently
checkable witness. A field may be inapplicable only when the checked
phase rule omits it.

The checker must obtain the degree and list rules from independently
reviewed, versioned P2 and P3 records for the precise relation and
challenge sharing. Recompute their outputs from the reconstructed
inputs and compare every field. **Reject the phase** if a required rule
is missing, has different hypotheses or cannot be replayed. In
particular neither a claimed `ν`, a product of individual list sizes
nor the recertification experiment's assumptions below authorize a packed, later or joined entry.

**Reproduction targets.** At the ordinary pad counts the recertification
experiment reproduced every comparable cell of the outside analysis's
parameter table and layout using the planner's bound code and arithmetic
on the fold-rule experiment's dimensions. The construction remains
unreviewed. The next two tables give the experiment's computed values in level order. In the fold column `x^k`
means `k` repetitions of `x` bits. These are controls for the production
planner, never a substitute for its generated records.

| `log_T` | `k` | `K` | `p` | `r` | `Q` clear → candidate | Candidate `A0` |
|---:|---|---|---|---|---|---|
| 20 | 5,5,3 | 65536,2048,256 | 16,16,32 | 240,64,60 | 226,57,48 → 228,59,54 | 93240,8740,1853 |
| 22 | 5,5,4 | 262144,8192,512 | 16,16,32 | 232,64,48 | 221,57,39 → 222,57,41 | 371568,33487,4700 |
| 24 | 5,5,4,4 | 1048576,32768,2048,128 | 16,16,16,32 | 224,64,44,40 | 217,57,39,30 → 217,57,39,34 | 1485220,134087,17113,3026 |

| `log_T` | Entry bits | Fold bits by level | Position bits | Base bits |
|---:|---|---|---|---:|
| 20 | 9,9,8 | `9^5 / 8^5 / 7^3` | 16,16,13 | 7 |
| 22 | 9,10,8 | `9^5 / 9^5 / 9^3,8` | 18,16,14 | 8 |
| 24 | 9,9,9,8 | `9^5 / 8^5 / 10^4 / 8^4` | 20,16,14,12 | 8 |

For these inputs the experiment computed zero grinding bits at each OOD site and
one per scalar closing round except four at the terminal site. The old
`A0` fails the enlarged Johnson test at all levels at 20, at level 2
at 22 and at level 3 at 24. Do not copy a clear row even where that
test still passes.

**8,192-pad control.** Use the experiment's computed first-level query counts
**230, 222 and 217** at 20, 22 and 24. These correct the estimates
229 at 20 and 218 at 24 of the unreviewed outside analysis. The experiment found no
interpolation witness in the search for 229 at 20. At 24 it found
a feasible 217-draw row. The corresponding first-level `A0` values
are 93,461, 371,748 and 1,484,745. The experiment computed `B=K+512` at level
zero and `A_used=24` instead of 16 at level one for all three sizes.
Level zero also changes its site bits: at 20 it uses five 8-bit folds
instead of five 9-bit folds, and at 24 it uses five 10-bit folds and a
10-bit entry instead of five 9-bit folds and a 9-bit entry. All other
site bits, including those at 22, stay as in the ordinary table. Later
aligned lengths and query counts stay fixed. Byte totals alone cannot
verify the site bits: the two controls' totals differ at 20 (248,546
versus 250,005 bytes, a 1,459-byte gap) and coincide at 22 and 24.

**Production planner work.** The experiment assembled the calls outside the
production schedule. Replace the power-of-two length assumption in
`crates/binary-jolt-planner/src/levels.rs::Level::big_k` and
`crates/binary-jolt-planner/src/levels.rs::final_degree` on the ZK
path with separate main and actual lengths. Use the exact sampled
prefix length in separation and entry calculations. Add an affine
base-case variant to `crates/binary-jolt-planner/src/phases.rs::Site`
and emit its conditioning bound, witness, grinding bits and changed
position threshold. Rebuild them in the checker.

For the experiment's controls hold `k,n` fixed. For each grid value `η_grid` in
`crates/binary-jolt-planner/src/levels.rs::etas` try
`floor(sqrt(n(D+k))) + ceil(n η_grid)` for `A0`. Require convergence,
including the experiment's computed last-level sequence `48 → 53 → 54` at 20.
The probe used entrance degree 127 or the preceding draw count and
assumed zero extra mask batching units (unreviewed outside analysis).
It checked the individual site targets under those assumptions. Reprice
the actual packing and joint entrance. The experiment establishes neither the
hiding lemmas nor an encoded row or whole-run Fiat–Shamir certificate.

#### Bytes, replay and grinding

Compute the joint closing price as a rational before rounding. For each
sampled root let `P(s)=(1−s/n)^Q`. Expected distinct leaves and sibling
digests follow from `crates/binary-jolt-planner/src/cost.rs::query_bytes`
(computed from source). Retain the fraction before that
function's final ceiling for S5's ranking. To reproduce the recertification experiment's byte
table only, round up the combined leaf and sibling cost per level
before subtracting the clear price.

```text
leaves  = n (1−P(1))
siblings = Σ_(h=0..d−1) (n/2^h) (P(2^h)−P(2^(h+1)))
path_bytes = field_bytes l leaves + digest_bytes siblings
```

Use S7's field and digest widths. For exhaustive static substitute
`leaves=n` and `siblings=0`. The final reconstructed mask lane adds
no transmitted field. Charge each root's path once per use. For sampled
trees bound it before draws by `field_bytes l Q + digest_bytes d Q`
or the tighter checked multiproof ceiling. After draws require the
exact length for the actual distinct positions.

Use [S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order)
and [S7, Opening sites](zk-formats.md#opening-sites)
for all frame and site prices. Charge one ordinary or joined transition
per switch, including its root, all predecessor overflow fields and the
answers exactly once. Outside these frames sum the packing messages,
one field per private mask claim, four per affine round (one aggregate
record at a synchronized entrance), only the last level's `k` overflow
fields, `D_last+3` base fields, two per closing round and all paths.
Count each positive grinding site once. Exclude inferred path counts
and modelled variable nonce lengths. Leave standalone commitments,
proof nonces, stage sends and outer framing to S7.
Compute separate ceilings for each component, role, certificate
and package by checked sums. Record hash calls, field operations, peak
buffers, sample and draw counts, retry maxima, absorb and squeeze lengths
and every grinding input. Check before allocation and meter replay.

Require [S6, Root spacing](zk-continuations.md#root-spacing) in every
session. Apply only [S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves)
to the actual absorbed stream, including repeated identities and
transitions. Reject a spacing violation. Include fill in replay and
permutation work only.

Require the bounded least-nonce search in
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
on every backend (unreviewed outside analysis, P6). The verifier checks
the bound and predicate without repeating losing trials. Account for
exhaustion under S1. No random starting offset or timing-dependent
winner is allowed.

#### Proof obligations and inputs to S1

One outside model reviewer proposed every argument marked as unreviewed
outside analysis, in a security review, a hiding-error account and an
affine-fold hiding argument. Require independent review of each lemma below.
Use the book's classical adaptive adversary, fixed program and trusted
preprocessing, ideal duplex permutation `ψ` with inverse access and
independent Merkle random function `S`. Distinguish interactive hiding,
hash simulation, and soundness of the compiled proof.

**P2. Interactive opening and binding.** For every admitted schedule,
public input, ordered list of true linear claims and allowed honest
challenge tape, require a polynomial-time simulator given only the
schedule, public data and weights, aggregate target, public static input
or its authenticated public view, and tape. It must reproduce the joint
distribution of all messages and queried symbols for every satisfying
private input, with statistical distance zero in the interactive oracle
model. It must supply early sample answers before later claims become
available. Extend the statement to adaptively determined weights using
only public history. Never give it a private source's individual target.
The following six obligations specialize the proposed single-source
argument of the **unreviewed outside analysis**.

1. **Queries.** Condition on the main and carried data, sample pads,
   mask and high seeds. For any set of at most `Q` distinct positions,
   require full rank of the map from low seeds to all queried lanes.
   Repeated positions return the same tuple. Establish the last-level
   joint version with the base overflow below.
2. **Mask and affine rounds.** Establish the required block isolation
   for every generalized projection through `k` folds. For every allowed
   challenge tape and nonzero `ε`, the mask map to `μ` and the four
   fields of every round has rank `1+4k`. Include `a=1` and `b=0`.
   Show independence from the observations reserved to the seed blocks.
3. **Overflow.** Show that the entire high polynomial has the distribution
   produced by running the recurrence on fresh top `k` rows with all
   other inputs zero. Require the joint distribution with the mask and
   query observations. Do not assume uniform independent overflow fields.
4. **Samples.** For every pair of points, show that the two masked
   answers are uniform given prior history and current data, jointly
   compatible with all later checks, including prime selection. Prove
   the separation and entry bounds for the sampled tuple.
5. **Transition.** Given only the folded target and corrected positions,
   show that fresh encoding hides the entire carried vector at each
   switch. Prove the same for the synchronized entrance, common rounds,
   different source lengths, shared challenges and independent queries.
   Include arbitrary auxiliary weights, repeated static keys and empty
   application support.
6. **Last vector.** Show that `a_star I+b_star N_D` is invertible on
   the allowed support, with the necessary invariant blocks. Conditional
   on the masked vector, require mask rank `2+4k` including `e_star`
   and low-seed rank `l × distinct_positions + 1` including `h_star`.
   Account for the forced `μ_star`, reconstruction of `g` and all
   scalar closing records. Require joint simulation with the earlier
   levels, including a one-level proof.

For soundness, require round-by-round extraction of one consistent
decoded application tuple for every accepting source, except with the
certified phase errors. Prove that the sample equations bind that tuple
before subsequent challenges, and that the folded query checks, overflow,
join injection and affine base case preserve the claimed relation in
both directions for honest data and backwards for extraction. Cover
arbitrary values in ignored physical slots, the restriction on the base
challenge, and a malicious mask row committed in the last tree. Combine
this with Merkle binding and S1's Fiat–Shamir argument. P1, P4 and P5
receive the decoded coordinates and their checked relations.

**P3. Packing.** Show that the combined bit and native equation implies
an accepting packing transcript for honest data. Conversely bound
acceptance when the extracted bits or pad terms violate that equation,
including adversarial bridge cells. Establish a simulator for the
trace-zero messages and linearized square response conditional on the
public history. Prove that substituting the combined native form for
the hidden target pad, with correlations from S2 and S5, preserves the
distribution and that the sparse and factored evaluators equal the
dense bit weights. Account for the joint draw and both packing challenge
groups. The target is zero interactive hiding error (unreviewed outside analysis).

**P9. Unopened leaves.** For every single-use private tree and permitted
challenge tape, condition on all non-hash observations, including every
opened tuple, fold, carried seed observation, overflow, sample, packing
response and final disclosure. For any unopened position require
conditional maximum point probability at most `2^−κ_i` for its tagged
leaf payload, where `κ_i = 128(2^k_i−k_i−1)` bits (unreviewed outside analysis).
Include the bundled final mask. The minimum at `k=3` is 512 bits,
computed from that proposed bound.
Do not import a stronger entropy estimate from another seed layout.

Show that after simulating the duplex, the side information satisfies
the independence hypothesis of ZOOK Lemma B.2. Replace unopened leaf
digests by uniform strings, compute internal hashes consistently and
then substitute P2's simulator. Bound adaptive queries before and after
the proof, including repeated tags or proof nonces and previous proofs.
A conservative single-proof candidate is
`t_S Σ_i n_i 2^−κ_i` for `t_S` Merkle queries (unreviewed outside analysis).
Its claimed estimate below `t_S × 2^-490` applies only to the example
schedules of that analysis. Use a tighter tagged bound only
after proving it. For two uses repeat the conditional statement with
**both** complete views, the union of query sets and the same identity.
P7 must supply the resulting entropy and simulation error to S1.

**P6 inputs.** For each proof, role and package supply the following
ledger to [S1, Combined hiding statement](zk-overview.md#combined-hiding-statement).
The combined calculation and release approvals remain pending. These
proposed accounting terms come from the **unreviewed outside analysis**. Use S1's
adaptive game, proof and query budgets and retry policy. Do not spend
the full hiding allowance independently at each layer.

| Contribution | Input to the combined statement |
|---|---|
| Interactive stages, covers, packing, samples, folds and close | Zero conditional on P1–P5 and the supports in [S2, Challenges and grinding](zk-pads-and-residual.md#challenges-and-grinding) and [S5, Prime-field events](zk-bitz.md#prime-field-events). Use S5's ordered support vector for the prime residual. Count every rejection and exhaustion. |
| BitZ | Import the ledger from [S5, P4 theorem required for release, Inputs to P6](zk-bitz.md#p4-theorem-required-for-release), including the limb count `L`, widths and bit count `J_bits`, S5's pad range size `B`, modulus `q`, prime draws, supports and retry costs. Count pad reduction, challenge bias and sampler terms once across the horizon. |
| Unopened leaves | Per-tree `n,k,Q`, role, tag, nonce, use count and the P9 bound. Reconcile repeated identity and nonce events across proofs. |
| Least-nonce search | The simulator performs the honest search, preserving the inspected predicate bits and programming only the remaining challenge output and hidden state at success. Target zero distributional difference. Charge actual search work and identical abort behavior. |
| Duplex programming | Supply the first-squeeze entropy `κ_root` for each session, programmed squeeze count `N_prog`, total simulator work `v_sim` and forward plus inverse query count `t_ψ`. Include repeated or public pre-states separately. |

The candidate duplex term from the unreviewed outside analysis is

```text
t_ψ 2^−κ_root + 2 t_ψ N_prog / 2^576
    + (t_ψ + v_sim)² (2^−576 + 2^−1600).
```

Justify first-squeeze entropy under the actual nonce, instance and root
order, including a root that straddles rate blocks. Never count the
same nonce as fresh twice. Charge labelled randomness expansion under
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding).
S1 must combine all terms, including aborted attempts,
and check the owner's adaptive `2^-128` target in the book's model.

### Alternatives Considered

- **Separate pad tree or another sheet.** At `log_T = 22` a join-price experiment computed with the planner
  56,573 and 57,827 extra opening bytes for joining 4,096 and 8,192
  cells. The cheapest tails opened every leaf. A mask-placement experiment gives 11,700–14,818
  extra opening bytes (one to two sheets, unsalted, planner-computed).
  At 22 one extra sheet adds 128 MiB of raw trace storage (computed
  from source in that experiment). Private input coordinates avoid that second
  tree and routine doubling.
- **Plain folding.** The fold-rule experiment found no certified scalar fold on a sampled
  untrusted level. ZOOK Lemma A.1 requires three times the permitted
  disagreements to be strictly below the minimum distance. That condition
  does not justify the Johnson schedules. Keep the affine combiner,
  including the base check.
- **Unshifted encoding or unpadded samples.** High basis factors vanish
  on part of the clear domain. The shift protects the queried positions.
  The invertible matrix covers every full-field sample pair, including
  duplicates. Neither change replaces the other (unreviewed outside analysis).
- **Leaf salts.** The design uses unsalted tagged leaves. The
  unreviewed outside analysis estimated 15.5–23.7 KiB for 32-byte salts
  across the full configuration at 22, from 496.7 to 758.6 expected
  distinct opened leaves over the trace, advice and BitZ auxiliary trees. Require P9 before admission.

### Open points

- **P2 and P9 review.** The outside affine-fold hiding argument ends with
  the verdict `proved-with-changes` and is unreviewed. Its reported machine checks cover block isolation on
  concrete layouts over a prime field and rank and base simulation over
  `GF(2^8)`. They do not establish the production-field lemmas. Require
  independent review of the six statements, the generalized projection,
  ignored slack, conditioned soundness and the full unopened-leaf hybrid.
- **Joins and P3.** The synchronized entrance and single combined packing
  reduction are proposals. Settle them with the aggregate simulator,
  correlated-pad packing proof, joint list and shared-phase bounds and
  measured comparison of compatible widths. Include the key-fixed static
  entrance. Require reviewed P2/P3 rules for each applicable discrepancy
  degree, mask charge, list bound and shared draw in the per-site
  certificate. Until an independent checker reproduces those inputs and
  the phase errors, reject the affected rows.
- **Smaller traces.** The recertification experiment rules out the current level-zero geometry at
  12–15 for its tested counts. It did not search alternative geometries.
  Keep the version 1 floor of 16 on this set. As a later optimization
  search dedicated small-trace rows, compare complete bytes and work
  against the padded row and require fresh P2, P9 and planner coverage.
- **Rows and size policy.** Integrate the recertification experiment's bound calculations in the
  production planner, repeat with the actual stage counts and reconcile
  the opening allowance at 22 with measured costs. Publish the full capacity
  sweep, numeric fraction limits and exact exception tuples if any.
  Require a measured necessity, public cutoff and explicit approval
  before allowing any one-sheet doubling. Generate each role's IDs,
  rates, records, memory and work ceilings with S7. No estimate qualifies
  a release row.
- **Compiled hiding.** S1 must settle the multi-proof programming terms,
  nonce reuse, bounded retries, grinding exhaustion and labelled randomness
  assumptions. Freeze the S3 retry limits, static and advice commitment
  framing, session replay and independent vectors with S7. Measure paired
  costs at M5 and M8 before publishing a supported profile.
- **Later roles.** Settle the two-use layout and exact seed allowance with
  P7 and P9, including joint overflow and overlap tests. Price RAM plus
  the digest and RAM plus the state table on complete packages. Certify
  the chosen flat profiles and the separate P8 last-node profile before
  enabling their S7 cells.

## Documentation

When the design lands, fold the layout, opening and packing into
[Commitment](../docs/book/src/02-commitment.md). Add the session and
grinding rules to [Transcript](../docs/book/src/01-transcript.md), the
catalogue and pricing to [Planners](../docs/book/src/implementation/planners.md)
and the admission split to [Formats and epochs](../docs/book/src/08-formats.md).
State the reviewed bounds in [Soundness parameters](../docs/book/src/07-soundness.md)
and [Soundness proofs](../docs/book/src/security/proofs.md). Update the
[Zero knowledge](../docs/book/src/future/zero-knowledge.md), [continuations](../docs/book/src/06-continuations.md)
and [design rationale](../docs/book/src/decisions.md).
Remove this spec and its index row after integration.

## Execution

The shared components have landed, and no end-to-end ZK mode exists yet.
`crates/binary-jolt-prover/src/prover.rs::prove_in_execution_with` and
`crates/binary-jolt-prover/src/prover/batches.rs::prove_from_outer`
already run over
`crates/binary-jolt-prover/src/commitment/driver.rs::BitsCommitmentDriver`,
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` runs over
`crates/binary-jolt-verifier/src/domain.rs::StageDomain`, and
`crates/binary-jolt-pcs/src/ntt/geometry.rs::EncoderGeometry` describes the
encoder with extra coefficients. Check that the ZK driver and verifier use
these without a public unchecked acceptance path. Preserve the existing clear adapters.
Implement the following changes behind mode-neutral interfaces.

| Change | Existing implementation to generalize |
|---|---|
| Shifted domain and transform, including the position lookup | `crates/binary-jolt-pcs/src/ntt.rs::Encoder`, `crates/binary-jolt-verifier/src/whir/code.rs::DomainTable`, `crates/binary-jolt-verifier/src/whir/code/positions.rs::domain_coordinate`, `crates/binary-jolt-verifier/src/whir/fold.rs::fold_leaf` |
| Explicit lane dimensions, layout checks and commit requests | `crates/binary-jolt-pcs/src/commit.rs::commit_through`, `crates/binary-jolt-verifier/src/whir/params.rs::Schedule::validate_records`, `crates/binary-jolt-verifier/src/whir/verify.rs::check_levels` |
| Truncated partners, carry and high polynomial | `crates/binary-jolt-verifier/src/whir/projection.rs::Projection`, `crates/binary-jolt-pcs/src/affine.rs::AffineLevel::fold_overflow`, `crates/binary-jolt-verifier/src/whir/projection.rs::overflow_correction` |
| Padded samples at every root on host and device | `crates/binary-jolt-pcs/src/sample.rs::row_answers`, `crates/binary-jolt-verifier/src/whir/verify.rs::draw_samples` |
| Mask claim, nonzero challenge, round fields and wire validation | `crates/binary-jolt-verifier/src/whir/verify/body.rs::Entry`, `crates/binary-jolt-verifier/src/whir/fold.rs::FoldChallenges::next_claim`, `crates/binary-jolt-verifier/src/whir/wire.rs::WhirOpeningProof` |
| General weights, packing and source injection | `crates/binary-jolt-pcs/src/open/body.rs::Bridge`, `crates/binary-jolt-verifier/src/whir/bridge.rs::slice_claims`, `crates/binary-jolt-verifier/src/whir/claim_batch.rs::ClaimBatch::weight`, `crates/binary-jolt-verifier/src/whir/verify.rs::WhirBits::opening_body` |
| Tagged leaves, bundled mask, reconstruction and masked close | `crates/binary-jolt-pcs/src/merkle.rs::MerkleTree::hash_canonical_into`, `crates/binary-jolt-verifier/src/whir/merkle.rs::hash_leaf`, `crates/binary-jolt-verifier/src/whir/verify/body.rs::OpeningBody::run`, `crates/binary-jolt-verifier/src/whir/verify/body/ordered.rs::Messages::hints` |
| Coupled search, base phase, join pricing and certificate replay | `crates/binary-jolt-planner/src/search.rs::generate`, `crates/binary-jolt-planner/src/levels.rs::fold_rows`, `crates/binary-jolt-planner/src/phases.rs::positions_error`, `crates/binary-jolt-planner/src/certificate.rs::verify_level`, `crates/binary-jolt-planner/src/compose.rs::kappa_avg` |

Start M5 with one native private source on CPU. Add the trace suffix,
packing and one finalizer before enabling public RV64I. Add joins, advice
and the late BitZ source only with their pricing and tests. Keep the
experimental and release policies distinct through M8.

## References

- [ZOOK, Zero-Knowledge IOPPs for Constrained Interleaved Codes](https://opencryptology.org/2026/391.pdf),
  §§6, 9, 11, 12 and Appendices A and B.
- [Affine Combiners for Reed–Solomon Proximity Gaps](https://opencryptology.org/2026/2863.pdf#page=24),
  Theorem 4.10 and the definitions in §§1, 3 and 4.
- [Sumcheck bit packing](https://opencryptology.org/2026/2770.pdf#page=10),
  Figure 2, Theorem 4.3 and §4.1.
- For the project owner's decisions of 2026-12-22, see S1's
  [design choices](zk-overview.md#components), [performance targets](zk-overview.md#performance), [proof obligations](zk-overview.md#proof-obligations) and [milestones](zk-overview.md#execution).
- The arguments marked as unreviewed outside analysis are unverified inputs
  to the proof obligations.
