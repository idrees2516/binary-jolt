# Spec: One-time pads and a residual zero-check for Binary Jolt

| Field | Value |
|---|---|
| Author(s) | An engineering reviewer (draft for review) |
| Created | 2026-12-22 |
| Status | proposed |
| PR | [#12](https://github.com/a16z/binary-jolt/pull/12) |

## Summary

Binary Jolt's sum-check messages and evaluation claims reveal functions of the execution.
In zero-knowledge (ZK) mode the prover adds a fresh, precommitted one-time pad to each
binary field element that it sends in the stages. Both parties derive challenges from
the padded messages. The verifier records the checks that it would perform on the
clear values, batches the linear checks and verifies the remaining products in one
sum-check, the **residual zero-check**. The ZK WHIR commitment opening authenticates
the resulting linear equations. The CPU and CUDA sum-check kernels still compute
clear messages.

## Intent

### Goal

Hide every stage send over `F = GF(2^128)` while enforcing the same stage equations
as the clear verifier at the challenges drawn from the ZK transcript.

A **send** is an element that the prover actually puts on the stage wire. A **pad**
is an independent uniform field element reserved for one send. A **domain** gives the
stage verifier operations on either field values or symbolic expressions. A **row**
is an equation that the symbolic domain records in place of a comparison.

This spec (S2) contributes to adaptive non-interactive ZK with total hiding error at
most `2^-128` (owner decision). This is a requirement on the composed proof.
The stage argument alone does not establish it.

### Invariants

| Property | Enforcement |
|---|---|
| Public shape fixes the order and number of sends, rows and product pairs, and every pad index before the first challenge. | A checked layout counts the same operations as the verifier. The event cursor rejects exhaustion, reordering, duplication and leftovers with typed errors. |
| Each send consumes its own pad. Reusing a claim reuses its expression. | Disjoint ranges in the layout and the send census test below. The commitment binds the entire region before any draw. |
| The verifier and prover absorb the same transmitted elements in the same order. | One encoded vector per event, checked by the prefix and shared-tick fixtures and the transcript test below. |
| The recorded equations express every clear check, including deferred evaluations. | Both domains run the same generic verifier. The domain exposes no conversion from a private handle to a field element or Boolean. The equivalence test resolves every row. |
| Each intermediate has one definition that uses only earlier operands. Only public scalars enter opening weights. | The row builder checks operand indices and provenance. It rejects forward references and unsupported operations. |
| Successful verification discharges every row and opening obligation. | The ZK entry point accepts only the result of the checked opening finalizer. It rejects a wrong mode, malformed encoding or pending obligation with a typed error. |

### Non-Goals

- [S4, Public weights and hidden products](zk-hidden-shape.md#public-weights-and-hidden-products)
  defines the capacity-based relations. S2 needs their public schedules, including
  the checks in [Private halt and advice](zk-hidden-shape.md#private-halt-and-advice).
- ZK WHIR defines the private encoding in
  [S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding),
  the bridge in [Checked equations and packing](zk-whir.md#checked-equations-and-packing)
  and the joint opening in [Joint entrance for several sources](zk-whir.md#joint-entrance-for-several-sources).
  Private levels retain the affine combiner.
- [S5, Integer pads](zk-bitz.md#integer-pads) and
  [The prime-field residual](zk-bitz.md#the-prime-field-residual) govern all
  runtime prime-field messages. Reduce integer pads modulo `q` there. Keep the
  scaled endpoint pads and separate prime residual. Never add a second offset
  or apply the binary unit-coefficient test to these endpoints. S5 reduces the
  claims to bits. Only its binary stages use S2. See
  [Planner and admission](zk-bitz.md#planner-and-admission) for the one-column terminal and raised work budget.
- [S6, Part A](zk-continuations.md#part-a-flat-private-continuations) defines
  flat private continuations. Recursion comes later, with ZK at the last
  step over non-ZK children.
- [S7, Identifiers and ownership](zk-formats.md#identifiers-and-ownership)
  is the sole registry of identifiers. Allocation does not enable a route. Require
  [Admission matrix](zk-formats.md#admission-matrix) and
  [Policy and certification](zk-formats.md#policy-and-certification) to permit
  the role and schedule before reading the body.

## Evaluation

### Acceptance Criteria

Each checkbox names a test or command. The letter gives the test-policy keep class
for each new test in that item. For real opening, end-to-end and device
acceptance, require independent implementations to agree on layout,
commitment, opening and seeded transcript vectors for the selected S3 rows.

- [ ] **(a) End to end.** Prove and verify a single-chunk public RV64I program
  without advice on CPU under an experimental ZK row. Verify with the real joint
  opening and no access to pads. Repeat for each route before enabling it.
- [ ] **(c) Layout.** Compare the counting pass, the actual sends and the recorded
  rows for distinct executions of the same public shape, including empty and full
  record slots and zero carries. Match ordered event IDs, ranges, the structure of
  defining rows and pair counts. Coefficients and targets may differ. Reconcile
  field widths with serialized bytes. Check that each decoded binary stage send contains
  its own pad with coefficient one before batching.
- [ ] **(d) Transcript.** Inject distinct nonzero offsets in the mixed BitZ and
  Keccak fixture. Match every write, absorb, nonce, challenge and final transcript
  state across prover and verifier. Compare clear folds at those same draws.
  Exercise a prefix exit, aliases, scheduled zeros and a shared tick. Match
  S7's first affected Keccak draw, shared tick and permutation count. For
  each cut fixture (one segment and multiple segments), compare the inherited
  frames and draws at its admitted depth with an independent replay.
  Pin the binary residual endpoint's expanded event
  ordinal, vector width, lane order and next scheduled draw. Check the
  isolated endpoint fixture in Order of events. For each opening source,
  compare the next squeeze against independent S3 and S7 replay,
  including a case with padding checks. Require the same comparisons against
  device receipts before enabling CUDA. Freeze the two
  event sequences in Order of events separately. Force redraws and exhaustion,
  and compare the least passing nonce with an ascending CPU scan.
- [ ] **(d) Mixed route.** Match S5's worked exponent vector and the shared S4
  Xbigint fixture below. Check each root, split, sparse endpoint and auxiliary
  partial against the scheduled host and pad index. Compare the ordered rows
  below, including the empty case, across counting and recording.
- [ ] **(c) Geometry.** Given the same candidates in opposite enumeration
  orders, require identical selected geometry, offsets and counts or the same
  admission failure. Include an exact fit, a tie and a case with no fit.
- [ ] **(c) Equivalence.** In tests only, resolve the expressions with known pads.
  Compare every running claim, terminal equality, opening request and verdict with
  clear evaluation on the decoded messages and the same challenge sequence.
  Include false equations, unequal member windows, zero-round members and a zero
  extension factor. Compare the unbatched rows before testing random batching.
- [ ] **(c) Residual.** On small systems enumerate the Boolean cube and compare the
  weighted row sum with the cube sum of the covered integrand before masking.
  Include a row whose products satisfy only their sum, a chain of products
  and unused slots. Check the mask sum,
  endpoint equations and final linear functional against direct evaluation.
  Exercise rejection sampling with both excluded values.
- [ ] **(e) Wire rejection.** Require a decoding error for truncated vectors or
  trailing data, a grind error for a failing nonce and a dispatch error for a
  mode mismatch. Mutate each class of send, an intermediate, the mask sum, a
  residual coefficient, each endpoint and the opening proof in fixed fixtures.
  Pin the first rejection for each vector (transcript grind, relation or joint
  opening). A downstream grind failure alone does not test the equation.
- [ ] **(e) Local rejection.** Inject stale pad indices, duplicate events,
  forward references and cycles directly into the builder. Require typed
  range, order or dependency errors there. Inject a missing or repeated
  obligation at finalization and require a consumption error. With the transcript
  fixed, alter a computed target and require a failed equation against the
  known assignment. These indices and targets have no independent wire field.
- [ ] **(c) Simulation.** Run the test-only replay below twice with a fixed
  public instance and seed. Require identical bytes, draws, ordered obligations
  and final states, and reject a changed opening request. This checks the
  simulator interface without establishing the hiding bound.
- [ ] **(d) Compatibility.** Run the clear golden suite and the compatibility
  baseline `crates/binary-jolt-prover/tests/proof_golden/compatibility.rs::registered_bytes`,
  which the pull-request wire selection already runs. Follow
  [S7, Compatibility](zk-formats.md#compatibility) for what it pins and for every
  intentional change.
- [ ] **(a) Build boundaries.** Keep the existing dependency-direction check
  (`scripts/ci/check_zk_dependency_direction.py`), which fails on a reverse
  dependency or a prover-side crate in the ZK verifier's graph, and the downstream
  driver test in `crates/binary-jolt-prover/tests/downstream/`. Check that the
  isolated verifier still builds for host and guest as the ZK crates grow.

### Testing Strategy

Keep the verifier, wire and tamper suites green. Preserve the clear tests
`crates/binary-jolt-prover/src/stages/hosted/tests.rs::stream_interleaves_prefix_exit_and_rounds`,
`crates/binary-jolt-prover/src/prover/tests/opaque.rs::stages_run_over_an_opaque_domain`,
`crates/binary-jolt-prover/src/prover/tests/writers.rs::offset_keccak_sends_replay_event_by_event`
and `crates/binary-jolt-prover/tests/e2e/bitz/exponent.rs::shared_ticks_keep_the_clear_products`.
Run the clear wire fixtures with
`cargo nextest run --locked --cargo-quiet -p binary-jolt-prover --features test-utils --test proof_golden`.
The helper `crates/binary-jolt-prover/tests/proof_golden/fixtures.rs::golden`
checks the existing path. The compatibility baseline `registered_bytes` pins
more digests than this helper. [S7, Compatibility](zk-formats.md#compatibility)
specifies it.

ZK changes proof bytes. Add separate fixtures for ZK proofs and their admitted
descriptors and keys. S2 requires no specific edit to a clear encoding. The owner permits
small proof, key or descriptor changes that simplify integration or the code.
For each such change, regenerate affected fixtures and record the digest and
generated-table differences in S7. Keep tests that import ZK crates downstream.
Prefix each new test with `// keep: (x) <reason>` using the class above.

**Test-only replay.** Use the public RV64I fixture, its admitted shape,
public commitment handles from the simulated commitment phase, and a fixed
test randomness stream. The P1 simulator has no witness or real pads. At the
opening boundary give the simulated opener the public instance, handles,
selected geometry, ordered typed equations with targets, pre-opening transcript
state and remaining test coins. Return simulated opening bytes, a replay log of
transcript effects and the final state or a typed abort. Freeze these outputs
and the complete input request as a fixture.

Run the recording verifier from the start with the same deterministic test
oracle. It must rebuild the request without reading the fixture's equations.
Only the test adapter may match that request and the opening bytes against
the fixture, replay the effects, check every draw and final state, and consume
the obligations. Return a test verdict only. Wrap this mock replay in a
test-only envelope outside S7's admitted formats. Require production dispatch
to reject that envelope. Keep the real-opening test separate.

### Performance

Measure the full prover and verifier on matched clear and ZK workloads. Use the
public RV64I, committed production and full routes at `log_T = 22`. [S1, Performance](zk-overview.md#performance)
sets provisional whole-proof targets of at most 10% more bytes, 10% more proving
time and 20% more verification time. These are budget estimates, not measurements.
Alternate release runs on the same idle host with identical inputs and capacities.
Measure cold and warm layout caches separately. Report median ratios, peak memory,
recording time, weight construction time and bytes by section. Use unchanged
paired runs of `binary-jolt-bench-prod` to set the clear-path noise tolerance.

The [residual zero-check](#one-residual-zero-check) takes an estimated 8–9 rounds, which
gives 39–43 private cells and 576–640 bytes under the cost formula below.
Count pairs after lowering before using that estimate. Use the exact cost
formula below for allocation. Report pad and mask cells as a fraction of
the main trace and flag every change in the number of sheets.

## Design

### Architecture

The admission row selects the proof mode. The existing crates expose the same
operations to both modes. No existing crate depends on a ZK crate.

```text
admitted shape -> counting pass -> pad layout -> trace commitment
                                                     |
clear stage kernels -> scheduled sends + pads -> wire and transcript
           ^                                         |
           +------------ challenges -----------------+
                                                     |
                              generic verifier on symbolic values
                                                     |
                         padded intermediates -> completed rows
                                                     |
                     affine batch + one residual zero-check
                                                     |
                     linear equations -> joint ZK WHIR opening
```

| Crate | Responsibility |
|---|---|
| `binary-jolt-zk-common` | Define the layout over plain shape inputs, event indices, row types and the codes of the seed interface specified by S7. Depend on arithmetic, transcript and the upstream field and masking interfaces. The checked linear equations are in `binary-jolt-arith` and the send contract is in `binary-jolt-transcript` (S1, "Crates and dependencies"). |
| `binary-jolt-zk-verifier` | Run the counting and recording domains through the existing verifier, cache layouts by public shape, verify the residual, construct opening weights and finalize with the ZK WHIR scheme. Own the tag framing of S7. Depend on common, the existing verifier and `binary-jolt-integer` for the runtime prime field. |
| `binary-jolt-zk-prover` | Provide a local driver for that scheme, sample the private cells, pad scheduled sends, evaluate intermediates, prove the residual and call the commitment and opening code. Own the seed and its labelled streams. Depend on both ZK libraries, the existing prover, `binary-jolt-pcs`, the existing verifier, `binary-jolt-integer` and `jolt-field`. Enable upstream `masking-prover` only here. |

Apply the verifier lints to both verifier-side crates. Keep them free of
dependencies on the prover, `binary-jolt-pcs` and CUDA.

#### Public layout and private coordinates

Count before choosing a WHIR schedule. For each candidate geometry supplied
by the planner, derive the stage plan from the configuration, program mode,
role, trace and RAM dimensions, reservations, advice capacity and the candidate
BitZ geometry. Use S4's [Pad region sizing](zk-hidden-shape.md#pad-region-sizing)
and S5's [Planner and admission](zk-bitz.md#planner-and-admission) for those inputs.
Import the columns, reads, host degrees, weights and ordered checks for the
admitted role from [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order).
Replay the generic verifier symbolically once per distinct candidate. Cache by
all these public inputs and the protocol and encoding versions. Keep every
structurally present term even if its coefficient later vanishes.

Return the following **binary subtotal** in elements of `F`. Indices are
relative to the start of S2's range. All intervals are half-open.

| Relative range | Count | Order |
|---|---|---|
| `[0,G)` | Binary stage sends | Event order, then lane, after filtering |
| `[G,G+I)` | Intermediate sends | Definition order below |
| `[G+I,G+I+R)` | Residual cells | Mask coefficients, covers and product-table pad as specified below |

Here `R = d(k+1)+3` uses the actual pair count for that candidate. Pass
`G,I,R` and their internal order to
[S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function).
S3 alone maps these cells to absolute bit ranges and field coefficients.
Require the map to preserve S2's contiguous ranges without gaps. Check
unit conversions and exact range consumption. No send may address the
zero-filled alignment tail. Keep the bit count and order from
[S5, Integer pads](zk-bitz.md#integer-pads) separate from this subtotal.

Apply [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection)
for the trace floor, sampled capacities, pricing across levels and
deterministic choice of the smallest feasible fit. If a change in geometry
affects a stage, count that candidate separately. Both sides use the
winner's layout. Reject overflow, a missing schedule or a mismatch before
allocating proof buffers. Never derive sizes from live counts, the proof
body or sampled challenges.

The prover samples and commits all pads and masks before the first challenge.
It computes intermediate products only after their operands and challenges
exist, as a trace of the transcript order computed from source shows. Keep private inputs small relative to the
trace. They share the trace codeword, tree and queries. Only S3's rare
admitted exceptions may double a one-sheet trace.

Require [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
to hide commit-time out-of-domain answers with private coordinates
(P2, unverified). Require unsalted private leaves
whose tags bind the role, level, position and proof nonce. Require sampled
schedules even for small private inputs. The leaf policy and small-input
observations require review under P6 and P9 (unverified). Apply
[S7, Catalogue and generators](zk-formats.md#catalogue-and-generators)
at admission. Reject any private level that opens every leaf.

Use [S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding)
for the rounded seed count per lane and the fold constraints at each
private level (P2 and P9, unverified). Keep these seeds
outside the binary subtotal.

#### Send inventory

Count the transmitted representation after compression. A source survey of the
stages and a census of the clear wire format identify the following groups.

| Stage group | Elements that consume pads |
|---|---|
| Spartan and routers | Outer coefficients and lane or family outputs, slot rounds, native prefix exit and shares, slot folds, new cycle inputs, cycle rounds and outputs |
| Memory and records | Read, image, value and bytecode rounds, inputs and terminals, read and write addresses, hosted record and port reads, address links, coverage and straddle values |
| Reductions and advice | Cycle reductions, column claims, column-opening reduction rounds and outputs, advice evaluation, rounds and columns, and snapshot columns when sent |
| Keccak | Output lanes and flags, product coefficients, standalone rounds, initial scalar, layer terminals, slices, split and link values |
| BitZ over F | Common nonterminal roots, exponent rounds, children, leaves, multisource splits, sparse endpoints, hosted auxiliary partials and each joint BitZ and Keccak round once |
| Hidden shape | Any new activity, selector, neutral-record, halt or advice-length rounds and endpoint reads in S4's schedule |

Include coefficients of a cofactor when the codec factors out a public equality
polynomial. Include scheduled zeros. Exclude reconstructed coefficients, aliases,
locally derived values, challenges, grinding nonces, commitments (including their
field samples), headers, alignment bytes and WHIR opening messages. S3 hides
private opening data. A prime-field residue and a raw exponent partial are outside
this census even when their byte width equals that of an element of `F`.

A census of the clear wire format counted the following **clear stage sends**.
It measured six verified proofs and accounted for every byte, and it computed the
larger exponents from the source formulas. In each row the counts follow
the listed trace exponents in order. Capacity means records per present type.

The census ran the optimized CPU prover with clear WHIR under experimental
admission, one chunk per proof, on three fixtures:

- **Public RV64I** (configuration mask 0): an add-immediate and success in two
  cycles, RAM exponent 5, no records.
- **Committed** (mask 29): RV64IM with Keccak, Zbc and Xgf128, no advice. Eight
  cycles with MUL, a carryless multiply, a GF multiply and SHA3-256 on 64 bytes,
  RAM exponent 11, one record each of M, CarrylessMultiply, GfMultiply and
  Keccak Short.
- **Full** (mask 63): adds Zicclsm and Xbigint and uses committed advice. Sixteen
  cycles that also load an eight-byte advice word, cross word boundaries on a load
  and a store, run one MulMod and use KeccakFXor. RAM exponent 11, advice word
  exponent 5, and extra records StraddleLoad, StraddleStore, Bigint (MulMod) and
  Keccak Sponge.

The small measured runs use the first power of two that fits each program. The
census reached `log_T = 12` by extending each trace with stalls while keeping the
program and live work fixed. It counted values sent to the verifier and excluded
locally derived claims and challenges. For the larger exponents it evaluated the
verifier's dimensions from source without generating proofs, keeping the program,
RAM and advice dimensions fixed. Unit-capacity rows keep the measured record
entries. Scaled rows set every present capacity and encoded live count to
`2^(log_T − 6)`, one record per 64 cycles. For the public route the formulas
reduce to `363 + 18 log_T` binary sends. The real ZK front sends more, and
[S3, Performance](zk-whir.md#performance) prices its recount under "Ordinary layout". Advice alone contributes
`1 + 256 + 2 log_words` binary sends. The census added an assumed 70-cell
residual as a planning input when it compared these counts with candidate
regions. For the estimated 8–9 rounds, the cost formula in
[One residual zero-check](#one-residual-zero-check) gives 39–43 cells instead. The
round count depends on the number of product pairs after lowering, so the cell count
changes with it.

| Route | Capacity | `log_T` | Sends over F | Evidence |
|---|---|---|---|---|
| Public RV64I, no advice | No records | 1, 12 | 381, 579 | Measured |
| Committed | 1 | 3, 12 | 2,577, 2,634 | Measured |
| Full | 1 | 4, 12 | 3,317, 3,250 | Measured |
| Public RV64I, no advice | No records | 22, 26 | 759, 831 | Computed from source |
| Committed | 1 | 22, 26 | 2,861, 2,954 | Computed from source |
| Full | 1 | 22, 26 | 3,523, 3,635 | Computed from source |
| Committed | Scaled | 22, 26 | 3,577, 3,958 | Computed from source |
| Full | Scaled | 22, 26 | 4,381, 4,760 | Computed from source |

These counts exclude the new endpoint fields, intermediate sends and residual.
The largest projection already exceeds the smaller candidate region of
4,096 cells. The [pad sizing example](zk-hidden-shape.md#pad-region-sizing) gives an estimated 8,192-cell region for large rows.
Neither figure is an admission rule. [Intermediate products](#intermediate-products)
gives the endpoint fields and intermediate sends of selected checks.

#### Order of events

Both parties expand the same public schedule into a list of events (the
**tape**). Identify an event by its action and by the transcript's event
identity `crates/binary-jolt-transcript/src/event.rs::EventId`: stage,
message, member, occurrence, encoding and width. The message names the
batch phase and the encoding names the field. Occurrences count events with
equal stage, message and member in traversal order and reserve the ordinals
of absent peers between batches. A producer is identified by this identity.
Number vector lanes from zero in wire order. Reject a
missing action or a duplicate ID. A producer and a consumer of one claim
have different event IDs.

1. Resolve aliases by public opening identity. `Skip` reuses a handle or
   computes an expression locally, with no write, absorb or pad. `Absorb`
   binds the specified public expression without a write or pad. `Send`
   writes and binds each new binary element with its own pad. Only `Send`
   advances the binary pad cursor. Dispatch prime events to S5 unchanged.
2. Form the clear scheduled vector `m`. For a compressed Boolean round omit the
   linear term and fill trailing zeros to the admitted width. For a joint round
   combine the members before encoding. Keep the clear polynomial and claims
   for arithmetic.
3. Apply the offset once, after filtering and encoding. For lane `j` in a
   vector starting at cursor `b`, form `s_{b+j} = m_j + p_{b+j}`. Advance
   by the width. Use this single transformed vector for both the write
   and transcript absorption. Apply the event table in
   [S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding)
   to each action. Preserve the clear Keccak wrapper's framing for inherited
   events, including both cut fixture depths in
   [S6, Boundary PC and register choices](zk-continuations.md#boundary-pc-and-register-choices).
   Use the admitted depth for the adapter checks in **Hash reads** under
   [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order).
   Use S7's assigned framing for ZK-only sends. A vector in this
   tape can require several absorbs. Never draw from one representation
   and serialize another.
4. After binding the vector, perform the scheduled grind and draw. The verifier
   binds the received vector and checks the nonce before drawing. The prover
   folds the clear polynomial at that challenge. The verifier uses the symbolic
   values `s_i + p_i` in the same arithmetic. Addition undoes the pad in
   characteristic two.

**Production tape.** Follow the checked verifier's stage and member
traversal, including prologue and exit events. Within a host use native
members then hosted members in registration order, as in
`crates/binary-jolt-verifier/src/stages/engine.rs::Instance::new`.
Bind new inputs before the host mix, then run rounds and bind outputs.
Use the following action map on the inventory above. Every actual round
coefficient and new endpoint is a `Send`, including a zero coefficient in a
scheduled lane. Reconstructed terms are `Skip`. No derived input defaults
to `Absorb`.

| Site | Action and verifier expression |
|---|---|
| BitZ forest | Import the ordered events, widths and split identities from [S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening). `Send` each common root once. `Skip` duplicates, public terminal and identity roots and interpolated layer inputs. |
| Forest reduction | `Send` children even for a zero-round layer, scheduled leaves and every piece of a split with multiple pieces. `Skip` empty and single-piece splits. Enforce S5's target check or reuse rule in each case. Never send the removed raw partials. |
| Keccak wrapper | `Send` partition lanes and flags. `Absorb` the public instance coordinates, native shape and depth at their wrapper observations. For the repeated output lane observation `j`, `Absorb` the public sum `Σ_c eq(top,c) s[c,j]` of already transmitted lanes, with weight one for a single partition. Use the decoded lanes in the same sum for arithmetic. `Skip` recomputed layer inputs and the second member's copy of a joint round. |
| Spartan outer | `Skip` the native zero input, sparse inputs derived from decoder claims, the auxiliary mix of prior bit claims and public zero product inputs. `Send` the lane triple, each sparse member's endpoint vector, the hosted auxiliary partials when present and the product endpoints. |
| Slot router | `Skip` the native input `lane_a az + lane_b bz + cz + ControlOne` and gathered prefix targets from earlier claims. `Send` the prefix exit fields when present and final folds. |
| Cycle inputs | `Skip` the five slot folds in variant, shift, memory, compare and branch order. `Send` the flag then class links. `Skip` the pending gather residual from the prefix split. `Send` the straddle inputs for the present load then store. |
| Cycle outputs | `Skip` each aliased native opening, using the canonical source in its relation's alias map. `Send` the other native openings. For flag and class links `Skip` register, Advice and Imm references to native cells. Use native Inc if present, otherwise `Send` the first linked Inc and `Skip` later copies. `Send` weights and flag counts. For straddles `Send` shared Code and Address once and one weight per present family. |
| Memory read and value | `Skip` native inputs derived from the router, prior reads, initial image, advice and boundary claims. `Send` the independent register and RAM outputs and new port addresses. RAM Store and Inc are `Skip` aliases of register Store and Inc. Neither causes an extra absorb. |
| Image, advice and snapshots | `Send` the initial-image input and genesis advice evaluation on their respective routes. `Send` the scheduled columns. `Skip` evaluations reconstructed from those columns at the public points. Later chunks bind the advice identity under S6 without another advice evaluation. |
| Bytecode | `Skip` native inputs from the preceding batches and hosted inputs from earlier targets. `Send` new link addresses, the address claim and independent hosted reads. `Skip` public program columns computed from public rows, configuration and address point. `Send` committed program columns. |
| Cycle and column reductions | `Skip` the input combinations of registered reads. `Send` the reduced columns. For growth sheets `Skip` the new input computed from the residual and the public mix of those columns, then `Send` the column rounds and endpoint partials. |

Use the verifier's checked traversal in
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` and
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream`.
For the outer host import the sparse endpoints and auxiliary partials,
including their counts, positions and lane order, from
[S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening).
Use the capacity geometry. Count each hosted send and each joint round
once by host event ID. Keep the auxiliary partials distinct from both
raw integer sums and growth-sheet partials.

The Keccak observation uses the weights of
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::native_statement`
at `crates/binary-jolt-keccak/src/wrapper.rs::Adapter::observe`. For cycle
aliases use
`crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::sent`,
`crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::plan` and
`crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::read_links`.
For the RAM pair use
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RamValEvaluation::aliased_output_openings`.

The ordinary round path starts at
`crates/binary-jolt-prover/src/recorder.rs::StreamRecorder::absorb_round_with_encoding`
and `crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_window`.
Two paths require particular care.

- **Slot prefix.** After the last prefix draw, evaluate the native polynomial,
  then send and absorb the padded native exit, the memory share when present and
  the scheduled increments in order. Compute the exiting members' residual as
  the joint claim minus the native exit. Resume the tail with the native claim.
  `crates/binary-jolt-prover/src/stages/hosted.rs::HostedRecorder::absorb_round_with_encoding`
  binds the exit vector through `StepRecorder::bind`, which writes and absorbs
  the fields that the sink returns. The reader is
  `crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in`.
  The later cycle inputs that alias slot folds do not send or bind them again.
- **Shared tick.** A tick groups BitZ exponent and Keccak rounds on the same
  draws. Transform the joint compressed coefficients before the inner recorder
  binds them in
  `crates/binary-jolt-prover/src/bitz/exponent/wire.rs::TickRecorder::absorb_round_with_encoding`.
  Its later field write is too late to change the draw. Both members fold their
  clear polynomials at the joint challenge.

A CPU experiment on event order, run with code outside this branch, measured
agreement on all 959 binary-field and 11 prime-field challenge
values in a mixed WHIR proof with 101 nonzero test offsets across the slot batch and
first shared tick. The test verifier knew the offsets. The experiment tested event order
on CPU only.

**Separate fixtures.** Freeze the experiment's clear geometry for the committed mixed
guest in
`crates/binary-jolt-prover/src/bitz/exponent/batch/tests.rs::shared_ticks_match_the_cpu_prover`
at `6963a6019b`. Pin both lists below as ordered subsequences of complete,
independently generated logs. Compare the prover and verifier logs within each
fixture, including every intervening draw.
Widths and multiplicities come from that experiment (measured) and the production skip
from source. Recompute the ZK geometry separately under S5. `N × w` means
`N` consecutive events of width `w`.

| Occurrence | Clear production | Offset fixture |
|---|---|---|
| First joint tick | Send 4 × 5, then 13 × 3 | Same |
| Native slot input before slot mix | Skip | Absorb 1 × 1 |
| Slot prefix rounds | Send 6 × 2 | Same |
| Native exit, memory, increment | Send 3 × 1 | Same |
| Tail rounds | Send 11 × 2 | Same |
| Final folds, then their cycle aliases | Send 1 × 5, then Skip 1 × 5 | Same |

In the offset replay only, evaluate the slot expression on test-decoded
outer values as in
`crates/binary-jolt-verifier/src/claims/router_short_lane.rs::RouterShortLaneSymbolic::input_expression`.
For this new test vector offset only the 101 transmitted lanes in the
table with successive raw field words `1,2,…` in tape order. All other
sends use the clear path. The experiment derived offsets from IDs. Its counts apply,
but its challenge bytes need not match. Include a case with a zero high
coefficient and check that the wire contains its offset. Freeze each tape's
own challenge vector. The extra test absorb changes subsequent draws.

**Binary residual endpoint fixture.** Start a fresh duplex with the synthetic
ID from the Keccak probe in [S7, Independent codec vectors](zk-formats.md#independent-codec-vectors).
At expanded event ordinal zero, encode one ZK-only vector of width three
with `(a,b,c) = (F(1),F(2),F(3))`. The next field in squeeze order must be
`41828d350d56f2f782d2d5ce34bc042e`, computed with the independent
[Python duplex](../crates/binary-jolt-verifier/tests/vectors/generate_session_vectors.py).
Splitting the vector into singleton events must fail this comparison.
This probe adds no draw to the production transcript.

#### Challenges and grinding

[S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
defines the preamble. Use [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
for randomness. Encode stage events under
[S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding).
Require independent randomness for binary sends, intermediates, mask
coefficients, each cover and the target pad. Bind the fresh proof nonce
before the first squeeze (P6, unverified). Enforce the
bound in [S6, Root spacing](zk-continuations.md#root-spacing) using
[S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves)
for the actual transcript. Apply the following dependencies in each
admitted execution, including each flat chunk.

1. Bind applicable advice, role and cut identities before the first stage
   draw. Import [S5, Commitments and draws](zk-bitz.md#commitments-and-draws)
   as one subprotocol, including the placement of the trace sample answers,
   prime residual, batching draw and auxiliary commitment. Require completed
   commitments for every source used by the exponent stage.
2. Follow the production tape. Insert S4 checks at their scheduled hosts.
   Import local boundary sends and draws in the order specified by
   [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate).
   Finish all stage sends before binding the intermediate block.
3. Bind that block, draw the affine coefficient and product-row point, bind
   the mask sum, draw the mask multiplier, then alternate residual messages
   and challenges. Bind the endpoint vector before submitting the opening list.

The following draw and grind rules cover binary stages and the binary
residual only. For opening events use the Opening contract below.
Preserve the stage verifier's ordered calls, vector lengths and phase
sites on the candidate geometry. Use the full field for
each scalar or vector coordinate once, with only the exceptions below.
A reused challenge incurs no squeeze. In particular the slot mix draws the
native coefficient and, only for nonempty gathers, one shared coefficient
(`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`).

| Draw | Support and attempt limit |
|---|---|
| Keccak product point | Outside the proper subfield, as tested by `s^(2^64) ≠ s`. Four attempts total, computed from `crates/binary-jolt-keccak-gkr/src/transcript.rs::product_point`. |
| Each covered binary residual coordinate | `F` excluding zero and one. Four attempts total per coordinate, an S2 protocol choice. |
| Other S2 draws, including `ρ`, each coordinate of `τ`, `ε` and remaining residual coordinates | All of `F`, one attempt per coordinate. |

Consume rejected draws in order with no intervening message or additional
grind. Accept the first permitted value. On exhaustion abort proving and
return a typed sampler error on verification. Neither side restarts the
session. Import prime-field supports and limits from
[S5, Prime selection and retries](zk-bitz.md#prime-selection-and-retries)
and [Prime-field events](zk-bitz.md#prime-field-events), including all
cover exclusions.

Keep existing binary phase and round grind sites, including shared rounds
once. For the new S2 events put a difficulty entry before `ρ`, before a
nonempty `τ` vector, before `ε` and before each residual round draw, after
binding the corresponding inputs. No other S2 event adds a site. The
difficulty at every site is a law of the residual's counted sizes under the
phase checks below, not row data: the prover and the verifier compute it from
the recorded shape before the residual segment, and the admitted schedule stores
none. One difficulty serves all residual round draws, priced at the worst
support, since the first two challenges come from `F ∖ {0,1}`. The residual
proof carries one nonce per positive site in event order. Apply
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
at each site. At positive difficulty require the prover, simulator and every
accelerator to return the same least passing nonce or abort on exhaustion.
The verifier checks the bound and predicate before the guarded draw.
Keep the proof nonce independent of these searches. P6 must justify the
least-nonce rule (unverified).

**Phase checks (provisional, conditional on P1 and P2).** These charges come
from an unreviewed outside analysis. P1 must justify them and their composition
with WHIR and Fiat–Shamir before a release policy admits a zero-knowledge row.
Write `q_F = |F| = 2^128`, `m_aff` for the counted affine rows, `N` for the
product rows including the intermediate definitions,
`ℓ_τ = ceil(log2 max(1,N))`, `k = ceil(log2 max(4,n))` for `n` pairs and
`d = 4`. Charge each site in units of `1/q_F`.

| Site | Charge | Difficulty |
|---|---|---|
| Affine batch `ρ` | `max(m_aff − 1, 0)` | Zero for `m_aff ≤ 2`, else `ceil(log2(m_aff − 1))` |
| Product-row point `τ`, only for `N > 1` | `ℓ_τ` | Zero for `N = 2`, else `ceil(log2 ℓ_τ)` |
| Mask multiplier `ε`, over all of `F` | 1 | Zero |
| Each of the `k` rounds | `d + 1` | `ceil(log2(d + 1)) = 3` |

The round charge covers `d/(q_F − 2)` at `α_1` and `α_2`. The later rounds
would need only `d` units, and one difficulty for all rounds takes the larger.
At `N = 2`, `ρ` and `τ` share a squeeze phase on disjoint relations with
combined loss `max(m_aff − 1, 1)/q_F`. Each site must satisfy
`error × 2^−g ≤ 2^−128`, computed with
`crates/binary-jolt-verifier/src/grinding.rs::phase_bits`. A site whose
difficulty is zero has no nonce. Refuse a shape whose law needs more than
`crates/binary-jolt-keccak/src/nonce.rs::MAX_GRINDING_BITS` with a typed error
before reading any residual byte. Compose the residual segment with the stages
and S3's opening under the book's composition rule and require at least
127.133 bits of average security.

#### One verifier and three domains

Use the upstream [ClaimDomain interface][domain] from `jolt-transcript`.
Model the recording pass on the [recording implementation][rows] from
`jolt-zk`, but do not use its `RowsDomain` type: its constructor takes the
intermediate values up front, and here the block arrives after the stage
sends. Recording rows that name each slot's received value and substituting
the block once it arrives is the replay that
[Intermediate products](#intermediate-products) requires. Separate the read of a
wire element from construction of a domain value. Keep points, challenges,
public coefficients, shape checks and malformed-input errors concrete.

- The clear domain evaluates the current field operations and compares values.
- The counting domain walks the same operations with symbolic indices. It
  allocates from expression structure alone.
- The recording domain represents a private read by the affine expression
  `s_i + p_i`. An affine expression has the form `b + Σ_j a_j p_j`, with
  public coefficients and constant. Addition and public scaling preserve this
  form. Use the upstream affine operand rule on both sides of a product.

Write each check once over this interface. For example, if the running sum is
`v` and a compressed round sends `c_0,c_2,…,c_d`, reconstruct
`c_1 = v + Σ_{j≥2} c_j` and evaluate at the draw in the domain. For a
round with the equality factor removed, recover the constant of the cofactor
as `v + τ Σ_{j≥1} c_j` for equality coordinate `τ`. Carry the cofactor's
evaluation as the next claim, including when `τ = 0`. Preserve the stage's
terminal convention for the public equality factor. See
`crates/binary-jolt-transcript/src/schedule/execute.rs::RoundMessage::check_claim`
and the upstream [round evaluator][round].

| Operation | Recorded check |
|---|---|
| Compare affine values | Subtract the right side and emit an affine row `b + ⟨a,p⟩ = 0`. |
| Check one product | Emit `L · R = O`, where all three expressions are affine. |
| Check a sum of products | Keep the pairs and the affine remainder in [ProductSum][sum]. For `b + Σ_j L_j R_j = t`, emit one [product row][product] with target `O = t − b`. |

The host checks its weighted sum of members against the running claim. Do not
assert that each member separately equals that claim. Preserve the public
coefficients of every member. Use [BatchPrelude][batch] with zero extension.
For each member start with native claim `m` and public scale `f = 1`.
An idle round contributes `f m (1 − X)` and updates `f ← f (1 − r)`
at draw `r`. An active round contributes `f s(X)` for the member's polynomial
`s` and updates `m ← s(r)`. Use the prelude's output scale for the final
`f m`. Never divide out the scale. A power-of-two multiplier `2^gap` would
erase any member with a positive gap in characteristic two.

An implementation must preserve the following correspondence at each event.
Substituting the committed pads into a handle gives the clear value at that
event. Substituting them into a row gives the clear comparison, subject to the
earlier defining rows. A deferred table read adds a matching opening equation.
Use one control flow for all domains, with branches only on public data.
Reject any unsupported private operation with a typed error. Compare with
the clear semantics of the same relation, including any split reads, at the
ZK draws. Rehashing decoded messages as a clear proof would change those draws.

#### Intermediate products

A product needs an **intermediate** when a later operation needs its value in
affine form, for example as a factor of another product. Keep the last pair of
each term pending through addition and public scaling until the actual equality.
If a sum must become affine first, materialize each pending pair in order.
The counting pass assigns permanent indices. Start separate zero-based
counters for affine rows, product rows, pairs and intermediate slots.
Visit checks in verifier order, native then hosted members within a batch.
Visit terms on the left before terms on the right, in expression order on
each side. Preserve the order of sums and factors. Fold a product chain
from the left. Attach a public scale on a pending pair to the right operand.
Keep the two operand positions even when the field is commutative. Do not
sort, deduplicate, distribute across terms or merge common products. Reuse
only declared aliases. The port terminals and the Keccak record link below
are the exceptions.

At each operation that needs an affine result, visit its pending pairs in
order. For each pair reserve the next slot `j`, its pad at relative index
`G+j`, and the next product row **immediately**, before continuing with the
consumer. Record `L_j R_j = u_j + p_{G+j}` there. Only earlier handles and
slots may occur in the operands. At an equality subtract the right side,
move the affine remainder to the target and reserve one row for all remaining
pairs in traversal order. Without pairs reserve an affine row instead. Each
product row occupies a consecutive run of pair positions. Do not drop a
term based on a sampled coefficient.

During stage verification buffer this instruction sequence with references
to the reserved slots. After the last stage send, the prover evaluates it
in dependency order and sends one block of `u_j = L_j R_j + p_{G+j}` in slot
order. No stage draw depends on the block. Bind it and require the exact
count. Replay the buffered instructions at their original positions with
the received values. Each upstream `product` call consumes the next slot and
fills its already numbered row. Never append definitions after the host
equality. Reject any difference from the counted indices and require that
all counters finish at their planned bounds before drawing `ρ`.

For example, in `x y z + a b = t`, send only the padded value of `h = x y`.
Record `x y = h` and `h z + a b = t`. A chain of `d` hidden digits with a
public weight needs `max(d − 2, 0)` intermediate sends at a terminal equality.

The M record terminal in `crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RecordReduction::terminal`
visits the terms of the binary record terminal: the equality factor, live
mask and masked weight are public columns, followed by the `OneHot_P` terms
and then `weight·Π_u D_u`. The sent digits are private, but the terminal
takes no additional private factor for the mask because S4 makes the live
mask a capacity prefix.

Three cases fix the traversal and the endpoint encoding.

- For the port terminals, the factored expression of
  `crates/binary-jolt-verifier/src/stages/reduce/ports/builder/terminal.rs::MemberPlan::evaluate_in`
  is the definition on both sides. It computes each port's head, each cycle
  product and each carry once per family, keyed by the sent values they
  read, and visits the monomials as a trie over their lowest-ranked factors,
  with each node's children in rank order. Visit every structurally present
  carry edge, even when the incoming hidden value is zero. Simplify only the
  public initial state and absent edges.
- For the Keccak record link, the factored expression of
  `crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::LinkMember::terminal_in`
  is the definition on both sides. Each monomial's public equality factor
  joins its weight. The hidden factors rank as direct cycle reads, mirrored
  reads, padding pieces, then flags, and the monomials are visited as a trie
  over their lowest-ranked factors. With `k` cycle chunks a partition's five
  members take `2(k − 1)` intermediates, which
  `crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_products`
  counts from the shape alone, and `3 + c + b` final pairs for `c`
  certified chunks and `b` padding blocks. Neither depends on the number of
  calls.
- In `crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::PointerCertificate::bigint_claims_with`,
  a hidden digit would enter a mirror's opening weights. Use the split
  reads from [S4, Public weights and hidden products](zk-hidden-shape.md#public-weights-and-hidden-products).
  Give each supplied read a distinct send and authenticate its stored
  linear part with public weights. Include its affine constant on the
  target side. Use S4's public tail `1 − P_B(u)` on the padding read,
  where `P_B` is the capacity prefix at record point `u`. Keep the separate
  activity correction for inactive slots **inside** the reservation.
  Include any hidden selector as a factor. In the shared S4 fixture compare
  the corrected gather with the sum over live ranks and match S4's split
  read indices, including a live pointer to cycle zero and an inactive slot.
  Process record prefixes before port members.
  The split reads have landed with the live prefix in place of the
  capacity prefix, and without the activity correction. S4 records the
  rulings.

A hand trace of selected products computed the following example from source, assuming public capacity weights
and no product reuse. The comparisons use the same host equalities.

| Check | Endpoint fields | Extra endpoint sends | Intermediates with sums | Intermediates with one pair per row |
|---|---:|---:|---:|---:|
| Spartan outer lane | 3 | 0 | 0 | 0 |
| Protected KeccakF port and address link | 25 | 0 | 13 | 25 |
| Xbigint record with 8 digits, including mirror checks | 17 | 8 | 6 | 14 |
| Total | 45 | 8 | 19 | 39 |

Thus the trace computes **27 added sends versus 47** including the split reads. These
checks use different example geometries. Their sum is not a whole-proof count.

**Ordered product fixture.** These indices are computed from the same source trace.
Use a component fixture containing just the listed terms, first the outer
equality, then the bytecode equality with record and port members. Use
`h_j` for decoded slot `j`. Write `D_j,M_j` for record digits and mirrors
and `P_1 = D_1`. For the port member, `a_i,c_i` are the two carry head
inputs, `F_p` the flag, `W_p` the increment read and `C_i,T_i` the access
and write cycle reads. `U,μ,μ′,V` are the public access, protection,
increment and output coefficients. `G_0,P_1^b,G_1` are the bounds reads,
with public weight `eη`. Keep the public host scales on the final terms.
Use the access and write head computations before their respective runs.
The fixture shows the public factors already inside each operand. Apply
any additional scale on a pending pair to its right operand.

| Product row | Definition or pending pairs in order |
|---|---|
| 0 | Outer host, `az · (e_outer bz)` with the affine `cz` contribution in the target |
| 1–6 | For `j = 2…7`, `h_{j−2} = P_{j−1} D_j`, then use `P_j = h_{j−2}` |
| 7–8 | Access head, `h_6 = a_0 c_0`, `h_7 = a_1 c_1` |
| 9–10 | Access prefix, `h_8 = (U F_p) C_0`, `h_9 = h_8 C_1` |
| 11–12 | Write head, `h_10 = a_0 c_0`, `h_11 = a_1 c_1` |
| 13–15 | Write prefix, `h_12 = F_p W_p`, `h_13 = h_12 T_0`, `h_14 = h_13 T_1` |
| 16–18 | Protected prefix, `h_15 = (μ F_p) W_p`, `h_16 = h_15 C_0`, `h_17 = h_16 C_1` |
| 19 | Bounds prefix, `h_18 = (eη F_p) G_0` |
| 20 | Bytecode host, the ordered list below, with its single affine target |

Row 20 contains the following runs. The positions are local to the row.

1. Position 0 is `P_7 · (w D_8)` with S4's membership weight. Positions
   1–8 are the digit and mirror pairs in digit order with S4's mirror
   coefficients and equality weight.
2. Position 9 is `h_9 · (h_6 + h_7)`. Positions 10–11 are
   `(h_14 + h_17) · (h_10 + h_11)` and `(μ′ F_p) · (V W_p)`.
3. Positions 12–13 are `h_18 · P_1^b` and `(eη F_p) · G_1`.
4. Positions 14–15 pair the active base's digits with their reflected
   reads in digit order. Position 16 pairs that base's padding read with
   the flag. Positions 17–18 hold the unused base's digit pairs. Finish
   each base before starting the next, as in
   `crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::plan_one_hot`
   and `crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirror_summand`.
5. Positions 19–20 pair the weighted flag with the low then high address
   digit. Include the remaining public scales and affine corrections in
   the host equation exactly as in the clear check.

The fixture has 21 product rows and 41 pairs. An empty batch adds no rows,
pairs or slots and leaves every counter unchanged. A batch with a scalar
member but no rounds still records its endpoint. If the entire system has
no product rows, use the empty residual layout below.

#### Affine batch

After the intermediate block, draw one independent challenge `ρ`, for any
number of affine rows. Use the affine row indices assigned during counting. For rows `b_i + ⟨a_i,p⟩ = 0`,
append the following equation to the list for the opening.

```text
⟨Σ_i ρ^i a_i, p⟩ = −Σ_i ρ^i b_i
```

An empty sum is zero. The verifier computes both the weights and the target.
The prover sends no field for this batch. The challenge is separate from the
member scales in the stage batches.

#### One residual zero-check

The residual must test **row sums**. Testing each pair against the row target
would change the relation. This draft specializes the public row weights of
MORPS §5 to the following layout. Its equivalence is part of P1.

Use the counted indices of the `N` product rows. After `ρ`, draw a fresh
point `τ` of length `ceil(log2(max(1,N)))` over `F`. This consumes no
draws for zero or one row. For row `i` let `w_i = eq(τ,i)`,
the product of `τ_j` for set bits and `1 − τ_j` for unset bits. A single row
has weight one. List all pairs consecutively, first by row, then in their
original order. For each pair allocate one position in four tables.

| Table | Entry for pair `j` of row `i` |
|---|---|
| `W` | The public weight `w_i` for every pair of this row |
| `A`, `B` | The affine factors `L_ij`, `R_ij` |
| `C` | The affine product target `O_i` for the first pair, zero for all others |

For `n` pairs set `k = ceil(log2(max(4,n)))` and zero-fill all tables to
`2^k`, including the empty case. Use least-significant-bit first throughout.
The minimum supplies distinct cover coordinates (from an unreviewed outside security review, unverified). Use the same letters for the
multilinear extensions.
The claimed Boolean sum of `W (A B − C)` is zero. On the cube it is exactly
`Σ_i w_i (Σ_j L_ij R_ij − O_i)`. In particular there is no independent weight
on the pair index within a row.

Use the following hiding form (from the outside security review, unverified).
A **cover** adds a random polynomial that vanishes on the Boolean cube.
With fresh cells `ξ_A, ξ_B, π_C`, set

```text
A'(X) = A(X) + ξ_A (X_1² − X_1)
B'(X) = B(X) + ξ_B (X_2² − X_2)
G(X)  = W(X) (A'(X) B'(X) − C(X)).
```

Number the bound variables from 1 in draw order. Use the uniform individual
degree bound `d = 4` for this layout. The public weight contributes one
degree, the covered factor two and the remaining factor one. Use the mask
polynomial below for the residual only (ZOOK Lemma 6.2). Place the
independent cells `σ_{i,e}` in increasing
`i`, then `e` order, followed by `ξ_A, ξ_B, π_C`. Keep this rectangular
layout for every `0 ≤ i ≤ k` and `e < d`, including cells that the
sum-check messages do not need.

```text
P_0(X) = 1
P_e(X) = Σ_{j=1}^k X_j^e                         for e > 0
U(X)   = Σ_{e=0}^{d−1} P_e(X) Σ_{i=0}^k σ_{i,e} ∏_{j=i+1}^k X_j
```

1. The prover sends and binds `μ = Σ_{x in {0,1}^k} U(x)`. Defer this linear
   equation on the mask cells to the opening. Draw a fresh challenge `ε` only
   after binding `μ`.
2. Run one sum-check on `U + ε G` with initial claim `μ`. At each variable the
   prover sums over the remaining Boolean suffix and sends the compressed
   degree-`d` polynomial. The verifier restores the linear coefficient from
   the running claim, binds the sent coefficients, checks any scheduled grind,
   draws `α_j` and evaluates the polynomial there. These messages already
   contain the polynomial mask. They do not start another stage pad allocation.
   Every residual send is already hidden, because an intermediate carries its
   pad and the later messages carry the mask; both parties write and absorb
   each one as it is, with no stage pad.
3. For **both** `α_1` and `α_2`, draw uniformly outside `{0,1}` by repeated
   transcript draws subject to the limit in Challenges and grinding.
   The cover multiplier that must be nonzero is the public factor
   `α_j² − α_j`, which this draw guarantees; sample the cells `ξ_A` and
   `ξ_B` uniformly with no exclusion.
   Draw the remaining coordinates over `F`.
4. The prover sends the binary residual endpoint as one event of width three.
   Both parties bind the vector `(a,b,c)` in that order, with `a = A'(α)`,
   `b = B'(α)` and `c = C(α) + π_C`. Use the ZK-only send rule in
   [S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding).
   Let `v` be the last running claim and `q = ε W(α)`. In addition to
   the mask sum, require the opening to prove

```text
A(α) + ξ_A (α_1² − α_1) = a
B(α) + ξ_B (α_2² − α_2) = b
C(α) + π_C                = c
U(α) + q π_C              = v − q (a b − c).
```

Only the public values `a,b` are multiplied at the endpoint. The verifier
computes `W(α)` directly. It must never request the separate clear values of
`U(α)`, `C(α)` or a factor.

For this uniform-width encoding, count `d(k + 1) + 3` private cells and
`1 + dk + 3` transmitted fields before grinding. Use
[S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
for the field encoding. At the [estimated 8–9 rounds](#performance), the counts
computed with the 16-byte field width of the clear wire are 39–43 cells and 576–640 bytes.

#### Opening contract

S2 hands one **ordered list of typed equations** to the finalizer in
[S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing).
The verifier derives the list locally using S3's term and span types.
The list carries no joint batching weights. Use the producer event ID and
the local equation ordinal for stage obligations. Give the remaining
equations distinct IDs by their position in the suffix below.

1. Append stage opening obligations in registration order, with ties in
   event and lane order. Register each required evaluation once, even if
   other checks reuse its handle. For a hidden read of table `T` with
   weight `w`, constant `b` and send `s_i`, append
   `⟨w,T⟩ + p_i = s_i − b`. For a derived claim substitute its affine
   expression. Retain every pad coefficient through the packing bridge.
   Import the ordered activity, halt, advice and other role-specific reads from
   [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order),
   the bit and auxiliary claims from
   [S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening)
   and the applicable local requests from
   [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate).
   No prime scalar enters this list.
2. Append the affine batch, the mask sum, then the two covered factor
   equations, the padded product target equation and the combined mask
   equation, in the order displayed above. Include the zero affine batch.
   Expand table evaluations with multilinear weights at `α`, and move
   constants to the right. Within a derived form preserve expression order
   and enumerate each weight in increasing logical coordinate order.
3. Submit this list once. Require S3's sole finalizer to check the IDs,
   sources, dimensions and ranges against the plan, include its padding
   checks and bind every target. Require one fresh joint weight vector
   applied to both sides and exact consumption of every obligation.
   Reject duplicates, omissions, extra terms, invalid ranges and wrong
   modes. Only the completed opening can yield acceptance.

For every source follow [S3, Opening event order](zk-whir.md#opening-event-order).
Both parties must replay every scheduled squeeze, grind and transition,
including verifier-derived padding draws. Use the site encodings in
[S7, Opening sites](zk-formats.md#opening-sites)
throughout, including for query positions.

The resulting joint equation has the form
`⟨λ,p⟩ + Σ_T ⟨w_T,T⟩ = t`. Here `p` includes the residual cells. S3 must
support an arbitrary linear functional `λ` on these coordinates fixed after
all stages, and prove the equation without revealing individual summands.
A single tensor evaluation does not suffice.

A chunk uses its trace and pads in this opening once. A cut certificate
is a separate proof instance with its own codeword, fresh cells and
finalizer. It cannot reuse either chunk's pad region. Account for repeated
boundary openings under [S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root)
and [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate).

#### Proof obligation P1

P1 must establish zero knowledge and soundness of the padded stages and the
residual under the stated hiding and binding interface to S3. It must supply
the following results for the composed non-interactive argument.

- **Faithfulness.** For every admitted shape and transcript, evaluating the rows
  at the committed pads and satisfying their definitions must give exactly the
  clear verifier's checks and deferred claims on the decoded messages. Cover
  every codec, alias, window, prefix exit, shared draw and split endpoint. Prove
  that the count and evaluation orders agree and that intermediate dependencies
  are acyclic. Discharge the analogue of MORPS §13.3 Assumption C.
- **Hiding.** Give a simulator from the public statement and shape. Account
  jointly for the sequence of padded sends, the polynomial mask, both covers,
  the padded product target, rejected draws and all public opening targets.
  State the assumptions on independent streams and on the opening simulator.
  Supply the hiding contribution for the overall adaptive bound.
- **Soundness.** Relate any accepting transcript to a single committed assignment
  and a clear stage execution. Account for the affine batch, row weighting,
  flattening of pair sums, masked sum-check, restricted challenge sets and joint
  opening batch. Include empty systems and the possibility of zero weights.
  Supply the errors for composition with WHIR and Fiat–Shamir with grinding.

Adapt MORPS `docs/zk-pads.md` §13, Jolt's ZK front end and ZOOK Lemma 6.2 for
the mask. The generic verifier and differential tests support this obligation.
They do not discharge it.

#### Inputs to the adaptive hiding bound

[S1, Combined hiding statement](zk-overview.md#combined-hiding-statement)
defines the adaptive game and P6. Use its public view, oracle and proof
budgets, chunk horizons, abort rules and session retry policy. The combined
calculation and approvals remain pending. For each admitted shape and role,
supply the following inputs to the versioned bound.

- P1 must justify a **zero conditional statistical contribution** for the
  binary sends and residual on successful sampling, assuming independent
  uniform pads, the stated cover restrictions and a simulated hiding
  opening. An unreviewed outside hiding-error analysis sets this target.
  Include the full joint distribution of the repeated Keccak observations,
  intermediate block and endpoint equations. Charge any deviation from
  ideal randomness separately in P6.
- Supply the ordered public events, message lengths, counts of cells and
  rows, squeeze supports, redraw limits, maximum transcript calls and all
  public failure outcomes. For the two binary covers, report the exhaustion
  bound `2 (2 / |F|)^4` per invocation under independent ideal draws,
  computed from the S2 attempt limit. Include the Keccak product-point
  limits separately. Record the realized retry counts in test logs.
- Supply the difficulty vector, nonce bounds, worst-case oracle calls and
  abort events for the least-nonce searches. The simulator must run the
  same search. P6 must justify identical abort distributions and zero
  additional hiding loss for this step, the target that the same unreviewed
  analysis sets.
  The search limit is a completeness condition. Report aborts even when
  they coincide in both worlds.
- S1 must compose these inputs with S3's opening and leaf terms (including
  P9), S5's prime-field terms and the applicable continuation bounds.
  An individual component cannot spend the entire hiding budget or claim the
  adaptive guarantee on its own.

### Alternatives Considered

- **Mask every stage polynomial and cover its factors.** Covers change the
  factors that the kernels fold. A zero-round member has no challenge coordinate
  for a cover, and the digit and mirror check spans a later authentication step.
  Pads work with the existing compressed, factored and joint rounds. The cost
  is a generic verifier and a separate proof of its recorded equations.
- **Weight the affine rows by `eq(ρ,i)`.** Drawing `ceil(log2 max(1,m_aff))` coordinates in place of the powers of one `ρ` would lower the `ρ` difficulty: at `m_aff = 2^20` it would cut `ρ` from 20 bits to 5. The option changes the protocol to save those bits (outside analysis, unverified).
- **One pair per row.** This needs additional sends when several products share
  a target, as the hand trace of selected products shows (27 versus 47 added
  sends in its example). Keeping each sum intact lets the verifier apply one public
  weight to the whole equality.
- **A second sum-check as in MORPS.** MORPS pads the system rounds and reduces
  the endpoint claims over columns in another sum-check. The estimate for
  this option is about 1 KiB (from the outside security review, unverified).
  The general linear functional in S3 lets the verifier compute the endpoint
  weights directly and use one sum-check with covers.
- **Commit the pads separately.** A planner experiment, run with code outside
  this branch, computed the expected costs from the
  planner for an unsalted 4,096-cell table with auxiliary set 10 at
  `log_T = 22`. It costs 27,671 bytes to open alone or 56,573 extra bytes
  to join in the tested schedules. A second planner experiment estimates that
  the extra private coordinates can instead share the trace tree, adding up to
  796 unsalted bytes at `log_T = 22` when the grinding caps stay fixed. Its prices
  cover only the first degree change. Doubling every one-sheet trace would
  defeat the small-region requirement.

### Open points

- **Exact sizes.** The clear wire census in the [send inventory](#send-inventory) counts current sends. Run the recording traversal on
  the S4 capacity schedules and S5 endpoint definitions to publish base sends,
  intermediate sends, affine rows, product rows, pairs and residual widths for
  each admitted route. Reconcile these counts with the serialized ZK fixtures.
- **S3 layout and opening.** Generate schedule records
  with the measured counts under [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection).
  Sweep every level and capacity change, including small traces. Report
  the smallest fit, rank, failures, work, bytes, peak memory and private
  fraction per shape. Report physical capacity increases separately.
  Obtain owner approval for each numeric policy ceiling and any measured
  sheet-doubling exception. The exception list starts empty. Compare the offsets
  and final alignment from independent implementations of
  [S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function). Match seeded commitments, ordered equations,
  weights, draws, fixed-query lengths and final states. Reject malformed
  spans and exhaustive private levels. Include the separate cut-certificate
  layout before enabling flat proofs.
- **Cross-spec fixtures.** Freeze independent full
  transcripts for concrete capacities under [S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding).
  Include aliases, Keccak observations, shared ticks, intermediate blocks,
  S4's mixed advised case, cuts, fixed and sampled primes, retries and
  exhaustion. Include a first integer draw for the inner batch. Compare
  every nonce and final state.
  Price the specified grind sites in the schedule certificate and compare
  CPU and device least-nonce results before enabling the device.
- **Proofs and combined budget.** Review P1 against the actual
  row layout, mask polynomial and simulated opening. Require independent
  review of [S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1),
  including P2 and P9 for the rounded seeds and sample masks (unverified)
  and the unsalted leaf policy and small-input cases (unverified).
  S1 must establish P6 at every enabled horizon with the inputs above.
  Keep release admission closed pending review.
- **Cost limits.** Measure unchanged paired runs for the clear tolerance and
  compare the first integrated ZK routes against the [whole-proof targets](#performance). Report
  the costs of the recording pass and opening weights separately before
  setting release limits.

## Documentation

Move the stage design and its rationale into the book's
[Zero knowledge](../docs/book/src/future/zero-knowledge.md) chapter when the
feature lands. Add the event diagram, decoded-row correspondence and
residual equations to its summary of the pads and the residual zero-check. Update
[Transcript](../docs/book/src/01-transcript.md) and
[Layout and stage order](../docs/book/src/05-layout.md) with the auxiliary block
and draw order. Describe the general linear claim in
[Commitment](../docs/book/src/02-commitment.md), the mode in
[Formats and epochs](../docs/book/src/08-formats.md) and the reviewed P1 argument
in [Soundness proofs](../docs/book/src/security/proofs.md).

## Execution

The shared components of M2 have landed on main. No end-to-end ZK mode exists
yet. Steps 1–4 below start from interfaces that exist and name the integration that
remains. Steps 5 and 6 are new work.

1. **Check the generic verifier (M2).** The first stage checks already run over
   the value domain `crates/binary-jolt-verifier/src/domain.rs::StageDomain`,
   which separates decoding from arithmetic in the stream channel. Check that
   every remaining stage check, including links, ports and both circuit
   verifiers, uses that interface, and extend it where one does not. Keep the
   clear entry point working after each step.
2. **Connect the send contract (M2).** The typed contract
   `crates/binary-jolt-transcript/src/event.rs::Sends` exists, with
   `crates/binary-jolt-transcript/src/event.rs::ClearSends` on the clear path and
   `crates/binary-jolt-transcript/src/event.rs::Checked` against an event tape.
   The prover records through `crates/binary-jolt-prover/src/recorder.rs::Steps`
   and drives stages through
   `crates/binary-jolt-prover/src/prover/backend.rs::ProvingBackend`. On main
   the claim recorder, the stream recorder, the hosted recorder over it and the slot and cycle routers
   send through `Sends`. The BitZ exponent messages, including the shared BitZ
   and Keccak tick in [Order of events](#order-of-events), send through
   `crates/binary-jolt-prover/src/bitz/exponent/wire.rs::Messages::send` before
   their challenges, and the verifier's BitZ readers receive the same events. On
   the native Keccak path the wrapper's lanes, flags and split send through
   `Sends`, and the Keccak GKR schedule sends through
   `crates/binary-jolt-transcript/src/schedule/execute.rs::Stage`. In a proof
   with shared ticks the Keccak stage lends its wire and sink to the BitZ
   writer, so the Keccak lanes, flags, GKR fields and split and the BitZ fields
   of each tick send through one sink before their challenges, at Binary Jolt's
   scheduled widths and with no randomness on the clear path. The resident
   BitZ prover on CUDA sends through the same sink but binds each clear round
   before sending it, so a transforming sink there also needs step 6. The ZK
   prover's seed streams are `crates/binary-jolt-zk-prover/src/seed.rs::Streams`.
3. **Check the driver split (M2).** The prover driver
   `crates/binary-jolt-prover/src/commitment/driver.rs::BitsCommitmentDriver`
   has an associated verifier scheme, separate from
   `crates/binary-jolt-prover/src/commitment/mod.rs::BitsCommitmentProver`.
   The downstream test in `crates/binary-jolt-prover/tests/downstream/`
   implements it for a local type, and the three ZK crates are workspace members
   under CI. Keep the feature, dependency and isolated guest checks passing.
4. **Check the opening and encoder (M2).**
   `crates/binary-jolt-verifier/src/commitment.rs::LinearOpeningRequest` pairs
   `crates/binary-jolt-verifier/src/commitment.rs::OpeningRequest` with a list of
   linear equations (`crates/binary-jolt-arith/src/linear.rs::LinearEquations`),
   and `crates/binary-jolt-pcs/src/ntt/geometry.rs::EncoderGeometry` describes the
   encoder with extra coefficients. The request holds unchecked equations, and
   the scheme validates them into
   `crates/binary-jolt-arith/src/linear.rs::CheckedEquations`. Clear WHIR has no
   finalizer yet and rejects a non-empty list. Check that the clear adapter
   supplies an empty list and that the zero-extra case is unchanged. S3's
   finalizer, which alone batches the equations, is planned work (step 5).
5. **Integrate on CPU.** First compare resolved rows with the clear verifier
   in a test-only finalizer. Then verify the residual and discharge the list
   through S3. Keep the public ZK entry closed until that finalization works.
   The prover runs the residual after the last stage send through
   `crates/binary-jolt-prover/src/prover/backend.rs::StageSink::conclude`. The
   verifier records the rows with
   `crates/binary-jolt-zk-verifier/src/residual.rs::record_stages` and then
   verifies the residual segment on the same transcript. Both return the
   opening list, which no opening consumes yet.
6. **Integrate on CUDA.** Keep the stage kernels' clear arithmetic. If the
   device advances the transcript, provide pads before its absorb or return
   the draw to the host. Check the transmitted vector against the receipt and
   the clear reduction at the same challenge. Host replay after a device draw
   cannot correct an earlier clear absorb.

## References

- [Jolt claim domains][domain], [recorded rows][rows], [product sums][sum],
  [product row representation][product] and [batch padding][batch] at the
  revision in `Cargo.lock`.
- MORPS, [Zero knowledge by pure pads and a compiled verifier system](https://github.com/idealgroup/MORPS/blob/d0f48a960adf61e711a66d33efcdcd5e13c3c57b/docs/zk-pads.md),
  §§5 and 13, and [the linear opening](https://github.com/idealgroup/MORPS/blob/d0f48a960adf61e711a66d33efcdcd5e13c3c57b/docs/zk-lincheck.md),
  §4.
- [Zero-Knowledge IOPPs for Constrained Interleaved Codes](https://eprint.iacr.org/2026/391)
  (ZOOK), Lemma 6.2 and Construction 12.3.
- For the project owner's decisions of 2026-12-22, see S1's
  [design choices](zk-overview.md#components), [performance targets](zk-overview.md#performance), [proof obligations](zk-overview.md#proof-obligations) and [milestones](zk-overview.md#execution).

[domain]: https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-transcript/src/claim_domain.rs#L9-L94
[rows]: https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/lowering.rs#L318-L426
[sum]: https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/lowering.rs#L465-L539
[product]: https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/residual.rs#L209-L224
[batch]: https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-sumcheck/src/batch.rs#L41-L76
[round]: https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-poly/src/compressed_univariate.rs#L103-L120
