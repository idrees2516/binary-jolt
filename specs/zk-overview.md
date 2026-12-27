# Spec: Zero knowledge for Binary Jolt

| Field | Value |
|---|---|
| Author(s) | An engineering reviewer (draft for review) |
| Created | 2026-12-22 |
| Status | proposed |
| PR | [#12](https://github.com/a16z/binary-jolt/pull/12) |

## Summary

A Binary Jolt proof currently exposes execution data through its header, stage messages
and commitment openings. In zero-knowledge (ZK) mode a prover establishes the same
public result while hiding the execution and its use of the declared capacities.
The verifier checks the computation on masked values and finishes with a joint opening
of the committed data. This overview (S1) specifies the public statement, connects
[S2–S7](#architecture) and sets one [hiding requirement](#combined-hiding-statement)
for the entire published proof. **No ZK row is certified.** The [proof obligations](#proof-obligations)
include an adaptive simulation argument that no component establishes on its own.

## Intent

### Goal

Prove in adaptive non-interactive zero knowledge that the fixed guest program ran
from its prescribed initial state to the claimed output and halt within the public bounds.

An **admitted row** is a registration descriptor that the verifier accepts under its
policy. The verifier trusts its preprocessing, including the public program or a key
derived from that program. The caller supplies the memory layout, public input and
output bytes and panic flag. The prover declares a **shape**, the public dimensions
and capacity choices within the row. A **profile** fixes the rules, schedules, resource
limits and security evidence for a domain of such declarations. A **route** is an
allowed combination of program mode, arithmetic, advice policy and proof role.
A **clear** proof uses the existing protocol without ZK.

A witness consists of a valid execution and, on an advised route, private untrusted
advice that initializes the designated RAM region. The proof establishes that some
such advice suffices. The verifier checks the registered guest convention, a nonempty
prefix within capacity and a zero suffix. For raw bytes the prefix length is existential,
even with trailing zeros. For framed advice the verifier also checks the guest-visible
payload length against the private prefix under
[S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice). The public
device in `crates/binary-jolt-verifier/src/statement.rs::Statement` keeps both
advice vectors empty. Neither ordinary guest input nor program code gains a
privacy guarantee by using a committed program.

The execution must satisfy the instruction, register, memory and precompile relations,
including exact call coverage. It must reach the success or panic instruction selected
by the statement. A single execution can halt at entry. A **flat continuation** proves a
run in chunks and checks that adjacent chunks agree on the complete boundary state.
The last chunk ends when the next instruction is the halt, even at a planned cut.
The verifier derives a **seal** from each finished chunk transcript to bind its
result to the check at the cut. A **horizon** limits the number of invocations or
chunks covered by a security claim.
A later recursive proof checks the same run inside a final verifier guest.

#### Public and private values

A **record class** groups operations that share a record type. Its capacity limits
the number of calls. Choosing capacities from actual usage can disclose a range
of counts. To hide differences in usage, choose the same capacities for both runs.
If a class has only one operation, its identity is already public.

A **simulator** must reproduce the observable proof data, including lengths, from
the public request alone. A randomized message is visible even when it hides the
underlying value. The table includes values that the verifier derives locally.

| Part | Public or observable | Private within these bounds | Deciding section |
|---|---|---|---|
| Program and statement | Program or trusted key, digests, static commitment, instruction and image geometry, entry, device layout and limits, input and output including lengths and padding, panic | Advice and execution witness beyond the public result | [S4, Leak table](zk-hidden-shape.md#leak-table) |
| Registration and route | Epoch, backend, proof and key kinds, role, suite, set and schedule identifiers, configuration, program mode, scope, registration, resource limits and placement rule | No secret choice of route | [S7, Admission matrix](zk-formats.md#admission-matrix) |
| Execution | Declared trace exponent `log_T`, RAM and family exponents, placement digest and padded size. S3's encoder floor leaves the logical execution bound unchanged | Real cycle count, stall boundary, witness-selected final program counter (PC), trace, registers, RAM, accesses and highest address used | [S4, Leak table](zk-hidden-shape.md#leak-table) and [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection) |
| Experimental M5-9 only | The final PC word of the staged fixture's header, which the staged codec compares and the ZK verifier does not read. The kind 8 header omits it. | The private halt guarantee applies only after M6-7. | [S7, Policy and certification](zk-formats.md#policy-and-certification) and [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice) |
| Families | Reserved and absent classes, per-class capacities, totals, Keccak Short and Sponge capacities and batch geometry | Live counts, activity, operations within a class, partition and tile occupancy, crossing counts, coverage and gather evaluations | [S4, Activity and coverage](zk-hidden-shape.md#activity-and-coverage) |
| Advice | Presence, convention, location, capacity, packed extent, declared horizon, fresh commitment and execution binding | Bytes, actual length, partial word and last used position | [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice) and [S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains) |
| Stages and integer arithmetic | Plans and dimensions, arithmetic presence, prime, auxiliary geometry, masked sends and public targets | Coefficients, evaluations, intermediate products, partial sums, quotient, pads and masks | [S2, Send inventory](zk-pads-and-residual.md#send-inventory) and [S5, Clear sends and their replacements](zk-bitz.md#clear-sends-and-their-replacements) |
| Commitments and transcript | Roots, masked samples, proof nonce, challenges, grinding sites and nonces, opening messages including transmitted overflow coefficients, the final masked vector and closing fields, query positions, encoded leaves, paths, byte bounds and actual proof length | Secret seed, raw samples, individual contributions to the opening and the underlying private data masked by the folds, overflow and closing messages | [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions) and [S7, Opening sites](zk-formats.md#opening-sites) |
| Flat package | Chunk count, indices and roles, uniform profile and horizon, snapshot extent, state variant, randomized identities, verifier-derived seals, certificates and any caller-required exact halt PC | Cut positions, local utilization, boundary PCs and registers, snapshots, highest nonzero address and any witness-selected halt PC | [S6, Part A. Flat private continuations](zk-continuations.md#part-a-flat-private-continuations) |
| Later recursive root | Outer statement and predicates including any caller-required exact halt PC, trusted keys and registrations, root profile, fixed advice capacity, public chunk bound and success | Actual count and tree, child geometry, proofs, receipts, child advice identity and private state | [S6, Part B. ZK at the last recursion step](zk-continuations.md#part-b-zk-at-the-last-recursion-step) |

### Invariants

| Requirement | Enforcement |
|---|---|
| Keep the book's 128-bit soundness target for every released execution. Independently require hiding error at most `2^-128` in the book's ideal model. | S7's certificate generator checks both results over the entire profile. Missing approval or an undefined bound disables the row. The headline metric is the per-query reading of the [combined hiding statement](#combined-hiding-statement). |
| Fix the plan before inspecting private activity. Removing valid, inactive records and padding must recover the claimed execution. | S4's checked shape and activity, halt and advice relations. Compare equal-shape witnesses and reject invalid padding with the S4 fixtures. |
| The prover binds exactly the masked values that it writes. Both parties use the same challenges and account for every equation once. | S2's event cursor, S5's field-specific checks and S3's checked finalizer reject missing, duplicated or pending work. Replay the slot exit and the challenge shared by BitZ and Keccak, where an unreviewed CPU experiment measured prover and verifier agreement on all 959 binary-field and 11 prime-field challenges. |
| Keep private coordinates in the trace encoding. Permit a doubled one-sheet trace only for an explicitly approved rare exception. | S3 checks fit and the private fraction for each candidate. The exception list starts empty. The encoder floor is separate from sheet count. |
| Every private level must meet S3's minimum fold width and sample fewer positions than the leaf count. Tag private leaves without salts. | Apply [S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding) to each private source, transition and join, including repeated uses. Reject exhaustive or underseeded private levels. [S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves) defines the identity binding. |
| A clear proof retains its meaning and encoding. The verifier never retries another grammar. | S7's typed route checks, existing wire fixtures and the clear compatibility baseline in [S7, Compatibility](zk-formats.md#compatibility). |

### Non-Goals

This proposal does not hide facts implied by public data, program identity, prover
timing, host memory access patterns or local failures before a valid request. Protocol
aborts on valid requests are in scope. It makes no claim against quantum adversaries
or for the deployed shared permutation beyond the book's idealization. It neither
converts existing proofs to ZK nor certifies recursive soundness.

## Evaluation

### Acceptance Criteria

- [ ] **Admission.** Enumerate [S7, Admission matrix](zk-formats.md#admission-matrix) over every legal configuration mask and both suites. Verify each enabled combination through its intended entry. Cross kind, role, policy, set, key, advice convention and program mode individually and assert the specified first error.
- [ ] **Execution.** Run the public and committed single-proof matrix, including advised committed guests, every family, mixed BitZ and Keccak, successful exits and panics. Compare results with clear execution. Reject a wrong output, halt, advice suffix, missing call or duplicate record.
- [ ] **Shape.** Vary activity, advice length and halt time within one declaration. Compare plans, work bounds and event inventories, then compare lengths and weights at fixed public draws and query positions. Exercise the cutoff cases in [S3, Acceptance Criteria](zk-whir.md#acceptance-criteria) and reject every unsupported private level.
- [ ] **Replay.** Compare independent encoder, prover and verifier tapes through the final state at fixed randomness. Force each rejection, rollback and exhaustion path. Check the work counters, typed outcome and any search winner. Check the next draw only if replay continues. On terminal exhaustion, assert the typed failure, the exact prefix consumed and the absence of another squeeze. Tamper with each class of masked send, residual, opening and boundary relation.
- [ ] **Certification.** Regenerate S7's release projection and independently replay the [P6 account](#combined-hiding-statement) for every admitted horizon. In separate tests, remove a term, substitute an outdated approval, exceed a budget or omit an intermediate count. Each case must withhold the affected cell. Compare generated tables with the checked-in versions.
- [ ] **Compatibility and cost.** Run the dependency and guest checks below, compare the frozen clear artifacts, and reconcile complete serialized sizes and paired measurements against [Performance](#performance).
- [ ] **Later releases.** Before enabling each later role, run S6's package or root matrix, including crossed seals, mismatched boundaries and private child tampering. Before enabling a device route, require fixed-seed byte and challenge parity on hardware and passing mock dispatch tests.

### Testing Strategy

Keep the existing verifier, wire and tamper suites, CPU and port fixtures, planner
tests, mock CUDA and Lean drift checks green. Run the relevant crates with
`cargo nextest run --locked --cargo-quiet` and the project feature selections.
Require the nonempty golden selection in [S7, Compatibility](zk-formats.md#compatibility).
Add separate ZK proof, key and transcript fixtures. No clear fixture regeneration
is authorized by this design.

Use the component tests for local equations. Give each new integration test its
primary keep class from the [test policy](../.claude/skills/test-policy/SKILL.md).

- **(a)** Check public entry results, typed aborts and the supported guest builds.
- **(c)** Compare counting and recording with an independent event and cost inventory.
  Compare public shape across witnesses and check the P6 horizon totals against a
  hand-enumerated single, flat run and last node.
- **(d)** Pin clear compatibility, seeded ZK bytes, oracle replay and CPU/device parity.
- **(e)** Reject crossed routes, malformed proofs, stale evidence, out-of-domain
  declarations and incomplete verification. Test every release gate with a failing input.

Inspect normal, build and development edges with `cargo metadata --locked --format-version 1`.
Keep the existing downstream driver test
(`crates/binary-jolt-prover/tests/downstream/main.rs::downstream_rv64i`), which proves
both program modes, passing, and build the verifier alone for the recursion guest. CPU checks suffice for initial ZK proving. Keep existing
CUDA checks on shared code. Simulator fixtures test implementation agreement only.

### Performance

At `log_T = 22`, compare each of public RV64I, committed production and all families
with its own clear run. This section sets the whole-proof budget of **at most +10% proof bytes (aim +6.5%), +10%
prover time and +20% verifier time**. These are targets. No paired end-to-end ZK
measurement establishes any of them.

| Quantity | Evidence relative to clear | Measurement required |
|---|---|---|
| Whole proof | A census of the clear wire format **measured** 183,928 bytes for the full advised clear route at exponent 12. At 22 the census **computed from source** 3,523 binary stage sends with one slot per active class and 4,381 with one slot per 64 cycles per active class ([S2, Send inventory](zk-pads-and-residual.md#send-inventory) gives the fixtures and method). No current estimate covers the whole ZK proof. | At M5-9 and M8 reconcile every section to the actual serialized proof, including paths, framing and all auxiliary sources. Compare the complete totals. |
| Trace opening at 22 | A planner comparison of fold rules **computed from source** 672 bytes of affine data already in clear. A planner estimate of mask placement gave +796 bytes for the first degree change alone. A planner recertification of the opening **estimated** 265,079 clear versus 268,753 ZK bytes on the execution stream, a 3,674-byte increase. That includes 1,896 fixed bytes, which the recertification **computed from source** for the construction in the unreviewed affine-combiner argument. | Measure the integrated M5 opening separately. The recertification's estimate exceeds its 3 KiB allowance by 602 bytes, **computed** from the same estimate. Do not add these overlapping estimates. |
| Prover time | No current estimate. | Time encoding, hashing, recording, residuals, BitZ, opening and total proving. Compare paired elapsed times at M8. |
| Prover memory | S3, Performance, **computed from source and the recertification's dimensions** 376,832 extra lane-input bytes across levels and 534,272 bytes for a retained final mask and encoding in the ordinary example at 22. These are storage amounts with different lifetimes. | Measure peak resident memory, scratch and retained trees, then device peaks at M10. Enforce registered ceilings. [S3, Performance](zk-whir.md#performance) sets no percentage memory cap. |
| Verifier work | The recertification **computed from source** three extra position draws at 22 for the ordinary example. A BitZ planner sweep **computed from measured selections and source** that 24 of 28 mixed vectors fit the old one-column work budget, with an **estimated** sampler charge. | Count field operations, permutations, paths and retries. Reprice S5's full frontier and measure total verification at M8. Planner units do not measure time. |

Use a downstream paired benchmark with the `binary-jolt-bench-prod` fixtures on one
quiet host. Fix inputs, capacities, suite, worker count and seed set. Declare the
per-proof or distribution comparison before running. Measure unchanged clear code
first to set separate prove and verify tolerances at M2. The clear compatibility baseline in
[S7, Compatibility](zk-formats.md#compatibility) fixes bytes only. Measure flat packages and roots against their matching clear modes separately.

## Design

### Architecture

#### Components

**[S2, One-time pads and a residual zero-check](zk-pads-and-residual.md).**
For every binary stage element over `F = GF(2^128)`, the prover sends its sum with
a fresh uniform secret field element, a **one-time pad**. The prover keeps the clear
value for arithmetic. The verifier represents the unknown value as the received sum
minus its pad. It records affine equations and sums of products, including equations
for padded intermediate results computed after challenges. A **residual** is the
difference between the two sides of a check. The verifier batches affine checks
linearly. One masked zero-check proves that the binary product residuals vanish
and reduces them to linear claims. A **cover** hides a factor at the final evaluation
point while preserving the Boolean sum. S2 needs S4's public shape, S5's binary
sends and S3's ability to open arbitrary linear forms in the committed pads.

**[S3, Hiding commitments and joint openings](zk-whir.md).**
The hiding WHIR scheme, `ZkWhir`, encodes the trace with extra private input
coordinates for pads and masks. The prover commits to the encoding and sends
masked sample answers. A packing proof connects claims on bits to claims on
field elements. A **join** combines several sources into a common opening without
revealing their individual contributions. The affine combiner folds lanes with
coefficients that depend on the evaluation point. S3 moves evaluations to a coset
disjoint from the subspace where the random seed terms vanish. It adds fresh
randomness at each level and masks the final vector. P2 must cover the round
messages, overflow coefficients, sample answers and queried leaves together.
S3 needs the component counts, checked equations and S7's commitment identities.

**[S4, Hidden execution shape](zk-hidden-shape.md).**
The prover declares capacity for each record class. A private activity bit distinguishes
each real call from a valid neutral record with no execution effect. The verifier checks
coverage, ordering and the private halt, and checks that advice initializes RAM.
The prover sends the public declarations and masked claims about the private columns.
S4 uses S2 for these claims, S3 for their placement and opening, and S7 for the
registration and guest convention. Even an unused reservation affects the plan.

**[S5, BitZ integer arithmetic](zk-bitz.md).**
BitZ proves RV64M and Xbigint arithmetic over a prime field. The prover commits
integer pads with the trace before the verifier selects the prime. It masks prime
messages with their residues and proves a separate prime residual. Its scaled
endpoints get no second pad. The prover reduces the integer query and pad checks
to one terminal column, commits a bounded quotient and partials, and proves the
reduction with a binary exponent circuit. S2 protects that circuit's sends.
S3 opens the bits and auxiliary commitment. S5 requires a raised, separately
versioned planner budget based on all capacities.

**[S6, Private continuations and a zero-knowledge recursion root](zk-continuations.md).**
A flat prover publishes chunk proofs and an equality certificate at each cut.
Each certificate checks equality of the two RAM copies and any PC and register
tables. In the digest variant each adjacent chunk checks its own PC and registers
against the same salted digest. The certificate has its own codeword and never
reopens chunk pads. S4 defines the role-specific columns. S3 must hide both
uses of each boundary commitment together. S7 separates the sessions and binds both verified results.
Later, only the last recursion step uses ZK. Its private advice contains the ordinary
child proofs and statements.

**[S7, Formats and admission](zk-formats.md).**
S7 specifies how the verifier recognizes a ZK proof and binds the public values and
masked messages without sending a private count or length. It defines the canonical
encodings, session domains, randomness streams and policy checks. It uses the event
inventories from S2–S6 and the reviewed bounds from S1. An allocated identifier
alone never enables a route.

#### Proof assembly

Follow [S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
and [Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding).
The following is a dependency map. S7 specifies the wire and transcript, including
the distinction between a standalone commitment and a transition inside an opening.

1. **Commit.** Both parties derive the schedule from the admitted shape. The prover
   uses fresh randomness, binds any advice and commits the trace with its private
   coordinates. The verifier checks the public bindings and binds the masked
   sample answers into the transcript for checking during the opening.
2. **Prove the stages.** The prover computes on clear values at challenges derived
   from masked messages. The verifier records the corresponding equations. Where
   BitZ applies, [S5, Commitments and draws](zk-bitz.md#commitments-and-draws)
   connects the prime residual and auxiliary commitment to the binary circuit.
3. **Reduce the checks.** Complete the stage, shape and applicable boundary relations.
   Prove the binary residual. [S2, Opening contract](zk-pads-and-residual.md#opening-contract)
   gives the verifier an ordered list of linear obligations. For example, a masked
   read `s` of a committed table `T` with weight `w` and pad `p` requires
   `⟨w,T⟩ + p = s`. Opening the read separately would disclose the value.
4. **Open and finish.** Follow [S3, Opening event order](zk-whir.md#opening-event-order)
   and use [S7, Opening sites](zk-formats.md#opening-sites) for the encodings.
   The verifier binds the targets and batches both sides once as specified in
   [S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing).
   The prover supplies the packing proof, affine opening and authenticated queries.
   The verifier checks the masked close, all obligations and exact stream
   consumption before accepting or sealing
   a result for [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate).

#### Shared interfaces

Use the following division of responsibility when changing a shared rule.

| Interface | Deciding spec and section | Inputs or users |
|---|---|---|
| Registration, role, advice scope, backend, set and model binding | S7, Admission matrix and [BitZ execution model](zk-formats.md#bitz-execution-model) | S5 selects the arithmetic model and cap. S6 defines the later roles. |
| Bytes, domains, tags, framing and preamble | S7, [Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains), [Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding) and [Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves) | S2–S6 supply semantic events. Preserve Keccak label and field frames. S6 supplies the spacing bound. |
| Randomness streams and nonce search | [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding) | S2–S6 supply the events and private ranges. S5 specifies the projection retry exception. |
| Binary send actions, intermediate products, residual and stage challenges | S2, [Order of events](zk-pads-and-residual.md#order-of-events) and [Challenges and grinding](zk-pads-and-residual.md#challenges-and-grinding) | Include S4's hosts and S5's binary events once, including shared draws and aliases. |
| Shape columns, weights, halt, cuts within a chunk and advice | S4, [Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order) and Private halt and advice | S6 specifies the relation between chunks. S7 binds the convention. |
| Prime draws, retries, residual, quotient, one-column search and work cap | S5, [Prime selection and retries](zk-bitz.md#prime-selection-and-retries), [Prime-field events](zk-bitz.md#prime-field-events) and [Planner and admission](zk-bitz.md#planner-and-admission) | S3 returns opening prices and ranks. S7 binds the selected model even on empty placements. |
| Absolute private coordinates, alignment and schedule selection | S3, [Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function) and [Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection) | S2 and S4 supply relative inventories per candidate. [S5, Integer pads](zk-bitz.md#integer-pads) supplies the exact number of bits `J_bits` for integer pads. S6 supplies role and reuse. |
| Joint finalization, packing and seed counts | S3, [Checked equations and packing](zk-whir.md#checked-equations-and-packing) and [Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding) | S2 or S6 supplies unbatched equations. S7 assigns distinct random streams only to independent cells. |
| Opening order and encodings | [S3, Opening event order](zk-whir.md#opening-event-order) defines the order. [S7, Opening sites](zk-formats.md#opening-sites) defines the encodings. | The prover, verifier and planner replay the same opening. |
| Cut relation, state variants, session bindings and last-node contract | S6, Opening schedule and cut certificate, [Root spacing](zk-continuations.md#root-spacing) and Part B | S7, [Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats), specifies the package. |
| Schedule certificates and release decisions | S3, [Catalogue and certification](zk-whir.md#catalogue-and-certification), and S7, [Policy and certification](zk-formats.md#policy-and-certification), respectively | S6 supplies continuation profiles. S7 requires S1's combined calculation and the applicable approvals. Both remain pending. |
| Adaptive game, query and invocation budgets, abort policy and P6 | S1, [Combined hiding statement](#combined-hiding-statement) | S2–S6 supply conditional views and errors. S7 supplies the complete transcript and randomness rules. |

#### Crates and dependencies

The admitted row selects the mode. A Cargo feature or an untrusted proof byte cannot
switch verifiers. The table lists allowed direct project dependencies for each new crate.

| Crate | Responsibility | Dependencies |
|---|---|---|
| `binary-jolt-zk-common` | Plain shape inputs, layout, event numbering and row types, catalogue, domains, the session, side, object and stream codes of the seed interface, and error inputs | `binary-jolt-arith`, `binary-jolt-transcript`, `jolt-zk`, `jolt-field` |
| `binary-jolt-zk-verifier` | Counting and recording, layout cache, residual verifier, `ZkWhir`, checked ZK verification entry, and the tag framing `Tag(x)` of S7 | `binary-jolt-zk-common`, `binary-jolt-verifier` |
| `binary-jolt-zk-prover` | Local driver, seed and its labelled streams, seeded proving entry, padding recorder, witnesses, residual prover, commitments and openings | `binary-jolt-zk-common`, `binary-jolt-zk-verifier`, `binary-jolt-prover`, `binary-jolt-pcs`, `binary-jolt-verifier`, `jolt-field` |
| `binary-jolt-zk-tests` | The downstream home of the integration tests: zero-knowledge proofs of traced guests, checked against their clear proofs and residuals. It is test-only, and nothing depends on it | The three ZK crates, `binary-jolt-prover`, `binary-jolt-verifier`, `binary-jolt-pcs`, `binary-jolt-trace`, `binary-jolt-isa`, `tracer`, `jolt-field`, `binary-jolt-arith`, `common` |

Two groups of types that the clear crates' own traits name live in existing crates,
because no existing crate may depend on a ZK crate. The linear equations
(`crates/binary-jolt-arith/src/linear.rs::LinearEquations`, and `CheckedEquations`,
which validation produces) are in `binary-jolt-arith`, since the verifier's commitment
trait carries the list in its opening request. The send contract (`crates/binary-jolt-transcript/src/event.rs::Sends`,
`EventId`) is in `binary-jolt-transcript`, since the clear prover's recorder calls it.
On main only some send paths use it (see the Prover item below). The ZK prover depends
directly on `binary-jolt-verifier` and `jolt-field`, as the clear prover does. Today it
exports only the seed API (`crates/binary-jolt-zk-prover/src/seed.rs::Streams` and its
related types). Its planned proof and statement signatures will name the verifier's
digest, proof and statement types and the binary field. `Tag(x)` has one owner on the verifier side,
which the ZK prover calls, because the ZK verifier cannot depend on the ZK prover.

No existing crate may depend on a ZK crate, including for tests or builds. Keep
comparative benchmarks, generators and integration tests downstream. Apply the
verifier lints to both verifier-side crates and keep their dependency graphs free
of the prover, `binary-jolt-pcs` and CUDA. Use the default `jolt-zk` features
on the verifier side. Enable `masking-prover` only for proving.

- **Verifier.** Generalize stage code over a value domain as in the pinned
  [Jolt claim interface](https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-transcript/src/claim_domain.rs#L9-L94).
  The first stage checks already run over
  `crates/binary-jolt-verifier/src/domain.rs::StageDomain`. Extend it to the other stages.
  The same checks run on concrete fields, count operations for a public candidate,
  or record expressions in hidden values. Challenges, lengths and public weights
  stay concrete during verification. Reject unsupported operations. Expose checked
  stage and opening operations without a way to accept an unfinished proof.
- **Prover.** Implementing the foreign trait
  `crates/binary-jolt-prover/src/commitment/mod.rs::BitsCommitmentProver`
  for a scheme defined in another crate fails to compile. The driver split has landed:
  `crates/binary-jolt-prover/src/commitment/driver.rs::BitsCommitmentDriver` takes the
  scheme as an associated type, and the downstream test drives it with a clear WHIR
  delegate. Check that the ZK driver implements it and that the clear adapter stays.
  Drive stages through
  `crates/binary-jolt-prover/src/prover/backend.rs::ProvingBackend`. On main the
  stream recorder (`crates/binary-jolt-prover/src/recorder.rs::StreamRecorder`), the
  hosted recorder over it and the slot and cycle routers pass their sends through
  `crates/binary-jolt-transcript/src/event.rs::Sends`, and so do the BitZ exponent
  messages, through `crates/binary-jolt-prover/src/bitz/exponent/wire.rs::Messages::send`.
  The BitZ exponent tick, which Keccak shares, sends its compressed coefficients before
  its challenge is drawn. The Keccak wrapper and the Keccak GKR schedule still write
  field bytes directly, and connecting them to `Sends` is work to do. Transform each scheduled send once in
  `Sends` before writing or absorbing it. Keep the seed unused on the clear path.
- **Commitment implementation.** Checked general linear requests
  (`crates/binary-jolt-verifier/src/commitment.rs::LinearOpeningRequest` over
  `crates/binary-jolt-arith/src/linear.rs::LinearEquations`) and an encoder geometry with
  extra coefficients and a domain offset
  (`crates/binary-jolt-pcs/src/ntt/geometry.rs::EncoderGeometry`) have landed. Extend
  `binary-jolt-pcs` with explicit lane lengths, projection and overflow handling, source
  joins and mask-aware closing. Keep the existing request for the clear path. The clear
  encoder uses its original geometry.
- **CUDA later.** The device must receive pads before absorbing the message or
  return the draw to the host. Replaying a clear device draw afterwards cannot
  implement S2. Cover shifted encoding, joins and least-nonce selection as well.

#### Admission and compatibility

The owner permits additive kinds and sets inside epoch 1. Use the ZK backend and
proof kind assigned in [S7, Identifiers and ownership](zk-formats.md#identifiers-and-ownership).
Keep the ZK catalogue separate. An experiment that added one trace set to the clear catalogue
broke generator and verifier checks even though the old committed selections stayed fixed.
Pass explicit candidate lists to searches and project checked ZK records into the
base verifier without a reverse dependency.

`crates/binary-jolt-verifier/src/admission/descriptor/admission.rs::Admission::admit`
remains the only public admission entry. Experimental policy relaxes certificate
coverage for eligible singles only. Release requires a canonical route, full
descriptor-domain coverage under the actual suite and model, feasible placement
and work at every capacity, certified private schedules, and reviewed soundness
and hiding for the complete profile. Recompute phase, completion and hash errors
for the new degrees, restricted challenges, joins, grinding and any sealed sessions.
Keep the book's per-query ceiling of `2^-128` and average-case floor of 127.133 bits
([Soundness parameters, Security target](../docs/book/src/07-soundness.md#security-target)).
Withhold a cell if a discrepancy degree, list bound, resource ceiling, applicable
review or horizon is missing. A valid example cannot establish coverage.

Follow [S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order).
Preserve every clear proof, key, descriptor, registration digest, session preimage,
draw, planner selection and generated protocol table byte for byte. Refresh source
freshness hashes separately. The owner allows a reviewed cosmetic encoding change
only with an explicit S7 list of affected objects and coordinated fixture changes.
S7 currently lists none. Incompatible replacements require another epoch.

#### Combined hiding statement

**P6, game version 1.** For every certified domain and horizon there must be one
efficient, stateful simulator that receives only the public inputs and disclosures
above. For every admissible classical adversary, the difference between its real and
simulated output probabilities must meet the owner's `2^-128` target under the
selected reading below. The experiment covers the joint distribution of all
published bytes, outcomes and oracle answers. Giving each chunk or each component
the whole allowance would not establish this claim.

**Game.** Use [Soundness parameters, Threat model](../docs/book/src/07-soundness.md#threat-model).
Fix the program and trusted preprocessing before the adversary runs. Use a uniformly
random permutation `ψ` on the 1,600-bit duplex state with a 576-bit capacity
and an independent random function `S` with 256-bit outputs for Merkle hashing
(parameters from the book's model). The adversary has unbounded local computation and classical
access to `ψ`, its inverse and `S`. Let `t_ψ` count forward and inverse queries
together and `t_S` count Merkle queries. Write `Q = t_ψ + t_S` for the
shared adversary query budget. Record the verifier's, prover's and simulator's work separately
from that budget. WHIR position draws are part of the schedule. They do not
set the adversary's query budget.

1. The adversary may query before, between and after proof requests. On each request
   it chooses an eligible row, true statement, allowed declarations and satisfying
   witness using its entire history. It can retain that witness and repeat a request.
   The challenger checks eligibility identically in both worlds.
2. In the real world the challenger runs the honest prover with fresh invocation
   randomness. In the simulated world it gives the simulator the public request
   alone. The simulator generates the randomized part of the public view, including
   commitments and any execution digest derived from them. It may program fresh
   oracle entries consistently with all prior answers and the permutation's inverse.
   It cannot replace an answer already given or reset the oracles between requests.
3. Return the complete proof or package, or the observable failure, including any
   exposed retry information. Include verification results and lengths. Keep the
   oracle effects of unsuccessful work. Do not condition on success or grant a
   hidden restart. The adversary outputs a bit. For the specified horizon,
   `Adv(Q)` is the largest absolute difference in its probability of outputting
   one between the two worlds over adversaries with at most `Q` queries.

**Budgets.** The profile's certified chunk limit is the largest number of chunks
that its certificate covers. An instance may declare a smaller horizon but must
never exceed that limit. [S7, Policy and certification](zk-formats.md#policy-and-certification)
defines the horizon word and its encoding for each profile.

The P6 record specifies the game version, metric, query range, maximum number
`P` of proving invocations including aborts, allowed roles, per-run chunk limit,
aggregate chunk and session limits, retry limits and worst-case honest and
simulation work. Use one query history for the whole horizon. The
certificate must cover every legal choice up to these limits, including adaptive
mixtures if permitted. A proof for the largest count suffices only with a reviewed
monotonicity argument.

| Request | Work and observations in one invocation |
|---|---|
| Single | One execution, including any static replay, advice session and inline BitZ work. The initial scope, proposed by the unreviewed hiding-error account, is `P = 1` and one chunk. A larger declared advice horizon does not create additional chunks. |
| Flat run | For actual count `N` within the admitted and caller limits, include First, every Middle, Last and all `N−1` equality certificates, per [S6, Inputs to the combined hiding statement](zk-continuations.md#inputs-to-the-combined-hiding-statement). Count genesis advice once. Include each commitment session and every subsequent use of its identity. |
| Last node | One published root under S6's public bound `B`. Include the observable effects of private child generation and all permitted counts and tree shapes under `B`. Only P8 may justify omitting child observations. |

For each case include any partially completed invocation in the resource limits.
No multi-proof or chunk horizon follows from a clear certificate or a worked
example. Review the single-invocation case first. No horizon has approval.

**Readings of the target.** The unreviewed hiding-error account proposes these
three definitions. The owner fixed the error and the adaptive non-interactive model,
and chose the per-query reading as the headline metric. The certificate uses it.
The other two readings remain diagnostics.

| Reading | Test for the complete horizon |
|---|---|
| Per query | Require `Adv(Q) ≤ Q / 2^128` for every integer `1 ≤ Q ≤ 2^128`. This uses the form of the book's average-case measure. |
| Fixed query budget | Require `Adv(Q) ≤ 2^-128` at the stated budget. The example limits are `2^127.133` from the book’s average-case floor and `2^128` from the unreviewed hiding-error account. Record the exact approved limit. |
| Statistical | Require total variation distance at most `2^-128` for the interactive oracle proof before Merkle and Fiat–Shamir compilation. Total variation is the maximum difference in event probabilities. This diagnostic alone cannot establish adaptive non-interactive ZK. |

**Retries and exhaustion.** For each draw use the deciding component's support,
attempt limit and typed failure. Consume rejected candidates without changing
the event or starting another grind. Follow [S2, Challenges and grinding](zk-pads-and-residual.md#challenges-and-grinding)
for binary covers and Keccak, [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
and [Affine base case and closing](zk-whir.md#affine-base-case-and-closing) for opening
draws, and [S5, Prime-field events](zk-bitz.md#prime-field-events) for prime scalars.
The binary residual excludes zero and one on its covered coordinates. For the
prime residual, import the four restricted challenge supports and their retry costs from
*Inputs to P6* in [S5, P4 theorem required for release](zk-bitz.md#p4-theorem-required-for-release).

The honest prover, simulator and every accelerator follow the least-nonce search
in [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding).
The verifier checks the submitted branch. Only
[S5, Prime selection and retries](zk-bitz.md#prime-selection-and-retries) permits
rolling back a failed projection trial. Restore its transcript and meter only
for the listed exhaustions, then try the next eligible nonce. Never erase the
oracle work. Without a permitted retry, stop on the first failure. At the search
limit return exhaustion. A subsequent request counts as another invocation and requires fresh randomness.
Forbid witness-dependent fallback, resizing, retry and selective publication by
the proving algorithm. Report completeness failures even if P6 establishes that
their distributions coincide.

**One account for the published view.** Use the following inventory for every
profile. The starting decomposition, proposed by the unreviewed hiding-error account, is

```text
Adv(Q) ≤ ε_stat + α Q + β (Q + v_sim)².
```

Here `ε_stat` represents interactive distance, `α` query-dependent guessing,
`β` collision costs and `v_sim` simulator work. This is a proposed form for
that account's model. It supplies neither a complete formula for this protocol
nor coefficients for arbitrary horizons. **No source gives the combined bound
for the specified game.** The rows below specify the inputs that
P6 must reconcile. The display describes the proposed form of the result and
does not add another term.

**Stat** enters the interactive diagnostic and both compiled readings. **Oracle**
enters both compiled readings, using the actual query split for each allowed
budget. **Compiled** also enters both readings even when the event is independent
of adversary queries. For a mixed event separate its interactive loss from its
oracle effect. A zero below is conditional on the indicated proof. A missing
source never counts as zero.

| Contribution and supplier | Reading | Required accounting and evidence |
|---|---|---|
| Binary sends and residual, [S2, Inputs to the adaptive hiding bound](zk-pads-and-residual.md#inputs-to-the-adaptive-hiding-bound) | Stat | Target zero on successful sampling with independent pads. Include intermediate products, repeated Keccak observations, mask polynomial, covers, padded target and all public equations together. P1, as proposed by the unreviewed hiding-error account. |
| Shape, [S4, Proof obligation P5](zk-hidden-shape.md#proof-obligation-p5) | Stat | Target zero additional distance for deterministic declarations, weights, work and lengths at equal public inputs and draws. P5, as proposed by the unreviewed security review. Random paths and commitments belong to S3. No source establishes the full role-specific relation. |
| Packing, [S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing) | Stat | Target zero for the hidden target and both packed halves per the unreviewed hiding-error account. P3 must cover correlated native terms and the derived square. No source gives that joint result. |
| Interactive opening, [S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1) | Stat | Target zero for queried symbols, affine messages, overflow, carried values and masked close per the unreviewed affine-combiner argument. Include early out-of-domain answers with an invertible mask matrix even for repeated points, and the restricted final pair and bundled mask on a one-level tree. Reject exhaustive queries on private trees. [S3, BitZ and source selection](zk-whir.md#bitz-and-source-selection) permits them on the public static source. No source covers the complete adaptive join with a reused static key. |
| Integer pads, [S5, P4 theorem required for release](zk-bitz.md#p4-theorem-required-for-release) | Stat | For prime `q < 2^b`, S5's local pad range size `B` and `h = B mod q`, the proposed distance for `L` pads is at most `L h(q−h)/(qB)` for an independent fixed prime, per the unreviewed hiding-error account. Charge every active invocation. No source proves this substitution conditional on the actual prefix, chosen prime, prior sends and scaled endpoints. |
| Prime residual, quotient and post-selection draws, S5, Prime-field events and P4 theorem required for release | Stat | Target zero extra distance on successful exact sampling, including the public quotient width. Use S5's post-selection scalar count and charge its window exhaustion allowance once per active instance, including late cover rejections. S5 adapts the cover and sampler analysis of the unreviewed hiding-error account. No source proves the full four-coordinate adaptation or the joint exponent reduction. |
| Other sampling and aborts, S2, S3, S5 and S7 | Stat and Compiled | Charge the binary cover exhaustion allowance in S2, Inputs to the adaptive hiding bound. Include Keccak product-point draws, rejected matrices, nonzero mask draws, final pairs, prime candidates and bases, raw and work limits, projection rollback and all observable errors. The public prime sampler has proposed zero extra loss per the unreviewed hiding-error account. No source bounds the complete capped and retried process. Record abort probabilities and justify any cancellation between worlds. |
| Flat and last-node views, S6, Inputs to the combined hiding statement | Stat and Oracle | P7 must supply the incremental joint loss of both uses of each boundary copy, equality requests, seals and any salted state digest. P8 must account for child generation and private framing. No source gives these bounds. Include ordinary components for each role only once. Charge leaf guessing below. The state salt is distinct from leaf randomness. |
| Labelled seed expansion, [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding) | Compiled | Account for replacing the actual secret-seed expansion by independent coins across all labels, sessions and invocations, including seed reuse or prediction. Preserve intentional shared values. Check that the derived packing square consumes no independent randomness and that the last mask and second boundary mask receive distinct streams. No source gives a reduction for S7's SHAKE256 derivation in the book's model. |
| Proof nonces and repeated identities, [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding) and [Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains) | Compiled and Oracle | Use the fresh proof nonce before the first squeeze and in private tags. Retain a reused identity's nonce. Account for collisions, prediction and repeated pre-states across sessions and proofs. The unreviewed hiding-error account proposes the entropy gain. No source bounds this joint event. Count a first-state prediction already included in duplex programming only there. |
| Grinding, [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding), with S5's projection exception | Oracle | Target zero extra distinguishing loss for the distribution of honest search outcomes per the unreviewed hiding-error account. Preserve all tested predicate bits and failures. At success program only the remaining challenge output and hidden state consistently. Count every losing, discarded and exhausted trial in work. No source supplies a horizon-wide exhaustion analysis with projection retries. |
| Duplex programming, S7 sessions and S3 replay | Oracle | The single-proof candidate is `t_ψ 2^(-κ_root) + 2 t_ψ N_prog / 2^576 + (t_ψ + v_sim)² (2^-576 + 2^-1600)` per the unreviewed hiding-error account. Establish conditional first-squeeze entropy `κ_root`, programmed squeeze count `N_prog` and total simulated permutation calls `v_sim`. Include forward and inverse consistency, roots crossing rate blocks, internal capacity hits and bijection collisions. No source extends this to all actual first squeezes, public pre-states and repeated sessions. |
| Unopened leaves, S3, Proof obligations and inputs to S1, and S6 for reuse | Oracle | For a single use the candidate is `t_S Σ_i n_i 2^(-κ_i)` with `κ_i = 128(2^(k_i) − k_i − 1)`, leaf count `n_i` and folded variables `k_i` at level `i`, per the unreviewed affine-combiner argument. Include pre-proof and subsequent queries, all private sources and joins, the full final mask view and consistent internal hashes. No source covers the two-use or adaptive multi-proof case. |

For P9 use [S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding).
Its rounded seed rule, from the unreviewed affine-combiner argument, replaces the earlier seed
count in the hiding-error account. It reserves randomness for the sampled positions, affine
overflow and the extra final observation. Use the corresponding P9 estimate
above, without importing the earlier entropy estimate. Check the
union of positions, coincident queries, both folds and the same tagged identity
for repeated openings. A single-use calculation cannot approve that case.

**Release evidence for P6.** The proof author must give one simulation argument
conditioned on the prior history at each step. Use S7's actual replay,
including the first squeeze of each private session, public static replay and
each repeated binding. Record the maximum work and loss for each allowed
declaration, including failed attempts. Identify shared events once. Explain any
omitted loss and any dependence between terms. Evaluate the reviewed expression
over the entire query and invocation domain. The maximum completion error in a
sealed soundness calculation cannot replace the hiding calculation. Record the
inputs, expression and results with the P6 budgets. Under
[S7, Policy and certification](zk-formats.md#policy-and-certification), the
approval record binds the query, invocation and session limits through the
digest of the P6 record and ties the reviewed proof revision to the profile.
Withhold release when an input is missing or a supported case exceeds the target.

#### Proof obligations

**P1–P9 are all unverified.** The table distinguishes proposed arguments from
experiments. The same outside model reviewer wrote the three unreviewed analyses cited here: a
security review of the plan, a hiding-error account and a hiding argument for WHIR with the affine
combiner (the affine-combiner argument). None of them is in the repository. The checks
below do not establish the proofs. Under [M1-8](#execution), an outside model reviewer checks
the proofs first and the project owner reviews them next. Release separately requires a named
trusted reviewer's approval of the exact proof revision and profile under
[S7, Policy and certification](zk-formats.md#policy-and-certification).

| Obligation and deciding section | Statement to establish | Argument and machine evidence |
|---|---|---|
| P1 · [S2, Proof obligation P1](zk-pads-and-residual.md#proof-obligation-p1) | For every admitted tape, resolving the recorded equations at the committed pads must give exactly the clear stage checks and claims. Simulate the joint masked view and bound false acceptance through batching, product sums, covers and the residual, including empty systems. | Partial argument in the unreviewed security review. A source analysis traced selected products by hand. A CPU experiment measured offset replay at a slot exit and shared tick, without checking full lowering. |
| P2 · [S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1) | Simulate the complete interactive opening from the public history, weights, aggregate target and honest challenges, including early samples, queries, masks, affine rounds, overflow, joins and final reconstruction. Extract one consistent decoded tuple except for the certified phase errors. | Single-source argument in the unreviewed affine-combiner argument. It reports block isolation on concrete layouts over a prime field and rank and base-case simulation checks over `GF(2^8)`. The planner recertification recomputed ordinary examples with planner functions, not the theorem or joint opening. |
| P3 · [S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing) | Prove completeness and bound acceptance of a false combined bit and native equation on both packed halves, including malicious bridge cells. Simulate the trace and square responses with correlated hidden target terms and show that optimized weights equal dense weights. | Hidden-target correction in the unreviewed security review. No machine check of the full reduction or joint proof reported. |
| P4 · [S5, P4 theorem required for release](zk-bitz.md#p4-theorem-required-for-release) | Establish completeness subject to stated aborts and recover the original integer query from the same bits, including the residual, power batch, both congruences, strict quotient bound and mandatory pad partials. Simulate prime selection, retries, endpoints, auxiliary commitment and exponent circuit jointly. | Partial argument in the unreviewed security review. Numerical checks of independent pad bias in the unreviewed hiding-error account. The BitZ planner sweep ran the planner, without checking the integer proof. |
| P5 · [S4, Proof obligation P5](zk-hidden-shape.md#proof-obligation-p5) | Prove that padding and stripping preserve the execution in both directions with exact call coverage, valid advice and halt. Show equality of deterministic metadata and of all public work and weights at fixed draws for equal public inputs. | Requirements in the unreviewed security review. The BitZ planner sweep found identical plans for empty, sparse and full live counts at fixed capacities. No machine check of the full relation reported. |
| P6 · [S1, Combined hiding statement](#combined-hiding-statement) | Give the adaptive simulator and reviewed bound for the complete published view at every certified horizon, including aborts and programming. Separately justify Fiat–Shamir knowledge soundness with the actual grinding, oracle work and sessions. | Partial account in the unreviewed hiding-error account. An engineering review reproduced isolated codec, nonce and draw vectors. No machine check of composition or complete argument reported. |
| P7 · [S6, P7. Proof owed for flat private continuations](zk-continuations.md#p7-proof-owed-for-flat-private-continuations) | Extract a single execution with legal cuts, consistent advice, equal RAM, PC and registers, and the claimed result under the sealed soundness bound. Simulate all chunks and certificates together, including both uses of each boundary and the chosen state variant. | Reuse issue raised by the unreviewed security review. No joint argument or machine check of the private hand-off reported. |
| P8 · [S6, P8. Proof owed for the last node](zk-continuations.md#p8-proof-owed-for-the-last-node) | Simulate the published root for every private child arrangement under the same public bound. Extract a complete execution under an explicit recursive assumption and loss, authenticating every active receipt and excluding inactive evidence. | Disclosure analysis in the unreviewed security review. No full argument or root check reported. The clear compatibility baseline checked node registration only. |
| P9 · [S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1) | Bound the maximum conditional probability of each unopened tagged payload given the complete non-hash view, including both views on reuse. Justify replacing unopened digests while answering adaptive queries consistently before and after publication. | Candidate single-use result in the unreviewed affine-combiner argument. The earlier affine kernel check over `GF(2^8)` in the unreviewed hiding-error account used a different seed assumption. No machine check establishes the production bound. |

### Alternatives Considered

- **Covering stage messages individually.** Some terminal checks multiply several
  hidden values. Recording their equations lets the verifier check sums of products
  in one binary residual while retaining the clear arithmetic kernels. A source analysis counted
  19 intermediate sends beyond 45 endpoint fields in three examples
  ([S2, Intermediate products](zk-pads-and-residual.md#intermediate-products)), so the prover
  must also budget for intermediate sends.
- **Separate mask commitment or routine sheet doubling.** At `log_T = 22` the current planner
  priced the cheapest tested join of a 4,096-cell mask table at 56,573 extra bytes, against
  27,671 bytes for an independent opening, and that join opened every leaf of the tail. A
  planner estimate of mask placement found that private input coordinates avoid
  an extra tree. S3 requires a measured exception before doubling a sheet.
- **Plain folds or salted leaves.** The planner has no certified price for sampled plain folding
  on an untrusted trace in either decoding regime. Keep the affine combiner and recertify its degrees. Unsalted tagged
  leaves avoid per-leaf proof bytes and make P9 mandatory. Among sound options
  that meet the resource limits, prefer fewer serialized proof bytes.
- **Random grinding starts.** The existing verifier bounds the nonce. A simulator
  that chooses a winner without reproducing the failed trials has no justification
  here, per the unreviewed hiding-error account. Keep deterministic least-nonce search.
- **Recursion first.** Flat proofs allow direct verification of the state relation.
  A final ZK node requires separate recursive soundness evidence even if it hides
  its children. S6 keeps that route disabled until its own review.

### Open points

- **Horizons.** The owner approves the invocation and chunk limits for each
  profile. Keep the statistical diagnostic.
  No source establishes an aggregate budget for repeated proofs or flat packages.
- **Compiled simulation.** The P6 author must supply the missing seed-expansion
  argument in the book's model, the joint nonce collision and prediction terms,
  first-squeeze entropy for the actual sessions, and consistent duplex and Merkle
  programming across prior requests. No report supplies the combined expression.
  An independent proof reviewer must check it against S7's complete event replay.
- **Sampling and failure.** S2, S3 and S5 implementers must freeze and replay the
  bounded samplers, prime rollback, discarded work and grinding exhaustion. P4 and
  P6 reviewers must check the conditional integer-pad substitution, the prime
  cover adaptation, failure distributions and total loss. No source supplies
  those bounds for the implemented schedules.
- **Component proofs.** Independent reviewers must settle P1–P5 and P9 against
  concrete profiles, especially shape equivalence, adaptive joins, correlated
  packing, conditioned closing and the unsalted leaf argument. S3's planner
  must reject missing phase inputs pending those reviews.
- **Measurements.** The implementation team must check the clear baseline of
  [S7, Compatibility](zk-formats.md#compatibility), measure timing variation, reconcile seeded transcripts, sweep capacities with
  actual counts and measure whole proofs, including the 602-byte overrun of the estimated trace opening. The owner
  sets the private fraction ceilings, any rare sheet exceptions and the final
  raised BitZ cap from that evidence.
- **Later profiles.** S6 implementers must measure both state variants and padded
  guest limits. The owner chooses the flat variant, any state salt length and
  performance limits. No source supplies the repeated-opening, state-digest or
  child-observation bounds. Require P7 and P9 review for the flat case, P8 and
  separate recursive soundness review for the root, and P6 review of each profile.

## Documentation

When the design lands, expand the short summary of this proposal in
[Zero knowledge](../docs/book/src/future/zero-knowledge.md) with the approved design
of the seven specs. Move the chapter into the protocol part of the book. Include the disclosure
table, proof assembly and approved security statement. Mark clear proofs explicitly
in [Introduction](../docs/book/src/00-scope.md) and update the roadmap and guides.

- Update [Architecture](../docs/book/src/protocol/architecture.md), [Execution](../docs/book/src/03-execution.md),
  [PIOP relations](../docs/book/src/protocol/piop.md), [Precompile families](../docs/book/src/04-families.md),
  [BitZ](../docs/book/src/protocol/bitz.md) and [Layout and stage order](../docs/book/src/05-layout.md)
  with the private relations and stage reductions.
- Update [Transcript](../docs/book/src/01-transcript.md), [Commitment](../docs/book/src/02-commitment.md)
  and [Formats and epochs](../docs/book/src/08-formats.md) with session separation,
  the hiding opening, additive policy and clear compatibility.
- Put the reviewed game, soundness and hiding results in [Soundness parameters](../docs/book/src/07-soundness.md),
  [Soundness proofs](../docs/book/src/security/proofs.md) and [Proof supplements](../docs/book/src/appendix/proof-supplements.md).
  Record the design choices in [Design rationale](../docs/book/src/decisions.md).
- Update the crate map, prover, planners, formal verification and benchmark chapters
  with their measured or checked scope. Update [Continuations and recursion](../docs/book/src/06-continuations.md),
  the recursion roadmap and CUDA chapter as their gates open. Keep proposed and
  certified modes distinct.

## Execution

The shared components of the first M2 wave have landed on main: the seed and its labelled
streams (`crates/binary-jolt-zk-prover/src/seed.rs::Streams`), the tag framing
(`crates/binary-jolt-verifier/src/transcript/tag.rs::tag`), the send contract
(`crates/binary-jolt-transcript/src/event.rs::Sends`), checked linear requests
(`crates/binary-jolt-arith/src/linear.rs::LinearEquations`), the driver split
(`crates/binary-jolt-prover/src/commitment/driver.rs::BitsCommitmentDriver`), the three
ZK crates with their dependency check (`scripts/ci/check_zk_dependency_direction.py`) and
the clear compatibility baseline of [S7, Compatibility](zk-formats.md#compatibility). No
end-to-end ZK mode exists. The specs describe the rest as work to do and the landed parts
as code to check.

Version 1 targets CPU single proofs for every legal configuration. Public and
committed programs support bare executions. The advised single route requires
a committed program. Cover RV64I, M, Xbigint, Zbc, Xgf128, Zicclsm and Xkeccak,
including legal combinations. Coverage of a configuration never implies admission
of every capacity vector. Flat private continuations are the first multi-chunk
release. Recursion and device proving have separate gates.

Three subtasks have their own exit criteria. **M1-8** records the proof review
sequence: an outside model reviewer checks P1–P9 first and the project owner next.
**M5-9** integrates the first public RV64I proof under the experimental policy and exits
when the endpoint lookup passes. **M6-7** completes the private halt and exits when the
hidden-halt tests pass.

At M5-9 the first integrated public RV64I proof runs only under the experimental
policy. The verifier reads the final PC only in the private endpoint lanes, and only the
staged fixture's header still carries a final PC word. Release
requires the private halt at M6-7 under [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice)
and [S7, Policy and certification](zk-formats.md#policy-and-certification).

| Plan milestone | Specs | Exit evidence |
|---|---|---|
| M0 · Development baseline | S1, S7 | Verify the source sync against the approved exceptions, CI coverage and protected development branch. |
| M1 · Design | S1–S7 | Review the proposed specs, decisions, wire census, experiments and obligation registry. Record the M1-8 proof review sequence, an outside model reviewer first and the project owner next. Resolve shared interfaces before code relies on them. The clear compatibility baseline may run in parallel. |
| M2 · Shared code | S2, S3, S7 | The first wave has landed (see above). Before ZK code changes shared paths, check that the clear compatibility test runs in CI and matches its frozen table hash, and set separate proving and verification tolerances from unchanged runs. Exercise counting and recording on the first verifier stages. Check the event, seed and opening interfaces. Pass clear compatibility, downstream driver, dependency and guest checks. |
| M3 · Recorded stages | S2, S3, S4, S7 | Exercise public RV64I through an experimental row and test-only opening. Compare revealed test rows with clear checks and count every send. |
| M4 · Residual | S2, S3 | Match clear verdicts with the binary residual and deferred equations. Run simulator fixtures without a production clear check. |
| M5 · Hiding WHIR | S2, S3, S7 | Price and check the encoder and opening in parallel with M3–M4 after the initial shared slice. Integrate the public RV64I proof at M5-9 and test the endpoint lookup. Report remaining shape leaks. |
| M6 · Shape and families | S2–S4, S7 | Pass equal-shape tests, hidden halt, advice, committed program, Keccak and every non-BitZ family. |
| M7 · Integer arithmetic | S2–S5, S7 | Verify all-family single proofs including mixed integer routes, reprice the frontier and benchmark real programs. |
| M8 · Single release | S1–S5, S7 | Approve P1–P3, P5, P6 and P9, plus P4 for integer routes. Require S7's approval records, generated certificates, passing cost and drift checks, updated book and independent final review. |
| M9 · Private continuations | S1–S7 | Start with committed, advised Zicclsm runs. Require P7, joint P9 and updated P6, certified profiles and package tests. Later, gate the last node on the approved guest, both child branches, P8, recursive soundness and a separate profile. |
| M10 · CUDA | S1–S5, S7 and S6 for chunks | After M8, require mock rejection and fixed-seed CPU/device agreement on bytes, roots, draws and least nonces on real hardware. Device continuations require M9 and a further integration test. |

## References

- [Binary Jolt book](../docs/book/src/SUMMARY.md), especially
  [Soundness parameters](../docs/book/src/07-soundness.md) and
  [Zero knowledge](../docs/book/src/future/zero-knowledge.md).
- The [shared interfaces](#shared-interfaces) record the rulings of the engineering reviews of
  earlier drafts. Those reviews covered engineering consistency and do not certify security.
- See the [design choices](#components), [performance targets](#performance), [proof obligations](#proof-obligations) and [milestones](#execution).
  Numerical targets and protocol identifiers are decisions. The cost table distinguishes
  measurements, computations and estimates. This spec states the results it uses from the
  unreviewed experiments and analyses behind the draft, which are not part of the repository.
- The outside model reviewer's security review, hiding-error account and affine-combiner
  argument all await independent review.
