# Spec: Zero knowledge for BitZ integer arithmetic

| Field | Value |
|---|---|
| Author(s) | An engineering reviewer |
| Created | 2026-12-22 |
| Status | proposed |
| PR | [#12](https://github.com/a16z/binary-jolt/pull/12) |

## Summary

BitZ proves integer arithmetic over a prime field whose modulus the verifier can choose
after the witness commitment. The clear proof reveals field evaluations and the last
integer column sums. In zero-knowledge (ZK) mode the prover commits random integers
with the trace, uses their residues to hide the field messages and commits a bounded
quotient in place of the last sum. A single exponent circuit reduces the integer query
and the checks on its pads to claims on committed bits. The verifier admits only
capacity vectors for which it can plan that circuit with one terminal column.

## Intent

### Goal

Prove RV64M and Xbigint arithmetic in adaptive non-interactive zero knowledge with
a hiding error of at most `2^-128` for the whole proof, including flat private
continuations.

The [BitZ chapter](../docs/book/src/protocol/bitz.md) defines the integer relations.
Flat continuations prove consecutive chunks separately and link their private
boundary states. The verifier learns the chunk count and the uniform public profile.
Write `Fq` for the field modulo the odd prime `q` and `H` for the binary field
`GF(2^128)`. A pad is secret randomness reserved for one sent element. A residual
is the difference between the two sides of a verifier check. The ZK verifier
records checks on hidden values as equations in the pads. BitZ needs its own
residual zero-check over `Fq`. The exponent circuit uses the common stage protocol
over `H`. WHIR, the commitment scheme, opens only binary-field claims.

### Invariants

| Property | Enforcement |
|---|---|
| The public statement, configuration, capacities and chunk profile determine every dimension. Live counts, active slots, record contents, pads, sums and the quotient stay hidden. | Admission derives the layout and schedule before reading stage bytes. The shape test compares empty, sparse and full executions. |
| Each binary stage send takes one binary pad. Each prime-field send uses one reduced integer pad, scaled at the two endpoints. The prover writes and absorbs the same masked vector once. | A typed event cursor checks stage, member, occurrence, field, encoding, width and action. It rejects missing, duplicate, misordered and unused slots. The transcript test checks shared rounds. |
| Every integer pad is fixed before prime selection. Every partial and quotient bit is fixed before the exponent challenges. | Separate trace and auxiliary commitment states enforce this order. The decoder rejects missing roots, unexpected roots and noncanonical residues. |
| The prime-field reduction authenticates the same bits as the binary opening. | The verifier derives all bit weights and source offsets. It rejects a failed residual, exponent, parity, bridge or opening check with a typed error. No prover-supplied plan or unchecked conversion between fields is valid. |
| Every admitted terminal has one column and satisfies the integer bound below. | The planner checks dimensions, work and prime bounds with checked arithmetic. The verifier rejects unsupported models, overflow and infeasible schedules before allocation. |

The target and the format decisions below are requirements from the project owner's
[design decisions](zk-overview.md#components). Counts for existing code are measured or computed
from source as marked. Counts for the proposed protocol are estimates derived
from the stated construction. Indices, field identities and protocol identifiers
denote definitions.

### Non-Goals

This spec does not change the integer instruction semantics, expand the record
law, hide public capacities or choose new WHIR parameters. The hidden-shape
specification (S4) defines activity and neutral records. The continuation
specification (S6) defines the flat hand-off. Recursion comes later. This spec
states the proof obligation P4 and does not discharge it.

## Evaluation

### Acceptance Criteria

- [ ] At M7, the CPU route test proves and verifies single proofs on all
  three routes below, including a word operation with a fixed prime,
  a sampled prime, shared Keccak rounds and the one-level witness example.
  Until M9, admission rejects flat chunks as disabled roles. At M9 the test
  verifies a flat package under [S6, Certified continuation profiles](zk-continuations.md#certified-continuation-profiles)
  with a distinct BitZ trace and auxiliary commitment per active chunk.
- [ ] The shape and transcript tests reproduce the clear counts below for the
  same fixtures, reconcile every ZK byte and pad, and find no raw terminal sum.
  A positive capacity with no live records still runs BitZ.
- [ ] The algebra test checks the recorded equations against the clear verifier
  and an independent integer calculation through every reduction level. Both
  sides derive identical public weights, challenge order and opening sources.
- [ ] Under the clear planner's pricing, the planner test reproduces each minimum
  of the [offline replay population](#offline-replay-population) and rejects one unit below it. Separately,
  the ZK generator and an independent enumerator agree on the full winning
  tuple, charge vector and all rejections at the cap and one unit below.
- [ ] Each negative fixture returns the failure specified below. Removing
  or invalidating P4 evidence omits the release cell and admission refuses it.
  Finalization rejects an unconsumed residual or opening obligation.
- [ ] The paired benchmark reports the costs below and reconciles the byte
  totals with the encoded proofs. The compatibility fixtures pass with every
  intentional change recorded by the formats specification (S7).

### Testing Strategy

Keep the clear `proof_golden`, `wire` and `tamper` suites, integer vectors,
frontier generation and shared-round tests passing. Existing anchors include
`crates/binary-jolt-prover/tests/rest/bitz/staged/determinism.rs::late_integer_sha3_proof_bytes_are_frozen`,
`crates/binary-jolt-prover/src/prover/tests/opaque.rs::stages_run_over_an_opaque_domain`,
`crates/binary-jolt-prover/src/prover/tests/writers.rs::offset_keccak_sends_replay_event_by_event`,
`crates/binary-jolt-prover/tests/e2e/bitz/exponent.rs::shared_ticks_keep_the_clear_products`
and `crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::frontier_is_generated`.
Run the relevant crates with `cargo nextest run --locked --cargo-quiet`.

| New test and keep class | Independent observation |
|---|---|
| Routes (a) | The public entry points accept valid proofs for public and committed programs. Fresh seeds change proofs without changing the statement or result. |
| Shape and transcript (d) | Freeze both codecs, root order, challenge prefixes, event offsets, nonces and source spans. Compare equal capacities with no live records, one per reserved class and full occupancy. Include absent BitZ, zero outer rounds, a single witness level and shared ticks. |
| Algebra (c) | On small exhaustive inputs, compare the residue histogram, affine replay, residual sum, batched bit query, exact partials and quotient with direct arithmetic. Exercise zero and maximal quotient, nonzero high pad bits and both parities. |
| Planner (c) | Check the vectors below at the minimum and one unit below it. Compare regenerated tables with checked-in tables and direct search. Record trace expansion, auxiliary capacity and charges separately. |
| Rejection (e) | Check each failure below separately, including the first failed phase. |
| Backend agreement (d) | When CUDA supports ZK, compare seeded CPU and device events, bytes and challenges, including shared ticks. Reject unsupported device geometries explicitly. |

The transcript fixture (d) includes the S7 advised mixed-route instance, the
empty placement and each legal nonempty reservation case. Freeze the inputs,
nonce, selected prime, consumed draws, post-selection state and first actual
integer challenge for fixed, sampled and retried prime runs. Include a
single-slot, single-equation case where that first draw is the inner batch.
Compare the prover, stream verifier and an independent transcript replay
against the same frozen vectors. Force each sampler limit in a component test.

For each of the third and fourth residual coordinates in turn, use the
restricted prime draw from [S7, Independent codec vectors](zk-formats.md#independent-codec-vectors).
Force a rejection followed by success. Check the extra window, unchanged
grind count, accepted coordinate and next draw against independent replay.
Then reject both windows at that coordinate. Require `ChallengeExhausted`
before the next send. Check the P6 counts on both paths.

For the prime endpoint, freeze the expanded event ordinal, width two,
ordered lanes `(a,d)` and the next challenge `theta` after the batch grind.
Compare the prover, stream verifier and independent replay with this fixture.
In the cursor test, replace the vector with two singleton sends carrying
the same residues. Require rejection at the first width mismatch.

In the shared Keccak fixture, compare the first affected draw, one shared
tick and the permutation count with [S7, Independent codec vectors](zk-formats.md#independent-codec-vectors).
For a two-level opening and a joined opening, reconcile each frame with
the encoded byte ranges and replay the next draw. Reject gaps or double
charges in the byte totals.

For the one-level witness test, require the pad reductions and their auxiliary
root. Even the smallest case `m=0, n=7, E=1` needs 28 pads and at least
7,056 bits, exceeding 4,096 terminal rows (computed from the send count in
[Clear sends and their replacements](#clear-sends-and-their-replacements), the clear planner's geometry and the
width below). Only synthetic algebra fixtures use a quotient-only auxiliary
input or a zero-round first exponent layer. Neither fixture enables a row.

Use fixed draws and change one input at a time in the following tests.
Use component tests for relation failures so an earlier transcript mismatch
cannot hide the check. Error names below describe the required typed failures.

| Mutation (e) | Expected failure |
|---|---|
| Residue at least `q`, missing auxiliary commitment, extra raw sum appended to a bounded section | Decoder rejects noncanonical residue, truncated commitment or trailing bytes respectively. |
| Swap trace and auxiliary roots across sessions, or change a committed pad bit with the opening fixed | Commitment replay rejects the wrong role or sample. For a changed bit the joint opening rejects the authentication path. |
| Change a residual coefficient with the batch inputs fixed, or alter a mirror read | Prime residual output equation or S4 mirror equation fails in the decoded comparison. |
| Change a terminal coordinate or high quotient bit with a nonidentity base | Terminal product equation fails. |
| Flip the low quotient bit, or give the parity component integers differing by the group order | Parity equation fails, including when the group exponents agree. |
| Omit a split, change the aggregate target, or leave a pending equation | Split count, split sum or finalizer reports an unfinished obligation respectively. |
| Replay a clear proof as ZK, change the budget or use a disabled chunk role | S7 admission rejects the mode, model or role before the body. |

For the release generator test (e), delete P4 evidence, then independently
change its model, schedule, statement version or bound. Each run must omit
the affected cell. Check missing coverage through
[S7, Policy and certification](zk-formats.md#policy-and-certification).
Human review approves evidence. The generator checks that approval against
the exact inputs, including the P6 bound for the supported horizon.

ZK changes proof bytes and needs descriptor, key-binding and proof fixtures.
[S7, Identifiers and ownership](zk-formats.md#identifiers-and-ownership)
alone assigns identifiers. Allocation does not enable a schedule. Follow
[S7, Compatibility](zk-formats.md#compatibility) for clear vectors,
generated artifacts and the clear baseline. CUDA must pad before
device absorption and pass the backend test before enablement.

### Performance

Use the clear send counts in [Clear sends and their replacements](#clear-sends-and-their-replacements) as the clear baseline. The following
estimates count the proposed residual and batching scheme below. They exclude
changes in the WHIR schedule unless stated. Let `Q` count clear prime-field
sends, `U` raw terminal sums and `L` all ZK prime-field sends. Write `b` for
the public prime bit bound and `r` for the terminal row exponent. B and C
are the committed routes in the [wire table](#clear-sends-and-their-replacements).

| Cost | Increment over the same clear route |
|---|---|
| Prime-field wire, estimated from the clear send counts and MORPS phase one | Replace each old residue in place. Add four pairs of coefficients and two endpoints, so `L = Q + 10` when present. Delete `U` raw words. The change is `(10 - U)` field-width words and five positive grinding sites for the residual and batching. Use S7 for the encoded sizes. |
| Trace storage, estimated from the clear send counts with the pad width of the outside hiding-error analysis, unverified (P6) | Reserve `L(b + 136)` private bits, equivalent to `ceil(L(b + 136)/128)` packed cells in isolation. At `b = 116`, the B, C and scaled C26 examples need 60, 81 and 239 cells respectively. No BitZ means zero. Count binary pads separately. |
| Auxiliary storage, estimated from the clear planner's geometry | For `P` nonterminal columns across both input blocks, commit `128P + r` bits before alignment. Subtract `128P_clear` for the old columns. A previously single-level proof gains an auxiliary commitment. |
| Binary wire and pads, estimated from the clear stage sends and hand-traced intermediate products | Count the new forest and shared tick schedule minus the old one. Add one sent mirror per required mirror, plus any padded intermediate products from the common binary residual. Each extra binary send costs one field-width word and one private binary-field cell. |
| Verifier work, estimated from the clear planner's cost model and MORPS phase one | Add four quadratic folds, two evaluations on the residual grid, one endpoint product, one batching draw, five grind checks and a linear pass over the pad coefficients. Price the extra forests, quotient leaves, bridge and joint opening separately. The quotient bases need at most one inverse-power base and `r - 1` successive squarings. |

**Example estimate for one MUL without Keccak.** Take a single MUL record of
capacity one, so `log_N = 8`, and count sends as in Clear sends. The clear planner selects
16 rows and 16 columns. For a ZK accounting example, keep the 256 witness
bits until the terminal and choose pad row exponents 9, 9 and 8. The 30
pads of 255 bits occupy 60 packed cells. The virtual pad rectangle has
32 by 256 bits. Its reductions produce 16, 4 and 2 columns, leaving 256
bits to merge with the witness. This gives `r = r_max = 9`, hence `b = 119`,
and 2,825 auxiliary bits before alignment.

Using the source counts in
`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::sent_values`
and `crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::batch_counts`,
this example grows from 2 layers and 10 rounds to
5 layers and 55 rounds. The standalone forest sends 250 binary elements
instead of 49, including roots, children and leaves. At 5 products per
round and 6 per layer, the layer work increases by 243 binary products.
These estimates exclude splits, binary residuals, nonces and opening costs.
The example illustrates the calculation. Admission still has to price it.

Run paired `binary-jolt-bench-prod` measurements on the same host at `log_T = 22`
for public RV64I, committed production and all families. Report proof bytes,
peak memory, prove and verify times, pad fraction of trace inputs, auxiliary
symbols, transcript permutations and model units. The whole-proof targets in
[S1, Performance](zk-overview.md#performance) are +10% bytes, +10% prover time and +20% verifier time.
No paired measurement establishes these targets yet.

## Design

### Architecture

The shared ZK crate derives the event layout and weights from the public shape.
The ZK prover keeps clear values for arithmetic. The ZK verifier runs the same
stage checks over recorded values under the active modulus. It passes only
claims over `H` to the joint opening. The common pads and residual specification
(S2) handles binary stages. Use [S3, BitZ and source selection](zk-whir.md#bitz-and-source-selection)
for the ordered sources in each role and [S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing)
for the bridge to the joint opening. Retain the affine combiner on private
WHIR levels.

```text
S7 execution instance with applicable advice and cut bindings
  -> trace root (witness, integer pads, binary pads and masks)
  -> prime -> outer -> inner -> residual -> batching challenge
  -> auxiliary root (partial bits and quotient bits)
  -> exponent circuit -> bridge and binary checks -> joint WHIR opening
```

#### Clear sends and their replacements

Let `m = log_slots`, `n = log_N = log_bits` and `E` be the maximum number of
equations per record across reserved classes. The outer zero-check sends two
coefficients of the quadratic cofactor per round and then `E` ordered triples
`(A_e,B_e,C_e)`. With one slot it sends only the triples. The inner sum-check
sends two coefficients per round and the final bit evaluation `u`. Thus
`Q = 2(m + n) + 3E + 1`. The clear prover also sends one raw little-endian
`u128` per terminal column. Both kinds occupy 16 bytes. These counts come
from source,
`crates/binary-jolt-verifier/src/bitz/piop/wire.rs::PiopProof::wire_bound`
and `crates/binary-jolt-prover/src/bitz/exponent/batch.rs::forest_head`.

| Route and evidence | Trace exponent | Capacity per present class | Outer + inner residues | Q | U |
|---|---|---|---:|---:|---:|
| A, public RV64I, measured | 1, 12 | absent | 0 + 0 | 0 | 0 |
| B, committed RV64IM with Keccak, Zbc and Xgf128, measured | 3, 12 | 1 | 3 + 17 | 20 | 16 |
| C, B with Zicclsm, Xbigint and committed advice, measured | 4, 12 | 1 | 8 + 23 | 31 | 8 |
| B, computed from source | 22, 26 | 65,536 and 1,048,576 respectively | by formula | 84, 100 | 32, 32 |
| C, computed from source | 22, 26 | 65,536 and 1,048,576 respectively | by formula | 95, 111 | 4, 1 |

The census of the clear wire format in
[S2, Send inventory](zk-pads-and-residual.md#send-inventory) gives the fixture dimensions
and method. At unit capacity it accounted for every byte and measured B with MUL, carryless multiplication, binary-field multiplication
and short Keccak. C adds crossing loads and stores, slot-zero MulMod and
the Keccak sponge. At unit capacity the source projection for B and C at
both larger sizes keeps the measured counts. Size pads from the formula even
when a row exceeds the largest example of 111.

The clear verifier reduces each sum modulo `q`, exponentiates it and reads its
low bit for parity. ZK removes that entire wire vector and its absorption.
It also hides nonterminal root evaluations, exponent rounds, children, leaves,
splits, auxiliary reductions and bridge values. Grinding nonces remain public.

#### Commitments and draws

[S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
defines the preamble and session domains. Use the event table in
[S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding)
and the versioned seed derivation in
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding).
Require the preamble to bind the statement, program or key, capacities, optional advice,
placement, role and model before the trace commitment. Preserve the relative
order of existing events in
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace`.
Require S7's fresh per-proof nonce before the first squeeze and independent
streams per proof, chunk, field and event (per the outside hiding-error analysis, unverified, P6).
The public nonce is separate from grinding nonces.

Use the configuration and reservation table in
[S7, BitZ execution model](zk-formats.md#bitz-execution-model) for the model,
placement digest, arithmetic presence and transcript tag, including the
empty placement. Bind the applicable model even with empty reservations.
Only the arithmetic is absent then. Skip its draws, sends and auxiliary
root. With any reserved integer class run the full sequence even when all
slots are inactive. M and Xbigint share a prime, query and exponent circuit.

Apply the following dependencies to each enabled execution role.

1. In flat proofs bind the advice identity and applicable cut identities
   under [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate)
   before the chunk's first challenge. Commit both boundary copies before
   either side's boundary draws. Commit the witness and all pads in the
   trace and complete its sample answers before selecting the prime.
2. Select the prime as specified below. Run the integer query and the
   prime-field residual. Bind both endpoints before drawing `theta`.
3. Compute the combined query, its partials and quotient. Finish the private
   auxiliary commitment and its sample answers after `theta` and before
   any exponent draw. Extend
   `crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`.
4. Run the binary stages, including the local boundary requests when
   present. Complete the binary residual before S3's joint opening.
   Open genesis advice only where S6 requires it. A chunk opens its
   trace and auxiliary input once. Seal it after finalization. A cut
   certificate uses its own codeword and never reopens the chunk's pads.

#### Prime selection and retries

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose`
plans the source. Follow
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_stream`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::replay` and
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::bind_prime` for replay.
Derivation alone binds the modulus. Neither party sends or absorbs `q`.
A fixed source returns the planned prime without a nonce or sampler draw.
For every source the next integer draw starts at the successful transcript
state. Draw the record coordinates first if `m > 0`, otherwise the guard
weights if `E > 1`. With neither, send the triples before the inner draw.
Use the same rule after a retry. Discarded trials contribute no events
to this state.

For a sampled source, check the projection nonce when its difficulty is
positive. Draw uniform odd candidates in the planned half-open interval.
Skip candidates with a prime factor at most 257 (computed from source).
Draw independent uniform bases in `[2,candidate-2]`
until failure or all tests pass. Use the first passing candidate.
Keep the caps from source in
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::MAX_PRIME_CANDIDATES`
and `crates/binary-jolt-integer/src/sample.rs::sample_below`.
Each trial permits 4,096 candidates, 70 strong tests per surviving candidate,
19,788 raw draws including rejections and 256 attempts per range draw.
Reject a submitted branch on `CandidatesExhausted`, `RawDrawsExhausted`,
`Draw(Exhausted)` or `WorkBudgetExceeded`. Propagate transcript failures.

For nonce search and verification on every backend follow
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding).
On projection only, discard an aborted sampler trial, restore the
pre-trial transcript and meter, and resume at the next nonce as in
`crates/binary-jolt-verifier/src/bitz/prime/retry.rs::prove_with_search`.
Retry only the four exhaustion cases above. Report `RetryExhausted` at
the search limit or `SingleAttempt` on abort without a projection grind.
Other positive sites fail with grinding exhaustion when no nonce passes.
P6 must account for honest search and discarded trials (per the outside hiding-error analysis, unverified).
No other stage restarts a failed draw.

#### Prime-field events

Use [S2, Order of events](zk-pads-and-residual.md#order-of-events) for
the cursor and the event table in
[S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding)
for every wire and transcript action. Apply the mask once after compression.
An absorb-only event must be publicly derivable. A skipped alias consumes
nothing. Derive hidden input claims without absorbing their clear values.
Each draw below follows its grind. A zero-length vector has no draw or grind.

| Phase in order | Send before draw | Draw in coordinate order | Loss per draw site |
|---|---|---|---|
| Outer initialization | None | `m` record coordinates then `E-1` guard weights | `m + [E>1]` |
| Each outer round | Cofactor pair | One scalar | 2 |
| Inner initialization | `E` triples in equation order | `3E` independent weights in triple order | 1 |
| Each inner round | Quadratic pair | One scalar | 2 |
| After the inner rounds | Padded `u` | None | None |
| Each of four residual rounds | Quadratic pair | One scalar outside zero and one | 2 |
| Batch | One width-two event `(a,d)` | One `theta` | 4 |

The first four losses follow
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::sites`
and the order follows
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run`.
For ZK, sample uniformly on `Fq` except where restricted. For support
size `S`, request a uniform integer window of size `2^w` from S7's
prime challenge codec. Reject values at least `floor(2^w/S) S`. Reduce
the accepted integer modulo `S`, adding two for the restricted support.
Use at most two windows per scalar, including the first. Require S7 to
provide `w - b >= 128` for this rule. Consume the next window on rejection
without another nonce, then fail with `ChallengeExhausted` on a second
rejection. This sampler applies to every ZK draw after prime selection,
with `S = q` outside the residual rounds. Clear proofs keep their draws.
Freeze both rejection paths. Because both endpoint multipliers depend on
all four coordinates, S5 adapts the outside hiding-error analysis's fix for the two cover
challenges (unverified), which excludes zero and one, by excluding zero and one on every coordinate
of `z` (P4 and P6).

#### Integer pads

For a candidate schedule let `r_max` be the maximum row exponent including
the pad reduction and merged terminal. Set `b = 128 - r_max` and require
`q < 2^b` (computed from source), once, before drawing any pad or
recording any row. For each sent residue sample an
independent uniform integer `p_i` in `[0, 2^(b+136))` (width per the outside hiding-error analysis, unverified,
P4 and P6). Number residues by event, then by lane within each event.
Draw each pad from the `integer-pad` stream of
[S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
at its event's ordinal with its lane as the slot. Integer event `k`,
counted from zero in send order, takes the expanded event ordinal `o+1+k`,
where `o` is the intermediate block's ordinal. The two endpoint pads
belong to the endpoint event `(a,d)` below, slot 0 for `P_a` and 1 for `P_b`.
The verifier's cursor checks each event's identity and width in send order
and requires every event. It receives the endpoint as one width-two event,
whose lanes are the free cells, so the endpoint reads no further pad.
Store each pad in that order, least significant bit first, in a disjoint
private input region of the trace codeword. Allocate outer coefficient
pairs, triples in equation order, inner pairs, the query value, residual
pairs and the two endpoint pads in that order. The exact bit count is
`J_bits = L(b+136)` with arithmetic and `J_bits = 0` without it. Address
bit `j` of pad `i` at relative bit `i(b+136)+j` across packed cell boundaries.
Pass this exact bit count and order to [S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function).
Use its absolute mapping and alignment. Do not round the integer subtotal
to a cell boundary. Reject out-of-range accesses. The exponent leaves and
the opening must authenticate the same Boolean coordinates.

After selecting `q`, use `P_i = sum_j (2^j mod q) p_{i,j}` in `Fq`.
Normally send `v_hat_i = v_i + P_i` modulo `q` and record
`v_i = v_hat_i - P_i`. The two residual endpoints below use nonzero public
multipliers on their pads. Decode canonical residues only. Keep the original
quadratic formats in
`crates/binary-jolt-verifier/src/bitz/piop/rounds.rs::reduce_stream`.
The prover folds clear polynomials at the challenges from the masked wire.
The verifier folds affine expressions, including the omitted coefficients.
For an outer cofactor it receives the masked linear and quadratic coefficients
and recovers the constant from the equality-weighted sum rule. For an inner
round it receives the masked constant and quadratic coefficients and recovers
the linear term from the ordinary sum rule.

Size from this shape only. Import the witness counts and order from
[S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order)
and the binary subtotal and order from
[S2, Public layout and private coordinates](zk-pads-and-residual.md#public-layout-and-private-coordinates).
Count integer bits separately. Apply [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection)
for the trace floor, smallest supported fit, private fraction limit and
one-sheet expansion rule before allocation.

#### The prime-field residual

The only hidden products in the two integer sum-checks occur in the normalized
outer terminal. Let `s` be its output, zero if there were no rounds, and
`eta_e` the public equation weights with `eta_0 = 1`. The required relation is

```text
sum_e eta_e A_e B_e = s + sum_e eta_e C_e.
```

Individual triples at a random point need not satisfy `A_e B_e = C_e`.
The current catalogue gives at most four products and twelve
terminal elements, computed from
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor`
and `crates/binary-jolt-verifier/src/bitz/piop/verify.rs::OuterChallenges::check_residual`.
Use the affine expressions for the triples in the inner batching rule. Record the
inner output equation `s_in = W(rho) u`, where `rho` is the inner challenge
point and `W` the public weight polynomial. Never divide by `W(rho)`.

This draft instantiates the four-round check with the two free cells
of [MORPS](https://github.com/idealgroup/MORPS). A free cell is a random entry whose partner in the
product is zero. It hides an endpoint without changing the Boolean sum.

1. Form two length-16 arrays `A'` and `B'`. At index `e < E` put
   `eta_e A_e` and `B_e`. Reserve index 14 for `(P_a,0)` and 15 for
   `(0,P_b)` using the two endpoint pads. Fill every other entry with zero.
   Reject layouts with more than twelve product slots.
2. Starting from `s + sum_e eta_e C_e`, run sum-check on the product of the
   multilinear extensions of these arrays, low bit first. In each round send
   padded `c_0,c_2` for the quadratic. For incoming claim `v` recover
   `c_1 = v - 2c_0 - c_2` on the hidden coefficients. Evaluate at a fresh
   challenge uniform in `Fq` excluding zero and one. Use bounded rejection
   sampling and reject exhaustion.
3. At the resulting point `z`, send one vector of width two with
   `a = A'(z)` first and `d = B'(z)` second. Bind the entire vector
   before the batch grind and draw of `theta`.
   The endpoints already include their pads with multipliers `eq(z,14)` and
   `eq(z,15)`, both nonzero. Here `eq(z,i)` is the multilinear indicator
   of the Boolean index `i`. Do not pad them twice. Record the final
   running claim `s_res = a d` and both endpoint equations. Since `a,d`
   are on the wire, their product is public. All three equations are affine
   in the committed pads. The earlier round coefficients have independent
   pads even though the clear polynomials depend on the free cells.

#### From prime-field checks to the exponent circuit

WHIR cannot directly open the prime-field pad rows or residual endpoints.
The proposed remedy is to batch them into the exponent circuit's bit query
(proposed by the outside security review, unverified). The following
instantiation fixes the row order and accounts for the degree of the batch.

Write `x` for the logical witness bits. After binding the endpoints, form
these left sides in order, each with required value zero in `Fq`. Evaluate
all hidden expressions by the pad substitutions above.

```text
D0 = sum_s eq(rho,s) x_s + P_u - u_hat
D1 = s_in - W(rho) (u_hat - P_u)
D2 = s_res - a d
D3 = sum_e eq(z,e) eta_e A_e + eq(z,14) P_a - a
D4 = sum_e eq(z,e) B_e       + eq(z,15) P_b - d
```

Reconstruct omitted round coefficients from the running claims. This includes
the outer terminal relation in the starting claim for `D2`. No extra claimed
value may enter after the batch draw. Draw one fresh `theta` uniform in `Fq`.
Collect like terms in `sum_i theta^i D_i` and move the constant term to the
right. The verifier derives the public coefficients `lambda_i` and the
target `u_*` in the following equation.

```text
sum_s eq(rho,s) x_s + sum_i sum_j (lambda_i 2^j mod q) p_{i,j} = u_*  (mod q).
```

Price the new draws using the rule in
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::exact_q_grind`.
For loss `c` and support size `S`, use the least nonnegative `g` with
`2^g S >= 2^128 c`. The proposed residual rounds use `(c,S) = (2,q-2)`.
The five-row power batch has degree at most four and uses `(4,q)`.
A single draw here does not justify a unit loss. Include the new sites in
prime selection, the grinding schedule and the transcript certificate.

The bit query carries the batch. Its value is the affine form
`u_* - sum_i lambda_i P_i` in the pads. Its constant is the exponent
circuit's target `u_*`, and minus its pad coefficients are the pad weights
`lambda_i`, so no row D1 through D4 is recorded on its own. The batch nonce follows the endpoint event in the body, and `theta`
is the next draw, with no tag between them. Prime selection and the ZK
planner take the batch loss from the runtime's constant. No ZK transcript
certificate exists yet, and a clear proof draws no `theta`, so the batch site
joins that certificate when ZK admission adds it.

Both halves of a shared tick run in the stage domain: the Keccak product,
terminals and term are domain values, and the routed Keccak claims stay domain
values. Hidden BitZ and Keccak claims enter the batched claim linearly because
the padding rule leaves input claims unchanged. The Keccak term is not an
affine handle: like the last BitZ child pair, its pair `(κ + t₁, t₂)` stays
pending through public scales and additions until the tick's terminal
equality, as the pending-pair rule of S2 requires. When the domain rejects a
Keccak check inside a tick, the verifier reports that check's Keccak error, as
the tick's BitZ checks report theirs. When it rejects a Keccak read, the
verifier reports the domain's error, before any nonce that the round leaves
unread.

#### Reduction to one column

The clear query has a product of per-coordinate weights
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::query_tensor`).
Arbitrary `lambda_i` need not have that form. This draft proposes two input
blocks in the same exponent circuit. Both contribute to the single target.
No block subtotal goes on the wire.

- Keep the witness block in the book's order. In the pad block use the pad
  index as the low axis and bit position as the high axis. Round each axis
  up to a power of two with virtual zeros. Map `(i,j)` to trace bit
  `i(b+136) + j` relative to the pad region. Virtual entries have no opening.
  Keep the entire pad index in the first row dimension. The remaining row
  axes can take low bits of `j`. For `j = h 2^t + l` with `t` low bits,
  row and column weights are `lambda_i 2^l` and `2^(h 2^t)` modulo `q`.
- For either block split weights into row and column factors. For every
  nonterminal column commit the 128 bits of the exact dot product of the
  input bits with canonical row weights in `[0,q)`. Check each such integer
  by the book's exponent and parity equations. Give its bit `j` the old
  column weight times `2^j` modulo `q` at the next level. This is the
  recurrence in `crates/binary-jolt-verifier/src/bitz/tensor.rs::CoefficientTensor::next_level`.
  A nonterminal split with row exponent `s` replaces exponent `n'` by
  `n' - s + 7` and must shrink it (computed from source).
- Stop each block at a public size. Concatenate the remaining witness terms
  then the remaining pad terms, with their full public coefficients. Append
  zeros to the next power of two `R = 2^r`. This is the sole terminal
  column. Count all its rows when choosing the prime. A block that already
  fits can contribute its original terms directly. Never append extra pad
  terms to a terminal whose bound was computed for the witness alone.

The chain lists the witness nonterminals, then the pad nonterminals, then
the merged terminal. Tables keep their numbering, and the pad bits are the
table after the last partial table. The first level of each block and the
merged terminal take direct row weights, and every other level takes the
doubling recurrence. The merged terminal's coefficients are the witness
remainder's, then the pad remainder's, then zeros. The merged terminal
discloses nothing: it commits the quotient below. Until the sampled
zero extension of the auxiliary input lands, a chain with a pad block takes
the next power of two of its partial bits and quotient digits as its
auxiliary capacity. The prover derives `u_*` and the `lambda_i` as the
verifier does: it replays the verifier's prime-field phase on the body of its
own masked PIOP component, from a copy of the transcript taken before that
component. Release admission selects no schedule with a pad block; only the
experimental route does. The
claims on the pad bits are dense weights on `J_bits`, with zero weight on
every bit of the region that the pad block does not read. Before it draws
the auxiliary coefficients, the verifier registers each pad-bit claim as a
deferred read of the private trace, which the trace's one joint opening
proves with the other reads. The prover writes each pad's bits into
`J_bits`. Until the hiding auxiliary commitment lands, the verifier keeps the
auxiliary partials hidden and refuses a proof whose replay ends with an
auxiliary claim.

#### Committed quotient and binary opening

Write `lift` for the canonical integer representative. For terminal bits
`y_i` and coefficients `a_i`, define

```text
T = sum_{i<R} lift(a_i) y_i,    0 <= T <= R(q - 1)
k = (T - lift(u_*)) / q,       0 <= k < R.
```

The prover checks exact divisibility and range, and it refuses
either failure with its own error before it sends anything. In the auxiliary input put
witness partials first, then pad partials, each in level then column order,
least significant bit first. Append exactly `r` Boolean digits `k_j` of
`k`. Even a quotient-only auxiliary input must have a hiding commitment
(per the outside security review, unverified). The verifier derives
the width and authenticates these bits. It never receives `T` or `k`.

Use `g` with raw value 2 from
`crates/binary-jolt-verifier/src/bitz/generator.rs::GENERATOR`. Its order
in the multiplicative group of `H` is `M = 2^128 - 1`.
Use the following terminal product and parity checks. The sums in the parity
line are in the binary subfield.

```text
prod_i (1 + (g^lift(a_i) + 1) y_i)
  * prod_{j<r} (1 + (g^(-2^j q) + 1) k_j) = g^lift(u_*)
sum_i (lift(a_i) mod 2) y_i + k_0 = lift(u_*) mod 2
```

Let `D` count nonterminal levels across both blocks. Identify original
witness bits by `X0`, original integer-pad bits by `P0`, successive
partial tables by `X1,...,Xf` and `P1,...,Ph`, and the terminal quotient
by `K`. Thus `f+h=D`. These are logical source identities. The ordinal of
a partial table in the auxiliary input follows the witness-then-pad order
above. If the preceding tables cover `p` columns, bit `j` of local column
`c` has relative auxiliary offset `128(p+c)+j`. Quotient bit `j` has offset
`128P+j` for `P` total partial columns. `K` is the bit table after the pad bits. The claims
read it as `2^ceil(log2 r)` rows from offset `128P`, and the rows past `r`
carry zero weight. Zero-extend the auxiliary input
under [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection)
to the first supported sampled row that fits. The outside hiding-error
analysis observed that small auxiliary inputs, with a bit capacity exponent of
at most 16, would otherwise get schedules that open every leaf (unverified, P9). Retain the logical extent for all checks.
Reject if any private level opens every leaf or lacks a hiding schedule.

For trace and auxiliary inputs apply the rounded per-lane seed rule and
fold constraints in [S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding)
(per the outside affine-fold analysis, unverified, P2 and P9). Require the unsalted leaf policy
in [S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves)
(per the outside hiding-error analysis, unverified, P9). Use [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
for authenticated leaf contents and protection of commit-time sample
answers (per the outside affine-fold analysis, unverified, P2 and P9, and the
outside hiding-error analysis, unverified, P6).

**Exponent events.** Order nonterminal levels by block (witness first),
then increasing level within a block. Each has a left forest for its input
products and a right forest for its committed partials. The merged terminal
has one left forest with the `r` quotient leaves after its `R` rows. The
quotient changes the tree size without changing the bound on `T`. Its
tree has `2R` leaves, and the `R - r` after the quotient's are identity
leaves.
For `F=2D+1` forests use `v=ceil(log2 F)` slot variables. Use the maximum
column exponent `c` (zero for the terminal) and the least even row exponent
`d` covering every forest, including the `R+r` terminal leaves. Repeat
narrower forests across high column coordinates and use identity leaves
for unused rows and slots.

All binary draws below are independent full-`H` draws without rejection.
For a standalone site of loss `l>0` use `ceil(log2 l)` grind bits and
omit a zero-dimensional draw. Joint rounds use
[S2, Order of events](zk-pads-and-residual.md#order-of-events).
For both inherited and ZK-only sends use the event table in
[S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding),
including the Keccak wrapper at shared ticks. Record the action
for each event. Count no binary pad for a draw, public absorb or alias.

1. Draw `c` column coordinates at loss `c`. **Send D common roots** at
   that point, one per nonterminal equality. Reuse each decoded root
   for both slots. Treat the duplicate slot and the terminal root derived
   from `u_*` as skips with no absorption. Draw `v` slot
   coordinates at loss `v` and interpolate the slots in forest order. A
   chain with a pad block absorbs nothing in place of the clear terminal's
   disclosed partials.
2. Run the Goldwasser–Kalai–Rothblum (GKR) reduction top down. At layer
   `j` starting at zero, run `c+v+2j` rounds. Each solo round sends four
   cofactor coefficients and draws one coordinate at loss four. Count
   shared Keccak coefficients once in the joint event. Always send four
   children in child index order, record their product and draw two
   selector coordinates at loss two. This includes a zero-round layer.
   Insert the selectors immediately after the column coordinates and
   before the previous row and slot coordinates of the bound point, as in
   `crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::child_point`.
   Use `crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry`
   and `crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::LayerVerifier::verify`
   for the layer and child rules (computed from source).
3. Send `F` leaf evaluations in forest order. Use the final GKR point
   in column, row, slot order. For a forest with fewer axes use the
   low prefixes. When comparing with the aggregate, start from one
   and add each `(leaf + 1)` times its slot indicator and the indicator
   that unused high row bits are zero, as in
   `crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::Batch::check_leaf_claim`.
4. Form the equations below, draw one vector of `3D+2` independent
   coefficients in equation order, with no nonce, and combine both
   sides before splitting. This extends
   `crates/binary-jolt-verifier/src/bitz/exponent/claims.rs::planned_claim_tables`
   and `crates/binary-jolt-verifier/src/bitz/leaves.rs::draw_combination`.

| Level | Equations in order | Ordered input identities per equation |
|---|---|---|
| Nonterminal, from table `I` to `J` | Left leaf, right leaf, parity | `[I]`, `[J]`, `[I,J]` |
| Terminal | Left leaf, parity | `[Xf,Ph,K]` for each, using the original table for an unreduced block |

For each leaf equation use target `leaf + 1` and weight
`eq(row,i) eq(column,j) (base_i + 1)` on input bit `(i,j)`.
The bases are the row powers of `g`, the powers `g^(2^i)` on a right
forest and the displayed inverse powers on the quotient leaves. Evaluate
nonterminal parity at the **final** column point. Weight each input by
its row coefficient's low bit and each output column's low bit by one,
both times the column indicator. The target is zero. Use the displayed
terminal parity equation on the merged column. Enforce the resulting
binary claims on the actual bits, never on a cast of an `Fq` scalar.

**Splits.** Traverse tables by first appearance in the ordered equation
list. Expand `X0` by the first occurrence of each catalogue source in
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes`
using S4 capacities, including shared layouts. Each other table is one
piece. Preserve the distinction between `K` and a record quotient.
Merge repeated source terms, keep zero-weight pieces, and move known
constants to the target. Extend
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind`.
For zero pieces check a zero target. For one derive its value. Neither
case sends a split. For more than one, send **all** piece values as a
single vector in first-appearance order. Record that their sum equals
the adjusted target. Bind before the sparse prologue. Route `P0` to
the private trace region, `X0` to the record bridge and all partial
tables and `K` to the hosted auxiliary reduction.

**Hosted sends.** Preserve the sequence in
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_batch`.
Run the sparse prologue of
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify`
with capacity geometry. Absorb the S7 prologue tag without sending a
value. The loss for the single prologue site is the maximum of one,
each comparison's record exponent plus seven and
each sign extension's exponent plus six. At loss one the tag remains
and there is no nonce. In M block order, draw the
comparison record point, six bit coordinates and two weights when
present, then one coefficient per decoder piece, then the sign extension
record point and six bit coordinates when present. Next draw one gamma
per auxiliary piece in split order, without an additional grind.

Host both reductions in `spartan.outer`. Count the host coefficients
once in [S2, Send inventory](zk-pads-and-residual.md#send-inventory).
After the native outputs and before the other product endpoints, send
the following vectors once, even when all records are inactive.

- For each sparse member in prologue order send the comparison values
  `L(b), R(b), R(k), D0, D1, K, z` and the additional sign for signed
  division, or the decoder values `Wbar(t), D0, D1`. Sign extension has
  no separate endpoint. These local names and widths come from
  `crates/binary-jolt-verifier/src/bitz/sparse.rs::EndpointValues`.
- For the auxiliary member send 128 binary-field partials in increasing
  low-column index order (computed from source). Retain all
  of them when the auxiliary input is small. These are packed opening
  claims, distinct from the removed integer sums.

Use the gamma-weighted sum of auxiliary pieces as the degree-two member's
input. At the host point `t` evaluate each logical span with relative base
`o` and weights `w_i` as `sum_i w_i eq(t,o+i)`. Mix with the same gammas
and multiply by the folded partials from
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::bits_at`.
This extends `crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new`
to unaligned spans and the short quotient. Do not apply the clear
power-of-two alignment test to these spans. Use zero weights outside
them. The verifier evaluates a span whose offset is not a multiple of its
padded size by carrying `o+i` through the coordinates, low first, and
keeps the clear closed form for every aligned span. Send all resulting equations with their public weights and pad
terms to [S2, Opening contract](zk-pads-and-residual.md#opening-contract).
After the binary residual, run the single finalizer in the order specified by
[S3, Opening event order](zk-whir.md#opening-event-order).
Use [S3, Joint entrance for several sources](zk-whir.md#joint-entrance-for-several-sources)
for the combined opening. Require authenticated Boolean packing and
rejection of mismatched ranges or unused obligations without disclosing
any individual summand.

For Xbigint consume the reads and activity correction defined in
[S4, Public weights and hidden products](zk-hidden-shape.md#public-weights-and-hidden-products).
Keep the public tail `1 - P_B(u)` outside capacity `B` separate from
inactivity inside the reservation. Use S4's direct digits, required
mirrors in digit order and padding read in the shared S2 fixture.
Check that no hidden digit enters a public opening weight, including
the zero-round case.

**Worked MUL vector.** For the geometry in Performance, `X0` goes
directly to the terminal. `P1,P2,P3,K` start at auxiliary bit offsets
`0,2048,2560,2816`. The following counts are computed from that
geometry and the event rules above. Use this fixed chain in a component
fixture independently of which chain wins admission.

```text
column draw[4] -> send roots[P1,P2,P3] -> slot draw[3]
layers with 7,9,11,13,15 rounds, four children and two selectors each
send leaves[P0-left,P1-right,P1-left,P2-right,P2-left,P3-right,terminal]
combine[11] = (left,right,parity) for each pad level, then terminal left,parity
send splits[9] = P0,P1,P2,P3,Mul.Rs1Value,Mul.Rs2Value,Mul.RdOut,Advice(Mul),K
no sparse endpoints -> gamma[P1,P2,P3,K] -> hosted auxiliary partials[128]
```

For a scripted standalone draw stream returning consecutive raw field
values starting at one, use column values 1 through 4 and slot values
5 through 7. The layers consume 55 round draws and 10 child selectors.
The combination uses values 73 through 83 and the gammas use 84 through
87. These are computed test inputs. The production transcript derives
the challenges under S7.

#### Planner and admission

Use one provisional ZK Xbigint cap of **160,000** binary-field product
equivalents. This is an estimate: the [offline replay](#offline-replay-population)
needs at least 136,682 units before ZK costs. Two Xbigint-only vectors at
`log_N = 36` have one-column work estimates of 150,752 (InvMod) and 150,780
(MulMod) units, below 160,000. Both fail the record law before planning, so
they are work estimates only and outside the replay population. Retain **262,144**, the clear RV64IM budget, for ZK RV64IM
without Xbigint (computed from source). Apply the configuration's cap
even if only M classes have reservations. Freeze the provisional value
only after the full pricing run below. Require one matching label and
parameter set for that model in
[S7, BitZ execution model](zk-formats.md#bitz-execution-model).

**ZK candidate generation.** For each registration, role and capacity
vector, check the record law first. Derive the complete request, including
logical spans, sparse checks and defect bound, from the reserved classes.
With no reservations use the empty case in Commitments and draws. Otherwise
enumerate tuples `(r_max, X, Y, r, source, closing)`. Here `X,Y` list the
nonterminal row exponents of the witness and pad blocks respectively.
Use checked integer arithmetic throughout. Reject overflow and missing
prices. Never fall back to a clear row.

1. Try every `r_max` from one through
   `crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::r_log_cap_for`
   at `n`. Do not truncate at `n`. Recompute `b` and the pad rectangle.
   Start with exponents `n` and `ceil(log2 L) + ceil(log2(b+136))`.
   Here `E` is the largest equation count of one reserved class, not the
   clear request's sum over classes, and `m` is the request's record exponent.
2. At exponent `t` either stop or choose an integer
   `8 <= s <= min(r_max,t-1)`, append it to that block's list and continue
   at `t-s+7`. The first pad split must also have `s >= ceil(log2 L)`.
   This extends `crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level::continuation`.
   If the two stops are `t_X,t_Y`, set
   `r = ceil(log2(2^t_X + 2^t_Y))`. Keep exactly one terminal column
   and require `max(X concatenated with Y and [r]) = r_max`.
   Since `r = max(t_X,t_Y) + 1`, both stops are below `r_max`, and the pad
   block always splits at least once.
   Apply these constraints before pruning. A generated frontier must
   reproduce exhaustive selection including ties. Without a pad block, as in
   the offline replay, the witness stop is the terminal column and `r = t_X`.
   Restricting the generator to that stop before pruning reproduces the
   replay's minima.
3. Use the fixed-prime test, interval order and projection price of
   `crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose`.
   Extend its site list with the residual and power batch. For each site
   use the loss and support above. Sum `2^g` per site, retaining the
   source's unit charge for empty outer initialization. Evaluate at the
   fixed prime or take the exact arithmetic mean over **all integers**
   in the candidate interval. Add `2^g` for positive projection difficulty.
   Call this total `G`. For sampled sources minimize `G`, keeping the first
   interval on ties. Extend
   `crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::admissible`
   to check all sites at the fixed modulus or lower interval endpoint,
   including the reduced support. Reject a choice that exceeds a grind limit.
   As in the clear selector, such a rejection skips that `r_max` only.
   Compare sampled charges as exact rationals.
4. Run the counting pass in [S4, Pad region sizing](zk-hidden-shape.md#pad-region-sizing)
   with this geometry, including bridge products and shared events.
   Require the checked offsets above. Apply [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection)
   to each fixed candidate. Require an auxiliary bit capacity exponent
   `a >= ceil(log2(128P+r))` even when the sampled minimum exceeds `n`.
   For each trial capacity permit rate exponents from one
   through `clamp(27-a,4,8)`. Require actual initial auxiliary symbol bytes
   `Z <= 2^30`, including expansion. These limits follow
   `crates/binary-jolt-verifier/src/bitz/plan/aux.rs::choose_rate` and
   `crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::DEFAULT`
   (computed from source). Intersect them with the rows in
   [S3, Catalogue and certification](zk-whir.md#catalogue-and-certification).
   Require S3's deterministic schedule, rank and joint closing price, including
   the trace, auxiliary input and every other source for this role.
   Check the bound in [S6, Root spacing](zk-continuations.md#root-spacing)
   using only the byte rule in [S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves).
   Check peak memory, closing bytes, work and grinding against the registered bounds in
   [S7, Policy and certification](zk-formats.md#policy-and-certification).
   A missing bound or a private level that queries every leaf disqualifies
   the schedule. The clear standalone closing estimate cannot qualify it.

**Scaled work.** The following proposed charges are model estimates.
Use the clear planner's weights, which the formula below scales by 25: 1 per
binary-field product, 41/25 per prime-field product, 15 per exponentiation and
153/5 per permutation. Take the level and batch counts from
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::counts` and
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::batch_counts`.
Accumulate binary products `H_p`, prime products `Q_p`, exponentiations
`A_p` and transcript permutations `J`. Count a shared operation once.
For each nonterminal split put `N = 2^s`. Set `u = N` at the first
split of **each** block and `u = N/128` thereafter.

| Contribution | Add to H_p | Add to Q_p | Add to A_p |
|---|---:|---:|---:|
| Each split, including its right forest and parity | `3N + 3*128 + 3 + 2(N-u)` | `u` | `u + [first in block]` |
| Merged column, including target, quotient base and squarings | `3(R+r) + 2 + (r-1)` | `R` | `R+2` |
| GKR for both blocks | `5 sum_j(c+v+2j) + 6(d/2)` | 0 | 0 |
| Integer front end | 0 | request's `fq_multiplications` | 0 |
| Residual folds, indicator tree, weighted triples, two endpoints and public product | 0 | `2*4 + 15 + E + 2(E+1) + 1` | 0 |
| Affine batch, including constants | 0 | `5(L+1)` | 0 |
| Splits, sparse checks and auxiliary host | `S + T_l + T_e + (D+1) + 2a + 128` | 0 | 0 |

Sum layers over `0 <= j < d/2`. Here `S` counts split values actually
sent, `T_l` is the late coefficient count from
`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement::elements`
(zero without a late batch), and `T_e` counts sparse endpoints.
Charge one gamma product per auxiliary piece and two products per
active auxiliary host round, one round per variable of the padded
bit table. Price shared rounds at their BitZ member degree even when
another member fixes the wire width.
Use the capacity-based request from
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::fixed_costs`.

For `J` replay the event table in
[S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding).
Replay every scheduled absorb and squeeze, visiting each shared tick
once. Count all verifier permutations triggered by BitZ events. Use the maximum count
over legal post-selection window consumption for a single submitted
branch. Include nonce checks at positive sites. Exclude sampler replay and S3
commitment and opening events. Use the integral sampler estimate `U_s`
from `crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge`,
zero for a fixed prime. Charge S2's common binary residual and S3's
commitments and closing separately against the whole-proof limits.
Include those bytes once in the score.

```text
W = 25 H_p + 41 Q_p + 375 A_p + 765 J + 25 U_s
require W <= 25 cap
work = ceil(W/25)
```

Meter actual replay against `cap - (work - U_s)` as in
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`.
For `B` use the sum of two disjoint byte counts. Take every frame size
from [S7, Epoch rule and decoding order, Commitment framing](zk-formats.md#epoch-rule-and-decoding-order).

- Count the S7 wire bytes outside the opening. Include each standalone
  commitment carried by the instance once, including trace and late
  auxiliary. Do not add a commitment already counted in the header.
  Count each shared send once. Transcript-only absorbs add no wire bytes.
- Add the exact rational joint closing price from
  [S3, Bytes, replay and grinding](zk-whir.md#bytes-replay-and-grinding).
  It includes S7's ordinary and joined transition frames. Count each
  transition once inside that price, including its predecessor overflow.
  Never add a standalone commitment charge for a transition.

Compare rational prices without rounding. Use the corresponding maximum
closing size for admission. Extend
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Score` and
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::cost` as follows.

```text
score = B                                                for Xbigint
      = B + floor(work/64) + 512(D+1) + floor(Z/65536)   otherwise
key = (score, B, work, G, Z, D+1, len(X), X, len(Y), Y, r, r_max,
       source ordinal, S3 schedule rank)
```

Select the lexicographically least key, comparing row lists from the
first split. Use ordinal zero for fixed and one-based interval order
for sampled sources. Require S3 to supply a unique rank for its closing
choice. Reject if no tuple qualifies. Bind the terminal rule, pricing,
budget and frontier version to the ZK execution model. Key schedule
and continuation caches by the entire request, role, model and catalogue.
Reject mismatches and keep the clear frontier separate, as required by
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::check_execution_model`.

**Readings in the offline selector.** The selector
`crates/binary-jolt-verifier/src/bitz/plan/schedule/zk.rs::zk_schedule` prices steps 1 to 3
with the table above, takes the least candidate, and builds its pads and pad-block chain. It
reads the table as follows.

- `S` counts the pieces of `X0`, then `X1..Xf`, `P0..Ph` and `K`: the `X0` pieces plus `D+2`.
  The `X0` piece count comes from S4 and is an input until S4 exists.
- `a = max(a_0, ceil(log2(128P+r)))` is the first trial capacity of step 4. `P` counts the
  committed partial columns of both blocks, and `a_0` is the least auxiliary bit capacity
  exponent that S3 supports. `a_0` is an input until S3 exists.
- The GKR row exponent `d` is the least even exponent that covers every forest: the largest
  nonterminal row exponent and `ceil(log2(R+r))` for the merged column. `c` is the largest
  nonterminal column exponent, `v = ceil(log2(2D+1))`, and the layer count is `d/2`.
- `J` and `T_e` are request inputs, the same for every tuple of a request. A constant `J` is a
  temporary input until the S7 event replay exists, and `T_e` until the sparse checks exist.
- Until step 4 exists, the caller orders by the provisional key, the key without `score`, `B`,
  `Z` and the S3 rank. It prunes witness lists and keeps the least provisional key for each
  value of `r_max`, both stops, both list lengths, `c`, `d/2` and `a`. Both reductions are exact
  only for the provisional key. Step 4 also reads the partial count `P`, which the sizing in
  [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection) uses. Step 4
  must therefore select again with `P` in the grouping key and must not take these reduced
  candidates as final. For example, at 512 MULW records with floor 17 and `Y = [8,8,8,8,8,8]`, the
  witness lists `[8,8,8,8,8,8,9]` and `[8,9,8,8,8,8,8]` share the class and the work, but `P` is
  632 or 508, which leaves 391 or 515 whole padding cells and needs 9 or 10 draws.
- The shortened key describes this selector only. The selector does not check the record law.
  Its caller
  `crates/binary-jolt-verifier/src/admission/descriptor/route.rs::RegistrationDescriptor::bitz_zk_schedule`
  enforces the row's record law first, as admission does.

**Readings in the kind-8 front.** On the experimental route the ZK entry selects the schedule
of its integer reservations with `bitz_zk_schedule`.

- Selection skips a candidate whose pad-block chain needs an auxiliary root that no rate fits,
  and refuses the reservation when no candidate remains.
- The selected candidate replaces the clear schedule's prime source, sampler work, work and pad
  levels. The sites, expected grind, bytes and exponentiations remain the clear schedule's
  estimates.
- The auxiliary root is P6's root for the selected chain, not the provisional pricing. Step 3
  prices every candidate at the provisional capacity exponent `a = max(17, ceil(log2(128P+r)))`,
  but the committed root has the chain's own capacity. For one MUL on Xbigint the priced
  exponent is 17 and the root's is 13.
- Prime replay meters work against the selector's work cap (160,000 with Xbigint), not the
  clear cap.
- The entry reprices the clear byte bound from the rebuilt arithmetic, and on an M+Xbigint row
  it rebuilds the M preparation and its hosting from the swapped arithmetic too.
- The hidden stage domains run the prime-field phase over the selected pads and record no
  prime-field row of their own, so the front's pad weights reach the batched target.

Release admission selects no ZK schedule and refuses integer reservations.

**Independent selector vectors (c).** Use the worked MUL geometry under the
Xbigint model with only M reserved. Restrict this component test to two
pad chains and no witness splits. Stub the external prices with test
inputs `a=17`, `J=100`, front-end charge 100 prime products and equal
legal symbol costs. Give the first chain one fewer scheduled byte than
the second. Both have `r=r_max=9`. The table gives computed expectations
from the formulas above before adding the synthetic sampler estimate.

| Y | P | c | H_p | Q_p | A_p | W without sampler |
|---|---:|---:|---:|---:|---:|---:|
| 9,9,8 | 22 | 4 | 8,578 | 1,314 | 1,033 | 732,199 |
| 8,9,9 | 42 | 5 | 9,111 | 1,060 | 779 | 639,860 |

- Inject `U_s=130712` for both. The first wins at the provisional cap.
  One unit below, only the second fits.
- Inject `U_s=134405` instead. Only the second fits at the cap. One unit
  below, reject both for work. With identical score prefixes through
  `len(Y)` in a comparator test, the second wins by row order.
- Remove the closing price from the winning singleton. Reject it for
  missing coverage before scoring. Run the full sweep with real prices
  and no injected inputs before publishing any frontier.

#### Offline replay population

The offline replay reruns an unreviewed sweep of the clear planner that used code outside this
branch. The sweep measured one-column terminal selections on clear arithmetic geometry and
computed the work below from those selections and source, with an estimated sampler charge. The
minima exclude ZK costs and joint placement. The replay covers every generated vector that passes
the record law, 221 in all. Write `n = log_N`. Unlisted classes have zero capacity, and lists
follow `crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::ALL` order (13 M
opcodes, then 10 Xbigint flavours).

| Configuration | Capacity vectors | Vectors in law |
|---|---|---:|
| RV64IM | MULW alone at `2^(n-7)` for n 7–34, MUL at `2^(n-8)` for 8–35, REM at `2^(n-9)` for 9–36, and DM at 34: each M opcode `2^22 - 1`, with another `2^23` for REM | 85 |
| M and Xbigint enabled, only M reserved | The MULW and MUL rules with the same ranges, and DM's vector at 34 | 57 |
| Xbigint only | secp256k1 InvMod at `2^(n-10)` for n 10–35, MulMod at `2^(n-11)` for 11–35 | 51 |
| Mixed M and Xbigint | All, Split, Near, Dense, Tiles, Mix, P25 and P26 below | 28 |

- **All** gives every class `2^k - 1`, with `k = 1` at n 14 and `k = 2` to 18 at n 16–32.
  The law rejects `k = 19` to 21 (n 33–35).
- **Split** gives `2^(k - s) - 1` with `s = 32 - n` for n 30–32, in order for
  `k = [18,18,18,18,19,20,19,20,20,21,21,20,21,18,16,18,16,18,16,18,16,18,16]`.
- **Near** at 32 gives every class `2^18 - 1` and secp256k1 MulMod 685,145. At 33 it gives
  each M class `2^17 - 1`, each MulMod `2^20 - 1` and each InvMod `2^18 - 1`, with
  secp256k1 MulMod 1,177,918.
- **Dense**, **Tiles** and **Mix** have n 35. Dense gives 511 everywhere and adds
  `2^24 - 2^20` to secp256k1 MulMod. Tiles gives 1,023 to the first eleven M classes and
  511 elsewhere, with secp256k1 MulMod `2^24 - 2^15 - 1`. Mix gives REM `2^24` and
  secp256k1 MulMod `3 * 2^22`.
- **P25** and **P26** take the integer capacities of the two distinct vectors in
  `crates/binary-jolt-prover/src/continuation/run_profiles_generated.rs::RUN_PROFILES`
  (by `crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordType::id`). Three
  exponents describe each vector. The source profiles sit at trace exponents 25 and 26. The
  replay binds the vectors at trace exponents 23 and 24, the smallest that cover their reserved
  records, and they land at logical exponents `n` 32 and 33.

Use committed SHA3-256 descriptors and the smallest positive trace exponent covering the total
reserved records. Bind each vector three ways: empty, sparse (one live record per reserved class)
and full. Check each binding with
`crates/binary-jolt-verifier/src/admission/descriptor/capacity.rs::RegistrationDescriptor::check_capacities`
and require identical planner requests and schedules for all three.

Run two clear selections with the same selector, prime rules, row tiers and auxiliary limits
under the original work budgets. They differ only in when the selector filters candidates. The
first keeps the best feasible one-column entry of the checked-in frontier and finds one for 62
vectors. The second restricts generated candidates to one terminal column before final pruning
and finds one for 217. For each failing vector, a separate search varies only the work cap and
takes the least one-column work as the minimum. All
85 RV64IM vectors and 132 of 136 Xbigint vectors fit the old budgets (57 of 57, 51 of 51 and 24 of
28 mixed). Replay each minimum and reject one unit below it.

| Mixed vector | log_N | Minimum work | Excess over 131,072 |
|---|---:|---:|---:|
| Split | 32 | 134,255 | 3,183 |
| Near | 33 | 136,682 | 5,610 |
| Dense | 35 | 133,367 | 2,295 |
| Tiles | 35 | 135,179 | 4,107 |

#### P4 theorem required for release

For every admitted shape and valid public statement, assume binding and
hiding commitments to the specified Boolean inputs, sound binary reduction
and opening, the book's prime and transcript hypotheses and independent
labelled randomness. Prove the following statements for the actual scheduled
protocol, including adaptively chosen statements and all flat chunks.

- **Completeness and soundness.** Subject to the specified sampler and
  grinding aborts, an honest witness verifies. Except for the certified
  projection, sum-check, batching, GKR, commitment and transcript errors,
  acceptance implies the original integer query and all recorded checks on
  the same committed bits. In particular, for `Delta = T - k q - lift(u_*)`
  establish both congruences modulo `M` and modulo two, the strict bound
  `abs(Delta) < R q < 2^128 < 2M` and exact integer equality. Include the
  single-level witness with mandatory pad partials, the Boolean range of
  `k` and all pad terms in the row bound. Check the synthetic quotient-only
  and zero-round cases separately.
- **Hiding.** A simulator given only the public statement and shape must
  reproduce the joint non-interactive view within the allocated error.
  Include the trace and auxiliary roots, prime selection and retries,
  residual endpoints, nonces, shared ticks and openings. The sum of all
  component errors for the proof must be at most `2^-128`.

**Inputs to P6.** [S1, Combined hiding statement](zk-overview.md#combined-hiding-statement)
defines the public view, oracle access and query budgets, number of proofs
and chunks, permitted retries and required bound for each supported horizon.
For each active BitZ instance, S5 supplies the BitZ entry in
[S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1).
Pass the same entry to S1 for P6. Count it once across the two specs.
An absent instance contributes zero. Record these inputs for accounting
without adding proof fields or transcript events.

- Give the public capacities, limb count `L` (one integer pad per sent
  prime-field element), prime bit bound `b`, pad width `b+136` and
  `J_bits` from [Integer pads](#integer-pads). Record the planned
  prime source and the selected modulus `q` on successful replay.
- For [Prime selection and retries](#prime-selection-and-retries) record
  nonce queries, candidate and base draws, rejected range draws, discarded
  trials and exhaustion by cause. Keep the actual counts and the scheduled
  limits. Include search and simulation costs even for rolled-back trials.
- Supply the draw counts, window counts and supports in
  [Prime-field events](#prime-field-events) order. For the four residual
  coordinates `z_0, z_1, z_2, z_3` give the ordered support vector
  `(Fq ∖ {0,1}, Fq ∖ {0,1}, Fq ∖ {0,1}, Fq ∖ {0,1})`.
  Each coordinate costs one window on first success or two on retry,
  including exhaustion. Charge every consumed window at S7's width and
  count its squeeze work. A retry adds no grind. Budget up to eight
  windows for the four coordinates within the scalar totals below.
  On exhaustion charge only the consumed prefix for actual replay.
- Include the auxiliary schedule, observation counts, abort probabilities,
  simulation query cost and the statistical contributions below.

For a fixed independent prime put `B = 2^(b+136)` and `h = B mod q`.
The proposed single-pad total variation distance is
`h(q-h)/(qB) <= q/(4B) < 2^-138` (per the outside security review, unverified, P4,
with the width per the outside hiding-error analysis, unverified, P6). Charge at most
`L 2^-138` per instance by addition.
P4 must justify replacing the pads
given the commitment prefix, the transcript-selected prime and earlier
masked messages, including the free cells and their nonzero multipliers.
A fixed independent prime alone does not establish this step.

The prime events consume `C = 2m + 4E + n + 4` post-selection scalars
(computed from the event table). Conditional on successful independent
uniform windows, the proposed rejection rule contributes zero reduction
bias and zero probability of a vanishing cover. Budget at most
`C 2^-256` for window exhaustion from the two attempts per scalar.
These proposed P6 charges adapt the outside hiding-error analysis's account (unverified). Sum
`L_i 2^-138 + C_i 2^-256` over all active invocations `i` in the horizon.
Account separately for the S7 fresh nonce, least-nonce search, prime
replay, discarded branches and adaptive transcript simulation.
Count shared terms once. Require S1's versioned combined
bound before enabling the horizon. A simulator test cannot certify it.

Adapt the statements of [Integer pads](#integer-pads) and
[Committed quotient and binary opening](#committed-quotient-and-binary-opening),
the book's *Integer query* and *Parity CRT* arguments,
and MORPS `docs/zk-pads.md` §§5.1–5.2 and 13 (Lemma Z, Theorem Z and
soundness). Use MORPS `docs/zk-lincheck.md` §4.5 for the joint-view
argument. Those sources do not supply an adaptive proof for this combination
of a transcript-selected prime and a binary WHIR opening.

### Alternatives Considered

- Mask polynomials and separate covers for every stage require cover
  variables even when the outer check or an exponent layer has no rounds.
  One-time pads preserve the scheduled messages. One residual zero-check
  per field handles the hidden products.
- A separate tree for pads adds another commitment and opening. At `log_T = 22`
  the planner priced the cheapest tested joins of a separate mask table at 56,573
  extra bytes for 4,096 cells, against an estimated 796 bytes for the first degree
  change of private trace-codeword inputs, which the design therefore uses. The layout avoids routine sheet
  doubling and keeps challenge-dependent sums in the later auxiliary root.
- Padding a raw sum as an integer can exceed the range of the parity and
  exponent checks. Reducing it modulo the prime still requires a quotient.
  A wider terminal also needs a different hidden-sum check. One column
  keeps the range argument local to a single quotient.
- An exponent ceiling would discard feasible vectors while retaining some
  expensive mixtures. The raised cap and per-vector check preserve the
  record law. Flat private continuations apply the same rule per chunk
  without requiring a recursive verifier.

### Open points

- **Adaptive hiding and soundness.** Complete P4 against the direct
  arithmetic evaluator and have reviewers check the free cells, power
  batch and two-block reduction. Require P4 and P6 review of all four
  restricted coordinates, including successful retries, exhaustion and
  the costs in the BitZ ledger. The P6 calculation and approvals remain
  pending for each horizon. Reject any horizon without coverage.
- **S3 records and review.** Generate the sampled rows, ranks, prices and
  resource ceilings under [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection).
  Measure the private fractions and obtain owner approval for the limits
  and any expansion exceptions. Require P2 and P9 review of the rounded
  seeds and leaf observations, P3 review of packing and the joint entrance,
  and P2 and P6 review of sample protection.
- **Opening and transcript vectors.** Require independent encoders and
  verifiers to agree on offsets, final alignment, ordered equations,
  seeded bytes, challenges, fixed-query lengths and final states. Test
  rejection of malformed ranges and all-leaf private queries. Include
  the shared tick, both transition kinds and restricted draws above.
  Keep the route, transcript, planner and opening acceptance criteria
  open until these comparisons pass.
- **Production pricing.** With the generated records and S7 event fixtures,
  regenerate the full frontier using actual permutation counts. Compare
  independent winners, charges and first rejection reasons at the cap
  and one unit below for every vector of the
  [offline replay population](#offline-replay-population) and each enabled role. Use that
  sweep to finalize the provisional cap before S7 allocates the model.
- **Measured costs.** Reconcile the counts with S2's event inventory
  and run the paired benchmarks. Report the auxiliary commitment, joint
  opening and measured verifier work separately.

## Documentation

Fold the construction and diagram of commitment order into
[BitZ integer arithmetic](../docs/book/src/protocol/bitz.md). Update
[Planners](../docs/book/src/implementation/planners.md) with capacity-based
selection, [Formats and epochs](../docs/book/src/08-formats.md) with the ZK
binding and [Soundness proofs](../docs/book/src/security/proofs.md) with
P4 and its error account. Cross-link the private inputs in
[Commitment](../docs/book/src/02-commitment.md) and the flat chunk rule in
[Continuations and recursion](../docs/book/src/06-continuations.md).

## Execution

Implement the counting replay and constrained planner first. Check the
recorded prime-field equations against clear arithmetic before connecting
the auxiliary commitment. Then implement the merged terminal, exponent
and mirror changes, joint opening and end-to-end fixtures. Keep release
admission closed until the proof, costs and format bindings pass review.

## References

- [Binary Jolt BitZ tables](../docs/book/src/a-bitz-tables.md) and
  [soundness parameters](../docs/book/src/07-soundness.md).
- [Upstream masking recorder](https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/recorder.rs#L31-L45)
  for the pad-before-challenge contract. Binary Jolt retains its
  own codecs and transcript schedule.
- [MORPS](https://github.com/idealgroup/MORPS), *Zero knowledge by pure pads and a compiled verifier system* and
  *Zero-knowledge opening of linear constraints*.
- For the project owner's decisions of 2026-12-22, see S1's
  [design choices](zk-overview.md#components), [performance targets](zk-overview.md#performance), [proof obligations](zk-overview.md#proof-obligations) and [milestones](zk-overview.md#execution).
- The outside security review, hiding-error analysis and affine-fold analysis
  cited above are unreviewed analyses by an outside model reviewer. They are
  not part of the repository, and their statements here remain unverified until
  the reviews in [S1, Proof obligations](zk-overview.md#proof-obligations) settle them.
