# Spec: Private continuations and a zero-knowledge recursion root

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | An engineering reviewer (draft for the project owner)    |
| Created     | 2026-12-22                     |
| Status | proposed |
| PR | [#12](https://github.com/a16z/binary-jolt/pull/12) |

## Summary

A continuation splits a long execution into chunks that the prover can prove separately.
Today's verifier reads the registers and program counter at each cut and sees the
extent of each RAM snapshot. Build a flat zero-knowledge (ZK) proof first. The verifier
checks each chunk and a private hand-off at each cut. It learns the chunk count and a common size
declaration. Later, a prover can keep the entire tree of ordinary proofs private and publish
only a ZK proof of the last verification step. That proof discloses a bound on the chunk
count and needs a separate soundness certificate.

## Intent

### Goal

Prove one complete execution across private cuts under the same public input and output
contract as a single ZK proof.

The **execution statement** binds the program or its trusted key, the admitted registration
row, the device layout, public inputs and outputs, panic flag and the public halt and
advice policies defined under Part A. A **run profile** fixes the capacities that the prover declares for the whole
run. A **certified continuation profile** tells the verifier which declarations and chunk
limits the planner has checked. A **cut certificate** proves that one chunk resumes
from the state at the end of its predecessor.

### Invariants

| Invariant | Enforcement |
|---|---|
| The verifier checks one ordered execution from entry to an allowed halt. | The directory check rejects inconsistent roles, indices, keys and declarations before decoding bodies. The chunk relation checks the active rows. The verifier accepts only after checking every cut and the terminal output. |
| The successor starts with exactly the state that the predecessor produced. | Both chunk proofs bind their endpoints to the cut. The certificate checks equality of the hidden RAM images and, for the commitment variant, the hidden program counter (PC) and registers. For the hash variant, the verifier compares digests and each chunk proves its own preimage relation. |
| The proof reveals only the statement and the mode's public declaration. | The verifier derives every layout, message schedule and resource bound from public data and challenges. Shape tests compare executions with different witnesses. Proof obligations P7 and P8 cover the distributions. |
| Each pad masks one send and each pad region opens once. | The opening planner consumes a session's pad region when it builds the joint opening. A separate type permits only the two specified uses of a boundary commitment. Replay tests count both uses. |
| Release admission covers the whole run. | The verifier returns a typed admission error for a missing profile, an uncovered dimension or a cap violation. A flat profile never authorizes a recursive proof. |

The existing tests listed under Testing Strategy pin the clear protocol. The ZK tests
below extend those checks to hidden endpoints and new roles.

### Non-Goals

Part A does not hide the number of chunks. Part B does not require ZK at any child.
This spec does not certify recursion, change the guest instruction set, or address
leakage from a prover's timing, memory use or private logs. It states the proof
obligations without claiming that the proposed constructions meet them.

## Evaluation

### Acceptance Criteria

- [ ] **Flat execution.** On the CPU, prove and verify runs with and without a middle
  chunk. Compare output and panic with uninterrupted execution. Cover short and full
  cuts, a saturated record class, a store across a word boundary and a register-pair
  write immediately before a cut. On a program without the nonterminal padding row
  (PAD), reject short nonterminal chunks and accept terminal halt padding. Test both
  panic and success at a full terminal chunk. A halt at entry must take the
  single route. A halt exactly at a proposed cut must end that chunk. Reject an
  empty last chunk and a nonterminal chunk that reaches a halt.
  For both boundary variants, compare the counter, prover and verifier
  against [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order)
  for each role. Check both sides of Middle with distinct endpoint states.
  Reject an omitted or swapped side and a stall in place of nonterminal PAD.
- [ ] **Disclosure.** Hold the execution statement and run declaration fixed.
  Vary the cut positions, record occupancy, RAM extent, advice length and, under
  an unrestricted halt policy, the exit. Compare the deterministic fields by
  role, including indices, capacities, event types, field counts and byte bounds.
  Compare the equality pattern of repeated identities within each run. Exclude
  fresh nonces, commitments, digests derived from them, masked messages, draws,
  paths and seals from byte equality across runs. With the same witness and
  seed, replay the complete bytes. With distinct test seeds, check that fresh
  identities differ.
- [ ] **Length replay.** For each tree, reconstruct the query positions from
  the recorded draws. Sort and deduplicate them. Derive the leaf count and
  missing sibling count independently at each depth and compare the serialized
  lengths with the profile's widths and bound. Cross-check against
  `crates/binary-jolt-verifier/src/whir/merkle.rs::sibling_count`.
  Include repeated positions.
  At fixed draws and queries require identical lengths for either witness.
- [ ] **Authentication.** Reject a missing, duplicated or reordered chunk or certificate,
  a substituted request or seal, unequal boundary state, an invalid padding transition,
  a changed advice identity, a false halt and an altered output. Reject trailing bytes,
  cross-mode proofs and inconsistent declarations. Check that an incomplete prefix
  never yields success. In both modes reject a changed halt policy, a wrong
  exact PC, a prior advice pin, missing required advice and an unknown predicate.
- [ ] **Accounting.** Replay all enabled roles and both cut variants. Check the
  opening and pad counts, the spacing vector and both admission errors below.
  After extending the planner as specified under Certified continuation profiles,
  run `cargo run --locked --release -p binary-jolt-planner --features test-utils --bin grinding_policy -- --continuation-check`.
  Require byte equality for the separate clear and ZK ledgers and projections.
  Alter only the ZK ledger and require failure.
- [ ] **Release gate.** Delete a review record, change its covered schedule or
  horizon, substitute a different proof revision and exceed each security bound
  in separate fixtures. Require the generator to withhold the affected profile
  and the checker to reject a stale release entry. Human reviewers assess the
  proofs. The checker validates the record against the generated profile.
- [ ] **Later root.** Reject the reserved role in version 1. Once the experimental
  role is enabled, verify a direct group and a tree with an intermediate level.
  For each branch keep the registration and guest key fixed and reject a
  proof that substitutes the raw or length-prefixed advice convention.
  At fixed outer inputs and bound vary child sizes, count and tree. Compare the
  deterministic root fields and success output and repeat the length replay.
  Reject mixed child types, invalid fan-in, gaps, invalid children, wrong keys,
  a noncanonical length or unused slot, overflow and a changed result. Reject
  release even with a valid flat profile or a P8 review record alone.

For both flat variants, require independent encoders and verifiers to agree
on seeded bytes, draws and rejections under
[S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root).
Compare both uses of each boundary copy with coincident and disjoint query
sets. Reject a third use. A mock opening cannot satisfy these criteria.

### Testing Strategy

Keep the existing continuation, advice, wire, tamper and recursion suites green. In
particular, retain these checks.

- `crates/binary-jolt-prover/tests/e2e/continuations/emissions.rs::frozen_rv64i_chunk_emissions`
  compares batch and streamed output.
- `crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::register_boundaries_bind_nonzero_initial_and_final_values`
  and `crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::snapshot_values_replace_genesis_and_terminal_openings`
  check the boundary terms.
- `crates/binary-jolt-verifier/src/admission/descriptor/continuation/profile.rs::certified_block_profile_membership`
  checks joint coverage. The existing root-count tests appear under Root spacing.
- `crates/binary-jolt-recursion/src/recursion_root.rs::root_requires_recursion_opt_in`,
  `crates/binary-jolt-recursion/src/recursion_root.rs::root_requires_continuation_opt_in`
  and `crates/binary-jolt-verifier/src/join/union/tests.rs::root_rejects_each_incomplete_exterior`
  check policy and complete coverage.

Prefix each new test with `// keep: (x) <reason>` using the indicated class.

| Class | New tests |
|---|---|
| (a) Public contract | Flat and root round trips, comparison with uninterrupted execution, public results and capacity overflow at the prover API. |
| (c) Independent invariant | Enumerate short padding columns against the last active row. Compare boundary evaluations with direct word-by-word replay. Compare paired shapes, query lengths and single-segment versus multi-segment GKR obligations. Count pad uses and root ends. Recompute the planner's endpoint bounds independently. |
| (d) Wire compatibility | Freeze seeded chunk, cut and root bytes, inherited Keccak frames at both cut depths, the absorbed events through each seal, the first certificate draw, the crossing of a rate block, key and registration digests. Compare batch and streamed proofs. |
| (e) Rejection | Exercise each negative case above. Commit inconsistent endpoints before generating otherwise valid local proofs. Change the PC, a register and a high RAM word separately. For the hash variant, substitute a valid hash of unrelated state. Test stale review records, profile omission, segment mismatches and both policy switches. |

ZK adds proof bytes, key and descriptor fixtures and transcript domains inside epoch 1
(owner decision). The formats spec (S7) must list any small edits to existing encodings
and regenerate affected wire fixtures, registration digests and Lean tables together.
Keep unaffected goldens. Start on CPU. Before enabling CUDA, add mock dispatch and
rejection tests (e) and compare fixed-seed CPU and real-device bytes, draws, roots and
seals (d), including resident snapshots and recomputation.

### Performance

Measure flat runs against clear continuations with the same program, cuts, capacities,
hash suite, machine and worker count. Report chunk and certificate bytes separately,
prover and verifier time, peak resident memory and bytes retained while waiting for
the next seal. Vary the RAM exponent and include the smallest admitted boundary table.
Report the additional encoding and opening work of the candidate below separately.

No current estimate prices the ZK overhead per chunk or compares the proving work of
recursion with flat proving. Measure bytes and elapsed time for both. For Part B measure the full tree, including root
padding, against the same base execution. Report published bytes and verification time
at fixed public capacity separately from total prover work.

## Design

### Architecture

[S7, Identifiers and ownership](zk-formats.md#identifiers-and-ownership) is the
sole registry for proof and key bytes, identifiers, sets, tags and domains.
Use its one ZK execution kind. Derive the role from the admitted descriptor
and check it against the execution and package position. Require distinct
session domains for Single, First, Middle, Last, the last node and the cut
certificate. A cut certificate cannot stand in for an execution proof.

Decode the flat package under
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats)
and [Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order).
Require a common declaration, indexed chunk and cut directories and bounded,
exactly consumed bodies. Reject missing, overlapping,
out-of-order or extra entries and mismatched registrations before decoding
bodies. [S7, Admission matrix](zk-formats.md#admission-matrix) keeps all Later
cells disabled in version 1, including under experimental policy. Allocation
alone enables no schedule. The designs below describe subsequent enablement.

```text
A   genesis -> First -> cut -> Middle -> cut -> Last -> public output
                 |               |                |
                 +-- certificate +-- certificate -+
                     (each uses the two adjacent seals)

B   ordinary chunks and certificates -> ordinary nodes, if needed
                                      -> private advice of the last node
                                      -> one public ZK proof
```

The project owner set the [security target](zk-overview.md#combined-hiding-statement) and [common ZK interface](#common-zk-interface).
Counts in equations and schedules follow from the construction. Current wire widths
and limits are computed from the cited source.

#### Common ZK interface

Require adaptive non-interactive zero knowledge with hiding error at most
$2^{-128}$ for the published proof.
[S1, Combined hiding statement](zk-overview.md#combined-hiding-statement)
defines the P6 adaptive game, oracle and proof budgets, permitted retries and
aborts, and composition across invocations. The book's independent permutation
and random-function model applies. The average-case soundness calculation is
separate.

**Stages and openings.** Use [S2, Order of events](zk-pads-and-residual.md#order-of-events)
and [One residual zero-check](zk-pads-and-residual.md#one-residual-zero-check)
for binary-field stage sends only. Each such send uses a fresh additive pad.
Each chunk has one binary residual proof for its product equations. Include its
boundary and BitZ binary sends once. Keep pads and masks in the trace codeword.
[S4, Public weights and hidden products](zk-hidden-shape.md#public-weights-and-hidden-products)
determines the capacity-based weights.

Use [S5, Integer pads](zk-bitz.md#integer-pads),
[The prime-field residual](zk-bitz.md#the-prime-field-residual) and
[From prime-field checks to the exponent circuit](zk-bitz.md#from-prime-field-checks-to-the-exponent-circuit)
for BitZ. Reduce the widened integer pads modulo the prime. The separate prime
residual already scales its endpoint pads. Never add another offset. Authenticate
the reduction through bits. Keep the one-column terminal and import the raised
budget and feasibility test from [S5, Planner and admission](zk-bitz.md#planner-and-admission).

**Dependencies in each chunk.** Use [S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
for the preamble and [S5, Commitments and draws](zk-bitz.md#commitments-and-draws)
for the trace, prime and auxiliary dependencies. Apply
[S2, Challenges and grinding](zk-pads-and-residual.md#challenges-and-grinding)
in every chunk, including those without arithmetic.

- Complete the genesis advice commitment before binding its identity in any
  chunk. Bind all applicable cuts and the shared identity before the chunk's
  first challenge. Open advice only at genesis.
- Complete local boundary checks before the binary intermediate block.
  Submit the ordered equations from [S2, Opening contract](zk-pads-and-residual.md#opening-contract)
  to the single finalizer in [S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing).
  Use [S3, BitZ and source selection](zk-whir.md#bitz-and-source-selection)
  for the ordered sources of each opening, including a cut certificate.
  Follow [S3, Opening event order](zk-whir.md#opening-event-order) for
  both chunk and certificate openings and [S7, Opening sites](zk-formats.md#opening-sites)
  for their encodings. Require the finalizer to draw the joint weights once
  after binding all targets. Finish all openings and grinding before deriving the seal.

**Hiding requirements.** Apply the following rules to every private session.

- **P6, randomness (per an unverified outside analysis).** Use
  [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
  for fresh nonces, independent streams, least-nonce grinding and exhaustion.
  Bind each proof or commitment nonce before its session's first squeeze.
  Keep the original commitment nonce on replay. Test identical winning
  nonces across backends. Import the cover supports and retry limits from
  [S2, Challenges and grinding](zk-pads-and-residual.md#challenges-and-grinding)
  and [S5, Prime-field events](zk-bitz.md#prime-field-events).
  Include S5's widened integer pads and sampler failures in P6.
- **P9, leaf policy (per an unverified outside analysis).** Use unsalted private
  leaves with the tags in [S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves).
  Authenticate the entire tuple in
  [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions).
  For a boundary copy use the original identity on both openings. The
  secret salt on a PC/register digest has a separate purpose.
- **P2 and P9, private levels (per an unverified outside analysis).** Import the
  rounded per-lane seed counts and fold limits from
  [S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding).
  Require the affine combiner, dedicated masks for commit-time samples
  and hiding of overflow and terminal coefficients under
  [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions),
  [Affine opening at a private level](zk-whir.md#affine-opening-at-a-private-level)
  and [Affine base case and closing](zk-whir.md#affine-base-case-and-closing).
  P6 must cover the resulting transcript.
- **P6 and P9, sampled levels.** No private tree may open every leaf.
  Small inputs can expose every leaf (per an unverified outside analysis). Apply
  [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection)
  and [S7, Catalogue and generators](zk-formats.md#catalogue-and-generators)
  to traces, advice and auxiliary inputs. Require the first feasible sampled
  geometry for small boundary and certificate inputs too. Reject if none fits.
  Use [S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function)
  for all absolute offsets and alignment.

#### Part A. Flat private continuations

Let $N$ be the chunk count, $T=2^{\mathrm{log\_T}}$ the padded cycles per chunk
and $a$ the RAM exponent in words. Number chunks from zero. Cut $i$ separates
chunks $i-1$ and $i$. A flat package contains $N$ chunk proofs and $N-1$ cut
certificates. A single chunk uses [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice),
including the case of a halt at entry with no real instructions. In a multi-chunk
run only the first chunk initializes memory and only the last checks the output.
Every chunk must contain at least one real instruction. The assembler ends the
run in the chunk whose last real successor is the halt, even at a planned cut.
Cancel that cut. The verifier rejects an empty last chunk.

**Public predicates for both modes.** Use the policy encoding in
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats)
for the following closed choices in the execution statement. The verifier
derives them from the caller, compares them with the admitted statement and
rejects any unsupported request before body verification.

- The halt policy is either the program's panic-selected halt alone or that
  halt at an exact public PC. Only the exact case carries a guest address.
  Reject a missing, surplus or invalid address. In the exact case Part A
  additionally constrains the terminal private PC bits to that public word.
  Part B checks the same equality on the authenticated completion port inside
  the last node. The caller thereby discloses the required address. Neither
  mode returns a witness-selected PC.
- The first profile requires nonempty private advice under the declared
  capacity. The public predicate carries no prior advice identity. Reject
  a caller-supplied pin, including a prior hiding commitment, in both modes.
  The verifier has no equality proof between that commitment and a fresh one.
  Part A checks genesis and common identity as below. Part B checks the
  ordinary children's common advice binding inside the guest.

Bind both policies in every flat run and in the last node's public input.
Changing either policy changes the statement even if the witness meets both.

**Disclosure contract.** Beyond the execution statement the verifier learns exactly
$N$, `log_T`, $a$ and one uniform run profile. The profile fixes the configuration,
record capacity of each class, advice capacity, schedule choices and allowed horizon.
Indices and roles follow from $N$. Choose these public bounds before proving.
Neither a smaller last chunk nor an unusually busy middle chunk can change them.

| Value | Visible today | Flat ZK rule |
|---|---|---|
| Cut position | Real cycle count `t_c` on nonterminal chunks, plus local declarations | Hide the active prefix and all live counts, including precompile occupancy. Send no short-cut flag. |
| Boundary PC and registers | Both neighbours publish the values. | Keep the PC and register words private. Publish only hiding commitments or a salted digest at each cut. |
| RAM snapshots | Extent, deterministic identity, sample answers and requested columns | Fix every extent to $2^a$ words. Randomize commitments, hide samples and pad the requested columns. Hide the highest touched and highest nonzero address. |
| `final_pc` | The proof header exposes the padded endpoint. The caller can check a halt PC. | Prove the successor and exit conditions privately, including any caller restriction. Return no chosen PC. |
| Advice | The genesis identity includes exact length and commitment. Later chunks repeat the binding. | Expose capacity only. Prove the length bound, canonical unused bytes and initialization privately. Open a fresh hiding commitment only at genesis. Later chunks import the same randomized identity. |

The profile determines the public header and the schedule for each role, including
neutral valid records for inactive slots. Plan the cuts before binding $N$. If the
run exceeds the declared bounds, return a typed capacity error. Do not resize a
single chunk to fit its witness.

Today `crates/binary-jolt-prover/src/continuation/advice.rs::with_untrusted_advice_with_backend`
commits the advice and seeds genesis RAM. The constructor for
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion` derives the opening
domain from the actual length. Use S4's capacity-based advice relation for
the genesis opening, including the private prefix, unused bytes and any
guest-visible length. Bind capacity and the fresh identity throughout the
run. Never hash a clear length into a public identifier.

**Current hand-off.** In
`crates/binary-jolt-prover/src/continuation.rs::ChunkAssembler`, the prover replays a
complete instruction through all its writes, selects the outgoing extent from sparse
RAM, commits it and builds the next statement.
`crates/binary-jolt-verifier/src/continuation.rs::Continuation` carries the
role-specific endpoints.
`crates/binary-jolt-verifier/src/continuation.rs::Continuation::check_shape` checks
register vector lengths and the incoming index.
`crates/binary-jolt-verifier/src/continuation.rs::check_boundaries` checks entry,
text membership, cut length and snapshot dimensions.
`crates/binary-jolt-verifier/src/continuation.rs::check_final_state` checks the
nonterminal endpoint and zero values in `x0` and unused register slots.
`crates/binary-jolt-verifier/src/join/census.rs::DirectoryCensus` compares shared
data and `crates/binary-jolt-verifier/src/join/census.rs::check_boundary` compares
PCs, registers and snapshot identities and checks both RAM bounds.

For each present side, input first,
`crates/binary-jolt-verifier/src/continuation.rs::requests_with` takes the RAM
address point, exchanges 256 column values, absorbs them and then draws the column
point. This width is computed from source.
`crates/binary-jolt-verifier/src/snapshot.rs::SnapshotRequest` evaluates the selected
word and bit, including zero extension for a smaller snapshot.
`crates/binary-jolt-verifier/src/continuation.rs::seal` derives a post-terminal
transcript value, the **seal**, after all grinding.
`crates/binary-jolt-prover/src/continuation/certificate.rs::CertificateInput` pairs
the verified requests and seals for the worker.
`crates/binary-jolt-verifier/src/snapshot.rs::SnapshotContext` binds the key digest,
cut, snapshot, requests and seals, predecessor first.
`crates/binary-jolt-verifier/src/whir/verify/snapshot.rs::verify_snapshot_pair`
batches two requests in **one** clear opening (computed from source).
A request is provisional until the cut passes.

**Private cut relation.** Replace the public correction in
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::with_cut`
with a private cut. Use [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order)
for Single, First, Middle and Last. Import each role's padding and stall
columns, cut edge, endpoints, genesis flags, PC, register or hash reads,
host degrees and send order. Use that section and
[S4, Public weights and hidden products](zk-hidden-shape.md#public-weights-and-hidden-products)
for their weights. The committed Boolean $d_j$ marks rows after the last
active row. The stall bit $p_j$ marks execution of the halt instruction.
A PAD row is not a halt.

Every chunk in a multi-chunk run must have a nonempty active prefix.
Where S4 assigns $d$, require $d_0=0$ and $d_j(1-d_{j+1})=0$ for $j<T-1$.
At an outgoing cut the selector (`cut_edge`) must select exactly the
last active row, including at full capacity.

$$
e_j=(1-d_j)d_{j+1}\quad (j<T-1),\qquad e_{T-1}=1-d_{T-1}.
$$

Bind the shift to the next row of the same commitment without wrapping.
For Last allow only the halt stalls after the active prefix, as in
[S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice).
Enforce these relations inside each chunk proof.

- Active rows execute non-halt instructions. The first fetch equals the trusted entry
  or the authenticated incoming PC. For consecutive active rows the next fetch equals
  the current instruction's successor. In a nonterminal chunk bind the
  successor on the unique row with $e_j=1$ to a non-halt outgoing text PC,
  even at full length.
- For a short nonterminal chunk require the program's PAD row, a self-loop with
  no effects, throughout the suffix. Without PAD every nonterminal chunk must
  be full. The nonterminal padded endpoint is PAD's PC for a short cut and the
  outgoing PC otherwise.
- For the terminal chunk bind the last active instruction's successor to the
  hidden `final_pc`. Prove that the row at that PC in the bound program is the
  halt selected by the panic flag, even when the chunk is full. Repeat that halt
  on any suffix, whether or not the program has PAD. This preserves the two
  cases in `crates/binary-jolt-prover/src/continuation.rs::padding_fact`.
  Enforce the caller's halt predicate and public output checks.
- Keep registers and RAM unchanged on the suffix. At the cut include all effects
  of the last instruction, including both words of a straddling store and both
  register writes of a paired operation. No family record crosses the cut.
  Enforce zero in register `x0` and every nonarchitectural register slot.
- In `crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RegistersValEvaluation`
  replace the public initial and outgoing evaluations with claims on the private
  register bits. Start with zero registers at genesis. In
  `crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RamValEvaluation`
  use genesis image, inputs and advice or the incoming snapshot for the initial
  value. Use the outgoing snapshot or the terminal output check for the final
  value. Preserve the read and total-increment equations from the book.
  The fixed RAM extent removes the variable zero-extension factor.

#### Opening schedule and cut certificate

**Opening budget.** A session is one transcript from its domain-separated start
through its terminal checks. Several claims batched into one WHIR proof count as
one opening. A new session that folds the same commitment counts again. The schedule
that uses a middle chunk's pads in its own proof and both certificates has three
openings of those pads and two of each shared boundary commitment. These uses exceed
the single-opening hypothesis of S3's hiding argument, and unspaced roots can
exceed the duplex limit (per an unverified outside analysis).
Counting more query seeds alone does not establish joint hiding.

The verifier needs a link between the **unmasked** values. For example, proving
$y=C+p$ in a chunk and $y=C'+p'$ in a certificate with unrelated pads does not
enforce $C=C'$. The following candidate uses separate commitments to the two sides
of the same logical snapshot. It specifies where to check equality and gives a
baseline to price. It adds an encoding per cut relative to a shared root. The
single-opening restriction applies to pads even if the boundary encoding changes.

| Committed object | Session that first opens it | Further use |
|---|---|---|
| Chunk trace with its own pads and residual masks | That chunk's joint opening | None |
| Genesis advice | First chunk's joint opening | Later chunks bind the identity only |
| Outgoing boundary data $B_i^-$ | Predecessor chunk | Certificate at cut $i$ only |
| Incoming boundary data $B_i^+$ | Successor chunk | Certificate at cut $i$ only |
| Certificate's own small region of pads and masks | Joint opening of certificate $i$ | None |

A boundary object contains a fixed-extent RAM commitment and, in the WHIR variant,
a commitment to the PC and registers. Keep the chunk and certificate pad coordinates
out of these reusable objects. The certificate has its own small proof instance.
Its private input coordinates contain its pads and masks, independent of both traces.
They cannot occupy a slice of an already opened trace codeword.

**Logical tables.** Index coordinates least significant first. For word index
$u$ and bit $b$, the logical bit index is $64u+b$. The first six coordinates
select a bit, the next two select a word within a row and the remaining
coordinates select the row. RAM has $2^a$ words, hence $a+6$ bit coordinates
and $a-2$ row coordinates (computed from
`crates/binary-jolt-verifier/src/snapshot.rs::SnapshotIdentity::geometry_of`
and `crates/binary-jolt-verifier/src/snapshot.rs::SnapshotRequest::ram_value`). In the WHIR variant, word zero of the state table holds the PC
and words 1 through 32 hold `x0` through `x31`. Constrain words 33 through 63
to zero. This gives 12 bit coordinates and four row coordinates by the same
rule. Include these logical zeros in equality. Exclude all extra physical
padding, masks, seeds and packing randomness. Require the zero checks in
[S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing)
for physical padding.

**Session requirements for S7.** Use
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats)
for the cut record and [Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
for session encodings. At cut $i$, `P_i` binds **both** side identities.
Both neighbours and the certificate must use the same pair from that cut
record. The following rules specify the logical dependencies.
The **run binding** covers the common execution statement, both public policies,
$N$, the uniform declaration including the horizon, and the genesis advice
identity. It excludes cut values, proofs and seals. The descriptor selects
exactly one variant. The hash variant requires a state digest and forbids a
state table. The WHIR variant requires the state table and forbids the digest.

1. **Boundary commitment sessions.** Compute the state digest first when
   required. For each cut create independent commitments in outgoing then
   incoming order, RAM before state within each side. Before each commitment's
   first draw, bind registration, program key digest, run binding, cut index,
   RAM extent, variant, state digest when required, side, object (RAM or
   state), logical dimensions and that object's root. Finish the masked
   samples in [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
   to form the identity. An identity includes the original commitment
   nonce, parameters, root and masked answers needed for replay. The ordered
   pair of side identities exists only after these sessions finish. Bind
   that pair, extent, variant and any state digest in **both** adjacent chunks
   before either draws a challenge. For a middle chunk bind its incoming
   cut before its outgoing cut. Bind the chunk index and role as well.
2. **Local requests.** Process input before output. For a RAM address point
   $x$, take the row point $x[2:a]$ (upper endpoint excluded). At that
   point send the 256 padded column evaluations in increasing column order
   $64(u\bmod 4)+b$ before drawing the eight column coordinates. The widths
   follow from the logical tables. Compute the RAM value from the symbolic
   unmasked columns at the read's word and bit coordinates. Authenticate the
   columns with S3's packing check in the chunk opening. For WHIR state,
   authenticate the PC bits and register evaluations used by the local
   relation against the same side's state commitment. For the digest, apply
   the hash check below. Include every local pad term in its own chunk's
   equations. No prover-supplied pad indices enter the request.
3. **Verified exports.** Derive the seal after the last chunk check and all
   grinding. Export exactly one RAM request per present side. Its projection
   is the chunk index, side, row point, **last** column coordinate and the
   entire padded column vector in send order. The cut record already identifies
   the corresponding commitment. Use the point projection of
   `crates/binary-jolt-verifier/src/snapshot.rs::SnapshotRequest::bind`.
   The other column coordinates and local PC/register checks remain bound
   by the chunk seal. Derive the requests and seals from verified transcripts.
   Never accept another copy from the prover.
   `crates/binary-jolt-prover/src/continuation/certificate.rs::worker_authorization_digest`
   uses the full point and a local generation counter. Neither its preimage
   nor its digest enters the proof transcript. Adapt that local consistency
   check to the ordered pair. Retain boundary opening state, then release
   the chunk trace and pads.
4. **Cut certificate session.** Form the cut context (`X` in S7) by binding
   registration, program key digest, run binding, cut index, extent, variant,
   optional state digest, outgoing then incoming identities (RAM before
   state), predecessor then successor requests and predecessor then successor
   seals. Bind this context in the independent certificate commitment session.
   Complete its samples. Bind the same context and then the resulting
   commitment identity before the first equality draw.
   Use [S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root)
   for the certificate's main input, private region and opening blocks.
   Bind all required opening-mask commitments before the corresponding draws.
   The first draw in the certificate equality session is the first bit
   coordinate of the RAM point. Draw the entire RAM point, then the state
   point only for WHIR, in the coordinate order above. Use fresh independent
   binary-field coordinates for each table. No point depends on a sent equality
   evaluation.
5. **Equality messages.** For each table in that same order send the outgoing
   masked evaluation then the incoming masked evaluation. Each consumes one
   fresh binary pad in the certificate's **own codeword**, in send order.
   Thus the hash variant needs two evaluation pads and WHIR needs four,
   computed from the table count. S3 adds its own packing and opening cells.
   The profile permits no omitted evaluations or alternative direct equality
   encoding. For point $z$, logical tables $B^-,B^+$ and sent values $y^-,y^+$,
   submit these equations in order to the certificate finalizer.

   $$
   \widetilde B^-(z)+p^-=y^-,\qquad
   \widetilde B^+(z)+p^+=y^+,\qquad
   p^{-} - p^{+}=y^{-} - y^{+}.
   $$

   The tilde denotes multilinear extension. These equations are linear.
   They add no product residual. Bind all sends and targets before S3 batches
   the equations with the packing checks into one joint opening. Charge the
   polynomial identity error for each table. Neither chunk's pads occur here.
6. **Package verification.** Follow
   `crates/binary-jolt-verifier/src/join/bytes.rs::verify_package`.
   First check $N$ against the horizon, require exactly $N-1$ certificates and
   check the whole directory, including identical ordered cut identifiers
   on both sides, uniform capacities, profile membership and checked sums of byte
   bounds. Then verify chunks in order and check the preceding certificate after
   each successor. Return typed errors for malformed shape, failed chunk, failed
   cut or failed completion. Return success only after exact consumption.

**Two-opening obligation.** Apply the two permits in
[S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root)
to RAM in either variant and to each WHIR state table. Require independent
opening masks, folds and session domains for the chunk and certificate.
Bind both first-level masks in the original commitment. Preserve its identity
and count its root and commit-time samples as one correlated view.

Use S3's two-use seed allowance for pricing only. The single-use rule
(per an unverified outside analysis) does not establish joint hiding. P2, P7 and P9
must justify the seed and mask allowances given both folds, all observed
rows, samples, packing claims, affine overflow and coincident queries.
Reject a third use or a schedule without that evidence.

#### Boundary PC and register choices

Use a canonical sequence of the successor PC followed by architectural registers
in index order. The raw input is 33 little-endian words, or 264 bytes, computed
from the RV64 word width and the register checks in
`crates/binary-jolt-verifier/src/continuation.rs::check_final_state`.
The proof constrains the unused slots to zero. These bytes are private.

| Choice | Incremental wire bytes beyond RAM | Prover work | Proof owed |
|---|---|---|---|
| Hiding WHIR commitments | Two standalone state commitments, the extra pair of masked equality sends, packing and additional opening messages and paths in both chunks and the certificate. | Encode and commit both small tables, evaluate the register and PC claims, fold and authenticate each table locally and at the cut. Account for the minimum private table size. | Extend the two-opening lemma to the small packed tables and the joint equality check. |
| Salted Keccak digest | One state digest per cut, plus the increase in padded Keccak proof and opening bytes. The salt stays private. | Each neighbour proves the hash on its own endpoint. Include sponge padding, permutation rounds, links and any capacity increase. The certificate binds the common digest. | Show binding and hiding with a fresh secret salt, correctness of both input links and consistency of the hash model with the transcript. RAM still needs the two-opening lemma. |

Use the independent identities in
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats).
Take the commitment frame and digest widths from
[S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order)
and the equality send encoding from
[S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding).
Price the openings under [S3, Bytes, replay and grinding](zk-whir.md#bytes-replay-and-grinding).
Count each wire byte once. Measure the full change in package size for both variants.

**Price the hash first.** It avoids a pair of small private WHIR tables whose
minimum hiding size may dominate the raw state. The prover can use the existing
Keccak permutation proof. Measure the marginal cost even when the guest makes
no Keccak calls. A row without the necessary proof machinery cannot use this
variant until the planner covers that work.

For this variant, sample a fresh secret salt per cut and use the same salt on
the two sides. Price the Keccak digest and salt candidate in
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats)
first (per an unverified outside analysis). Require the dedicated domain, run
binding, cut index, secret salt and canonical state in the hash input.
Bind the same digest in both chunk transcripts. The verifier checks that
both neighbours use the cut's digest before body verification.
Inside each proof, link the actual endpoint bits to the sponge input. Constrain
the encoding, padding, block absorption and chaining between permutations.
Prove the permutations with the Goldwasser–Kalai–Rothblum (GKR) protocol for
Keccak and link the final lanes to the public digest. The reduction in
`crates/binary-jolt-keccak-gkr/src/verify.rs::verify` returns obligations for
inputs and output on every schedule.
`crates/binary-jolt-keccak-gkr/src/verify.rs::VerificationClaim::verify_tail`
also returns a middle-state claim only when the permutation has more than
one segment. Charge the middle sum-check, sends, pads and opening terms only
in that case. Discharge all returned claims against committed bits.

**Hash cut fixture.** The current wrapper accepts only depth 12
(`crates/binary-jolt-keccak/src/wrapper.rs::PermutationStatement::new`).
Run the fixture once per depth below. For each run the adapter must
check the depth admitted by the cut profile as specified under **Hash reads**
in [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order).
The segment counts follow from
`crates/binary-jolt-keccak-gkr/src/shape.rs::Shape::new`.

- At depth 12 require two segments and the middle claim.
- At depth 24 require one segment and no middle messages.

At each depth compare the prover's and verifier's inherited label and
field frames against [S2, Order of events](zk-pads-and-residual.md#order-of-events)
and [S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding).
Reject a depth mismatch, a surplus or missing middle claim and a valid
hash of unrelated state.

#### Root spacing

Require at most $r=3$ Merkle root ends in every sliding window of one
duplex rate block (128 bytes) within an absorb phase. Count a root at
its last byte. This bound covers every alignment, including roots that
straddle blocks. The current certificate assumes this limit and uses
$c_r=3/2$, hence the Merkle coefficient $3/2^{257}$. These values are computed
from `crates/binary-jolt-planner/src/compose.rs::kappa_avg` and the book's
[hash term](../docs/book/src/07-soundness.md). Without spacing, the additional
roots can exceed the limit (per an unverified outside analysis).

Use [S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves)
for the exact transcript fill, byte accounting and phase resets. Check
every root occurrence, including repeated identities inside instances.
Charge the extra blocks to verifier work and phase lengths in every session,
including advice, static, auxiliary, boundary, certificate and join roots.
Replay the crossing and reset fixture in
[S7, Independent codec vectors](zk-formats.md#independent-codec-vectors).
Compare absorbed bytes, root ends and both field draws with an independent
encoder. Reject prover-supplied spacing.

Replay actual alignment and every sliding rate-width window with
`crates/binary-jolt-verifier/src/test_utils/merkle_roots.rs::PhaseRoots`.
Extend `crates/binary-jolt-prover/tests/e2e/continuations/roots.rs::no_rate_block_ends_more_than_three_merkle_roots`
and `crates/binary-jolt-prover/tests/e2e/advice/scoped/roots.rs::advised_sessions_end_at_most_three_merkle_roots_per_rate_block`.
Reject a violating schedule. Any larger limit requires a new bound and regenerated
certificate before admission.

#### Certified continuation profiles

Extend `crates/binary-jolt-planner/src/grinding_report/family_levels/reader/certificate/continuation.rs::render`
and the profile selection in
`crates/binary-jolt-verifier/src/admission/descriptor/continuation/profile.rs::ContinuationProfile`.
Generate a distinct ZK catalogue and a reproducible ledger. Do not reuse clear
coverage. The first certified ZK continuation profile permits only committed
programs with required advice and Zicclsm, the route in
`crates/binary-jolt-verifier/src/admission/descriptor/route.rs::classify_route`.
Keep public-program and unadvised cells closed until S7 specifies their
program digest and role constraints and independent fixtures cover them.
For every candidate the planner must do the following.

- Key the entry by backend and ZK set, program mode, configuration, hash suite,
  trace exponent and boundary variant. Cover the RAM and matching snapshot
  exponent, advice capacity, per-class and aggregate family bounds, BitZ model
  and maximum chunk count. Include the exact schedule for each allowed shape or
  certify an upper bound over every shape in its range.
- Generate schedules for Single separately, then First, Middle, Last,
  all private commitments and each cut session. For each variant import the
  role counts from [S4, Pad region sizing](zk-hidden-shape.md#pad-region-sizing)
  and the ordered sends from [S2, Send inventory](zk-pads-and-residual.md#send-inventory).
  Include both sides of Middle. Use [S3, Catalogue and certification](zk-whir.md#catalogue-and-certification)
  for the opening schedules. Derive the pad inventory, masks, packing checks,
  queries, grinding, root spacing, proof bounds and verifier work from replay.
  Price both uses of every reusable table. Check the largest admitted vector
  and all schedule changes within the domain.
- At the horizon compute the maximum session completion error, sample errors
  for all boundary objects and genesis advice, seal guesses and total oracle
  work. Include new equality, hash and joint-opening terms. Use the sealed
  maximum only where P7 justifies it. Separately compose hiding errors across
  the whole package. Check smaller counts too unless monotonicity is established.
- Emit only entries meeting both targets. Generate verifier lookup data,
  the certificate cells, machine-readable ledger and corresponding Lean tables.
  Extend `crates/binary-jolt-planner/src/grinding_report/family_levels/reader/certificate/continuation.rs::continuation_file`.
  Today `--continuation-write` and `--continuation-check` cover clear data.
  Make each also generate or compare a distinct ZK ledger and verifier
  projection. Keep the clear inputs and outputs unchanged. Fail comparison
  on a missing file, changed entry, stale digest or unexpected release row.

**Review records.** Use the **Release evidence** requirements in
[S7, Policy and certification](zk-formats.md#policy-and-certification)
for the profile digest and each approval record. Check that every approval
uses the same P6 record digest as the profile. Require P7 for flat packages.
Withhold entries for missing, conflicting, stale or unapproved records.
A recursive candidate requires its own profile, P8 and recursive soundness
review. A matching review record alone never enables a reserved cell.

The current clear flat reference is a horizon of $2^{20}$ chunks and 127.133 bits of
average-case soundness with per-phase error at most $2^{-128}$ after grinding
(computed from the clear planner and [book](../docs/book/src/07-soundness.md)). Target that level for ZK. No current profile establishes it for ZK.
Use `crates/binary-jolt-verifier/src/admission/descriptor/admission.rs::admit`
as the only admission path. Require one matching profile for the entire declared
horizon and every chunk and cut. Test both failure paths after the role
becomes eligible.

- Use a descriptor that passes basic route and catalogue checks but has no
  continuation coverage. Require `AdmissionError::ContinuationNotCertified`
  from `crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit_row`.
- With an admitted descriptor, select a request outside its continuation
  profile while keeping the descriptor valid. Require
  `BinaryJoltVerifierError::ContinuationUncertified` from
  `crates/binary-jolt-verifier/src/preprocessing.rs::VerifierPreprocessing::check_continuation_edge`
  through `crates/binary-jolt-verifier/src/preprocessing.rs::check_continuation_profile`.
  Test the horizon, each snapshot side and family limits independently.

A capped experimental opt-in supplies no certified level.

#### Inputs to the combined hiding statement

For each supported horizon use the P6 game in
[S1, Combined hiding statement](zk-overview.md#combined-hiding-statement).
Supply the versioned public view, the count of each role, the maximum
number of proof invocations and retries under S1's limits, and the following
contributions as functions of the oracle budgets. Unverified outside estimates for
repeated invocations cannot establish a certified horizon.

- For Part A include the first and last chunk, every middle chunk and all
  $N-1$ certificates. Supply the statistical terms of the stage, BitZ,
  packing and opening simulators, including rejection or abort events.
  Count genesis advice once. Give a joint term for each boundary copy
  conditioned on both views, plus any state-digest hiding error. Do not
  treat the two uses as independent or count a shared term twice.
- Include nonce collisions, guessing and programming of roots and leaves,
  the full sequence of grinding queries, simulator work and permutation
  errors across all sessions. Include the adversary's prior proofs and oracle
  transcript under S1's adaptive rules. Record any observable failure or
  retry in that view. Supply bounds at every admitted count or justify using
  the horizon as the maximum.
- For Part B charge the single public root with its padded advice, trace,
  commitments, proof lengths and oracle view. Account for any observable
  effects of private child generation. Require P8 to justify which terms can
  be omitted. Never apply the sealed soundness maximum to hiding errors.

Require the versioned combined bound to meet the hiding target before release.
No local budget or restart policy overrides S1.

#### P7. Proof owed for flat private continuations

For every admitted multi-chunk declaration and adaptively chosen true execution statement,
give a simulator with only that statement and the Part A disclosure. It must
simulate the joint view of all chunks, commitments, advice bindings, requests,
seals, certificates, lengths, grinding and oracle responses within the whole-run
hiding target. State the bound as a function of oracle queries and the horizon,
including statistical and oracle simulation terms. A per-chunk bound alone
does not suffice.

Prove knowledge soundness in the book's sealed flat model. Extract one execution
with nonempty active prefixes, legal cuts, matching PC, registers and complete
RAM, consistent advice, correct entry, halt and output. Justify the two-opening
lemma and the equality test, plus the salted digest argument when selected.
Re-establish the sealed calculation for the new sessions. In the book's notation
the clear reference is

$$
(\eta+r e_c)(t_\psi+t_S)+\max_j H_j+(N-1)e_s+e_{\rm adv}
+\delta_{\rm exec}.
$$

Here $\eta$ is the phase error, $t_\psi,t_S$ count adversary queries, $H_j$ is
the completion error of session $j$, $e_s,e_{\rm adv}$ are snapshot and advice
sample errors, $e_c$ bounds either and $\delta_{\rm exec}$ covers hash work and
seal guesses. Derive the replacement for each affected term, including the
number of independent commitments at a cut. Do not assign the clear single
snapshot charge to two encodings without justification.

#### Part B. ZK at the last recursion step

Build this mode later. The prover makes ordinary non-ZK chunk proofs and snapshot
certificates. A **node** is a guest program that verifies a group of chunks or
proofs of smaller groups. A **receipt** states the covered half-open interval
and its endpoints, called **ports**, under a common execution context.
Intermediate nodes use ordinary proofs. The last node takes the child proofs
and their statements as private advice. Only this node uses the full single-proof
ZK prover. A small tree can end with a node that verifies chunks directly.

**Outer contract.** Use
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats)
for the public input, result and private envelope. Apply
[S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order)
and [Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains).
The verifier reconstructs the public values from trusted inputs and rejects
any different or trailing value.

- **Public input.** Bind the last-node role, admitted root profile, base and
  ordinary node key digests and their registration digests, execution statement
  including Part A's public predicates, public bound $B$ and the profile's
  fixed root advice capacity. The base statement binds the guest layout,
  input, output and panic. Bind the last-node program through its own trusted
  verification key and registration in the outer verifier. The guest need
  not contain its own key. Do not accept a key selected by the witness.
- **Public output.** Require the single success value
  `crates/binary-jolt-verifier/src/join/union/output.rs::NODE_SUCCESS` in S7's
  fixed result encoding, with no phase, length, receipt or other payload.
  The node itself must complete without panic. The verified base program
  may have panicked as declared. The verifier checks both input and output
  in that same proof and returns only success or a typed failure.
- **Disclosure.** Only $B$ conveys partition information. Derive the root
  profile from the public inputs. Publish no hash of a private receipt,
  child proof, advice identity or actual tree.

**Private frame.** Only the last node uses the full-capacity advice convention
in [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice).
Apply its prefix rule and the advice host equations in
[S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order).
The guest checks the child count, internal lengths and zero fill. It must
never interpret the child count as a byte length.

For the first experimental root require $2\le N\le B$
and bound $B$ by the minimum of the application's cap, the child admission
horizon, the root profile limit and the current recursive prover limit
given below. Set the children's declared horizon to $B$. Reject a single
chunk on this route. Use a fixed-capacity private envelope with these logical
fields. Apply the ordinary child codec to the active list only. The private
context and list lengths exclude the wrapper's zero fill.

| Field | Relation checked by the guest |
|---|---|
| Actual count and context | The count is $N$. A length-delimited canonical child context contains the private genesis dimensions and advised execution binding. Reconstruct it under the public keys, child registration, statement and horizon. Require byte equality. |
| Active child list | One length-delimited ordinary node advice list. Its checked count determines the active prefix. Every active item has the same discriminant, either `Base` or `Recursive`. No unknown or mixed list is valid. |
| Child item | Use the ordinary directory length and separately bounded request and verifier-advice lengths. Include the base descriptor exactly in the first base item. A base request authenticates one chunk and includes its incoming certificate exactly when its index is positive. A recursive item contains one ordinary node frame with its key, statement, proof and authenticated output receipt. |
| Unused capacity | Each length counts only its encoded payload under the selected codec. Enforce canonical internal alignment and consume each bounded slice exactly. Omit inactive directory entries. Fill every unused byte of the fixed envelope with zero. Reject overflow, overlapping slices, nonzero fill and an extra framed item even if empty. |

Use the ordinary list checks in
`crates/binary-jolt-keccak/rv-census/aggregator.rs::read_children` and
`crates/binary-jolt-keccak/rv-census/aggregator.rs::verify_framed` on the
active payload with its **private** length. Keep that length out of the
public frame. Authenticate the base key and ordinary node key against the
public pins. Admit every supplied descriptor against its pin. Check the
recursive frame's group or upper kind against its authenticated receipt as
in `crates/binary-jolt-keccak/rv-census/recursion_union.rs::Child`.

**Allowed groupings.** Compute the following limits from
`crates/binary-jolt-verifier/src/join/union.rs::NodeChildren::new`,
`crates/binary-jolt-verifier/src/join/union.rs::MAX_CHUNK_CHILDREN` and
`crates/binary-jolt-verifier/src/join/union.rs::MAX_NODE_CHILDREN` (current
node geometry). A base group contains 1 through 12 consecutive
chunks. A direct last-node group must contain exactly $N$ chunks, hence at
least two. A recursive join has 2 through 4 ordinary node children. Each
child covers a nonempty interval. Their ordered concatenation covers the
parent interval. Require these rules throughout the tree, subject to the
fixed resource bounds. The actual child count is the number of frames,
which can differ from $N$ for a join.

**Guest checks.** Require the private count to match the child context
and every child statement to match that context. Preserve the ordinary
children's halt policy in their internal context. Enforce any additional
exact-PC predicate on the authenticated result in the last node.
Verify each actual proof before using its
receipt. In a group, verify each internal certificate and the incoming certificate
if the group starts after genesis. In a join, require equal contexts, nonempty
adjacent intervals and identical interior ports, including the predecessor
request and seal. The right group already checked the incoming certificate.
These are the checks in
`crates/binary-jolt-verifier/src/join/group.rs::verify_components` and
`crates/binary-jolt-verifier/src/join/group.rs::append`. Require complete
coverage, the program entry and a permitted completion as in
`crates/binary-jolt-verifier/src/join/group.rs::check_root_receipt`. Only then
emit success. This keeps the original receipt relation private even when the
outer statement omits its fields.

**Public fields to remove.** The current root exposes the following fields
(per an unverified outside analysis). The cited encoders and return types show
where the current implementation exposes each value.

| Current path | Replacement at the last node |
|---|---|
| `crates/binary-jolt-recursion/src/recursion_root.rs::RootVerification` takes raw chunk context and request. `crates/binary-jolt-recursion/src/recursion_root.rs::with_group_context_on` builds the group. `crates/binary-jolt-verifier/src/join/group/context.rs::canonical_base` includes genesis trace and RAM exponents, actual count and horizon. | Replace the raw inputs with the outer contract. Keep actual dimensions and count in private advice. Check them against the pinned child policy and use them to reconstruct the internal context. Derive public bounds from $B$ and the registered profile. |
| `crates/binary-jolt-verifier/src/join/group/receipt.rs::IntervalReceipt` contains context, kind, `start` and `end`. `crates/binary-jolt-verifier/src/join/union/output.rs::encode_output` emits the receipt and its length. At the root, `end` is the exact count. | Check the interval $[0,N)$ privately. Replace the entire receipt frame with the fixed success output. Require coverage through the actual count, even when it is below the bound. |
| `crates/binary-jolt-verifier/src/join/group/receipt.rs::Port` includes `Completion { final_pc }`. `crates/binary-jolt-recursion/src/recursion_root.rs::finish` returns the PC, interval and count. | Check the authenticated completion port and Part A's halt policy inside the guest. Expose only successful verification. Hide the node's own exit through the single-proof ZK relation. |
| `crates/binary-jolt-verifier/src/join/group/context.rs::canonical_context` frames `crates/binary-jolt-verifier/src/advice/execution.rs::CheckedAdvisedExecution`. The encoded `crates/binary-jolt-verifier/src/advice/mod.rs::AdviceIdentity` includes the commitment and the exact byte length from `crates/binary-jolt-verifier/src/advice/mod.rs::metadata`. | Keep the entire base advice identity private. Check its region, nonempty length, commitment and common binding inside the guest. Reject prior advice pins at the outer interface. |

A second length concerns the **node's** advice.
`crates/binary-jolt-recursion/src/tree.rs::node_input` writes the serialized byte
count into `crates/binary-jolt-verifier/src/join/union/input.rs::NodePublicInput`.
Replace it with the public capacity. Keep any actual frame lengths inside private
advice. Provide a separate public result. Keep
`crates/binary-jolt-recursion/src/lib.rs::ProgramProof`,
`crates/binary-jolt-recursion/src/lib.rs::ProofEvent` and
`crates/binary-jolt-recursion/src/node.rs::NodeProof` private. They can contain
child bytes, cuts, intervals, context or expanded row counts.

**Pad the root itself.** Child count and proof sizes affect parsing, memory,
hashing and verifier work. Today
`crates/binary-jolt-recursion/src/node.rs::check_trace` sizes the trace and RAM
from execution, and `crates/binary-jolt-recursion/src/node/gpu.rs::prepare`
counts actual records. For each public bound and policy, generate one root
profile covering every allowed last-node input, including different fan-ins
and child types. Use the same public root program, key, proof kind and schedule
for these alternatives.

- Bound the number of child slots and the bytes of each proof, statement,
  receipt, certificate and auxiliary witness. Check lengths and offsets with
  checked arithmetic. Require a nonempty active prefix, exact parsing of its
  contents and canonical zero fill in the remaining bytes and unused slots.
  Never count unused slots toward coverage.
- Fix the total advice region and public length, RAM exponent, padded trace
  length, per-class record capacities, Keccak partitions, integer schedules
  and public input and output frame sizes. Fill unused cycles and records by
  the single-proof ZK rules. Hide the actual branch, live counts and lengths.
  Apply these choices before commitment on every backend.
- Reject overflow without publishing a larger profile selected from private
  work. For fixed public inputs the proof size distribution and verification
  work may depend on public transcript draws only. The prover still computes
  every child proof.

**Admission and cost.** The recursive prover accepts 2 through 256 chunks
(computed from `crates/binary-jolt-recursion/src/block_stream.rs::CHUNK_CAP`
and `crates/binary-jolt-recursion/src/tree/plan.rs::check_chunks`).
This is a prover limit, separate from the flat horizon.
`crates/binary-jolt-recursion/src/recursion_root.rs::verify_root_with_replay`
requires an explicit experimental recursion policy.
`crates/binary-jolt-keccak/rv-census/aggregator.rs::admit_chunk_child`
refuses the release continuation policy even for a certified flat row. The caller
must also select capped experimental continuations. This path requires a
committed base key and advice. It has no public-program or unadvised route.

The book's [recursive bound](../docs/book/src/07-soundness.md) assumes knowledge
soundness of the instantiated recursive Fiat–Shamir protocol. Its loss factor
is $2N-1$ (computed from the bound on tree nodes). Apply the worst
case at $B$. Account separately for the proving overhead measured under Performance.
To authorize release, justify the instantiation, verify that the pinned node
program implements the receipt and admission checks, and certify the child,
intermediate and ZK root schedules together. Include all allowed tree shapes,
the loss, oracle costs, padded resource limits and P8. Require a dedicated
recursive admission entry that reaches the release target before changing either
policy gate. Certifying a single execution of the node program alone is insufficient.

#### P8. Proof owed for the last node

For every adaptively chosen true outer statement and bound, give a simulator
for the entire public root view using only that statement, the trusted public
parameters and $B$, with hiding error at most $2^{-128}$. Cover varying
child proofs, private contexts, actual counts, shapes and advice lengths under
the same public bounds. Use S1's P6 game and budgets. Include the serialized
output and oracle view. No step
may require a simulator for a published non-ZK child. Separately show that
acceptance implies a complete execution under the stated recursive knowledge
assumption and its loss, with no unauthenticated receipt or inactive slot used
as evidence.

### Alternatives Considered

Flat proofs let the verifier check a long execution without taking on the
recursive Fiat–Shamir assumption. Their bytes and verification work grow with
the number of chunks. A last-node proof bounds the public work by one padded
proof. It also hides the exact count, at the cost of proving the verifier and
certifying recursion. Hiding every internal node would add work even though
only the last proof leaves the prover.

| Investment | Use if the last node becomes the release mode |
|---|---|
| Shared | Single-proof ZK, private advice and exit checks, capacity-based placement, padded Keccak and BitZ, hiding WHIR, transcript accounting and admission tooling remain necessary. |
| Part A only | Private cut selectors for nonterminal chunks, hiding snapshot and register links, two-opening analysis, certificate pad regions, flat ZK package format, P7 and its profile tables can be retired if flat ZK is retired. Ordinary chunk and certificate verification remains in the guest. |
| Part B only | Private child framing, the last-node guest and key, fixed public result, padded root profiles, recursive soundness certificate and P8 serve the recursive route. Flat verification needs none of them. |

### Open points

- **Reserved format vectors.** For each flat variant, compare independent
  encodings of [S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats)
  through both neighbours' seals, the independent certificate commitment
  and the first equality draw. Freeze the matching bytes and draws before
  enabling the variant. Require vectors for both branches of the last node
  before enabling that role.
- **Opening records and review.** Generate schedules and independent encoder
  and verifier vectors for [S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root).
  Check the dedicated certificate codeword, both uses of each boundary copy,
  hidden packing targets, checked offsets and the smallest sampled geometry.
  Under [S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1),
  require independent P2 and P9 review of the rounded per-lane seed count
  (per an unverified outside analysis) and P9 review of the unsalted leaf policy
  (per an unverified outside analysis).
  For each two-use schedule require a joint P2, P7 and P9 review of the
  exact seed and mask allowances, overflow and unopened-leaf bound given
  both views, including overlapping queries. A future shared encoding
  would require a separate schedule and proof.
- **Joint cost.** Measure both PC/register variants on the same rows, including
  both RAM encodings, Keccak segment choices and the certificate's own
  commitment. Select the variant and secret **state-digest** salt length
  only after the hiding and binding calculations and paired measurements.
  Set performance thresholds from those runs.
- **Release domain.** The P6 calculation and approvals remain pending for
  each horizon. Apply the budgets, retry and abort rules in
  [S1, Combined hiding statement](zk-overview.md#combined-hiding-statement).
  Generate the ZK ledger with the versioned P6 bound, equality errors and
  every extra commitment session. Review the result at each candidate
  horizon to determine the covered rows and work limits. Public-program
  and unadvised cells need their own digest, role rules and fixtures.
- **Recursive release.** Generate the private frame limits and padded root
  profile by measuring the largest admitted child envelopes on the actual
  guest. Freeze the supported bounds and S7 fixtures together. Keep the
  root experimental until a separate review of the recursive soundness
  argument, P8 and a passing recursive certificate authorizes release.

## Documentation

Fold Part A into [Continuations and recursion](../docs/book/src/06-continuations.md)
with the disclosure table, cut relation and session diagram. Update
[Formats and epochs](../docs/book/src/08-formats.md),
[Soundness parameters](../docs/book/src/07-soundness.md) and
[Soundness proofs](../docs/book/src/security/proofs.md) with the actual format,
scope, bounds and reviewed P7. Record the boundary choice in
[Design rationale](../docs/book/src/decisions.md). Keep Part B in
[Recursion and signature aggregation](../docs/book/src/future/recursion.md)
until it ships. Then document its public statement, padding, policy and P8
in the same protocol and security chapters.

## Execution

1. Derive the public shape and pad schedule for each role and the certificate.
   Implement the private cut and endpoint relations. Check them against clear
   replay before integrating the hiding openings.
2. Prototype the boundary encodings, starting with the salted PC/register digest.
   Integrate the certificate worker, ordered seals, whole-directory checks and
   transcript replay under experimental admission. Record costs and complete P7.
3. Generate and review the ZK profiles. Enable release only for covered rows.
   Keep the later root's statement and role separate in the format allocation.
4. Later, build the private last-node guest over ordinary children. Test the
   padded route under both experimental switches. Review P8 separately.

## References

- The book's [continuation relations](../docs/book/src/06-continuations.md),
  [commitment and packing checks](../docs/book/src/02-commitment.md) and
  [transcript](../docs/book/src/01-transcript.md) define the clear protocol.
- The pinned upstream [pad indices and layout](https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/pads.rs#L19-L36)
  illustrate how to assign slots from a public schedule.
- [ZOOK](https://eprint.iacr.org/2026/391) is the basis of the single-opening
  hiding argument that S3 adapts to the affine combiner. P7 requires a separate result for reused boundary data.
- For the project owner's decisions of 2026-12-22, see S1's
  [design choices](zk-overview.md#components), [performance targets](zk-overview.md#performance), [proof obligations](zk-overview.md#proof-obligations) and [milestones](zk-overview.md#execution).
