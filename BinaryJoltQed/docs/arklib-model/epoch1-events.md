# Comparing the epoch-1 protocol with the Rust verifier

This page compares two orders of events for one execution. One order is the epoch-1
Lean protocol that the main theorems are about. The other is the Rust verifier
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`. An event is a prover
message, a verifier challenge or a verifier check.

The scope is one execution of an admitted public program, proved by a single proof.
That proof has no continuation and no separate advice commitment. Continuations would
change the events: a chunk with an output snapshot draws no τ for the RAM output check
(`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream`).
The configuration is one of the four in scope: RV64I, RV64IM,
RV64I_Zicclsm and RV64IM_Zicclsm. Their configuration masks are 0 to 3.

## Terms

- A **shape** is the public parameters of a statement: the registration, the trace,
  RAM and program-table dimensions, the record entries with their capacities, and the
  placement (`Shape` in
  [`Spec/Defs/Instance/Epoch1.lean`](../../BinaryJoltQed/Spec/Defs/Instance/Epoch1.lean)).
  The shape fixes the branch of the verifier and the ledger's replay.
- An **admitted instance** of a shape adds the configured statement, the source
  program and the final PC, with the admission checks on them (`Instance` in
  [`Spec/Defs/Instance/Admission.lean`](../../BinaryJoltQed/Spec/Defs/Instance/Admission.lean)).
- The **protocol spec** `binaryJoltProtocolSpec` is a tree of message and challenge
  types. Only a public prover message can select the next type. A challenge or an
  oracle message has a single continuation. So even at a fixed shape the spec has
  several paths. For example, a crossing reply follows the point challenge, and a
  reply that fails to decode ends its path (`oneSpec` and `afterSpec` in
  [`CrossingRegistration.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Reduction/CrossingRegistration.lean),
  `closingChild` in
  [`LiveReply.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Honest/Epoch1/LiveReply.lean)).
  The spec is not a shape in the sense above.
- A **continuing path** is a path on which every crossing reply decodes. Different
  reply values give different continuing paths with the same sequence of types. The
  Lean stage lists on this page apply to any continuing path unless they say
  otherwise.
- The **paired lists and counts** describe a Rust run that reaches the end of the
  compared stages. A Rust rejection inside a stage ends the Rust run there. A failed
  Lean check need not end the Lean path, which may continue to later challenges. For
  example, configuration 1 has no crossing replies. With a reserved M table, a failed
  BitZ outer residual check stops Rust there before λ. The Lean path still draws λ
  ([BitZ front](#bitz-front-of-a-reserved-m-table)). The page names each rejection it
  discusses where it occurs. It does not study every rejection.
- A **sheet** is a block of 256 committed trace columns per cycle; the committed table
  may hold more sheets than the trace uses.
- The **M table** holds the M records that BitZ proves. It is **absent** without the
  M extension, in configurations 0 and 2. It is **empty** when the header reserves no
  M records. Otherwise it is **reserved**, and the protocol has an integer reservation.
- A **crossing family** collects the loads or the stores that cross a word boundary.
  It exists only with Zicclsm, so only in configurations 2 and 3. A family is
  **occupied** when the header declares a positive record capacity for it
  (`occupiedStraddles` in [`Ledger/Defs.lean`](../../BinaryJoltQed/Piop/Ledger/Defs.lean)).
- A **hosted member** is an extra claim inside another batch, with its own batching
  coefficient and its own window of rounds.
- A **window** is the run of consecutive rounds of a batch in which one member is
  active.
- A **gather** is a claim about a weighted sum of source values over cycles and word
  bits. The verifier derives each weight from the registered claims and its
  gather coefficients (`gatherWeight` in
  [`Coverage.lean`](../../BinaryJoltQed/Piop/Integer/Bridge/Defs/Coverage.lean)).
  The slot batch reduces the six word-bit coordinates of every gather. Each occupied
  crossing family registers two gathers, a trace gather and a RAM gather
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`).
  The slot prefix gives c_mem, the joint memory target of the RAM gathers. The RAM read
  batch receives c_mem
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`).
  The router cycle batch hosts every gather except the RAM gathers. So for each
  occupied crossing family it hosts the trace gather. Its input adds c_mem
  and the increment values to the gather residual. Over a binary field, adding c_mem
  cancels the RAM part
  (`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace`,
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`). At the end of
  the cycle batch the prover sends the values of these weights, mapped to cycles, at
  the batch's final point
  (`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs`).
- The **family member** of the cycle reduction is the hosted claim for the record
  families. In scope the ledger runs it when the M table is reserved or a crossing
  family is occupied (`familyReduction` in
  [`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean)).
  [Cycle reduction](#cycle-reduction) leaves open whether Rust's condition is the same.
- **Growth** means that the family member runs and the committed sheets outnumber the
  trace sheets (`grows` in
  [`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean)).

## Stages covered

The table lists every stage in verifier order. Each stage has been compared. The
status names what a stage's section leaves open and any difference it found. "With
the ledger" means that the Lean order was read from the ledger's replay schedule, not
from the protocol moves.

| Stage | Status |
| --- | --- |
| [Sheet message](#sheet-message) | compared |
| [M front](#m-front) | compared for an empty or absent M table |
| [BitZ front of a reserved M table](#bitz-front-of-a-reserved-m-table) | compared at the level of phases; draw counts compared for the integer argument and the exponent forest only, not for the prime sampler or the auxiliary commitment's samples and opening; with the ledger, except the prime choice and the integer argument; the absorbs inside the exponent forest not traced |
| [Keccak and big-integer steps](#keccak-and-big-integer-steps) | compared: neither side runs them in scope |
| [Spartan outer sum-check](#spartan-outer-sum-check) | order compared from τ onward; the sparse prologue's order with the ledger only, and only where the presence conditions match; its decoder count with the Lean protocol; open: whether the ledger's tag and grind condition matches Rust's, Rust's decoder coefficient count and the auxiliary coefficient count |
| [Registration and router slots](#registration-and-router-slots) | compared; the crossing exchange and the slots with the ledger only; with gathers, Rust's prefix endpoint check has no Lean counterpart, because in Lean the prefix point is read from the slot point, so the equality holds by construction |
| [Router cycles](#router-cycles) | compared with the ledger only; with a gather, Rust's gather endpoint check has no Lean counterpart, because the Lean batch core reads one cycle point for all outputs; open: the size of the pointer certificate draw (the gather count and the mirror counts), whether the two column-read counts are equal, and whether a reserved M table's placement has a pointer |
| [RAM](#ram) | compared; differs: with an occupied crossing family, Rust checks that the memory target is present before it draws the fold f, and Lean checks after; when the check passes and both batches complete, the field and challenge coordinate counts agree; on a failed check Rust draws nothing more, while the Lean read protocol alone keeps its later challenges and rejects; without an occupied crossing store, Lean also sends an empty vector, which Rust does not read |
| [Public bytecode and hosted records](#public-bytecode-and-hosted-records) | compared, except the degree of each crossing member; assumes, as Router cycles does, that a reserved M table's placement has a pointer |
| [Cycle reduction](#cycle-reduction) | compared if three presence conditions coincide: the bridge coefficient's, the increment link's and the family member's; the bridge condition differs between the ledger and Rust; open: the family claim counts, for the M group the mirror and advice counts |
| [Trace opening](#trace-opening) | compared up to the oracle boundary |

[Differences](#differences) lists the differences that the reading found and the
limits of the reading. Rust's trace opening has events that the Lean protocol lacks.
The comparison replaces commitments and openings with ideal oracles, and these events
then fall outside it ([At the oracle boundary](#at-the-oracle-boundary)).

## Where the Lean protocol is defined

The theorems state completeness and knowledge soundness of one oracle reduction.
[`BinaryJoltRbrKnowledgeSound`](../../BinaryJoltQed/Piop/Composition/Configured/Epoch1/Statements.lean)
quantifies over every shape in scope. At each shape it states
`BinaryJoltRbrKnowledgeSoundAt` for the reduction `Epoch1.binaryJoltReduction`.

[`binaryJoltReduction`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Protocol.lean)
pairs the honest prover with the oracle verifier of `binaryJolt`. That verifier is
`PublicVerifier.defaultRun`. Its protocol spec, the tree of message and challenge
types, is `binaryJoltProtocolSpec`.

[`PublicVerifier`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/PublicVerifier.lean)
has two branches, and the shape fixes the branch in advance. Both branches start with
the same sheet message. The branch decides only what follows that message. Within a
branch the spec still has several paths. The Lean stage lists apply to any continuing
path. The Rust lists describe a run that reaches the end of the compared stages
([Terms](#terms)).

- Without an integer reservation, the verifier runs `UnreservedVerifier.remaining`
  ([source](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/UnreservedVerifier.lean)).
  Its reader `RunSlots.run`
  ([source](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/RunSlots.lean))
  runs three parts in order. The front guard and the outer batch come first
  (`OuterBind.run`). The slot exchange follows (`GroupedSlots.run`). The remaining
  batches come last (`ResumeCycles.run`).
- With an integer reservation, the verifier runs `reservedRemaining`. This runs the
  BitZ front and the reserved reader of
  [`CommonSchedule`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/CommonSchedule.lean).

The theorem `integer_none_iff` in
[`DecodedEpoch1.lean`](../../BinaryJoltQed/Spec/Proofs/Instance/DecodedEpoch1.lean)
says when each branch applies. Lean's integer placement is `none` exactly when the
header reserves no M records. Configurations 0 and 2 have no M extension, so they
always take the unreserved branch. Configurations 1 and 3 take the unreserved branch
when the header reserves no M records, and the reserved branch otherwise.

Lean's `placement.integer` stands for the M part of the placement with its pointer. Rust
builds an integer placement for every admitted M configuration, even with all counts
zero ([M front](#m-front)). So `placement.integer` corresponds to a Rust placement with a
pointer, not to every Rust integer placement. In the Lean model, `Shape.ofProof_pointer`
in the same file proves that the decoded pointer is present exactly when
`placement.integer` is.

## Where the Lean ledger charges each challenge

The word "ledger" covers three lists. They differ in which events they keep.

1. The replay schedule lists selected events of one execution in verifier order. Its
   events are absorbs, checks, draws, grinding phases and sum-check rounds. An absorb
   puts a prover message or a fixed tag into the transcript. A draw takes one or more
   challenge coordinates, each one field element. The schedule leaves out a draw with
   no coordinates and a sum-check window with no rounds. The schedule lists no such
   event at all, rather than an empty one. The schedule also leaves out the sheet
   message, values read without an absorb, and the absorbs and checks inside a WHIR
   opening (the module docstring of
   [`Events.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Events.lean)). It does
   list the draws of the auxiliary WHIR opening (`FrontShape.openingEvents` in
   [`Front.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Front.lean)). It
   has no target check in the RAM read batch ([RAM](#ram)). The ledger of a shape
   uses the schedule of one replay at zero auxiliary inputs, as the end of this
   section explains. That replay gets an empty list of auxiliary opening draws, so
   its schedule has none (`ofShape` in
   [`Error.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean)).
   This list is `ReplayShape.schedule` in
   [`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean).
2. The priced nodes are the events that add error. Each sum-check round, each grinding
   phase and each nonempty part of a priced draw gives one node. Absorbs and checks
   give none. Three kinds of draw give none (`Guard.priced` in `Events.lean`): a draw
   that an earlier grinding phase already prices, a draw under the opening guard,
   and a draw of the auxiliary opening. The opening guard covers the sample positions
   of an auxiliary commitment. Without growth it also covers the trace opening's fold
   point and ρ. The Lean protocol draws neither the fold point nor ρ
   ([At the oracle boundary](#at-the-oracle-boundary)). This list is
   `ReplayShape.nodes` in
   [`Prices.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Prices.lean).
3. The compressed ledger drops from the priced nodes the family coefficient rows of
   cycle reduction. Those coefficients share one joint challenge with the native row.
   This list is `compressedNodes` in
   [`Error.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean).

Apart from the node of a sampled prime, each node has a loss d. The bad event is a
zero, at the challenge, of a nonzero polynomial of degree at most d. By the
Schwartz–Zippel lemma, a node of loss d over F_{2^128} has error at most d/2^128. The
ledger charges this bound: 3/2^128 for a sum-check round of degree 3, for example.
Over a prime field F_q each challenge coordinate is one wide draw reduced mod q. Each
residue of that coordinate then has probability at most 1/q + 2^-320. The ledger
charges 1/L + 2^-320 per unit of loss, where L is a lower bound on q (`Price.error` in
[`Ledger/Defs.lean`](../../BinaryJoltQed/Piop/Ledger/Defs.lean)).

The node of a sampled prime has no loss. Its ideal charge is a bound on the number of
candidate primes that divide a nonzero residual. The ledger divides that bound by a
published lower bound on the number of primes in the sampling interval.
`Price.error` adds 2^-128 to this charge, for the chance that the actual sampler
accepts a composite.

`binaryJoltNodeError` in `Error.lean` gives the error of each protocol challenge. It
reads the compressed ledger by position along the protocol, skipping each challenge
with one possible value. Such a challenge has error zero. It is still a move of the
protocol, unlike a draw that the replay schedule leaves out. The total
`binaryJoltError` sums every priced node. Rust sets its grinding bits from a separate
loss rule; no theorem relates that rule to these lists.

The replay schedule concatenates, in order, `frontEvents`, `outerEvents`,
`slotEvents`, `cycleEvents`, `readEvents`, `imageEvents`, `valueEvents`,
`bytecodeEvents`, `reductionEvents`, `openingEvents`, then the opening events of a
reserved BitZ front. `Error.lean` builds the ledger of a shape by replaying an
admitted instance at zero auxiliary inputs. These inputs are the run of the prime
sampler and the sample and opening draws of an auxiliary commitment. The docstring of
`ReplayShape.ofShape` states that they change no ledger node. With these inputs the
auxiliary sample and opening draws have no coordinates. So the ledger of a shape has
no auxiliary sample or opening draw. Below, a section that says "the ledger lists"
means the replay schedule.

Below, t is the base-two logarithm of the trace length. The letter a is the same for
the RAM size in words, and b for the bytecode table size.

Two kinds of ledger rows do not occur in scope. Product rows exist only for the GF
product of Xgf128 and the CL product of Zbc. The image batch exists only for a
committed program. A public program therefore has neither.

## Sheet message

**Lean.** The prover sends every sheet as the first message. The verifier then reads
the sheets through an oracle. `PublicVerifier.run` attaches the sheets with
`SheetExtraction.withSheets` before either branch. This message has no challenge, so
the ledger charges nothing for it.

**Rust.** `read_body` calls `bind_trace` before any front or outer step.
`bind_trace` first builds the transcript with `commit_preamble`. The preamble absorbs
only public data. With an integer placement this includes the placement digests. The
trace commitment is then the first prover message of the body. `bind_trace` reads it
with `S::read_stream_commitment`
(`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace`,
`crates/binary-jolt-verifier/src/bitz/placement.rs::commit_preamble`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`).

**Comparison.** Rust reads the commitment, and Lean receives the sheets as an oracle
message. Both happen before any challenge. Lean records typed messages and challenges
in an oracle transcript (`RunSlots.run_eval`). It has no Fiat–Shamir byte transcript
and no preamble. So this page does not compare Rust's preamble absorbs.
The Lean model replaces the commitment by this ideal oracle, as the
[trust review](../trust.md) describes.

## M front

**Lean.** `OuterBind.frontChecks` in
[`BindOuter.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/BindOuter.lean)
runs before the first outer challenge. Without M it adds no check. With M enabled
and no reservation it adds one check, named `FrontError::Shape`. That check holds
when the selected placement has no integer pointer (`OuterBind.noPointer`). The
ledger agrees: `frontEvents` gives no event without M and one `noPointer` check for
an empty M table. A reserved M table runs the
[BitZ front](#bitz-front-of-a-reserved-m-table) instead.

**Rust.** `read_body` runs `front::verify_prepared_stream` exactly when the
configuration enables M. Without an arithmetic shape that function calls `empty_front`.
`empty_front` returns `FrontError::Shape` unless an integer placement exists and has
no pointer. It reads no message and draws no challenge
(`crates/binary-jolt-verifier/src/bitz/front.rs::empty_front`).

Later, `register_integer` calls `RegisteredCoverage::register` with no endpoints. For a
placement with no reserved ranks, `log_records` is `None`
(`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::log_records`).
Then `register` draws nothing and returns no gathers
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register`).

**Comparison.** Both run the empty-front check before the outer challenge, with no
message and no draw. Both reject a placement with a pointer.

**Remark on the placement test.** Rust's `empty_front` also fails when the family
descriptor has no integer placement. The Lean check has no such test. In scope this
cannot make the two differ: an admitted descriptor with M enabled always has an
integer placement. Rust gives an M configuration the proof kind `Integer`
(`crates/binary-jolt-verifier/src/proof/execution_header.rs::execution_kind`). The
header of that kind carries the M record counts, so admission takes the integer route
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::NativeExecutionHeader::admit_stream`).
Every successful integer route supplies an integer placement, but the routes build it
differently. The ordinary route places the counts with `with_integer_counts`, even
when every count is zero. On success that call sets the integer placement
(`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`).
The joint route does the same for every M configuration without Xbigint
(`crates/binary-jolt-verifier/src/admission/descriptor/joint.rs::RegistrationDescriptor::joint_geometry`).
The image route of a pinned geometry does not always call `with_integer_counts`. When
every reserved M capacity is zero, it builds the placement directly with
`RecordPlacement::from_admitted_rects`. A pinned recipe admits only headers whose M
counts equal their capacities, so these capacities are also the live counts
(`crates/binary-jolt-verifier/src/statement/registration/pinned.rs::PinnedIntegerRecipe::supports_records`). Otherwise `admit_live` takes the placement of
the header admission, or places the counts with `with_integer_counts`. It rejects a
descriptor without an integer placement
(`crates/binary-jolt-verifier/src/statement/registration/image_geometry.rs::PinnedIntegerGeometry::materialize`,
`crates/binary-jolt-verifier/src/statement/registration/image_geometry.rs::PinnedIntegerGeometry::admit_live`).
So the extra Rust test never fires on an admitted input in scope.

## BitZ front of a reserved M table

**Lean.** The reserved reader `SparseReport.run` in
[`SparseReport.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/SparseReport.lean)
starts with the front that `SparseReport.selected` picks. With more than one level
it runs `IntegerStage.bitzFront` for a fixed prime and `IntegerStage.idealBitzFront`
for a sampled prime
([`Stage.lean`](../../BinaryJoltQed/Piop/Integer/Defs/Stage.lean)). With one level,
and so no auxiliary oracle, it runs `IntegerStage.singleFront` or
`IntegerStage.idealSingleFront` in the same way
([`Single.lean`](../../BinaryJoltQed/Piop/Integer/Defs/Single.lean)). Each front
starts with a prime-field prefix from
[`Protocol.lean`](../../BinaryJoltQed/Piop/Integer/Defs/Protocol.lean). For a fixed
prime the prefix is `bitzFrontOn`, which takes the prime from `choosePrimeOn`. For a
sampled prime it is `idealBitzFrontOn`, which takes it from `chooseIdealPrimeOn`.
The ideal form draws the prime as one uniform challenge over the primes of the
interval. Both prefixes then run `modularFrontOn`.

The order below comes from the ledger `FrontShape.events` in
[`Front.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Front.lean). The protocol
moves were read only for the prime choice and the integer argument: the moves of
`modularFrontOn` follow items 2 to 5. For items 1, 6, 7 and 8 this section compares
Rust with the ledger, not with the protocol. The ledger lists, in order:

1. the work-reservation check; for a sampled prime, the projection nonce when its
   difficulty is positive, and the sampler's draws;
2. the joint draw of τ (m coordinates) and η (E - 1 coordinates), at loss
   m + [E > 1];
3. m rounds of degree 2, the 3E terminal claims and their check;
4. the 3E coefficients λ, at loss 1;
5. n rounds of degree 2, the value u and the inner check;
6. with more than one level, the auxiliary commitment: the check of the commitment,
   its root, the sample positions and their answers;
7. the exponent forest: the target check and the partials, and the column point of C
   coordinates; with more than one level, the ℓ - 1 asserted roots and the slot point
   of s coordinates; then for each layer j its C + s + 2j rounds of degree 4, the
   children, the layer check and a two-coordinate child point;
8. the leaves, the leaf check and the combination check, the 3(ℓ - 1) + 2
   combination coefficients, the splits and the split check.

Here m is the logarithm of the slot count, n that of the bit count, and E the
number of equation slots. The exponent forest has ℓ levels, and C is its largest
column logarithm. The slot logarithm s is the bit width of 2ℓ - 2, so it is
zero for one level. With one level the schedule omits the slot point, because it
omits a draw of no coordinates. It lists the asserted roots only when there are
nonterminal levels, so with one level it lists none
(`FrontShape.exponentEvents` in `Front.lean`,
[`Exponent/Defs/Schedule.lean`](../../BinaryJoltQed/Piop/Integer/Exponent/Defs/Schedule.lean)).

The decoded coefficients lie in F_q. In the integer argument each challenge
coordinate is one 320-bit word, a `WideDraw`, which the verifier reduces mod q
([`Carriers.lean`](../../BinaryJoltQed/Piop/Integer/Defs/Carriers.lean)). The joint
challenge of τ and η is one vector of m + E - 1 words, drawn when it has coordinates.
The challenge λ is one vector of 3E words. Each round challenge is one word
(`drawJointOn` and the front in
[`Protocol.lean`](../../BinaryJoltQed/Piop/Integer/Defs/Protocol.lean)). Rust draws
the joint challenge and λ as one vector each
(`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run`). Each coordinate is a
reduced word and is therefore not exactly uniform over F_q. Each residue of one
coordinate has probability at most 1/q + 2^-320. The ledger prices each unit of loss
at 1/L + 2^-320, where L is a lower bound on q. The prime choice and the exponent
forest use no wide draws. For a sampled prime the prime choice draws one
`AllowedPrime`. The exponent forest draws its points and coefficients over F_{2^128}
([`Exponent/Defs/ProtocolSpec.lean`](../../BinaryJoltQed/Piop/Integer/Exponent/Defs/ProtocolSpec.lean)).

**Rust.** `verify_arithmetic_stream` runs the same phases in the same order. It first
runs the prime phase, then the integer argument, then the auxiliary commitment. It
then reads the partials and runs the exponent forest
(`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`).

- The prime phase builds the work meter and binds the prime. It reads and checks a
  projection nonce only for a sampled prime with positive projection difficulty. A
  fixed prime or a zero difficulty has no nonce
  (`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::projection_bits`,
  `crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_stream`).
- The integer argument draws `log_slots + E - 1` coordinates after a grind at
  `outer_draw_loss`. It runs `log_slots` rounds, or none when `log_slots` is zero.
  It reads 3E claims and checks the residual. It then grinds at loss 1, with bits
  that `draw_bits` derives from q. These bits are positive, because q is below 2^128
  (`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::draw_bits`,
  `crates/binary-jolt-verifier/src/bitz/plan/prime.rs::exact_q_grind`). It draws 3E
  coefficients, runs `log_bits` rounds, reads the value and makes the inner check
  (`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run`). Both sum-checks have
  degree 2 (`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::OUTER_DEGREE`,
  `crates/binary-jolt-verifier/src/bitz/piop/verify.rs::INNER_DEGREE`).
- The exponent forest opens the root, verifies the layers and binds the leaves. It
  then draws the combination, reads the splits and binds them
  (`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`). To open the
  root it checks the target, absorbs the partials and draws the column point of C
  coordinates. It then reads and absorbs the ℓ - 1 asserted roots and draws the slot
  point of s coordinates. It draws nothing for a point of no coordinates and absorbs
  no empty root list
  (`crates/binary-jolt-verifier/src/bitz/exponent/mod.rs::open_root`,
  `crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::new`).
  The combination has 3(ℓ - 1) + 2 coefficients: three for each nonterminal level and
  two for the terminal level
  (`crates/binary-jolt-verifier/src/bitz/exponent/claims.rs::planned_claim_tables`,
  `crates/binary-jolt-verifier/src/bitz/leaves.rs::draw_combination`). Each layer round
  has degree equal to the arity, which is 4
  (`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Layer::quotient_degree`,
  `crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::ARITY_LOG`).

**Comparison.** The phases and their order agree. This page compares the draw counts
of two phases, the integer argument and the exponent forest, and they agree. The
round degrees agree. Three kinds of Rust draws fall outside this comparison. They are
the raw draws of the prime sampler, the sample positions of the auxiliary commitment
and the draws of its opening.

This comparison describes a Rust run that passes the outer residual check. If that
check fails, Rust returns `PiopError::OuterCheck` before the inner grind and the λ
draw (`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::OuterChallenges::check_residual`,
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run`). The Lean front checks the
same equality and then still draws λ. Its spec does not depend on the check
(`modularFrontOn` in [`Protocol.lean`](../../BinaryJoltQed/Piop/Integer/Defs/Protocol.lean),
`queryProtocolSpec` in
[`ProtocolSpec.lean`](../../BinaryJoltQed/Piop/Integer/Defs/ProtocolSpec.lean)).

For a sampled prime both verifiers run Rust's sampler. Rust squeezes raw values and
tests candidates until one passes. It aborts if it exhausts its candidate budget, its
raw-draw budget or its work meter first
(`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::MAX_PRIME_CANDIDATES`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BUDGETED_PRIME_RAW_DRAWS`).
The Lean protocol draws all the raw values the sampler may read as one uniform
challenge and runs a Lean model of the sampler on them (`drawPrime` in
[`PrimeSampler.lean`](../../BinaryJoltQed/Piop/Integer/Defs/PrimeSampler.lean)), with
the work meter that Rust starts at the lane cursor of the prime phase. The
[trust review](../trust.md) lists the uniform raw draws as a model choice, so this page
does not count the single challenge as a difference. An abort makes the honest prover
fail, which is the completeness error `binaryJoltAbortError`.

The ledger of a shape replays the front at zero auxiliary inputs: no extra sampler
draws, no auxiliary sample positions and no auxiliary opening draws. One sampler node
prices the whole prime choice. So the ledger does not follow Rust's sampler draws,
its auxiliary samples or its auxiliary opening draws one by one.

This page compares the front at the level of phases, and the draw counts of the
integer argument and the exponent forest. It does not trace each absorb inside the
exponent forest.

## Keccak and big-integer steps

**Lean.** The ledger draws nothing for Keccak or Xbigint. The scope predicate
`Configuration.InScope` in
[`Domain.lean`](../../BinaryJoltQed/Spec/Defs/Domain.lean) excludes Zbc, Xgf128,
Xkeccak and Xbigint.

**Rust.** `read_body` runs the big-integer registration only when the family
descriptor has big-integer records. It runs the Keccak native stream and its RAM
registration only when the descriptor has Keccak ports
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`).
`build_keccak` adds a Keccak port only for a Keccak family with a declared capacity
(`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs::build_keccak`).

Rust rejects a Keccak record while it decodes the header, when the configuration
lacks Xkeccak. The stream header reader reads the records through
`RegisteredHeaderLayout::read`. That reader accepts a record type only if the
configuration lists its family. Any other type fails with `ProofDecodeError::ProofShape`
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::read_header`,
`crates/binary-jolt-verifier/src/proof/execution_header.rs::RegisteredHeaderLayout::read`,
`crates/binary-jolt-verifier/src/format.rs::RecordBlock::read_checked`). A
configuration lists a family only when it contains the family's add-on
(`crates/binary-jolt-arith/src/configuration.rs::Configuration::families`). The
family catalogue gives the Keccak family the add-on Xkeccak
(`crates/binary-jolt-arith/src/family/catalogue.rs::FAMILIES`).

A later metadata check would also reject such a record. A public program's metadata
lists exactly the families of its configuration's add-ons
(`crates/binary-jolt-verifier/src/program.rs::describe`,
`crates/binary-jolt-verifier/src/key.rs::FamilyEntry::check`). Header admission
requires a family entry for every declared record, and fails with
`DomainError::Declarations` otherwise
(`crates/binary-jolt-verifier/src/key.rs::FamilyEntry::admit_records`,
`crates/binary-jolt-verifier/src/proof/execution_header.rs::admit_fields`). In scope a
Keccak record never reaches this check.

**Comparison.** Neither side runs these steps in scope.

**Outside scope.** Keccak lies outside configurations 0 to 3. For the Rust phases
below, the Keccak protocol's errors charge the degree that Rust's `challenge_policy`
gives the phase.

- `layerError` in [`Layer.lean`](../../BinaryJoltQed/Piop/Keccak/Defs/Layer.lean)
  charges 3/|F| per layer round and 2/|F| for β. The layer rounds bind the pack and
  segment variables, then the position variables (`layerRounds` in
  [`Params.lean`](../../BinaryJoltQed/Piop/Keccak/Defs/Params.lean)). Rust gives
  `PackSegment` and `Position` degree 3, and `Beta` degree 2.
- `tailError` in [`Opening.lean`](../../BinaryJoltQed/Piop/Keccak/Defs/Opening.lean)
  charges 2/|F| per middle round, per low round and per input slot round, and 6/|F|
  for ρ. Rust gives `MiddleRound`, `InputPack` and `InputSlot` degree 2, and
  `SliceVector` degree 6
  (`crates/binary-jolt-keccak/src/schedule.rs::challenge_policy`).

The comparison covers only those phases. `challenge_policy` also gives `InitialVector`
degree 16, and `Product` degree 46 over a smaller challenge set
(`crates/binary-jolt-keccak/src/schedule.rs::challenge_policy`). On the Lean side,
`layerError` charges the product point (productBits − 1)/|S|, with S the set
`productPoints`. `reductionError` in
[`Chain.lean`](../../BinaryJoltQed/Piop/Keccak/Defs/Chain.lean) adds (segLog + 5)/|F|
for the head point and 5/|F| for the lane point of the output opening. This page
compares none of these three Lean terms with a Rust phase. In particular it compares
neither the product point with `Product` nor any term with `InitialVector`.

## Spartan outer sum-check

**Lean.** Without a reservation, `IndexedOuter.run` in
[`IndexedOuter.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/IndexedOuter.lean)
defines the batch. It draws the equality point τ of 6 + t coordinates in F_{2^128}.
It then runs the routed zero-check host with no hosted member. With a reservation,
`joint` in
[`CoverageJoin.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/CoverageJoin.lean)
makes the same draw. It then runs the host with the sparse members of the prologue.
The list below comes from the ledger `outerEvents`. Only the draw of τ and the host
were read from the protocol. The order of the sparse prologue was compared with the
ledger only. Its decoder coefficient count was also read from the Lean protocol
(`decoderDraws`, below).
The ledger lists, in order:

1. the sparse prologue of a reserved M table, if any;
2. the draw of τ, which the ledger prices as its own phase, named F2;
3. one native batching coefficient and one per hosted member;
4. the rounds of the batch, then the terminal check and the absorbed outputs.

The native member has 6 + t rounds of degree 3. Each hosted member's window ends at
the last round. The batch has as many rounds as its longest window. Each round has
the largest degree among the members active in it (`hostedDegrees` in
[`Ledger/Defs.lean`](../../BinaryJoltQed/Piop/Ledger/Defs.lean)). A sparse member's
record rounds have degree 5 for a comparison and 4 for a decoder (`sparseDegrees`).
So a reserved M table can lengthen the batch and raise a round's degree above 3.

The sparse prologue lists, when its groups have coordinates, a grinding phase, the
absorbed tag and the grind check. The phase has a nonce only when its bit width
`nonceBits` is positive. Then come the decoder-input check and the sparse
coefficients. With an auxiliary commitment, the auxiliary-term check and the
auxiliary coefficients follow.

**Rust.** `outer_stream` runs the outer batch
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`). With a reserved M
table, it reads the prologue nonce when `prologue_bits` is positive and runs
`SparsePrologue::verify`
(`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify`). With an
auxiliary commitment it then draws the auxiliary coefficients
(`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new`). Next it
draws the F2 point of 6 + t coordinates
(`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer`).

The hosted batch draws one batching coefficient for the native claim and one per
hosted member (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`). The
members are the sparse members, then the auxiliary member; product members need
Xgf128 or Zbc. The native zero-check has 6 + log T rounds of degree 3
(`crates/binary-jolt-verifier/src/stages/spartan/lane/spartan_outer.rs::SpartanOuter`).
Rust aligns each member's window at the last round and gives each round the largest
degree among its members
(`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::merge_widths`).
After the rounds Rust reads Az, Bz and Cz, each sparse member's values and the
auxiliary partials. It then checks the terminal claim and appends the outputs.

**Comparison.** From the draw of τ onward the order of events agrees. The draw of τ,
the batching coefficients and the round degrees agree. Before τ, the events of the
sparse prologue agree in order whenever both sides include them. Two presence
conditions are open: when the tag and the grind check occur, and when Rust draws the
decoder coefficients.

Three conditions govern the prologue tag and grind. The ledger lists the grinding phase, the
tag and the check when the prologue groups have coordinates (`sparseEvents` in
[`Front.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Front.lean)). Rust absorbs
the tag and runs the grind check when `prologue_loss` is nonzero. Rust reads a nonce
only when `prologue_bits` is positive, and a loss of one gives zero bits
(`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify`). Rust's loss
is zero exactly when no block has a comparison or a sign extension, the decoder count
is zero and no auxiliary commitment exists
(`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::new`). This page has
not checked that the ledger's condition matches Rust's nonzero loss.

The sparse coefficients of a comparison and of a sign extension agree in count:
ℓ + 8 and ℓ + 6 for a block of ℓ record bits (`sparseGroups` in `Front.lean`).
A decoder block is a block of the signed remainder shape `.rem`, which covers REM and
REMW (`SparseShape.hasDecoder` in
[`Sparse.lean`](../../BinaryJoltQed/Piop/Integer/Records/Defs/Sparse.lean)). It needs
a reserved M table, so configurations 0 and 2 have none. In configurations 1 and 3 the
decoder coefficients compare as follows.

- The ledger draws two coefficients per decoder block (`sparseGroups`). The Lean
  protocol draws one per decoder piece (`decoderDraws` in `Sparse.lean`). Lean proves
  that an admitted plan has exactly two pieces per decoder block (`decoder_inventory`
  in [`Security.lean`](../../BinaryJoltQed/Piop/Integer/Records/Proofs/Security.lean)).
  So in Lean the decoder count is never zero when a decoder block exists.
- Rust checks the decoder count while it prepares the plan, before the prologue
  (`crates/binary-jolt-verifier/src/bitz/prepared.rs::ArithmeticShape::from_schedule`).
  `SparseGeometry::new` budgets two coordinates per decoder block when the count is
  nonzero, and none when it is zero. It then requires a nonzero count to equal twice
  the number of decoder blocks. A count of zero passes this check
  (`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::new`).
- Later the prologue draws one coefficient per quotient or gap piece of the block's
  opcode (`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw`).
- Rust's decoder count is the number of quotient and gap pieces in the leaf schedule
  (`crates/binary-jolt-verifier/src/bitz/leaves.rs::LeafSchedule::new`). The compiler
  finds those pieces in one of two ways. For a per-class layout it reads each remainder
  block's rank-zero rectangles through the class's views
  (`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes`,
  `crates/binary-jolt-verifier/src/bitz/leaves/source.rs::LeafSource::reads`). For a
  shared layout it walks the sources of each block directly
  (`crates/binary-jolt-verifier/src/bitz/leaves/compile/shared.rs::sizes`). Lean's
  `MLayout.originalClasses` in
  [`Inventory.lean`](../../BinaryJoltQed/Piop/Integer/Records/Defs/Inventory.lean)
  models both branches, but this page did not show that Rust's compiler gives both
  pieces for every admitted remainder block.

So whether Rust's decoder count can be zero beside a decoder block is open on the Rust
side only. This page has not compared the count of auxiliary coefficients.

The interactive Lean draw has no grind, because grinding lies outside the Lean model.

## Registration and router slots

**Lean.** With a reservation, the M registration is `coverageProtocolSpec` in
[`Coverage.lean`](../../BinaryJoltQed/Piop/Integer/Bridge/Defs/Coverage.lean), which
`bindCoverage` in
[`ReboundCoverage.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/ReboundCoverage.lean)
runs. Its verifier draws the membership point of `logRecords` coordinates, then one coefficient
per registered claim. `GroupedSlots.run` in
[`Exchange.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/Exchange.lean)
defines the crossing exchange and the slot batch. This page read the protocol moves
of the M registration only. For the crossing exchange and the slots it compares Rust
with the ledger `slotEvents`, not with `GroupedSlots.run`. The ledger lists, in
order:

1. for a reserved M table, the membership point and the gather coefficients;
2. for each occupied crossing family, load first: the value point, the value identity
   check, the absorbed term vector and the gather draw;
3. without an occupied crossing family, the slot lane pair, the slot coefficient and,
   with a reserved M table, one gather multiplier;
4. 17 rounds of degree 2, the terminal check and the absorbed outputs.

With an occupied crossing family, item 3 has no draws of its own. The last crossing
gather then draws in two parts. The first part holds its three gather coefficients and
the slot lane pair. The second part holds the slot coefficient and one gather
multiplier, with or without a reserved M table (`gatherParts` and `slotInputEvents` in
[`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean)). With any
gather, the first six slot rounds carry the gather prefix. After them come the absorbed
native exit and, with an occupied crossing family, the memory value. The last eleven
rounds follow.

This ledger list applies to any continuing path. In the Lean protocol a value vector
that fails the value identity ends its path. Then `decode` returns `none`, and the spec
continues with `done` (`oneSpec` and `afterSpec` in
[`CrossingRegistration.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Reduction/CrossingRegistration.lean),
`closingChild` in
[`LiveReply.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Honest/Epoch1/LiveReply.lean),
`readValues` in [`ValueCheck.lean`](../../BinaryJoltQed/Piop/Straddle/ValueCheck.lean)).
Rust rejects at the same identity, before it absorbs the values
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`).

**Rust.** `read_body` follows the same order of registration: `register_integer` after
the outer batch, then one `ValuePoint::draw`, one value vector and one registration
per occupied crossing family, then `slots::verify_stream`
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`). Rust
keeps one port geometry per occupied family
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::PortFamilies::with_links_cached`).

- For a reserved M table, `RegisteredCoverage::register` draws the membership point of
  `log_records` coordinates. One reserved rank gives zero coordinates. It then draws
  one gather coefficient per claim, even for one rank: one per native endpoint and two
  for membership
  (`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::draw_membership`,
  `crates/binary-jolt-verifier/src/bitz/bridge/verify.rs::combine_gathers`).
- For each occupied crossing family, `ValuePoint::draw` draws the value point, and Rust reads
  three values for loads or four for stores. `ValuePoint::register` checks that the
  values sum to zero, absorbs them and draws three gather coefficients
  (`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`).
- The slot batch draws the lane pair, then the slot coefficient and, with any gather,
  one multiplier. Rust reuses that one multiplier for every gather
  (`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`).
- The slot sum-check has `SHORT_VARIABLES` rounds of degree 2. Its value is 17 in every
  configuration (`crates/binary-jolt-verifier/src/public/routes.rs::SHORT_VARIABLES`,
  `crates/binary-jolt-verifier/src/claims/router_short_lane.rs::RouterShortLaneSymbolic`).
  With gathers, the first six rounds carry the gather prefix of degree 2
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::GATHER_DEGREES`). After
  those six rounds Rust reads and absorbs the exit value. It then reads and absorbs a
  memory value when the provider count is positive or a crossing family is occupied.
  After the memory value it reads one increment per provider
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`,
  `crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in`). The remaining
  rounds follow.
- The provider count is the number of Keccak ports plus the ported big-integer classes
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`). Both
  are zero in scope. A Keccak port needs a Keccak family, and a big-integer placement
  needs Xbigint
  (`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::check_bigint_header`).
  So in scope Rust absorbs the memory value exactly when a crossing family is occupied,
  and reads no increments.
- After the rounds Rust reads five values, checks the reduced claim and appends the
  outputs. With gathers, it saved the first six coordinates of the reduced point as
  the prefix point r_bit. After the outputs it checks that the first six coordinates
  of the output point equal r_bit. Otherwise it rejects with "the prefix endpoint is
  not the native word-bit point"
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::finish`), which
  `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` calls
  after the engine.

**Comparison.** The order, the draw counts and the round degrees agree with the ledger.
One Rust check has no ledger event: the prefix endpoint check. The ledger ends
`slotEvents` with the exit, and nothing follows the output absorb. Lean reads the
prefix point directly from the slot point (`VirtualOutput.prefixPoint` and
`VirtualOutput.pending` in
[`Virtual.lean`](../../BinaryJoltQed/Piop/Router/Slots/Defs/Virtual.lean)). So in Lean
the equality holds by construction and needs no check. [Differences](#differences)
lists this check with the other unpaired checks. With an occupied crossing family, the
ledger groups the slot lanes and mix with the closing gather. This changes only how the
ledger prices them, not their order or count. Rust draws the multiplier whenever a
gather exists, as the ledger does. Both absorb the memory value exactly when a crossing
family is occupied. The ledger tests `crossings`, the list of occupied crossing
families. Rust's test reduces to the same condition in scope, because the provider
count is zero.

## Router cycles

**Lean.** Without a reservation, `ResumeCycles.run` in
[`ResumeCycles.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/ResumeCycles.lean)
continues after the slot exchange. With a reservation, `bindCoverage` in
[`ReboundCoverage.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/ReboundCoverage.lean)
continues with `CoveredCycles.afterCoverage`. This page did not read the moves of
either protocol. It compares Rust with the ledger `cycleEvents`, which lists, in
order:

1. the link draw: for each occupied crossing family, two coefficients and then its
   record point; without an occupied crossing family the ledger lists no link draw;
2. with an occupied crossing family, the absorbed crossing inputs;
3. five native batching coefficients and one per hosted member;
4. t rounds of degree 5, then the exit: the terminal check and the absorbed outputs;
5. the crossing weights and the coverage check;
6. for a reserved M table, the absorbed M contribution and one draw for the pointer
   certificate. When the plan's read count is positive, that draw also holds the
   column-read coefficients, after the certificate's own coordinates.

A record point of zero width adds no coordinates. The ledger leaves out a draw of no
coordinates (`fieldDraw` in
[`Events.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Events.lean)). Each
sum-check batch from the Spartan outer batch through the cycle reduction ends with an
exit: a terminal event and then the absorb of the outputs (`exit` in the same file,
`ReplayShape.exit` in `Schedule.lean`). Some stages list further events after the
exit, as items 5 and 6 above show. The rule does not cover the BitZ front or the
column opening. Their rounds absorb the last values before checking them
(`arithmeticEvents` and `exponentEvents` in
[`Front.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Front.lean),
`openingEvents` in `Schedule.lean`). The terminal event depends on the batch's closure
(`closure` in [`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean)).
Under growth the cycle reduction defers it: the verifier records the residual for the
column opening instead of checking the terminal equality. Every other batch with an
exit checks its terminal equality. Rust's terminal step likewise either checks the equality or
records a deferred residual, and absorbs the outputs next in both cases
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/mod.rs::append_output_values`).

**Rust.** `RouterSession::read_cycles` first runs `cycle_batch`
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`).

- It draws the link challenges with `draw_links`
  (`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::draw_links`). For
  each occupied crossing family it draws two coefficients, then the record point.
  Without an occupied crossing family it draws nothing, even with a reserved M table
  (`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleDraws::draw_groups`).
  It then reads the cycle inputs, which carry the crossing inputs.
- The hosted batch draws one coefficient per native claim and one per hosted member
  (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`). The five native
  relations are variant, shift, memory, compare and branch, of degrees 3, 5, 4, 5
  and 4. So each of the t rounds has degree 5
  (`crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleShiftSymbolic`,
  `crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleCompareSymbolic`).
  The hosted members have degree 2
  (`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::CYCLE_DEGREE`).
- After the rounds it reads the native outputs and any port-link values. The native
  outputs carry one crossing count per occupied crossing family. With a reserved M
  table it then reads the M gather weights and the column reads. With an occupied
  crossing family it then reads the crossing gather fields, then the shared crossing
  cells, then one weight per occupied family. Product and big-integer fields would
  come before the crossing gather fields. Neither occurs in scope
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`,
  `crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::read_straddle`).
- It checks the outputs against the terminal claim and then absorbs them. With a
  gather, it then checks that the gather's endpoint equals the cycle point r₃, the
  branch point that the later batches read. On a mismatch it rejects
  (`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::Output::r_3`,
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`).

`read_cycles` then draws one weight β per occupied crossing family
(`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::Straddles::bind`). Product
steps follow; they need Xgf128 or Zbc. With a reserved M table, Rust reads the M
contribution, checks the coverage equation and absorbs the contribution
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::read_coverage`).
It then draws the pointer certificate through `RegisteredCoverage::prepare`
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`).
Last, `ReadPlan::column_claim` draws one coefficient per planned read, and nothing
without reads. Direct column reads and increment reads both count
(`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`).
Without a reserved M table, Rust checks the coverage equation with a zero M
contribution
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`).

**Comparison.** Apart from the size of the pointer certificate draw and the number of
column reads, the order, the draw counts and the round degree agree with the ledger.
The ledger prices the certificate and the column reads as one draw; Rust draws the
column reads after `prepare` returns.

One Rust check has no ledger event: the gather endpoint check. The ledger goes from
the exit straight to the crossing weights (`cycleEvents` in `Schedule.lean`). The Lean
batch core reads one cycle point r₃ from its lead member and sends every opening at it
(`configuredCore` in
[`Configured.lean`](../../BinaryJoltQed/Piop/Router/Cycles/Defs/Configured.lean)).
`MemberBatch.append` passes that point to the native and the hosted outputs alike
([`Native.lean`](../../BinaryJoltQed/Piop/Router/Cycles/Defs/Native.lean)). So in Lean
the gather's point is r₃ by construction. [Differences](#differences) lists this check
with the other unpaired checks.

Both sides draw one column-read coefficient per planned read. The ledger counts the
reads of the prepared sources (`planned` in
[`IntegerSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/IntegerSchedule.lean),
copied by `bridgeOf` in
[`AdmittedShape.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/AdmittedShape.lean)).
Rust counts the reads of its read plan
(`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`).
This page did not check that the two read counts are equal, or that either is
nonzero ([Cycle reduction](#cycle-reduction)).

Inside the certificate, the order of parts agrees. `prepare` draws one coefficient per
gather, one β, the record point of `log_records` coordinates and the mirror
coefficients
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`).
The ledger lists `sourceCount` coefficients, one coefficient, the record point of
`logRecords` coordinates and the mirror draws (`BridgePlan.pointerGroups` in
[`Ledger/Defs.lean`](../../BinaryJoltQed/Piop/Ledger/Defs.lean)). This page did not
check that the gather count equals `sourceCount`, or that the two mirror counts agree.

`prepare` draws nothing when the integer placement has no pointer. The ledger draws the
certificate for every reserved M table. The comparison therefore assumes that the
placement of a reserved M table has a pointer. In the Lean model, `Shape.ofProof_pointer`
and `integer_none_iff` give that the decoded pointer is present exactly when the M
table is reserved
([Where the Lean protocol is defined](#where-the-lean-protocol-is-defined)). That
result does not cover Rust's placement. [Cycle reduction](#cycle-reduction) leaves
the same pointer test open on the Rust side.

## RAM

**Lean.** `UniformSchedule.lean` gives the unreserved branch from here to the end, and
[`IntegerSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/IntegerSchedule.lean)
gives the reserved branch. On the unreserved branch, `memoryMoves` in
[`UniformSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/UniformSchedule.lean)
runs the memory-read batch, then the value batch. On the reserved branch, `suffix` in
`IntegerSchedule.lean` first runs the record preparation. It then runs the same two
batches. The read batch is
`configuredProtocolSpec` in
[`Read/Defs/ProtocolSpec.lean`](../../BinaryJoltQed/Piop/Memory/Read/Defs/ProtocolSpec.lean),
for the port plan `Epoch1.readPlan`
([source](../../BinaryJoltQed/Piop/Composition/Defs/Memory/Epoch1.lean)). That plan has
one family per occupied crossing family. Each family reads virtually, only the store
writes, and no family compares. The read batch therefore runs, in order:

1. the output point τ of a coordinates with the three register coefficients γ, as one
   challenge;
2. the protection draw: without an occupied crossing family the coefficient γ_p alone;
   otherwise the writer address q of a coordinates if the store is occupied, then γ_p
   and one fold f for the virtual read;
3. the check that the memory target is sent exactly when a family reads virtually;
4. three batching coefficients β;
5. a + t rounds of degree 3;
6. the seven native values, one read opening per occupied crossing family and, if the
   store is occupied, one write opening for the store.

Items 2 and 3 come from `readProtocol`, which runs `checkedPortProtocol` at a nonempty
plan, in
[`Read/Defs/Epoch1/Protocol.lean`](../../BinaryJoltQed/Piop/Memory/Read/Defs/Epoch1/Protocol.lean).
The ledger `readEvents` charges the same draws. It groups τ and γ in one phase, and
the protection draw in a second phase when a crossing family is occupied.

The value batch is `valueEvaluationProtocolSpec` in
[`Value/Defs/ProtocolSpec.lean`](../../BinaryJoltQed/Piop/Memory/Value/Defs/ProtocolSpec.lean).
It runs two value coefficients, two batching coefficients, t rounds of degree 4, then
four native values and the vector of store write openings. That vector is empty
without an occupied crossing store. The ledger `valueEvents`
charges the same draws.

**Rust.** `verify` runs the read batch, the image batch of a committed program, the
advice reduction, the snapshot requests, then the value batch
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`). In scope only the
two batches run. A public program has no image batch, and no advice commitment exists.
Without a continuation, `requests_with` returns before any draw
(`crates/binary-jolt-verifier/src/continuation.rs::requests_with`).

- The read batch first checks that the three register claims and the RAM claim share
  one point. It checks that the point's first six coordinates equal the router bit
  point. It then draws τ over `log_K_ram` coordinates
  (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream`).
- `finish_read` draws the three register coefficients in the `RegisterRead` phase,
  then the protection draw
  (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::finish_read`).
- Without a port plan, the protection draw is one plain challenge, followed by the
  target check. With one, the `RamProtect` phase draws q if a family writes, then γ_p.
  Inside the phase Rust then checks that the target is sent exactly when a family
  reads virtually. Only then does it draw the fold f, when the target is sent
  (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`,
  `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`).
- The hosted batch draws one coefficient per native member: registers, RAM reads and
  the output check
  (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`). Each member has
  degree 3 without pair reads
  (`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic`,
  `crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic`).
- After the rounds Rust reads the seven native values, one `RA_P` per family that
  reads virtually and one `WA_P` per writer. It checks the outputs and absorbs them
  (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream`,
  `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::fields`).

The value batch draws the RAM value and final coefficients. The register member draws
nothing without a continuation's final register state
(`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::MemoryValueBatchSumchecks::draw_ordered_challenges`,
`crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RegistersValEvaluation::draw_challenges`).
The hosted batch then draws two coefficients and runs t rounds of degree 4
(`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RamValEvaluationSymbolic`).
Rust reads `RdWa`, `Store`, `Inc`, `RamRa` and one `WA_P` per writer, checks the
outputs and absorbs them
(`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream`).

Rust's register member adds the reflected register writes only when the placement
has a GfMultiply table
(`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::MemoryValueBatchSumchecks::from_points`
calls `with_pair_writes`,
`crates/binary-jolt-verifier/src/proof/router_cycle.rs::LinkPresence::of_families`).
The family catalogue gives that family the add-on Xgf128, which no configuration in
scope has (`crates/binary-jolt-arith/src/family/catalogue.rs::FAMILIES`,
`crates/binary-jolt-arith/src/configuration.rs::Configuration::families`). So in scope
the value batch has no reflected register writes.

**Comparison.** When the target check passes and both batches complete, the draws,
their order, the draw counts and the round degrees agree. The place of the target
check differs. With an occupied crossing family, the check sits between two verifier
draws in Rust, γ_p and f. In Lean it sits after both. Lean sends one challenge
message, `ProtectionDraw`, with three components in order. The first is q, which has
no coordinates unless the store is occupied. The second is γ_p. The third holds the
folds: one f when a family reads virtually, and none otherwise
(`ProtectionDraw` in [`Ports.lean`](../../BinaryJoltQed/Piop/Memory/Read/Defs/Ports.lean),
`checkedPortProtocol` in
[`Read/Defs/Epoch1/Protocol.lean`](../../BinaryJoltQed/Piop/Memory/Read/Defs/Epoch1/Protocol.lean),
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`).
The check absorbs nothing in either verifier. Lean records typed challenges, not
Fiat–Shamir transcript bytes, so the page compares the draws only.

The failing path differs. With an occupied crossing family, Rust rejects inside the
`RamProtect` phase, before any fold draw, and draws nothing more. Without one, Rust
checks right after γ_p, rejects and draws nothing more
(`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`).
The Lean read protocol taken alone does not stop at a failed check. Its spec does not
depend on the check, so the failing path still has β and the later challenges. The
verdict on that path is rejection. In the composition the target comes from the slot
fields of the admitted shape. There Lean proves that the check passes
(`slotTarget_present` in
[`Memory/Epoch1.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Memory/Epoch1.lean)).
So the composed protocol never takes the failing path.
The ledger `readEvents` lists no target check.

A passing target check does not mean that both batches complete. After the read
rounds Rust checks the terminal claim. On a mismatch it rejects before the value
batch
(`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`). Lean's read batch
checks the same terminal equality (`TerminalMismatch` in `checkedPortProtocol` and
`readProtocol`,
[`Read/Defs/Epoch1/Protocol.lean`](../../BinaryJoltQed/Piop/Memory/Read/Defs/Epoch1/Protocol.lean)).
The Lean path still runs the value batch after a failed check (`memory` in
[`Memory/Epoch1.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Memory/Epoch1.lean)).

Here a count means transmitted field values and challenge coordinates. An empty
vector counts as nothing. In that sense the counts agree when the target check passes
and both batches complete. The message counts can differ. Lean always ends the
value batch with the vector of store write openings. Without an occupied crossing
store that vector is empty, and Rust then reads and absorbs no field for it
([`Value/Defs/ProtocolSpec.lean`](../../BinaryJoltQed/Piop/Memory/Value/Defs/ProtocolSpec.lean),
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream`).

Rust draws τ and γ at two sites. `from_upstream` draws τ in the `Output` phase as one
vector request of `log_K_ram` coordinates. `finish_read` then draws γ in the
`RegisterRead` phase as three scalar requests in scope
(`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::finish_read`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::linear_scalars`).
In scope these are two call sites of one priced phase. Rust's grinding table appends
`RegisterRead` as the tail of the `Output` phase, and the tail has no grinding bits.
So `RegisterRead` reads no nonce
(`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::insert_read_phases`,
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::planned_phases`).
Between the two sites Rust reads no prover value and absorbs nothing. Lean draws τ and
γ as one challenge, and the ledger prices them as one phase. The split changes no draw
coordinate and no absorb.

## Public bytecode and hosted records

**Lean.** `bytecodeMoves` in
[`UniformSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/UniformSchedule.lean)
draws 17 native coefficients plus `addedDraws` as one challenge. On the reserved
branch, `bytecodeMoves` in `IntegerSchedule.lean` draws the same count. Its port
protocol hosts the M record member before the crossing members. `addedDraws` in
[`Configured.lean`](../../BinaryJoltQed/Piop/Memory/Bytecode/Defs/Configured.lean)
adds one `Advice` coefficient when M is enabled, even without M records. It adds one
crossing coefficient when a crossing family is occupied. The port protocol follows:
`portProtocolSpec` in
[`Ports/Defs/Epoch1/Protocol.lean`](../../BinaryJoltQed/Piop/Reduce/Ports/Defs/Epoch1/Protocol.lean)
runs the port parameter draw, then the hosted batch of the native, record and port
members.

The ledger `bytecodeEvents` lists, in order:

1. for a public program, the check that the final row is the claimed halt;
2. the native challenges, 17 + 1 with M enabled + 1 with an occupied crossing family;
3. the port parameters: per occupied crossing family its cycle mirrors, μ for the store, the
   record point, one bound coefficient and the base mirrors;
4. one batching coefficient for the native member and one per hosted member;
5. the hosted rounds and the exit.

The hosted members are the M record member of a reserved table, then each occupied
crossing family's members. A load family has seven: link weights, link count, link table, cycle
OneHot, access, bounds and base OneHot. A store family adds a write member after the
access. The rounds number the larger of b and the longest member window. Each round
takes the largest degree of the members active in it (`hostedDegrees` in
[`Ledger/Defs.lean`](../../BinaryJoltQed/Piop/Ledger/Defs.lean)). The native member has
degree 2.

**Rust.** `verify` prepares the bytecode inputs after the value batch
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`).

- `draw_host_challenges` runs `check_public_halt` before any draw. That check compares
  the public row at the final index with the halt that the panic bit selects
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`,
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`).
- It then draws 17 native coefficients, one per present consumer, then one crossing
  coefficient when the router cycles carry crossing cells
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::draw_challenges`,
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`).
  The consumers are `Exit` when `ap` holds and `Advice` when `adv` holds
  (`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::present`).
  In scope `ap` is false and `adv` equals M
  (`crates/binary-jolt-arith/src/configuration/port.rs::Configuration::adv`,
  `crates/binary-jolt-arith/src/configuration/port.rs::Configuration::ap`).
- No Keccak chain and no GF or CL product exists in scope, so the next draws are the
  port parameters. Without a port family Rust skips them
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream`).
  With one, the `Ports` phase draws the parameters of each crossing family. In order
  they are its cycle mirrors, μ for the store, the record point, one η and the base
  mirrors
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters`).
  The same function draws μ′ after μ for an increment residual, and one η per port.
  A crossing family has one port and no output route, so it draws one η and no μ′. The
  store writes, so it draws μ
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/direction/straddle.rs::FamilyLowering::straddle`,
  `crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::parameters`).
- The hosted batch draws one coefficient per native and hosted member, with no member
  input absorbed
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::hosted`,
  `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream`).
  The hosts come in the order integer record, products, then port members. Each
  crossing family's members are the four record relations, access, write for a writer,
  bounds and OneHot
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::member_relations`,
  `crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs::RELATIONS`).
  The native member has degree 2
  (`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic`).
- After the rounds Rust reads the address claim, the M record reads and the port
  fields. For a public program it derives the bytecode columns from public rows. It
  checks the outputs. It absorbs the address claim as the only native value, then the
  outputs of the hosted members
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::outputs`
  reads them and `crates/binary-jolt-verifier/src/stages/engine.rs::verify` appends them
  through `crates/binary-jolt-verifier/src/stages/mod.rs::append_output_values`;
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish` computes the
  bytecode folds).

**Comparison.** The halt check, the draw counts, the order of draws and the member
order agree. The ledger records the halt check without a challenge, so it charges
nothing for it. When a crossing family is occupied, the ledger prices the batching
coefficients as one phase. Rust's grinding table does the same
(`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule`).
The member order and the batching count rest on the pointer assumption of
[Router cycles](#router-cycles).
Rust hosts the M record member only when `RegisteredCoverage::prepare` returns a
record reduction. It returns none when the integer placement has no pointer
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`).
This page did not trace the degree of each crossing member through
Rust's member builder. It relies on the ledger table `crossingMembers` in
[`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean) for those
degrees.

## Cycle reduction

**Lean.** `lastMoves` in
[`UniformSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/UniformSchedule.lean)
runs the cycle reduction, then the trace opening. On the reserved branch, `lastMoves`
in [`IntegerSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/IntegerSchedule.lean)
does the same. There the opening also depends on the BitZ exponent schedule. The
ledger `reductionEvents` lists, in order:

1. the native challenges: five bits coefficients, the increment link when the load is
   occupied, the bridge coefficient for a reserved M table (`bridged`), one shared
   address coefficient when a crossing family is occupied, two RAM product
   coefficients and one mirror coefficient per certified chunk;
2. when the family member runs, one coefficient per family claim, group by group;
3. four native batching coefficients, and a fifth for the family member when it runs;
4. t rounds of degree D, then the exit under the batch's closure.

The closure is deferred under growth and checked otherwise (`closure` in
[`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean)). A checked
exit checks the terminal equality. A deferred exit records the family residual for the
trace opening. Either way the outputs are absorbed next.

D is `reduceDegree`, the maximum of 3, one plus the number of program chunks, and one
plus the number of RAM chunks (`degreeFor` in
[`Cycles.lean`](../../BinaryJoltQed/Verifier/Stages/Reduce/Cycles.lean)). The family
member runs when a reserved M table, a product or an occupied crossing family exists
(`familyReduction`). It adds no rounds: it shares the t rounds of the batch, with
degree 2 in each. Under growth its residual is deferred to the trace opening.

The Lean protocol `NativeWindows.reduction` in
[`Windows.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Windows.lean) draws the
native and family coefficients as one joint challenge. When a family claim is present,
two cases follow. Without growth the protocol checks it as a fifth native claim of
degree D. Under growth it is a hosted member of degree 2 over the same t rounds. With
a family claim, both cases draw five batching coefficients. Without one, the protocol
has four native claims and no member, so it draws four (`NativeWindows.cycleShape`).

On the reserved branch the protocol adds the bridge coefficient when the record read
count is nonzero (`finishMoves` in
[`IntegerSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/IntegerSchedule.lean)).

**Rust.** `reduce_cycles::verify_stream` is called from
`crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream`. Its callback
argument collects the family claims and ignores the transcript it receives.

- The family member runs only if `has_live_records` holds. It holds when big-integer
  records exist, when some family has a nonzero record exponent, or when the integer
  placement has a pointer
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`,
  `crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::has_live_records`).
- The native draws come first. `BitsReduction` draws five coefficients, the
  increment link when linked, the bridge when bridged, then one coefficient per
  crossing column. Rust sets the bridge only when the read plan yields a column claim,
  and `ReadPlan::column_claim` yields none for a plan without reads
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::Inputs::with_bridge`,
  `crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`).
  Rust builds one crossing column, the shared address
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs::BitsReduction::draw_challenges`,
  `crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::column_claims`).
  The RAM product draws two, the chunk mirror one per certified chunk, the bytecode
  member none
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/mod.rs::ReduceCyclesBatchSumchecks::draw_challenges`,
  `crates/binary-jolt-verifier/src/claims/ram/ra_product.rs::RamRaProductChallenges`,
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::draw_challenges`).
- `FamilyMember::draw_admitted` then draws, group by group, one coefficient per
  tensor claim and one per deferred claim
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted`).
- The hosted batch draws one coefficient per native member, four in all. When the
  family member runs, it draws a fifth for that member, with the family input not
  absorbed
  (`crates/binary-jolt-verifier/src/stages/engine.rs::verify`). The native
  degrees are as follows. The bits reduction has degree 2. The chunk mirror has
  degree 3. The RAM product has one more than the RAM chunk count. The bytecode member
  has one more than the program chunk count
  (`crates/binary-jolt-verifier/src/claims/bits_reduction.rs::BitsReductionSymbolic`,
  `crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic`,
  `crates/binary-jolt-verifier/src/claims/ram/ra_product.rs::RamRaProductSymbolic`,
  `crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadCycleSymbolic`).
  The family member has t rounds of degree 2
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::FAMILY_DEGREE`).
- After the rounds Rust reads the column values, projects them onto the native
  outputs, checks the outputs and absorbs only the column vector. The family member
  sends no output values: its terminal reads the columns
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::Prepared`,
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::FamilyHost`).
- Without a family member, the terminal equality has only the four native terms and
  is checked here. With one, the batch ends in one of two ways. Without growth the
  terminal equality includes the family term and is checked here. Under growth the
  family term is left out. The verifier records the residual, and the trace opening
  checks the terminal equality at the column endpoint
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_drawn`,
  `crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`).

**Comparison.** The order, the native draw counts and the round degrees agree if
three presence conditions coincide. One of them, the bridge coefficient's, is a
difference in condition between the ledger and Rust. This page did not trace the other
two to a common definition.

The family draws follow the same rule on both sides: one coefficient per family claim.
In configuration 3 the M group and the crossing group can both be present. Lean draws
one vector whose length is the sum of the group counts (`finishMoves` in
[`IntegerSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/IntegerSchedule.lean),
`NativeWindows.reduction` in
[`Windows.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Windows.lean)). Rust draws
one challenge per claim, group after group
(`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted`).
If each group's claim count matches, the totals agree. Matching totals alone would
not establish the group boundaries. This page did not compare those counts. For the
M group the admitted replay counts
`mirrors + 1 + advice` claims (`replay` in
[`AdmittedShape.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/AdmittedShape.lean)).
Rust registers the pointer's mirror draws plus one, then the advice claims
(`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::PointerCertificate::reads_for_pointer`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::FamilyClaims::extend_integer`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::FamilyClaims::extend_integer_advice`).
So the M total also depends on the mirror counts that [Router cycles](#router-cycles)
leaves open, and on the advice counts.

- The bridge coefficient: the ledger adds it for every reserved M table (`bridged`).
  Rust and the Lean protocol add it only when the read plan is nonempty.
  `bridged` reads only the reservation, not a read count. The admitted replay builds
  the M bridge with `bridgeOf`. Its read count is the number of reads of the prepared
  sources (`bridgeOf` in `AdmittedShape.lean`, `planned` in
  [`IntegerSchedule.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/IntegerSchedule.lean),
  `ReplayShape.ofShape` in
  [`Error.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean)).
  Whether the conditions coincide stays open on both sides:
  - Lean has no theorem that a reserved M table gives `records.reads ≠ 0`. The
    pricing proof needs none. It charges the native draw of the reduction as one row
    at loss 1, whatever its length. It uses only that the native draw has at least one
    coordinate. The ledger's count `reduceChallenges` has a constant term of seven, so
    the draw is nonempty with or without the bridge coefficient, and its loss is 1
    (`reduceChallenges` in
    [`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean),
    `reduction_challenges` in
    [`Ledger/Proofs/Epoch1/Prices.lean`](../../BinaryJoltQed/Piop/Ledger/Proofs/Epoch1/Prices.lean),
    `reduction` in
    [`JoinRows.lean`](../../BinaryJoltQed/Piop/Composition/Epoch1/Sound/Reserved/Proofs/JoinRows.lean)).
    So the difference cannot change the error the ledger charges.
  - Both read plans concatenate the reads of the planned sources. The membership
    sources, advice and immediate, have no reads (`preparedComposition` in
    [`Prepared.lean`](../../BinaryJoltQed/Piop/Integer/Records/Defs/Prepared.lean),
    `crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::with_arithmetic`,
    `crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::MEMBERSHIP_SOURCES`). A
    plan therefore has a read exactly when a planned endpoint is a source with reads.
  - Every M class has the destination word among its views (`MOpcode.integerClass`
    in [`Class.lean`](../../BinaryJoltQed/Piop/Integer/Records/Defs/Class.lean)). Both
    sides map that word to the source `rdOut`, which has one increment read
    (`SourceId.reads` in
    [`Gather.lean`](../../BinaryJoltQed/Piop/Integer/Bridge/Defs/Gather.lean),
    `crates/binary-jolt-verifier/src/bitz/leaves/source.rs::LeafSource`,
    `crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::SourceId::reads`).
  - This page did not follow the leaf planning that decides which classes become
    endpoints (`plannedLeaves` in `Prepared.lean`,
    `crates/binary-jolt-verifier/src/bitz/leaves.rs::LeafSchedule::new`). So the
    definitions suggest a read for every reserved M table, but neither side shows it.
- The increment link: the ledger takes it from the load's occupancy, Rust from
  `is_linked`.
- The family member: the ledger runs it when a reserved M table or an occupied
  crossing family exists. Rust runs it when a family has a nonzero record exponent
  or the integer placement has a pointer. No product or big-integer record exists in
  scope. The two conditions agree if the exponent test matches the occupied crossing
  families and the pointer test matches a reserved M table. The ledger's M test reads
  a reservation in the header. This page did not check whether Rust's two tests read
  reservations or live records.

## Trace opening

**Lean.** `configuredOpening` in
[`Openings/Defs/Protocol.lean`](../../BinaryJoltQed/Piop/Openings/Defs/Protocol.lean)
selects one of two protocols before any move. It takes the column protocol under
growth (`familyDeferred`) and the direct opening otherwise.
`NativeWindows.columns` in
[`Windows.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Windows.lean) gives the
moves of each.

- Without growth, `directOpening` has no message and no challenge. It checks that the
  family left no residual. It then queries the sheet oracle for each trace column at
  the cycle point and checks each column claim.
- Under growth, `openColumns` first checks that the family left an endpoint. It then
  draws one coefficient δ per trace column, then one scale α. Then 8 + s quadratic
  rounds follow, where s is the base-two logarithm of the
  committed sheet count. The verifier computes the public weight at the final point q.
  It queries the sheet oracle once for the column value at q and checks the final
  claim against the two.

The ledger `openingEvents` in
[`Schedule.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Schedule.lean) has the
same two cases. Under growth it lists the same draws and rounds, then the absorbed
partials and the endpoint check. It lists no endpoint-presence check. Without growth,
on an admitted shape, it lists only the eight coordinates ρ and prices no node
(`direct` in
[`WindowPrices.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/WindowPrices.lean)).
The general rule lists a sheet fold point before ρ, with one coordinate per bit of the
trace sheet index. It is empty with one trace sheet, as on every admitted shape
(`trace_zero`). A reserved BitZ front adds one draw per entry of its auxiliary opening
list. The admitted replay passes an empty list, so it adds none (`ReplayShape.ofShape`
in [`Error.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean)).

**Rust.** `verify_stream` first runs the cycle reduction. At its end, after the
outputs are absorbed, `FamilyMember::defer` reads the family member's endpoint. It
rejects a deferring member without a residual and a checked member with one. With no
family member there is no closure
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_drawn`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::defer`).
The closure then selects the case
(`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream`).

- Under growth the closure defers the columns. `ColumnMix::draw` draws one δ per trace
  column, then α
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::ColumnMix::draw`).
  The sum-check runs 8 + `log_committed_sheets` rounds of degree 2
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::round_count`,
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::COLUMNS_DEGREE`).
  Rust then reads 128 partials, absorbs them and checks the endpoint against them
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`).
- Otherwise `SheetFold::new` draws one coordinate per bit of the trace sheet index,
  highest bit first. With one trace sheet it draws none. Rust then draws the eight
  coordinates ρ
  (`crates/binary-jolt-verifier/src/verifier/sheet_fold.rs::SheetFold::new`,
  `crates/binary-jolt-arith/src/layout.rs::LOG_SHEET_COLUMNS`).
- In both cases the trace commitment is opened next. A pending auxiliary opening of the
  BitZ front follows.

**Comparison.** Lean's endpoint checks have a counterpart in Rust's family closure.
Under growth both require the endpoint, and without growth both reject one. Both
checks sit after the cycle reduction's last message. Under growth both sit before the
first coefficient δ, and Rust neither draws nor absorbs between its check and δ.
Without growth Lean makes no opening draw: its check precedes its oracle queries.
Rust's check then precedes its opening draws. Under growth, the draws,
their order and the round degree agree. After the
rounds, Rust reads partials where Lean queries the oracle. Without growth, Rust draws
the fold point and ρ, and the Lean protocol draws nothing. On an admitted shape the
ledger lists only ρ. These events lie at the oracle boundary, described next.

These counts cover only the coordinates that both verifiers draw. With an auxiliary
commitment, Rust then opens it with its own draws. The ledger of a shape replays that
opening with an empty list of opening draws (`ReplayShape.ofShape` in
[`Error.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean)). So this
page compares no draw count of the auxiliary opening, as for the
[BitZ front](#bitz-front-of-a-reserved-m-table).

## At the oracle boundary

The [trust review](../trust.md#rust-correspondence-and-its-limits) states how a
comparison treats Rust: it replaces each commitment and opening by an ideal oracle.
The trace opening is where this replacement acts. The raw events below differ between
the two verifiers. They belong to Rust's opening, so after the replacement they fall
outside the comparison, and the page does not list them as differences.

**Under growth.** Rust reads 128 column partials, absorbs them and checks the endpoint
against them
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::verify_stream`).
`ColumnsClaim::new` repeats the 128 partials in both halves of a 256-entry column
vector. That vector is the column vector of Rust's opening claim
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::ColumnsClaim::new`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::ColumnsClaim::opening`).
The Lean protocol has no partials. Its verifier queries the sheet oracle once at the final
point and checks the endpoint with that answer (`openColumns`). The ledger lists the
absorb and the check, and charges nothing for either: absorbs and checks have no
ledger rows (`Event.nodes` in
[`Prices.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Prices.lean)).

**Without growth.** Rust draws the sheet fold point and ρ to form the trace opening
request (`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream`).
The Lean protocol draws neither. Its verifier checks each trace column through the
oracle (`directOpening`). On an admitted shape the ledger has one trace sheet. So its
fold point is empty, and it lists only ρ, under the opening guard, with no priced node
(`trace_zero` and `direct` in
[`WindowPrices.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/WindowPrices.lean)).
In general the ledger also lists the fold point when the trace has more than one sheet.
It charges nothing for either draw (`Guard.priced` in
[`Events.lean`](../../BinaryJoltQed/Piop/Ledger/Defs/Epoch1/Events.lean)).
The soundness error of the fold point and ρ therefore lies outside the Lean error
bound, the ledger total `binaryJoltError` of the shape
([`Error.lean`](../../BinaryJoltQed/Piop/Composition/Defs/Epoch1/Error.lean)). That
error belongs to the opening argument of the commitment. The trust review leaves
this argument to the deployment
([ideal oracles](../trust.md#public-inputs-and-explicit-assumptions)).

## Differences

The reading found the differences below for configurations 0 to 3, within the limits
listed in the closing section.

- **RAM target check.** The difference is the position of the check that c_mem is
  sent exactly when a family reads virtually. With an occupied crossing family, it
  sits between two verifier draws in Rust, γ_p and the fold f. In Lean it sits after
  both. When the check passes, both verifiers make the same protection draws in the
  same order, and the check adds no absorb. The failing path follows from this
  position. On a failed check Rust rejects and draws nothing more. With an occupied
  crossing family it therefore draws no fold. The Lean read protocol taken alone keeps
  β and the later challenges on that path, and its verdict is rejection. The composed
  protocol never takes that path, because Lean proves `slotTarget_present`
  ([RAM](#ram)).
- **Bridge coefficient condition.** The ledger adds the bridge coefficient of the cycle
  reduction for every reserved M table. Rust and the Lean protocol add it only when
  the read plan is nonempty ([Cycle reduction](#cycle-reduction)). Whether the
  conditions coincide is open in Lean and in Rust. The ledger charges the native draw
  at loss 1 whatever its length, so the charged error does not depend on it.

Apart from the open points of the closing section, it found no other difference
among the events that the sections pair: in their order, counts and degrees, or in
where each paired check occurs. This holds for a Rust run that reaches the end of
the compared stages ([Terms](#terms)). After a failed check Rust stops, while a Lean
path may keep later challenges. The page treats this as its convention, not as a
difference, and names the rejections it discusses where they occur.

The page does not claim a complete list of Rust checks without a Lean counterpart. It
found four consistency checks on claim points that have no counterpart, and the
sections do not pair them. Rust derives these points
from earlier challenges. The prover sends none of them.

- In the slot batch with gathers, Rust checks that the first six coordinates of the
  output point equal the saved prefix point r_bit
  (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::finish`,
  which `crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`
  calls after the engine).
  Lean reads the prefix point from the slot point, so the equality holds by
  construction (`VirtualOutput.prefixPoint` in
  [`Virtual.lean`](../../BinaryJoltQed/Piop/Router/Slots/Defs/Virtual.lean)).
- In the router cycle batch with a gather, Rust checks that the gather's endpoint
  equals the cycle point r₃. It checks after it absorbs the outputs and before it
  draws the crossing weights
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`).
  The Lean batch core reads one cycle point for the native and the hosted outputs.
  So the equality holds by construction ([Router cycles](#router-cycles)).
- In the read batch, Rust checks that the four read claims (three register claims
  and the RAM claim) share one point.
- In the read batch, Rust checks that the first six coordinates of that point equal
  the verified router bit point
  (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream`).

`ReadInput` states all four read claims at one point (p, r₃), so Lean needs no
shared-point check (`ReadInput` in
[`Read/Defs/Interface.lean`](../../BinaryJoltQed/Piop/Memory/Read/Defs/Interface.lean)).
Its docstring takes p to be the bit point of the router slots. This page did not
trace where the composition supplies p. It did not show that either read-batch check
always passes.

The endpoint checks of the trace opening are paired: Lean's two checks match Rust's
family closure ([Trace opening](#trace-opening)).

A count here means transmitted field values and challenge coordinates, as in
[RAM](#ram). In that sense an empty message counts as nothing. Lean's value batch
always ends with the vector of store write openings. Without an occupied crossing
store that vector is empty, and Rust reads no field for it. The counts cover only
the coordinates that both verifiers draw. They exclude Rust's prime sampler draws
and the sample positions and opening draws of the auxiliary commitment
([BitZ front](#bitz-front-of-a-reserved-m-table), [Trace opening](#trace-opening)).

## What this comparison does not establish

This page records a manual reading of the Lean and Rust sources. No program checks
it. The page gives no proof that the Rust verifier implements the Lean protocol. The
[trust review](../trust.md#rust-correspondence-and-its-limits) lists four points that
a comparison should check. This page addresses points 1 and 2 only, and only in part.
It does not address acceptance (point 3) or the relation (point 4).

The comparison has these limits of scope:

- It stops at the oracle boundary. The Lean verifier reads the sheets and the
  auxiliary commitment of a BitZ front through ideal oracles. This page does not
  compare how Rust opens either commitment ([At the oracle boundary](#at-the-oracle-boundary)).
- It models the raw draws of Rust's prime sampler as one uniform challenge, not as
  squeezes of the transcript.
- It follows the trust review in removing grinding. Rust reads a nonce at each
  positive grinding site, and the Lean protocol has no such absorb. The page compares
  grinding only as pricing: the ledger's grinding phases against Rust's grinding
  table.
- It does not pair the four consistency checks on claim points that only Rust
  makes, as far as it found. These are the slot batch's prefix endpoint check, the
  router cycle batch's gather endpoint check and two read-batch checks. One checks
  that the four read claims share one point. The other checks that the point's bit
  part is the router bit point ([Differences](#differences)). It does not claim that
  no other such check exists.
- It does not trace where the composition supplies the read point p. It does not
  show that either read-batch check always passes.
- It does not pair Rust's length checks or its checks on public layout data. For
  example, before γ_p the read batch rejects an advice region outside the RAM domain
  (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`).
- It follows the continuing paths of the protocol spec unless a section says
  otherwise. It does not compare every path on which a crossing reply fails to
  decode.
- Its paired lists and counts describe a Rust run that reaches the end of the
  compared stages. A failed Rust check ends the Rust run, while a Lean path may keep
  later challenges. The page discusses only the rejections that a section names, such
  as the BitZ outer residual check and the RAM checks. It does not study rejection
  paths in general.
- It follows the trust review in removing Fiat–Shamir. So it does not compare Rust's
  transcript preamble, which absorbs public data before the trace commitment
  ([Sheet message](#sheet-message)).
- It compares the order of events and selected counts. It does not compare every
  message length or the set from which each challenge is drawn. Its draw counts
  exclude Rust's prime sampler draws, the sample positions of an auxiliary
  commitment and its opening draws.
- It names the ledger charge of selected challenges only, not of every challenge.
- For some stages it reads the Lean order from the ledger's replay schedule, not from
  the protocol moves. These are the BitZ front apart from the prime choice and the
  integer argument, the sparse prologue of the outer batch, the crossing exchange and
  the slots, and the router cycles. No theorem identifies that schedule with the
  protocol tree: `Configured.publicNodes_eq` in
  [`PublicLedger.lean`](../../BinaryJoltQed/Piop/Composition/Proofs/Reduction/PublicLedger.lean)
  compares priced nodes only.

The reading found two differences, which [Differences](#differences) states:

- **RAM target check.** The difference is the position of the check. With an
  occupied crossing family, the check sits between the draws of γ_p and f in Rust
  and after both in Lean. With no occupied crossing family neither verifier draws f,
  and both check after γ_p. When the check passes, both make the same protection
  draws in the same order. The check adds no absorb. The failing path follows from
  this position. On a failed check Rust draws nothing more. With an occupied
  crossing family it therefore draws no fold. The Lean read protocol taken alone keeps β and
  the later challenges on that path, and its verdict is rejection. The composed
  protocol never takes that path, by `slotTarget_present` ([RAM](#ram)).
- **Bridge coefficient condition.** The ledger adds the bridge coefficient of the
  cycle reduction for every reserved M table. Rust and the Lean protocol add it only
  when the read plan is nonempty. Neither side shows that the read plan of a
  reserved M table is nonempty ([Cycle reduction](#cycle-reduction)).

The reading also leaves these points open:

- whether the ledger lists the prologue grind exactly when Rust's `prologue_loss` is
  nonzero; the ledger's condition is that the prologue groups have coordinates
  ([Spartan outer sum-check](#spartan-outer-sum-check));
- whether Rust's decoder count is nonzero whenever a decoder block exists (Lean proves
  its own count is two per block), and the count of auxiliary coefficients in the sparse prologue
  ([Spartan outer sum-check](#spartan-outer-sum-check));
- the size of the pointer certificate draw: whether Rust's gather count equals the
  ledger's `sourceCount`, the two mirror counts agree and the two column-read counts
  are equal, and whether every reserved M table's placement has a pointer
  ([Router cycles](#router-cycles));
- each absorb inside the BitZ exponent forest
  ([BitZ front](#bitz-front-of-a-reserved-m-table));
- the degree of each crossing member of the bytecode batch, and whether Rust hosts
  its M record member, which needs a pointer
  ([Public bytecode](#public-bytecode-and-hosted-records));
- the three presence conditions of the cycle reduction, including whether
  Rust's tests read reservations or live records ([Cycle reduction](#cycle-reduction));
- the family claim counts of the cycle reduction, on which the family draw totals
  depend: for the M group, the mirror counts and the advice counts
  ([Cycle reduction](#cycle-reduction));
- outside configurations 0 to 3, the Keccak charges of the product point, the head
  point and the lane point against Rust's `Product` and `InitialVector` phases
  ([Keccak](#keccak-and-big-integer-steps)).
