import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order

/-!
# The Xbigint add-on's verifier, part by part, in Rust's order

This module lists every part of the verifier that the Xbigint add-on runs, in the order Rust
runs it. For each part it names the host stage that runs it.

## The parts in Rust's order

All paths are under `crates/binary-jolt-verifier/src/`.

1. **Arithmetic front** (host: the front). With Xbigint on, the BitZ front runs at
   `BitzVersion::XBIGINT` over the M and Xbigint classes. It draws the prime and the front's
   challenges. Keccak's shared ticks may interleave with its draws.
   `verifier/commitments/stream.rs::read_body`, `:126-139`,
   `bitz/front.rs::verify_arithmetic_stream`.
2. **Advice claims** (host: the Xbigint registration). The verifier derives the advice claims of
   the Xbigint classes from the front's normalized values. It draws nothing.
   `verifier/commitments/stream.rs::read_body`, `:156-163` (`advice_claims_with_plan`).
3. **Registration** (host: the Xbigint registration). The `BigintRegistration` phase draws one
   record point per class. Then one coefficient per native endpoint, then two per class for
   the membership gathers. It checks that every class has port tiles.
   `verifier/commitments/stream.rs::read_body`, `:164-167`, `bitz/bridge/bigint.rs:296`
   (`RegisteredBigint::register`), draws at `bitz/bridge/bigint.rs:302`, `:350` and `:367`.
4. **Sparse prologue** (host: `spartan.outer`). The outer batch hosts the front's sparse
   prologue. Its draws are the outer batch's.
   `verifier/commitments/stream.rs::outer_stream`.
5. **Slot gathers** (host: `router.slots`). The registration's gathers join the slot batch's
   gathers. The slot batch checks them with its shared draws.
   `verifier/commitments/stream.rs::read_body`, `:222` (`OffsetGather::prefix_claim`).
6. **Cycle member** (host: `router.cycles`). The pending claim gives each part, Xbigint's among
   them, the prefix's one coefficient repeated once per gather of the part, with a zero residual
   (`verifier/lanes.rs::PrefixContinuation::new`, `:86-92`). Then
   `verifier/lanes.rs::PrefixContinuation::traced`, `:129-135`, adds the trace share of the
   residual to one part: to Xbigint's whenever Xbigint is present. The Xbigint part forms one
   cycle member. The port links of the classes enter here too.
   `bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs`, `verifier/lanes.rs::Gather::pairs`.
7. **Record phase** (host: the Xbigint records). The verifier checks the coverage count and that
   the obsolete lane values are zero. The `BigintRecord` phase draws the pushed-weight
   coefficients, then per class one coefficient and the record reduction's draws.
   `verifier/lanes.rs::RouterSession::read_cycles`, `:740-744`,
   `bitz/bridge/bigint.rs::RegisteredBigint::prepare`.
8. **Increment read** (host: the Xbigint records). When the cycle stage sends the increment, one
   coefficient reads it as a `RamPost` column claim.
   `verifier/lanes.rs::RouterSession::read_cycles`, `:746`,
   `bitz/bridge/bigint.rs::increment_claim`.
9. **Advice coverage** (host: the coverage stage). The coverage equation has one term per
   Xbigint class. `verifier/lanes.rs::RouterSession::read_cycles`, `:769` (`read_coverage`, with
   M records), `:781` (`check_port_advice_coverage`, without).
10. **Port reads** (host: `memory.read`). Every Xbigint class is its own RAM port family. The
    read batch draws the port families' protection challenges.
    `stages/memory/read/ports.rs::RamPortPlan::of_configuration`,
    `verifier/memory/stream.rs::verify`, `:45`.
11. **Port parameters** (host: the port parameters). The verifier builds the Xbigint port prefix
    from the registration's gathers. It then draws the port families' parameters.
    `verifier/memory/stream.rs::verify`, `:168` (`port_prefix`),
    `stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream`, `:205`
    (`draw_parameters`).
12. **Bytecode members** (host: `memory.bytecode`). The batch hosts the Xbigint record members and
    the Xbigint port families. Each record member's endpoint gives its tensor claims.
    `verifier/memory/stream.rs::verify`, `:195-196`, `:235` (`verifier_claims`).
13. **Family claims** (host: `reduce.cycles`). The Xbigint tensor claims join the family group
    with family code 6. The port claims join the Xbigint claims.
    `verifier/reduce.rs::family_claims`, `stages/reduce/ports/batch/claims.rs::PortClaims::join`,
    `stages/reduce/cycles/family/claims.rs::FamilyClaims::extend_bigint`.

The trace opening then opens the columns these claims reduce to. Xbigint adds no draw of its own
there.

## The certificate of each part

A certificate here is a soundness statement about a verifier script: round-by-round soundness,
`Router.Slots.Checked`, or for a part that a shared batch checks, the contract that batch asks of
the part. Eight parts have a script and a certificate. The others have no Lean script
yet, so nothing can be certified for them. The column "enters at" names where the schedule would
take the part's certificate (`Schedule.fullRemaining_checked`): through
`SlotContents.SlotChecked` for an exchange, or through the host stage's piece certificate for a
member list.

| part | script | certificate | enters at |
|---|---|---|---|
| front | `bitzFront` | yes | the front |
| advice claims | `adviceClaimsExchange` | yes | `beforeOuter` |
| registration | `registrationExchange` | yes | `beforeOuter` |
| sparse prologue | `[]` (no Xbigint member) | pricing only | `outerMembers` |
| slot gathers | `BigintGathers.registrations` | yes | `registrations` |
| cycle member | `BigintGathers.provider` | yes | `registrations` |
| record phase | `recordsExchange` | yes | `afterCycles` |
| increment read | `recordsExchange` (its second draw) | yes | `afterCycles` |
| advice coverage | none | none | `adviceCount` |
| port reads | none | none | `portIds` |
| port parameters | none | none | `portIds` |
| bytecode members | `drawProtocol` | yes | `bytecodeMembers`, `portIds` |
| family claims | none | none | `cycleClaims` |

The five exchange certificates, with their start claim, end claim and error:

* front: `ClassLayout.classFront_round_by_round_sound`, from `integerLanguage` to
  `bitQueryLanguage`, at `bitzFrontRoundError`.
* advice claims: `BigintParts.adviceClaims_checked`, from "the derived claims meet `post`" to
  `post`, at every error. The part has no draw and no ledger row.
* registration: `BigintParts.registration_checkedAt_rows`, from "every native endpoint closes and
  every class's membership holds" to `Bigint.GathersClose`, at the errors of
  `BigintRecords.registrationEvents`.
* bytecode members: `PortInventory.portChecked_of_keccak_bigint`, from `IncrementsHold` to
  `portPost`, at `portErrors`.
* record phase and increment read: `BigintParts.records_checked`, from `Bigint.RecordInputsTrue`
  (every class's pointer certificate holds at its cycle point, and its reported pushes and
  coverage count are true) and a true increment, to `Bigint.RecordInputsClose` (every record
  member's input is the cube sum of its summand) and the increment's column claim, at any error
  that gives each of the two draws $1/q$. `BigintParts.incrementRead_checked` certifies the
  increment's draw alone.
* slot gathers: the four gathers `RamPre`, `RamPost`, `Advice`, `Imm` that `router.slots` checks
  with its shared draws. `BigintParts.BigintGathers.gathersClose_iff` says that the
  registration's end claim `Bigint.GathersClose` is the statement that their residuals close the
  router's sum (`BigintGathers.gathers_residual` gives the sum). The degree bound is the slot
  batch's own: every gather product has degree two per variable.
* cycle member: one provider reads all four gathers. `BigintGathers.provider_fixed` and
  `BigintGathers.provider_sourcesAgree` are the provider contract that the joined member's
  certificate `Router.Cycles.Join.join_terms_agree` asks of each provider. The degree bound is
  two per cycle variable for every provider (`Router.Cycles.Join.joinSummand_bounded`).
  `BigintGathers.provider_terminal` says that the provider's terminal is Rust's: each gather's
  coefficient times its group of pushed weights times its native source, the RAM groups empty.
  It keeps the source connection as premises: the native `Advice` and `Imm` openings are the two
  tables at the common points, as for the binary products.

* sparse prologue: Xbigint adds no member, since Rust's prologue walks the M blocks only and
  rejects an Xbigint decoder input (`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-721`). Its
  script is the empty member list. What Xbigint changes is the front the outer stage reads:
  `BigintParts.ledgerShape_outerEvents_exactlyPricedBy_jointPlan` prices the outer stage at the
  joint plan's front, for the sparse plan that the verifier recovers from the joint plan
  (`BigintParts.arithmeticPlan_jointPlan_isSome`). The recovered plan does not pass sparse
  admission under Xbigint (`BigintParts.not_admitted_of_unreserved`), but its layout keeps the
  blocks of the declared M capacities, so every reserved remainder class has its decoder pieces
  (`BigintParts.decodersPlanned_of_arithmeticPlan`) and no premise remains.

The advice claims and the registration are in `Spine.BigintParts`
(`Full/Spine/Bigint/Registration.lean`). The slot gathers and the cycle member are in
`Spine.BigintParts.BigintGathers` (`Full/Spine/Bigint/Slots.lean`). The advice claims' script takes
the result of the derivation as an argument: no Lean definition computes Rust's
`advice_claims_with_plan`, since its inputs (the front's normalized advice endpoints and the
committed rectangles of the classes) have no Lean type yet. The registration's script takes its
shape checks as one Boolean and the endpoint residuals as a parameter, as
`Bigint.gatherCoefficients_checked` does. For the classes that the shape registers,
`BigintParts.registration_checkedAt_shape` gives the certificate at the shape's ledger rows, with no
premise on sizes or record exponents.

The front's certificate is about the front alone, over the committed bits. The stage-context form
`frontContext_bitzFront_round_by_round_sound` puts it over a larger oracle bundle. The port
certificate is about the bytecode batch with Keccak and Xbigint port members. It runs the port
draws of the port parameters too (`drawProtocol`), so it also covers that part's draws.

The record phase and the increment read share one exchange, `BigintParts.recordsExchange`
(`Full/Spine/Bigint/RecordPhase.lean`). `Bigint.recordDraws` splits its phase vector into each
class's draws in Rust's order. `RecordReduction.inputClaim_eq_cubeSum` says that at the true
pushes and count the record input is the member's cube sum, and `Bigint.prob_recordInputs_le`
bounds a false start claim by $1/q$. `BigintParts.incrementColumns` reads the true increment
from the committed columns, and `BigintParts.records_checkedAt_increment` states the certificate
at it. `MemberClass.trueAdvice_eq_pushedAt` and `MemberClass.trueImm_eq_pushedAt` say that the
record input's true pushes are the cycle member's pushed weights on a pointer that names each
call's cycle.

Lemmas that a certificate would use, but that are not certificates of a script:

* record phase: `RecordReduction.certificateSound` (the pointer certificate fails off a
  $2 \log T / 2^{128}$ fraction of cycle points).
* registration and slot gathers: `RecordReduction.membershipWeight_registered` (the gather
  weight is the extension of the membership weights).
* bytecode members: `RecordReduction.terminal_registered_eq_eval_memberSummand` (the record
  member's terminal is its summand), `RecordReduction.verifierReadClaimsHold_iff_of_recordRects`
  (the opened record claims are the packed reads).

The advice claims and the registration are adjacent and run in one host stage. Their exchanges
can compose by `Checked.bind`, since the advice claims keep the committed data; no Lean statement
composes them yet. No other two parts with a certificate are adjacent. Certificates of parts in
different host stages do not compose by `Checked.bind` alone: the verifier runs other add-ons'
parts between them in the same host stages. The schedule composes certificates per host piece
instead, over the Xbigint contents as one `SlotContents` value: `Spine.BigintParts.slots`
(`Full/Spine/Bigint/Contents.lean`) puts the front, the advice claims' check and the
registration before `spartan.outer`, the gathers and the cycle member in `registrations`, and
the record phase with the increment read after `router.cycles`.

## The ledger's charges

`Ledger.Full.FullShape` charges Xbigint in five places. The registration rows
(`BigintRecords.registrationEvents`) price the registration's certificate
(`BigintParts.registration_checkedAt_rows`). The record and increment rows
(`BigintRecords.recordEvents`) price the record phase's script exactly
(`BigintParts.recordsExchange_exactlyPricedBy`) and its certificate
(`BigintParts.records_checkedAt_rows`). The family coefficients (`.familyGammas .bigint`) have
no certificate: they are charged on the ledger side only. The front rows include the auxiliary
commitment and the exponent forest, which the front's certificate does not cover. The record
members join the bytecode batch's rounds, which all add-ons share. So apart from the registration
and the record phase, no error has been compared with its rows yet.

## Main definitions

* `BigintPart`: the parts of the Xbigint verifier.
* `BigintPart.all`: the parts in Rust's order.
* `BigintPart.host`: the schedule stage that runs a part.
* `BigintPart.rust`: where Rust runs a part.

## Main statements

* `BigintPart.hosts_ordered`: the hosts of the parts appear in the schedule's order.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

/-- **A part of the Xbigint add-on's verifier.** Each constructor is one step of the list in the
module docstring. A part runs inside one host stage of the schedule (`BigintPart.host`). -/
inductive BigintPart
  /-- The arithmetic front at the Xbigint version. -/
  | front
  /-- The advice claims of the classes, read from the front's values. -/
  | adviceClaims
  /-- The registration: record points, then endpoint and membership coefficients. -/
  | registration
  /-- The front's sparse prologue in the outer batch. -/
  | sparsePrologue
  /-- The registration's gathers in the slot batch. -/
  | slotGathers
  /-- The Xbigint cycle member and the classes' port links. -/
  | cycleMember
  /-- The record phase and the record reductions. -/
  | recordPhase
  /-- The increment's column claim. -/
  | incrementRead
  /-- The classes' terms of the advice coverage equation. -/
  | adviceCoverage
  /-- The classes' port families in the read batch. -/
  | portReads
  /-- The port prefix and the port parameters. -/
  | portParameters
  /-- The record members and port families in the bytecode batch. -/
  | bytecodeMembers
  /-- The tensor and port claims in the cycle reduction. -/
  | familyClaims
  deriving DecidableEq, Repr

namespace BigintPart

/-- **The parts in Rust's order.**
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def all : List BigintPart :=
  [front, adviceClaims, registration, sparsePrologue, slotGathers, cycleMember, recordPhase,
    incrementRead, adviceCoverage, portReads, portParameters, bytecodeMembers, familyClaims]

/-- The list `BigintPart.all` names every part. -/
theorem mem_all (part : BigintPart) : part ∈ all := by
  cases part <;> simp [all]

/-- The list `BigintPart.all` names each part once. -/
theorem all_nodup : all.Nodup := by
  decide

/-- **The schedule stage that runs the part.** A host stage may run parts of other add-ons too.
Two parts may share a host. -/
def host : BigintPart → Stage
  | front => .bigintFront
  | adviceClaims => .bigintRegistration
  | registration => .bigintRegistration
  | sparsePrologue => .spartanOuter
  | slotGathers => .routerSlots
  | cycleMember => .routerCycles
  | recordPhase => .bigintRecords
  | incrementRead => .bigintRecords
  | adviceCoverage => .coverage
  | portReads => .memoryRead
  | portParameters => .portParameters
  | bytecodeMembers => .memoryBytecode
  | familyClaims => .reduceCycles

/-- **Where Rust runs the part**, as a file, the item that holds the line, and the line (one per
branch where the part branches). The module docstring gives the function names and the draws. -/
def rust : BigintPart → String
  | front => "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :130"
  | adviceClaims =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :156"
  | registration =>
    "crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register, :296"
  | sparsePrologue =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :186"
  | slotGathers => "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :222"
  | cycleMember =>
    "crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::cycle_pairs, :404"
  | recordPhase =>
    "crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare, :445"
  | incrementRead => "crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::increment_claim, :509"
  | adviceCoverage =>
    "crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles, :769, :781"
  | portReads =>
    "crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::" ++
      "RamPortPlan::of_configuration, :86"
  | portParameters =>
    "crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::" ++
      "prepare_ports_stream, :205"
  | bytecodeMembers => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :195"
  | familyClaims => "crates/binary-jolt-verifier/src/verifier/reduce.rs::verify_stream, :47"

/-- **The hosts of the parts appear in the schedule's order.** Read along `BigintPart.all`, the
position of each part's host in `Stage.all` never decreases. So the list of parts follows the
schedule, which follows Rust's `verify_body`. -/
theorem hosts_ordered :
    (all.map fun part => Stage.all.idxOf part.host).Pairwise (· ≤ ·) := by
  decide

end BigintPart

end BinaryJoltQed.Piop.Composition.Full.Schedule
