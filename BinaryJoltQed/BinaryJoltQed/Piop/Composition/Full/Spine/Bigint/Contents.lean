import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.FrontPricing
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Front
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Increment
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Slots
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Tail
import BinaryJoltQed.Piop.Composition.Full.Spine.Gated

/-!
# The Xbigint add-on in the slots

This file puts the Xbigint stage scripts into the exchanges and lists of `SlotContents`, each at
the position where Rust runs it (`Full/Proofs/Bigint/StageChain.lean` lists the parts).

1. **Before `spartan.outer`**: the arithmetic front, then the advice claims' check, then the
   registration's two draws
   (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:126` to `:167`).
   The advice claims draw nothing, so their check sits in front of the registration's draws in one
   exchange (`BigintParts.registrationExchange`).
2. **`router.slots` and `router.cycles`**: the four Xbigint gathers and their one provider, the
   cycle member, at the registration's draws (`BigintGathers.registrations`,
   `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:222`,
   `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:399`).
3. **After `router.cycles`**: the record phase and the increment read
   (`BigintParts.recordsExchange`,
   `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:739-748`).
4. **`memory.bytecode` and `reduce.cycles`**: the record members and their tensor claims.

The registration and the record phase run only where the Xbigint family has records
(`Schedule.Stage.condition` of `bigintRegistration` and `bigintRecords`); the front runs where
the shape has an Xbigint arithmetic plan (`frontRuns`), with no Xbigint record needed. So the
registration and the record phase are gated by `occupied`, and the front by `frontRuns`.

## What stays a parameter (`BigintParts`)

* The front's head is a definition: `Integer.bitzFrontOn` on the committed bits of the host's
  bundle (`BigintParts.front`, `bitzFrontExchange`). What stays a parameter is what Rust's
  front reads beyond it (`crates/binary-jolt-verifier/src/bitz/front.rs:364`): the integer
  system and the prime source (tied to the ledger's front by `agrees`), the bits on the bundle,
  the transcript after the head, and the tail's exchange. The tail is the auxiliary commitment,
  whose oracle the host's bundle does not hold, and the exponent forest, which shares ticks with
  the Keccak GKR (`front.rs:439` and `:388`, the shared ticks at `:520`). Its spec and rows are
  definitions of the forest and the Keccak side of the ticks (`FrontTail`). Its result `Fronted`
  holds the normalized endpoints that the registration reads
  (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:164`).
* The derivation of the advice claims and the Booleans of the shape checks, as in
  `registrationExchange` and `recordsExchange`.
* The classes with public pointers, the native endpoints and the source tables, which the
  gathers read; the record members and their tensor claims, whose Lean scripts read the cycle
  stage's values that the host does not expose yet.
* The identities on committed data, and the replay obligation.

The tail is asked for at every shape, and a shape without a joint plan has none
(`BigintParts.false_of_plan_none`, `Full/Spine/Bigint/NoPlanTail.lean`). Shapes without a joint
plan exist (a plain RV64I shape has none), so no value of `BigintParts` exists, and the
theorems of `Full/Spine/Bigint/*` that take one are vacuous until the tail is asked for only
where the front runs.

## Main definitions

* `BigintParts`: what the Xbigint slots read from the host, and the parts no module defines.
* `BigintParts.contents`: the Xbigint contents where Xbigint is on.
* `BigintParts.slots`: Xbigint as an `ExtensionSlots` value; its add-on is `.xbigint`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Spec.Full.Epoch1 (Shape BigintRecordParts LedgerInputParts)
open Schedule (Addon familyOccupied)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)
open VirtualOperands (Weight)
open Reduce.Ports (HostedClaim)
open Router.Slots.Virtual (RamSources)
open Router.Cycles.Join (ProviderKind)
open Ledger.Epoch1 (coordinates)
open BinaryJoltQed.Piop.Bigint (ClassRecords pointCoordinates splitPoints)
open BigintParts (BigintGathers registrationExchange recordsExchange)
open Integer (IntegerSystem PrimeSource BitQuery bitzFrontProtocolSpec)
open Ledger.Full (ArithmeticFront lift)

namespace BigintParts

/-- The coordinates of the registration's point vector in the ledger: each class's
`logRecords`. -/
abbrev pointCount (s : Shape) (parts : BigintRecordParts) : ℕ :=
  coordinates (bigintPointGroups (s.bigintRecords parts))

/-- The number of the registration's gather coefficients: one per native endpoint, then two per
class. -/
abbrev gatherCount (s : Shape) (parts : BigintRecordParts) : ℕ :=
  (s.bigintRecords parts).endpoints + 2 * (s.bigintRecords parts).classes.length

/-- The number of occupied Xbigint classes. -/
abbrev classCount (s : Shape) (parts : BigintRecordParts) : ℕ :=
  (s.bigintRecords parts).classes.length

/-- **The shape has an Xbigint front**: Xbigint's arithmetic plan exists. The front runs only
then; a shape with Xbigint records and no front is rejected at the registration.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:127`
(`bigint_arithmetic`) and `:154` (`FrontError::Shape`) -/
def frontRuns (s : Shape) : Bool :=
  s.derivedFacts.xbigintArithmetic

/-- The coordinates of the record phase's vector in the ledger. -/
abbrev recordCount (s : Shape) (parts : BigintRecordParts) : ℕ :=
  coordinates (s.bigintRecords parts).recordGroups

end BigintParts

open BigintParts (pointCount gatherCount classCount recordCount frontRuns)

/-- **What the Xbigint slots read from the host, and the parts no module defines.** Every size
is the ledger's, from the shape's ledger parts `ledgerParts`, so each spec depends on the shape
alone.

How to read the fields:
* `system`, `source`, `bits`, `afterHead`: the front's head (the prime phase and the integer
  argument, `bitzFrontExchange`) on the host's bundle; `agrees` ties its dimensions to the
  ledger's front `xbigintArithmeticFront`.
* `tailParts`, `forest`, `tailUniform`, `tail`, `Fronted`, `unfronted`: the front's tail (the
  auxiliary commitment and the exponent forest): what it reads, its spec's facts, the exchange
  and its result.
* `adviceClaims`: the result of `advice_claims_with_plan`, `none` when it fails.
* `classesOk`, `shapeOk`: Rust's shape checks of the registration and of the record phase.
* `afterRegistration`, `afterRecords`: the host's transcript after each phase.
* `classes`: the occupied classes with their public record pointers; `classes_points` says that
  their points have the ledger's coordinates.
* `endpoints`, `sources`, `advice`, `imm`, `straddle`, `reads`: what the gathers and the
  provider read (`BigintGathers`).
* `recordExports`, `bytecodeMembers`, `cycleClaims`, `portIds`: the values that the host reads
  after the record phase, the record members, their tensor claims, and the class ports.
* `Identities`: what the Xbigint checks establish on the committed data.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:743`
(`RegisteredBigint::prepare`) -/
structure BigintParts (H : HostObjects) where
  /-- The ledger's input parts of the shape: the Keccak and Xbigint dimensions that no Lean
  layer computes from the shape. -/
  ledgerParts : Shape → LedgerInputParts
  /-- The integer system of the front: its record slots, bits and equation slots. -/
  system : Shape → IntegerSystem
  /-- The prime source of the front: a fixed prime, or a sampled one. -/
  source : Shape → PrimeSource
  /-- The committed bits that the front reads on the host's bundle. -/
  bits : (s : Shape) → (H.Bundle s).Data → (system s).Bits
  /-- The host's transcript after the front's head, at its bit query. -/
  afterHead : (s : Shape) → H.Transcript s → BitQuery (system s) → H.Transcript s
  /-- The head's prime source and integer system give the ledger's dimensions. -/
  agrees : ∀ s, ModularAgrees (xbigintArithmeticFront s) (source s) (system s)
  /-- What the front's tail reads beyond the ledger's front: the forest, its leaf sources and
  the Keccak side of the shared ticks.

  The field is total: it asks for a tail, with an exponent forest over the front's bits, at
  every shape, also where the shape runs no Xbigint front. Rust plans a forest only with a joint
  plan (`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`). Without a joint plan
  the front is the empty one, at bit logarithm zero (`logBits = 0`), and no forest exists there
  (`BigintParts.false_of_plan_none`). Shapes without a joint plan exist, so `BigintParts` has no
  value, and every theorem in the library that takes a `BigintParts` argument (the modules
  `Full/Spine/Bigint/*`) holds vacuously. -/
  tailParts : (s : Shape) → FrontTail (H.Bundle s)
    (s.ledgerShape (s.ledgerInputs (ledgerParts s))) (xbigintArithmeticFront s).front
  /-- Where the shape has an Xbigint front, the plan's forest is the tail's schedule. -/
  forest : ∀ s, frontRuns s = true →
    (xbigintArithmeticFront s).front.plan.toExponentSchedule = some (tailParts s).schedule
  /-- The tail's challenges are uniform draws. -/
  tailUniform : ∀ s, Choreo.HasUniformChallenges (tailParts s).spec
  /-- The result of the front. -/
  Fronted : Shape → Type
  /-- The front's result where the shape has no Xbigint front, which no accepting run with
  Xbigint records reaches. -/
  unfronted : (s : Shape) → Fronted s
  /-- The front's tail as an exchange, at the head's bit query. -/
  tail : (s : Shape) → H.Instance s → BitQuery (system s) → H.Transcript s →
    H.Draws s .beforeOuter → StageExchange (H.Bundle s) (H.Route s) (Fronted s × H.Transcript s)
      (tailParts s).spec
  /-- The derived advice claims. -/
  AdviceClaims : Shape → Type
  /-- The derivation of the advice claims, `none` when it fails. -/
  adviceClaims : (s : Shape) → H.Instance s → Fronted s → Option (AdviceClaims s)
  /-- The claims after a failed derivation, which no accepting run reaches. -/
  adviceFallback : (s : Shape) → AdviceClaims s
  /-- The registration's shape checks. -/
  classesOk : (s : Shape) → H.Instance s → Fronted s → Bool
  /-- The host's transcript after the registration. -/
  afterRegistration : (s : Shape) → H.Transcript s →
    (Fin (pointCount s (ledgerParts s).bigint) → F128) →
      (Fin (gatherCount s (ledgerParts s).bigint) → F128) → H.Transcript s
  /-- The occupied classes, with public record pointers. -/
  classes : (s : Shape) → H.Instance s → Fin (classCount s (ledgerParts s).bigint) →
    ClassRecords (H.Bundle s)
  /-- The classes' points have the ledger's coordinates. -/
  classes_points : ∀ s i, pointCoordinates (classes s i) = pointCount s (ledgerParts s).bigint
  /-- The RAM words that the port weights read. -/
  sources : (s : Shape) → RamSources (H.Bundle s)
  /-- The native endpoints of the front. -/
  endpoints : (s : Shape) → H.Instance s → Fronted s → List Keccak.Link.Endpoint
  /-- The ledger counts the native endpoints. -/
  endpoints_length : ∀ s i f,
    (endpoints s i f).length = (s.bigintRecords (ledgerParts s).bigint).endpoints
  /-- The `Advice` table. -/
  advice : (s : Shape) → (H.Bundle s).Data → Weight F128
  /-- The `Imm` table. -/
  imm : (s : Shape) → (H.Bundle s).Data → Weight F128
  /-- The straddle flags `load` and `store` of the native openings. -/
  straddle : Shape → Bool × Bool
  /-- The true trailing values of the cycle member: the increment and the coverage counts. -/
  reads : (s : Shape) → (H.Bundle s).Data → (Fin wordBits → F128) → (Fin s.core.logT → F128) →
    Fin (ProviderKind.bigint (classCount s (ledgerParts s).bigint)).readCount → F128
  /-- The record phase's shape checks. -/
  shapeOk : (s : Shape) → H.Instance s → H.Draws s .afterCycles → Bool
  /-- The host's transcript after the record phase. -/
  afterRecords : (s : Shape) → H.Transcript s →
    (Fin (recordCount s (ledgerParts s).bigint) → F128) → (Fin 1 → F128) → H.Transcript s
  /-- The values the host reads after the record phase. -/
  recordExports : (s : Shape) → (Fin (recordCount s (ledgerParts s).bigint) → F128) →
    (Fin 1 → F128) → List (H.CycleExport s)
  /-- The record members of `memory.bytecode`. -/
  bytecodeMembers : (s : Shape) → H.Instance s → Fronted s →
    (Fin (gatherCount s (ledgerParts s).bigint) → F128) →
      (Fin (recordCount s (ledgerParts s).bigint) → F128) → H.Draws s .bytecode →
        List (HostedClaim (H.Bundle s))
  /-- The tensor claims of `reduce.cycles`. -/
  cycleClaims : (s : Shape) → (i : H.Instance s) → Fronted s →
    (Fin (gatherCount s (ledgerParts s).bigint) → F128) →
      (Fin (recordCount s (ledgerParts s).bigint) → F128) → H.Draws s .reduce →
        List (Reduce.Cycles.TensorClaim (H.table s))
  /-- The port families of the classes. -/
  portIds : Shape → List Ports.PortId
  /-- What the Xbigint checks establish on the committed data. -/
  Identities : (s : Shape) → H.Instance s → (H.Bundle s).Data → Prop

namespace BigintParts

variable {H : HostObjects} (C : BigintParts H)

/-- The ledger's Xbigint record parts of the shape. -/
abbrev recordParts (s : Shape) : BigintRecordParts :=
  (C.ledgerParts s).bigint

/-- **The ledger shape of the shape**, at the slots' ledger parts. -/
abbrev ledger (s : Shape) : Ledger.Full.FullShape :=
  s.ledgerShape (s.ledgerInputs (C.ledgerParts s))

/-- The spec of the front's tail: the auxiliary commitment and the exponent forest. -/
abbrev tailSpec (s : Shape) : OracleProtocolSpec :=
  (C.tailParts s).spec

/-- The ledger rows of the front's tail. -/
abbrev tailEvents (s : Shape) : List Ledger.Full.Event :=
  FrontTail.events (C.ledger s) (xbigintArithmeticFront s).front

/-- **The Xbigint family has records at the shape**: the condition of the registration and of
the record phase.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:153` -/
def occupied (s : Shape) : Bool :=
  familyOccupied s .bigint

/-- What the registration hands on: its two draws and the advice claims. -/
abbrev Registered (s : Shape) : Type :=
  ((Fin (pointCount s (C.recordParts s)) → F128) × (Fin (gatherCount s (C.recordParts s)) → F128))
    × C.AdviceClaims s

/-- The registration's spec at the ledger's sizes. -/
abbrev registrationSpec (s : Shape) : OracleProtocolSpec :=
  bigintRegistrationProtocolSpec (pointCount s (C.recordParts s)) (gatherCount s (C.recordParts s))

/-- **The advice claims' check, then the registration.** The check passes when the derivation
succeeds; the registration then draws the point vector and the coefficient vector.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:156-167`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def registrationStep (s : Shape) (i : H.Instance s) (f : C.Fronted s) (t : H.Transcript s) :
    StageExchange (H.Bundle s) (H.Route s) (C.Registered s × H.Transcript s)
      (C.registrationSpec s) where
  uniform := inferInstance
  protocol r := Choreo.check "bigint advice claims" (C.adviceClaims s i f).isSome
    ((registrationExchange _ _ (C.classesOk s i f)
      ((C.adviceClaims s i f).getD (C.adviceFallback s)) (C.afterRegistration s t)).protocol r)
  public_eq _ _ := rfl

/-- The spec of the front: the head, then the tail. -/
abbrev frontSpec (s : Shape) : OracleProtocolSpec :=
  PFunctor.FreeM.append (bitzFrontProtocolSpec (C.source s) (C.system s)) fun _ => C.tailSpec s

/-- The front's challenges are uniform draws. -/
@[instance_reducible]
def frontUniform (s : Shape) : Choreo.HasUniformChallenges (C.frontSpec s) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => C.tailUniform s

/-- **The ledger rows of the front**: where the shape has an Xbigint front, the prime phase and
the integer argument of the ledger's front, then the tail's rows.
`crates/binary-jolt-verifier/src/bitz/front.rs:379` (the prime),
`crates/binary-jolt-verifier/src/bitz/front.rs:437` (the integer argument) -/
def frontEvents (s : Shape) : List Ledger.Full.Event :=
  if frontRuns s = true then
    lift (xbigintArithmeticFront s).primeEvents ++
      lift (xbigintArithmeticFront s).arithmeticEvents ++ C.tailEvents s
  else []

/-- **The Xbigint front on the host's bundle**: the head `Integer.bitzFrontOn` on the committed
bits, then the tail at the head's bit query.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def front (s : Shape) (i : H.Instance s) (t : H.Transcript s) (v : H.Draws s .beforeOuter) :
    StageExchange (H.Bundle s) (H.Route s) (C.Fronted s × H.Transcript s) (C.frontSpec s) :=
  @bitzFrontExchange (H.Bundle s) _ _ (C.system s) (C.bits s) (C.source s) (C.tailSpec s)
    (C.tailUniform s) fun q => C.tail s i q (C.afterHead s t q) v

/-- The result of the exchange before `spartan.outer`: the front's, and the registration's where
the family has records. -/
abbrev Early (s : Shape) : Type :=
  C.Fronted s × Gate (occupied s) (C.Registered s)

/-- The spec before `spartan.outer`: the gated front, then the gated registration. -/
abbrev outerSpec (s : Shape) : OracleProtocolSpec :=
  (gateSpec (frontRuns s) (C.frontSpec s)).append fun _ =>
    (gateSpec (occupied s) (C.registrationSpec s)).append fun _ => OracleProtocolSpec.done

/-- The challenges before `spartan.outer` are uniform draws. -/
@[instance_reducible]
def outerUniform (s : Shape) : Choreo.HasUniformChallenges (C.outerSpec s) :=
  @Choreo.HasUniformChallenges.append _ _
    (@gateSpec_uniform _ (C.frontUniform s) (frontRuns s)) fun _ =>
    @Choreo.HasUniformChallenges.append _ _ (gateSpec_uniform _ (occupied s)) fun _ =>
      inferInstance

/-- **The Xbigint exchange before `spartan.outer`**: where the shape has an Xbigint front, the
front; then where the family has records, the advice claims' check and the registration.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def outerExchange (s : Shape) (i : H.Instance s) (t : H.Transcript s)
    (v : H.Draws s .beforeOuter) :
    StageExchange (H.Bundle s) (H.Route s) (C.Early s × H.Transcript s) (C.outerSpec s) where
  uniform := C.outerUniform s
  protocol r :=
    ((gateExchange (frontRuns s) (fun _ => C.front s i t v) t).protocol r).bind fun gf =>
      let f := Gate.getD (frontRuns s) (C.unfronted s) gf.1
      ((gateExchange (occupied s) (fun _ => C.registrationStep s i f gf.2) gf.2).protocol
        r).bind fun gt => Choreo.done ((f, gt.1), gt.2) (OracleMap.id _)
  public_eq r r' := by
    have inner : ∀ (f : C.Fronted s) (t' : H.Transcript s),
        ((gateExchange (occupied s) (fun _ => C.registrationStep s i f t') t').protocol
          r).toPublic =
        ((gateExchange (occupied s) (fun _ => C.registrationStep s i f t') t').protocol
          r').toPublic :=
      fun f t' => (gateExchange _ _ t').public_eq r r'
    simp only [Choreo.toPublic_bind,
      (gateExchange (frontRuns s) (fun _ => C.front s i t v) t).public_eq r r', inner]

/-- **The gathers at the registration's draws**: the endpoint coefficients first, then each
class's two coefficients; the class points split from the point vector.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def gathersOf (s : Shape) (i : H.Instance s) (f : C.Fronted s) (reg : C.Registered s) :
    BigintGathers (H.Bundle s) :=
  BigintGathers.ofDraws (C.sources s) (C.endpoints s i f) (C.classes s i)
    (splitPoints (C.classes s i) fun k => reg.1.1 (Fin.cast (C.classes_points s i) k))
    (C.advice s) (C.imm s)
    fun k => reg.1.2 (Fin.cast (congrArg (· + _) (C.endpoints_length s i f)) k)

/-- The gathers carry one class per occupied class. -/
theorem gathersOf_classes_length (s : Shape) (i : H.Instance s) (f : C.Fronted s)
    (reg : C.Registered s) :
    (C.gathersOf s i f reg).classes.length = classCount s (C.recordParts s) :=
  List.length_ofFn

/-- **The Xbigint registrations of `router.slots` and `router.cycles`**: the four gathers and the
cycle member that reads them. -/
def slotRegistrations (s : Shape) (i : H.Instance s) (f : C.Fronted s) (reg : C.Registered s) :
    GatherRegistrations (H.Bundle s) s.core.logT :=
  (C.gathersOf s i f reg).registrations (C.straddle s).1 (C.straddle s).2
    fun d b c k => C.reads s d b c
      (Fin.cast (by rw [C.gathersOf_classes_length s i f reg]) k)

/-- The result of the record phase: its vector and the increment's coefficient. -/
abbrev Certified (s : Shape) : Type :=
  (Fin (recordCount s (C.recordParts s)) → F128) × (Fin 1 → F128)

/-- **The advice term of Xbigint** at the cycle point `r`: over the classes, the live records,
each weighted by the cube weight of its cycle at `r`.
`stages/router/cycles/ports/coverage.rs::check_port_advice_coverage` -/
def adviceCount (s : Shape) (i : H.Instance s) (r : Fin s.core.logT → F128) : F128 :=
  ∑ j, ∑ record ∈ Finset.range (C.classes s i j).reduction.live,
    Integer.cubeWeight r ((C.classes s i j).pointer record)

/-- **The Xbigint contents where Xbigint is on.** The registration and the record phase, and
everything read from them, are gated by `occupied`. -/
def contents : SlotContents H where
  spec s
    | .beforeOuter => C.outerSpec s
    | .beforeSlots => OracleProtocolSpec.done
    | .afterCycles =>
      gateSpec (occupied s) (bigintRecordsProtocolSpec (recordCount s (C.recordParts s)))
    | .beforeBytecode => OracleProtocolSpec.done
  specUniform s
    | .beforeOuter => C.outerUniform s
    | .beforeSlots => inferInstance
    | .afterCycles => gateSpec_uniform _ _
    | .beforeBytecode => inferInstance
  Early := C.Early
  beforeOuter := C.outerExchange
  outerMembers _ _ _ _ := []
  Registered _ := Unit
  beforeSlots _ _ _ t _ := .skip ((), t)
  closingDraw _ _ := none
  registrations s i e _ :=
    if h : occupied s = true then C.slotRegistrations s i e.1 (Gate.get _ h e.2) else .nil
  adviceCount s i _ r := if occupied s = true then C.adviceCount s i r else 0
  portIds := C.portIds
  Certified s := Gate (occupied s) (C.Certified s)
  afterCycles s i _ _ t v :=
    gateExchange (occupied s) (fun _ => recordsExchange _ (C.shapeOk s i v) (C.afterRecords s t)) t
  cycleExports s x :=
    if h : occupied s = true then C.recordExports s (Gate.get _ h x).1 (Gate.get _ h x).2 else []
  Recorded _ := Unit
  beforeBytecode _ _ _ _ _ t _ := .skip ((), t)
  portAddresses _ _ := []
  bytecodeMembers s i e _ x _ v :=
    if h : occupied s = true then
      C.bytecodeMembers s i e.1 (Gate.get _ h e.2).1.2 (Gate.get _ h x).1 v
    else []
  cycleClaims s i e _ x _ v :=
    if h : occupied s = true then
      C.cycleClaims s i e.1 (Gate.get _ h e.2).1.2 (Gate.get _ h x).1 v
    else []
  events s
    | .beforeOuter => C.frontEvents s ++
      if occupied s = true then (s.bigintRecords (C.recordParts s)).registrationEvents else []
    | .beforeSlots => []
    | .afterCycles =>
      if occupied s = true then (s.bigintRecords (C.recordParts s)).recordEvents else []
    | .beforeBytecode => []

/-- **Replay for Xbigint**: where Xbigint is on, the core identities and the Xbigint identities
make the Xbigint steps valid on the decoded run. No module proves it yet, so the slots take it as
a premise, as the binary products' slots do. -/
abbrev Replay : Prop :=
  ∀ s, Addon.xbigint.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    C.Identities s i d → AddonStepValid H.sup .xbigint (H.semantic s i d) (H.decodeRun s i d)

/-- **The meaning of Xbigint**: where Xbigint is on, its identities hold on the committed
data. -/
def semantics (replay : C.Replay) : ExtensionSemantics H where
  addon := .xbigint
  Identities s i d := Addon.xbigint.enabled s.configuration = true → C.Identities s i d
  identities_of_disabled _ _ _ off on := absurd (off.symm.trans on) Bool.false_ne_true
  replay s on i d core ids := replay s on i d core (ids on)

/-- **Xbigint as add-on slots.** Its contents are `contents` where Xbigint is on and nothing
elsewhere. -/
def slots (replay : C.Replay) : ExtensionSlots H where
  semantics := C.semantics replay
  contents := gatedContents (fun s => Addon.xbigint.enabled s.configuration) C.contents
  disabled_empty s off := gatedContents_empty _ C.contents s off

/-- The add-on of the slots is Xbigint. -/
theorem slots_addon (replay : C.Replay) : (C.slots replay).semantics.addon = .xbigint :=
  rfl

end BigintParts

end BinaryJoltQed.Piop.Composition.Full.Spine
