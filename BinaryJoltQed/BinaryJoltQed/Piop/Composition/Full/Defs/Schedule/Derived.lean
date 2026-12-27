import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Ledger
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.LedgerBase
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.KeccakClaims
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Error
import BinaryJoltQed.Piop.Integer.Exponent.Defs.Schedule

/-!
# The stage table's facts and the ledger's shape, from the shape

The stage table (`Schedule/Order.lean`) reads five facts about a statement that the shape does not
list, the record `DerivedFacts`. The full ledger (`Ledger.Full.FullShape`) reads its own record of
dimensions. This file computes both from the specification's shape `Spec.Full.Epoch1.Shape`.

## The five facts

* `xbigintArithmetic`: Xbigint is on and the shape has a joint BitZ plan.
* `sharedTicks`: some Keccak partition is occupied and the front's exponent forest has a layer.
* `auxiliary`: the front's plan has more than one exponent level.
* `portFamilies`: some Keccak, Xbigint or crossing family has records.
* `columnClosure`: some family has records and the committed sheets exceed the trace sheets.

The front is Xbigint's joint front when Xbigint is on. Otherwise it is the M front, whose plan is
today's selected plan `Spec.Epoch1.Shape.bitzPlan` of the M capacities.

## The ledger shape

`Shape.ledgerShape` takes its base from the shape alone (`Shape.ledgerBase`). It reads the
add-ons' presence from the shape. Its other inputs, the Keccak partitions, the Xbigint classes,
the advice opening and the Xbigint front, come from other layers. `LedgerInputs` carries them,
and the shape decides which of them the ledger uses. `Shape.ledgerInputs`
(`Inputs/Assembly.lean`) computes them from the shape, up to the dimensions that no Lean layer
computes.

## Main definitions

* `Full.JointPlan.forestLayers`: the layers of a joint plan's exponent forest.
* `Shape.mPlan`, `Shape.frontLayers`, `Shape.frontAuxiliary`, `Shape.familyRecords`: facts about
  the front and the family records.
* `Shape.derivedFacts`: the stage table's facts.
* `LedgerInputs`, `Shape.arithmeticFront`, `Shape.ledgerShape`: the ledger's shape.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Composition.Full.Schedule (DerivedFacts familyOccupied)
open Piop.Ledger.Full (FullShape KeccakPartition KeccakShape BigintRecords ArithmeticFront)
open Piop.Ledger.Epoch1 (ReplayShape FrontShape WhirDraw)

/-! ### The front -/

/-- **The number of layers of a joint plan's exponent forest.** Take the largest row exponent.
With more than one level, raise it to at least 7. Round it up to an even number and halve it.
Each layer folds two row variables.

`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::new`,
`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::layers` -/
def _root_.BinaryJoltQed.Full.JointPlan.forestLayers (plan : _root_.BinaryJoltQed.Full.JointPlan) :
    ℕ :=
  let rows := if plan.multilevel then max plan.rMax Piop.Integer.partialRowLog else plan.rMax
  (rows + rows % 2) / 2

/-- **The BitZ plan of the M front.** It exists when the M placement reserves records and the
planner selects a plan for the M capacities. This is the plan of today's M front.

Read `s.mPlan`. The planner is `Spec.Epoch1.Shape.bitzPlan`. The reservation is the M part of
today's placement.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::record_arithmetic` -/
def Shape.mPlan (s : Shape) : Option Spec.BitzPlan :=
  if s.core.placement.integer.isSome then s.core.bitzPlan else none

/-- **The number of layers of an M plan's exponent forest**, zero when the plan has no
exponent schedule.
`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::Batch::layers` -/
def mForestLayers (plan : Spec.BitzPlan) : ℕ :=
  (plan.toExponentSchedule.map fun schedule => schedule.layerCount).getD 0

/-- **The number of layers of the front's exponent forest**, zero without a front. Under Xbigint
the front is the joint front. Otherwise it is the M front.

Read `s.frontLayers`. Rust takes the Xbigint front first and falls back to the M front. The M
front does not run under Xbigint, so the two branches never mix.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::record_arithmetic`,
`crates/binary-jolt-verifier/src/chains.rs::Chains::has_shared_ticks` -/
def Shape.frontLayers (s : Shape) : ℕ :=
  if s.configuration.xbigint then (s.plan.map (·.forestLayers)).getD 0
  else (s.mPlan.map mForestLayers).getD 0

/-- **Whether the front has an auxiliary commitment.** A plan with more than one exponent level
commits to an auxiliary oracle. Under Xbigint the front's plan is the joint plan. Otherwise it is
the M plan, whose auxiliary variables exist exactly with more than one level.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` (`outer_stream` calls
`AuxDraw::new` exactly when the front committed an auxiliary oracle),
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new` -/
def Shape.frontAuxiliary (s : Shape) : Bool :=
  if s.configuration.xbigint then (s.plan.map (·.multilevel)).getD false
  else (s.mPlan.map fun plan => (Piop.Ledger.auxiliaryVariables plan).isSome).getD false

/-- **Whether some family has records for the cycle reduction.** The M family counts when its
front plan exists. Every other family counts when the header lists one of its record types.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::defer` -/
def Shape.familyRecords (s : Shape) : Bool :=
  s.mPlan.isSome ||
    [.gfMultiply, .carrylessMultiply, .keccak, .bigint, .straddleLoad, .straddleStore].any
      (familyOccupied s)

/-- **Whether the committed sheets exceed the trace sheets.** The trace sheets are those of the
native layout. The committed sheets are those of the placement.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::grows` -/
def Shape.sheetsGrow (s : Shape) : Bool :=
  decide (s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat < s.placement.logSheets)

/-! ### The derived facts -/

/-- **The stage table's facts, computed from the shape.**

* `xbigintArithmetic`: Xbigint is on and the shape has a joint plan.
* `sharedTicks`: Keccak is occupied and the front's forest has a layer.
* `auxiliary`: the front has an auxiliary commitment.
* `portFamilies`: a Keccak, Xbigint or crossing family has records.
* `columnClosure`: a family has records and the sheets grow.

The header's records must belong to enabled families and have positive capacity, as admission
requires. Then a listed record type is an occupied family, as in Rust.

`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::with_bigint_counts`,
`crates/binary-jolt-verifier/src/chains.rs::Chains::has_shared_ticks`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new`,
`crates/binary-jolt-verifier/src/statement/ports.rs::FamilyDescriptor::key_port_plan`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::ports_present`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::defer` -/
def Shape.derivedFacts (s : Shape) : DerivedFacts where
  xbigintArithmetic := s.configuration.xbigint && s.plan.isSome
  sharedTicks := familyOccupied s .keccak && decide (0 < s.frontLayers)
  auxiliary := s.frontAuxiliary
  portFamilies := [.keccak, .bigint, .straddleLoad, .straddleStore].any (familyOccupied s)
  columnClosure := s.familyRecords && s.sheetsGrow

/-! ### The ledger shape -/

/-- **The ledger's inputs from layers other than the stage table.** `Shape.ledgerInputs`
(`Inputs/Assembly.lean`) builds one value from the shape and the parameters that no Lean layer
computes. The shape decides which fields the ledger uses.

* `arithmetic`: the BitZ front under Xbigint: the joint plan in the M version's form, the
  sampler run and the auxiliary opening's draws (`Shape.arithmeticInput`). Rust builds the
  front in `crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`.
* `short`, `sponge`: the two Keccak partitions. The local exponent comes from the header's
  Keccak capacity, `crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs`,
  and the cycle pointer's mirror count from the trace exponent. The early members and the port
  family come from the Keccak link's record phase and the port placement, and stay parameters.
* `keccakClaims`: the claim count of the Keccak family group in the cycle reduction.
* `bigint`: the classes are `Integer.occupiedBigint` of the header's capacities, mapped to their
  ledger shapes. A class reserved with no live call still has its entry. The live counts give
  only each class's live prefix. `Integer.LedgerFollowsCatalogue`
  (`Piop/Integer/Defs/Catalogue.lean`) states that order. The endpoints, the pushed weights, the
  increment and the family claims come from Xbigint's record phase. Rust selects the classes in
  `statement/bigint.rs::FamilyDescriptor::place_classes` from the header it
  places, which holds the reserved capacities.
* `adviceOpening`: the draws of the advice WHIR opening, from the WHIR schedule at the shape's
  advice size. -/
structure LedgerInputs where
  /-- The plan, sampler run and auxiliary opening of the BitZ front under Xbigint. -/
  arithmetic : FrontShape
  /-- The short Keccak partition. -/
  short : KeccakPartition
  /-- The sponge Keccak partition. -/
  sponge : KeccakPartition
  /-- The Keccak family group's claims. -/
  keccakClaims : ℕ
  /-- The Xbigint records. -/
  bigint : BigintRecords
  /-- The draws of the advice opening. -/
  adviceOpening : List WhirDraw

/-- **Whether the header lists an Xbigint class of one operation.** An even flavour index is a
`MULMOD` class and an odd one an `INVMOD` class. Admission gives every listed class a positive
capacity, so a listed class is a present class of the front.

Read `s.bigintOperation invmod`: `false` asks for `MULMOD`, `true` for `INVMOD`.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::present_classes` -/
def Shape.bigintOperation (s : Shape) (invmod : Bool) : Bool :=
  s.records.any fun entry =>
    match entry.type with
    | .bigint flavour => decide (flavour.val % 2 = if invmod then 1 else 0)
    | _ => false

/-- **The Xbigint front of the ledger**, present when Xbigint is on with a joint plan. The shape
gives the M capacities and whether some `MULMOD` or `INVMOD` class is present. The input front
gives the plan in the M version's form, the sampler run and the auxiliary opening
(`Shape.arithmeticInput` maps the joint plan to it).

`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::with_bigint_counts`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan` -/
def Shape.arithmeticFront (s : Shape) (inputs : LedgerInputs) : Option ArithmeticFront :=
  if s.derivedFacts.xbigintArithmetic then
    some ⟨{ inputs.arithmetic with capacities := s.core.integerCapacity },
      s.bigintOperation false, s.bigintOperation true⟩
  else none

/-- **A Keccak partition, when the header lists its record type** (`Shape.keccakListed`). The
short partition has record type ID 1 and the sponge partition ID 2.
`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs` -/
def Shape.keccakPartition (s : Shape) (sponge : Bool) (partition : KeccakPartition) :
    Option KeccakPartition :=
  if s.keccakListed sponge then some partition else none

/-- **The ledger shape of a shape.**

* `base` is the base computed from the shape, `Shape.ledgerBase`.
* `xkeccak` and `xbigint` are read from the configuration.
* `arithmetic` is the Xbigint front, `Shape.arithmeticFront`.
* `keccak` is present when Keccak is occupied, with each listed partition.
* `bigint` is present when Xbigint is occupied.
* `advice` is present with the shape's advice, with its word exponent.

Read `s.ledgerShape inputs`. The inputs supply the dimensions from other layers. -/
def Shape.ledgerShape (s : Shape) (inputs : LedgerInputs) : FullShape where
  base := s.ledgerBase
  xkeccak := s.configuration.xkeccak
  xbigint := s.configuration.xbigint
  arithmetic := s.arithmeticFront inputs
  keccak := if familyOccupied s .keccak then
      some ⟨s.keccakPartition false inputs.short, s.keccakPartition true inputs.sponge,
        inputs.keccakClaims⟩
    else none
  bigint := if familyOccupied s .bigint then some inputs.bigint else none
  advice := s.advice.map fun advice => ⟨advice.logWords, inputs.adviceOpening⟩

end BinaryJoltQed.Spec.Full.Epoch1
