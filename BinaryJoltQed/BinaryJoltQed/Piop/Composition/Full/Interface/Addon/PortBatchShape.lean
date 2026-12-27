import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.PortSegments
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ProductExchanges
import BinaryJoltQed.Piop.Composition.Full.Interface.PricedExchange

/-!
# The port batch of a full shape

The scheduled port batch at `memory.bytecode` (`Schedule.PortBatchStage`) is exactly priced by
the ledger's rows when it has the ledger's shape (`PortBatchHasShape`). This file builds the port
batch of a full shape and proves that it has that shape, so its scheduled batch is exactly priced
with no shape premise.

The full shape fixes four things, as the Rust verifier computes them.

* The native claim: one claim over the bytecode address, quadratic in each round, with one
  reported value, the address claim (`bytecodeNativeShape`).
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::new`, `:889-891` (the
  one input), then `crates/binary-jolt-verifier/src/stages/engine.rs::verify`, `:724-728` and
  `:735` (the coefficients and the rounds), then
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::outputs`,
  `:1002-1010` (the address claim, then the static columns).
* Whether the stage draws the static column point: exactly for a committed program.
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1116-1118`
  (`static_columns` when the program has a key).
* The members before the ports: the Keccak early members, the M record member, the product
  members and the Xbigint record members, in host order (`addonMembers`).
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:191-195` (the senders
  before the ports, the Xbigint records last), `:208` (the batch).
* Per port family, in key order: its parameter draws and its members (`portFamilyRows`): the
  Keccak partitions and the Xbigint classes, then the crossing families.
  `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:225-230`
  (`draw_parameters`, one slice per family),
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:196` (the held port
  families last).

A port batch of the full shape (`FullPortBatch`) carries the claims of `Schedule.PortBatchStage`
with the native shape and the committed flag read from the full shape, and two laws that tie its
add-on claims and port contracts to the shape's members and draws (`AddonMembersOf`,
`PortFamiliesOf`). For an admitted shape whose header lists no Keccak and no Xbigint record,
`shapePortBatch` and `shapePortBatchOfNone` build the batch with both laws proved, from the
shape's add-on parts and its crossing contracts. With a Keccak or an Xbigint record the laws
are not proved. The Keccak early claims are supplied (`XkeccakPart`), but no result identifies
the add-on members and the family draws with the full inventory at such a shape: Lean has no
Xbigint record claims among the add-on parts and no Keccak or Xbigint port contract yet.

## Main definitions

* `bytecodeNativeShape`: the native claim of the bytecode batch.
* `addonMembers`, `portFamilyRows`: the ledger's members before the ports, and per port family its
  parameter kinds and members.
* `AddonMembersOf`, `PortFamiliesOf`: the add-on claims and the port contracts have those shapes.
* `FullPortBatch`, `FullPortBatch.toStage`: the port batch of a full shape.

## Main results

* `FullPortBatch.portBatchHasShape`: the port batch of a full shape has the ledger's shape.
* `FullPortBatch.scheduledPortBatch_exactlyPricedBy`: its scheduled port batch is exactly priced
  by the rows of the port parameters and the batch, for both kinds of program.
* `FullPortBatch.addonMembers_of_none`,
  `FullPortBatch.scheduledPortBatch_exactlyPricedBy_of_none`: with no record member the members
  before the ports are the add-ons' own claims, and the batch is exactly priced.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger.Full (FullShape)
open Ledger.Epoch1 (coordinates)
open Ledger (GroupKind ChallengeGroup group)
open Reduce.Ports.General (PortFamilyContract drawCount groupDrawCount portShapes)
open Ports (PortId)
open Binary (BinaryView DigitPointer BinaryHost)
open Schedule (AddonClaims BytecodeStatement ScheduledPortBatchOutput)

/-! ### What the full shape fixes -/

/-- **The native claim of the bytecode batch.** One claim over the $\log K_{\mathrm{bc}}$ address
variables, of degree two in each, and one reported value, the address claim. The address window
is nonempty: the program table has at least two rows.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::new` (one input),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1002-1003` (the address claim) -/
def bytecodeNativeShape (full : FullShape) (bytecode : 0 < full.base.logKBytecode) :
    Hosted.NativeShape where
  claimCount := 1
  rounds := full.base.logKBytecode
  rounds_pos := bytecode
  degrees _ := 2
  degrees_pos _ := Nat.zero_lt_succ 1
  valueCount := 1

/-- **The ledger's bytecode members before the ports**: the Keccak early members, the M record
member, the product members and the Xbigint record members, in host order.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the hosts before the ports) -/
def addonMembers (full : FullShape) : List (List ℕ) :=
  full.keccakPartitions.flatMap (·.2.earlyMembers) ++
    full.base.reserved.toList.map Ledger.BridgePlan.degrees ++
    full.base.products.flatMap (·.2.bytecodeMembers) ++
    full.bigintClasses.flatMap (·.recordMembers)

/-- **The parameter kinds of a crossing family**: its cycle mirrors, the store's protection
weight, its record point, its bound and its base mirrors.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups` -/
def crossingParameters (full : FullShape) (family : Spec.StraddleFamily)
    (records : ℕ) : List GroupKind :=
  [.linear full.base.cycleMirrors, .linear (decide (family = .store)).toNat, .point records,
    .linear 1, .linear full.base.baseMirrors]

/-- **The ledger's port families in key order**, each with its parameter kinds and its members:
the Keccak partitions and the Xbigint classes, then the crossing families.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
def portFamilyRows (full : FullShape) : List (List GroupKind × List (List ℕ)) :=
  full.ports.map (fun port => (port.2.parameters, port.2.members)) ++
    full.base.crossings.map fun crossing =>
      (crossingParameters full crossing.1 crossing.2,
        Ledger.Epoch1.crossingMembers full.base.cycleDigits full.base.baseDigits
          crossing.1 crossing.2)

/-- The degree lists of member shapes. -/
abbrev memberDegrees (shapes : List Hosted.MemberShape) : List (List ℕ) :=
  shapes.map fun m => List.ofFn m.degrees

section Laws

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}

/-- **The add-on claims host the shape's members before the ports.** Every add-on's claims in
Rust's order, with the binary record member among its product add-on's claims, have the full
shape's Keccak early, M record, product and Xbigint record degree lists.

Proved for the add-on claims of a shape with no Keccak and no Xbigint record
(`addonMembersOf_products`, used by `shapePortBatch`). Unproved with a Keccak or Xbigint record:
the Keccak early claims are supplied (`XkeccakPart`), but no result identifies them and the
Xbigint record members with the full inventory, and Lean has no Xbigint record claims among the
add-on parts.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the hosts before the ports) -/
def AddonMembersOf (full : FullShape) (A : AddonClaims (O := O) cfg (BytecodeStatement host)) :
    Prop :=
  memberDegrees A.precedingShapes = addonMembers full

/-- **The port contracts are the shape's port families.** The listed families, in order, draw as
many parameters as the ledger's families and host members with their degree lists.

Proved for the crossing contracts of a shape with no Keccak and no Xbigint record
(`portFamiliesOf_crossings`, used by `shapePortBatch`). Unproved with a Keccak or Xbigint
record: Lean has no Keccak or Xbigint port contract yet.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
def PortFamiliesOf (full : FullShape)
    (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId) :
    Prop :=
  ids.map (fun id => ((contracts id).drawCount, memberDegrees (contracts id).shapes)) =
    (portFamilyRows full).map fun row => (groupDrawCount row.1, row.2)

/-- **With no record member, the add-on claims host the shape's members before the ports
exactly when every add-on's own claims, in Rust's order, have them.** -/
theorem addonMembersOf_iff_of_none (full : FullShape)
    (A : AddonClaims (O := O) cfg (BytecodeStatement host)) (none : A.record = none) :
    AddonMembersOf full A ↔
      memberDegrees (Schedule.bytecodeAddons.flatMap A.shapes) = addonMembers full := by
  rw [AddonMembersOf, A.precedingShapes_of_none none]

end Laws

/-! ### The ledger's counts per family -/

theorem coordinates_shiftRelations (offset : ℕ) (groups : List ChallengeGroup) :
    coordinates (Ledger.Full.shiftRelations offset groups) = coordinates groups := by
  simp only [coordinates, Ledger.Full.shiftRelations, List.map_map]
  rfl

/-- **Groups in numbered relations draw the sum of their counts**, when a family's count does not
depend on its relation. -/
theorem coordinates_zipIdx_flatMap {α : Type} (g : α × ℕ → List ChallengeGroup)
    (count : α → ℕ) (h : ∀ a r, coordinates (g (a, r)) = count a) :
    ∀ (l : List α) (n : ℕ), coordinates ((l.zipIdx n).flatMap g) = (l.map count).sum
  | [], _ => rfl
  | a :: l, n => by
    rw [List.zipIdx_cons, List.flatMap_cons, coordinates_append, h,
      coordinates_zipIdx_flatMap g count h l (n + 1), List.map_cons, List.sum_cons]

/-- Kinds in one relation draw the sum of their lengths. -/
theorem coordinates_flatMap_group (kinds : List GroupKind) (relation : ℕ) :
    coordinates (kinds.flatMap (group · relation)) = groupDrawCount kinds := by
  induction kinds with
  | nil => rfl
  | cons kind kinds ih =>
    rw [List.flatMap_cons, coordinates_append, coordinates_group, ih]
    simp only [groupDrawCount, List.map_cons, List.sum_cons]

/-- **The ledger's port parameters draw the sum of the families' draws.**
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::parameter_groups` -/
theorem coordinates_portGroups (full : FullShape) :
    coordinates full.portGroups =
      ((portFamilyRows full).map fun row => groupDrawCount row.1).sum := by
  rw [FullShape.portGroups, coordinates_append, coordinates_shiftRelations,
    Ledger.Epoch1.ReplayShape.portGroups,
    coordinates_zipIdx_flatMap _ (fun port => groupDrawCount port.2.parameters)
      (fun port r => coordinates_flatMap_group port.2.parameters r),
    coordinates_zipIdx_flatMap _ (fun c => groupDrawCount (crossingParameters full c.1 c.2))
      (fun ⟨_, _⟩ _ => by
        simp only [coordinates_append, coordinates_group, crossingParameters, groupDrawCount,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          Nat.add_assoc])]
  simp only [portFamilyRows, List.map_append, List.sum_append, List.map_map, Function.comp_def]

/-- **The ledger's bytecode members are the members before the ports, then each port family's.** -/
theorem bytecodeMembers_eq (full : FullShape) :
    full.bytecodeMembers = addonMembers full ++ (portFamilyRows full).flatMap (·.2) := by
  simp only [FullShape.bytecodeMembers, addonMembers, portFamilyRows, List.flatMap_append,
    List.flatMap_map, List.append_assoc]

/-! ### The port batch of a full shape -/

/-- **The port batch of a full shape.** The fields are those of `Schedule.PortBatchStage`, with
the native claim of the bytecode batch (`bytecodeNativeShape`) and, for the column draw, whether
the shape's program is committed. The two laws tie the add-on claims and the port contracts to
the shape's members and parameter draws.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the
`prepare_ports_stream` call),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` -/
structure FullPortBatch (full : FullShape) (I : Type) (B : OracleBundle) (σ : Type) where
  /-- The binary view of the committed oracles. -/
  view : BinaryView B
  /-- The wire of the binary segment's outer batch. -/
  outerSpec : OracleProtocolSpec
  /-- The wire of the binary segment's join. -/
  joinSpec : OracleProtocolSpec
  /-- The wire of the binary segment. -/
  spec : OracleProtocolSpec
  /-- The digit pointer of the record draw. -/
  digits : DigitPointer B view.logT
  /-- Whether the records carry writes. -/
  writes : Bool
  /-- The bytecode configuration: which add-ons are on. -/
  cfg : Bytecode.Configuration
  /-- The binary segment that hands the batch its statement. -/
  binary : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec
  /-- The add-ons' claims, in Rust's order. -/
  addons : AddonClaims (O := B) cfg (BytecodeStatement binary)
  /-- The contract of each port family. -/
  contracts : PortId → PortFamilyContract B (BytecodeStatement binary)
  /-- The port families of the batch, in key order. -/
  ids : List PortId
  /-- The program table has at least two rows, so the address window is nonempty. -/
  bytecode : 0 < full.base.logKBytecode
  /-- The native bytecode claim at each statement. -/
  native : BytecodeStatement binary → Hosted.NativePart B (bytecodeNativeShape full bytecode)
  /-- The target of the native claim at each statement. -/
  nativeTargets : BytecodeStatement binary → Fin 1 → F128
  /-- The batch's statement at an instance, from the earlier stages' value. -/
  stmtOf : I → σ → BytecodeStatement binary
  /-- The value passed on after the batch and the column point of a committed program. -/
  merge : σ → ScheduledPortBatchOutput addons contracts ids full.base.committed
    (shape := bytecodeNativeShape full bytecode) → σ
  /-- The add-on claims host the shape's members before the ports. -/
  addon_members : AddonMembersOf full addons
  /-- The port contracts are the shape's port families. -/
  port_families : PortFamiliesOf full contracts ids

namespace FullPortBatch

variable {full : FullShape} {I : Type} {B : OracleBundle} {σ : Type}
  (d : FullPortBatch full I B σ)

/-- **The port batch of a full shape as a schedule stage.** -/
def toStage : Schedule.PortBatchStage I B σ where
  view := d.view
  outerSpec := d.outerSpec
  joinSpec := d.joinSpec
  spec := d.spec
  digits := d.digits
  writes := d.writes
  cfg := d.cfg
  binary := d.binary
  addons := d.addons
  contracts := d.contracts
  ids := d.ids
  shape := bytecodeNativeShape full d.bytecode
  native := d.native
  nativeTargets := d.nativeTargets
  committed := full.base.committed
  stmtOf := d.stmtOf
  merge := d.merge

/-- **The port batch of a full shape has the ledger's shape**: the ledger's port draws, one
native claim over the bytecode address, the ledger's members in host order, and the column draw
exactly for a committed program. -/
theorem portBatchHasShape : PortBatchHasShape full d.toStage where
  draws := by
    have sums := congrArg (fun l => (l.map Prod.fst).sum) d.port_families
    simp only [List.map_map, Function.comp_def] at sums
    rw [coordinates_portGroups, ← sums]
    rfl
  claims := rfl
  rounds := rfl
  members := by
    have lists := congrArg (fun l => l.flatMap Prod.snd) d.port_families
    simp only [List.flatMap_map] at lists
    rw [bytecodeMembers_eq, ← d.addon_members, ← lists, List.map_append]
    simp only [toStage, portShapes, List.map_flatMap]
  committed := rfl

/-- **The scheduled port batch of a full shape is exactly priced** by the rows of the port
parameters and the batch, for both kinds of program, with no shape premise.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:225-230`
(`draw_parameters`),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1116-1118` (`static_columns`) -/
theorem scheduledPortBatch_exactlyPricedBy :
    ExactlyPricedBy (FullShape.stageRows full .portParameters ++
        FullShape.stageRows full .memoryBytecode)
      (Schedule.scheduledPortBatchSpec d.addons d.contracts d.ids full.base.committed
        (shape := bytecodeNativeShape full d.bytecode)) :=
  Full.scheduledPortBatch_exactlyPricedBy full d.toStage d.portBatchHasShape

/-- **With no record member, the shape's members before the ports are the add-ons' own claims**,
in Rust's order: the batch hosts no product member.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape` -/
theorem addonMembers_of_none (none : d.addons.record = none) :
    memberDegrees (Schedule.bytecodeAddons.flatMap d.addons.shapes) = addonMembers full :=
  (addonMembersOf_iff_of_none full d.addons none).1 d.addon_members

/-- **With no record member, the scheduled port batch of a full shape is exactly priced** by the
rows of the port parameters and the batch, with the wire written over the add-ons' own shapes,
for both kinds of program. -/
theorem scheduledPortBatch_exactlyPricedBy_of_none (none : d.addons.record = none) :
    ExactlyPricedBy (FullShape.stageRows full .portParameters ++
        FullShape.stageRows full .memoryBytecode)
      (noRecordPortBatchSpec d.toStage) :=
  Full.scheduledPortBatch_exactlyPricedBy_of_none full d.toStage d.portBatchHasShape none

end FullPortBatch

end BinaryJoltQed.Piop.Composition.Full
