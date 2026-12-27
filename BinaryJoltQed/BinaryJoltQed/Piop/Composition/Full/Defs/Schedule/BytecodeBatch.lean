import BinaryJoltQed.Piop.Binary.Defs.HostedBytecode
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Members

/-!
# The members of the scheduled `memory.bytecode` batch

## What the schedule states today

The full schedule runs `memory.bytecode` as the host stage `Stage.memoryBytecode`. Its protocol
is the host's field `HostBatches.bytecode` (`Schedule/Compose.lean`). That field is either the
port batch (`BytecodeStage.ports`) or any plain step (`BytecodeStage.plain`). A host with the
port batch runs it by construction (`Schedule/PortBatchStage.lean`). The epoch-1 hosts give the
plain empty step. `Schedule/Parity.lean`, `Schedule/Unreserved.lean` and `PlainVerifier.lean`
run today's bytecode batch inside their closing script instead.

The add-ons reach the batch through the slot `SlotContents.bytecodeMembers`
(`Interface/Slots.lean`). Each add-on gives a list of hosted claims, and a disabled add-on gives
none. The honest run asks each claim to be true (`HonestAddonPasses`). No law ties these lists to
the host's step, and nothing fixes their order. `Stage.members .memoryBytecode` lists Rust's
order of the contributors, as a table only.

The binary segments state the batch on their own side, as `BinaryHost.BytecodeBatch`. Its output
language is a field. `BinaryHost.BytecodeBatch.HostedOutput` says that it is the hosted output
language of some native part and some members, with the record member among them.

## What this file adds

Rust's batch hosts the native bytecode claim, then the Keccak members, the integer record of M,
the binary product records (GF before CL), the Xbigint records, then the port members.
`ScheduledBytecodeOutput` says that the batch's output language is the hosted output language of
exactly that list. Each add-on's claims come from its own list, and disabled add-ons give none.
One claim of a binary product add-on is the record member of the binary segment. The member
shapes depend only on the add-on, not on the batch's output, as in Rust.

## Main definitions

* `bytecodeAddons`: the add-ons whose members precede the ports, in Rust's order.
* `scheduledClaims`, `scheduledShapes`: the hosted claims and their shapes in that order.
* `castMembers`, `scheduledMembers`: those claims as the member vector of a fixed shape list.
* `ScheduledBytecodeOutput`: the batch's output language is that of the scheduled members.

## Main results

* `bytecodeAddons_contributors`: the order agrees with `Stage.members .memoryBytecode`.
* `scheduledClaims_shapes`: the claims have the scheduled shapes.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost RecordReduction)
open BinaryJoltQed.Piop.Hosted (NativeShape MemberShape NativePart HostedMember HostedMembers
  HostOutput hostOutputLanguage)
open BinaryJoltQed.Piop.Reduce.Ports (HostedClaim claimShapes claimMembers)

/-- **The add-ons whose members `memory.bytecode` hosts before the ports**, in Rust's order:
Xkeccak, M, Xgf128, Zbc, Xbigint. Zicclsm adds members only through the port families.

Xgf128 comes before Zbc because Rust lists the GF product before the CL product.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
def bytecodeAddons : List Addon :=
  [.xkeccak, .m, .xgf128, .zbc, .xbigint]

/-- **The contributor of each add-on** in the table `Stage.members`. Zicclsm contributes its
crossing families. -/
def Addon.contributor : Addon → Contributor
  | .m => .m
  | .zicclsm => .crossing
  | .zbc => .cl
  | .xgf128 => .gf
  | .xkeccak => .keccak
  | .xbigint => .xbigint

/-- **The order of `bytecodeAddons` is the order of the stage table.** The add-ons' contributors,
then the port families, are the contributors of `memory.bytecode`. -/
theorem bytecodeAddons_contributors :
    bytecodeAddons.map Addon.contributor ++ [.ports] = Stage.members .memoryBytecode :=
  rfl

variable {O : OracleBundle}

/-- **The hosted claims of `memory.bytecode`, in Rust's order.** Each add-on of
`bytecodeAddons` gives its claims `memberOf a`, one add-on after another. The port claims
`ports` come last.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the port members) -/
def scheduledClaims (memberOf : Addon → List (HostedClaim O)) (ports : List (HostedClaim O)) :
    List (HostedClaim O) :=
  bytecodeAddons.flatMap memberOf ++ ports

/-- **The member shapes of `memory.bytecode`, in Rust's order.** Each add-on has the shapes
`addonShapes a`. The port shapes `portShapes` come last. -/
def scheduledShapes (addonShapes : Addon → List MemberShape) (portShapes : List MemberShape) :
    List MemberShape :=
  bytecodeAddons.flatMap addonShapes ++ portShapes

/-- **The scheduled claims have the scheduled shapes**, when each add-on's claims and the port
claims have their fixed shapes. -/
theorem scheduledClaims_shapes {memberOf : Addon → List (HostedClaim O)}
    {ports : List (HostedClaim O)} {addonShapes : Addon → List MemberShape}
    {portShapes : List MemberShape} (hm : ∀ a, claimShapes (memberOf a) = addonShapes a)
    (hp : claimShapes ports = portShapes) :
    claimShapes (scheduledClaims memberOf ports) = scheduledShapes addonShapes portShapes := by
  simp only [claimShapes] at hm hp
  simp only [scheduledClaims, scheduledShapes, claimShapes, List.map_append, List.map_flatMap,
    hm, hp]

/-- **A list of claims as the member vector of a fixed shape list.** The claims have the shapes
`shapes` (`h`). The vector's members are the claims' members, in order. -/
def castMembers (claims : List (HostedClaim O)) {shapes : List MemberShape}
    (h : claimShapes claims = shapes) : HostedMembers O shapes :=
  h ▸ claimMembers claims

/-- **The members of `memory.bytecode`** at the fixed scheduled shapes. They are the members of
`scheduledClaims memberOf ports`. -/
def scheduledMembers {memberOf : Addon → List (HostedClaim O)} {ports : List (HostedClaim O)}
    {addonShapes : Addon → List MemberShape} {portShapes : List MemberShape}
    (hm : ∀ a, claimShapes (memberOf a) = addonShapes a) (hp : claimShapes ports = portShapes) :
    HostedMembers O (scheduledShapes addonShapes portShapes) :=
  castMembers (scheduledClaims memberOf ports) (scheduledClaims_shapes hm hp)

variable {view : BinaryView O}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec} [Choreo.HasUniformChallenges bytecodeSpec]
  {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec}

/-- **The record reduction of the binary segment at the batch's output `w`.** It is built at
the outer endpoint and the gather draw that `w` reports. -/
abbrev recordAt (batch : host.BytecodeBatch digits writes)
    (sigma : host.Output → Fin view.logRecords → F128) (lambdas : host.Output → Fin 5 → F128)
    (w : host.Output) : RecordReduction O :=
  view.records digits writes (host.endpoint (batch.report w).1) (sigma w) (lambdas w)

/-- **The record member of the binary segment at the batch's output `w`**, at the join's points
that `w` reports and at the record draw `draws w`.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordCheck` -/
abbrev recordMemberAt (batch : host.BytecodeBatch digits writes)
    (sigma : host.Output → Fin view.logRecords → F128) (lambdas : host.Output → Fin 5 → F128)
    (draws : (w : host.Output) → Fin (recordAt batch sigma lambdas w).drawCount → F128)
    (w : host.Output) : HostedMember O (recordAt batch sigma lambdas w).shape :=
  (recordAt batch sigma lambdas w).member (host.bitPoint (batch.report w).2)
    (host.cyclePoint (batch.report w).2) (host.writePoint (batch.report w).2) (draws w)

/-- **The bytecode batch's output language is the scheduled one.** The batch hosts the native
part, then each add-on's claims in Rust's order, then the port claims. One claim of a binary
product add-on is the record member of the binary segment.

How to read it: at the batch's output `w`, `memberOf w a` are the claims of the add-on `a`, and
`ports w` the port claims. `hosted w` is the host output named by `w`. The record member is
claim `slot` of the add-on `product`. The add-ons `before` precede `product` in Rust's order.

Why each field is there.
* `off`: a disabled add-on hosts no claim. The add-on slots give this
  (`ExtensionSlots.disabled_empty`).
* `memberOf_shapes`, `ports_shapes`: the shapes depend on the add-on only. Rust fixes them
  before the batch's draws, so the transcript's shape is fixed.
* `language_eq`: the batch's output language is the hosted output language of these members.
* `binary`, `split`: the record member's add-on is a binary product add-on, at its place in
  Rust's order.
* `slot_lt`, `window_eq`: the record member's shape has the record cube as its window.
* `record_claim`: claim `slot` of that add-on is the record member, with some target.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:191-196` (the members in
field order) and `:208` (`memory_bytecode::verify::verify`),
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` (the output values absorbed) -/
structure ScheduledBytecodeOutput (cfg : Bytecode.Configuration)
    (batch : host.BytecodeBatch digits writes)
    (sigma : host.Output → Fin view.logRecords → F128) (lambdas : host.Output → Fin 5 → F128)
    (draws : (w : host.Output) → Fin (recordAt batch sigma lambdas w).drawCount → F128) where
  /-- The shape of the native part. -/
  shape : NativeShape
  /-- The native part at each output. -/
  native : host.Output → NativePart O shape
  /-- The member shapes of each add-on. -/
  addonShapes : Addon → List MemberShape
  /-- The member shapes of the port families. -/
  portShapes : List MemberShape
  /-- The hosted claims of each add-on at each output. -/
  memberOf : host.Output → Addon → List (HostedClaim O)
  /-- The hosted claims of the port families at each output. -/
  ports : host.Output → List (HostedClaim O)
  /-- A disabled add-on hosts no claim. -/
  off : ∀ w a, a.enabled cfg = false → memberOf w a = []
  /-- Each add-on's claims have its fixed shapes. -/
  memberOf_shapes : ∀ w a, claimShapes (memberOf w a) = addonShapes a
  /-- The port claims have their fixed shapes. -/
  ports_shapes : ∀ w, claimShapes (ports w) = portShapes
  /-- The host output named by the batch's output. -/
  hosted : host.Output → HostOutput shape (scheduledShapes addonShapes portShapes)
  /-- The batch's output language is the hosted output language of the scheduled members. -/
  language_eq : ∀ w (data : O.Data),
    (w, data) ∈ batch.outputLanguage ↔
      (hosted w, data) ∈ hostOutputLanguage (native w)
        (scheduledMembers (memberOf_shapes w) (ports_shapes w))
  /-- The add-on whose claims hold the record member. -/
  product : Addon
  /-- The record member's add-on is a binary product add-on. -/
  binary : product = .zbc ∨ product = .xgf128
  /-- The add-ons before `product` in Rust's order. -/
  before : List Addon
  /-- The add-ons after `product` in Rust's order. -/
  after : List Addon
  /-- `product` sits between `before` and `after` in Rust's order. -/
  split : bytecodeAddons = before ++ product :: after
  /-- The position of the record member among the claims of `product`. -/
  slot : ℕ
  /-- The position is one of the add-on's members. -/
  slot_lt : slot < (addonShapes product).length
  /-- The record member's window is the record cube. -/
  window_eq : ((addonShapes product)[slot]'slot_lt).windowLength = view.logRecords
  /-- Claim `slot` of `product` is the record member, with some target. -/
  record_claim : ∀ w, ∃ (lt : slot < (memberOf w product).length) (target : F128),
    (memberOf w product)[slot]'lt =
      ⟨(recordAt batch sigma lambdas w).shape, recordMemberAt batch sigma lambdas draws w, target⟩

end BinaryJoltQed.Piop.Composition.Full.Schedule
