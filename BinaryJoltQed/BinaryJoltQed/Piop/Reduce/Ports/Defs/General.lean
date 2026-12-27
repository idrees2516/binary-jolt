import BinaryJoltQed.Piop.Hosted.Defs.Protocol
import BinaryJoltQed.Piop.Ledger.Defs
import BinaryJoltQed.Spec.Defs.PortId
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Protocol

/-!
# The port reduction over named port families

Batch `reduce.ports` draws the late parameters of every occupied port family in one vector.
It then hosts the members of each family after the earlier members, in key order. The first
member of each family sends the family's fields once, and every terminal of the family reads
that block. This file states the batch over any list of `PortId`s. The straddle families enter
through the contracts of `Reduce.Ports.Defs.Epoch1.Contracts`.

A family enters through a *port-family contract*. The contract gives the challenge groups of its
draws, the member shapes, the length of the packet point, and the hosted claims at a statement
and at the family's own slice of the draw vector. The groups fix the number of draws, and the
slice has exactly that many entries. So no family reads another family's draws. The batch adds
up the draws, places each family's slice and first member, and runs one host.

The layout is the one of Rust for a list without repeats, such as the occupied families in key
order. A repeated name would count its draws twice but read the first slice and block twice.

## Main definitions

* `PortFamilyContract`, `groupDrawCount`: what a port family provides to the batch.
* `drawCount`, `drawOffset`, `firstMember`, `portShapes`: the layout of the batch.
* `portClaims`, `hostMembers`, `hostTargets`: the hosted claims of all families.
* `drawSpec`, `drawProtocol`, `drawLoss`: the parameter phase.
* `PortOutput`, `portOutput`, `portProtocolSpec`, `portProtocol`: the batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.General

open scoped Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor FreeM Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId)

/-- **The number of draws of a list of challenge groups**: the sum of the group lengths.

`crates/binary-jolt-verifier/src/grinding/phase.rs::ChallengeGroup` -/
def groupDrawCount (groups : List Ledger.GroupKind) : ℕ :=
  (groups.map Ledger.GroupKind.len).sum

/-- **What a port family provides to the port reduction.** A family has fixed challenge groups
and a fixed list of member shapes. At a statement and at its own draws it gives one hosted claim
per shape. The first member sends the family's fields.

Read `S` as the statement type of the batch, shared by all families. In `claims statement
slice first`, `slice i` is the family's `i`-th draw. The slice has one entry per drawn group
element, so a family reads only its own draws. The number `first` is the index of the family's
first member among all hosted members. Each terminal reads the field block at that index. The
field `claims_shapes` says the draws never change the transcript shape.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::family_checks` -/
structure PortFamilyContract (O : OracleBundle) (S : Type) where
  /-- The challenge groups of the family's draws, in draw order. -/
  parameterGroups : List Ledger.GroupKind
  /-- The window, degrees, output count and deferral of each member, in host order. -/
  shapes : List Hosted.MemberShape
  /-- The number of trailing host coordinates in the family's packet point. -/
  pointBits : ℕ
  /-- The hosted claims at a statement, the family's draws and its first member index. -/
  claims : S → (Fin (groupDrawCount parameterGroups) → F128) → ℕ → List (HostedClaim O)
  /-- The claims have the listed shapes, whatever the statement and the draws. -/
  claims_shapes : ∀ statement slice first, claimShapes (claims statement slice first) = shapes

variable {O : OracleBundle} {S : Type}

/-- **The number of late draws of a family**: the length of its challenge groups. -/
abbrev PortFamilyContract.drawCount (contract : PortFamilyContract O S) : ℕ :=
  groupDrawCount contract.parameterGroups

/-- **The number of fields a family sends**: the output count of its first member, and zero for
a family without members.

Only the first member has outputs in today's families. The batch reads the family's fields
from the first member's block.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::family_checks` -/
def PortFamilyContract.fieldCount (contract : PortFamilyContract O S) : ℕ :=
  match contract.shapes with
  | [] => 0
  | first :: _ => first.outputCount

/-- **A family without draws or members.** It stands for a family that a list never contains,
such as Keccak in a Zicclsm-only batch.

The contract is total in `PortId`, so every name needs some value. This one adds nothing to
the batch. -/
def idleContract : PortFamilyContract O S where
  parameterGroups := []
  shapes := []
  pointBits := 0
  claims _ _ _ := []
  claims_shapes _ _ _ := rfl

section Batch

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)

/-- **The member shapes of the batch**: the shapes of each family in list order.

Read `contracts id` as the contract of family `id`, and `ids` as the occupied families in key
order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
def portShapes : List Hosted.MemberShape :=
  ids.flatMap fun id => (contracts id).shapes

/-- **The number of late draws of the batch**: the sum of the draws of the listed families.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def drawCount : ℕ :=
  (ids.map fun id => (contracts id).drawCount).sum

/-- The late draws of the batch as one vector, the families in list order. -/
abbrev Draws : Type := Fin (drawCount contracts ids) → F128

/-- The draw at a position, and zero past the end. -/
def drawOf (draws : Draws contracts ids) (index : ℕ) : F128 :=
  if h : index < drawCount contracts ids then draws ⟨index, h⟩ else 0

/-- **A family's draw at a position**, and zero past the family's draws. -/
def sliceAt {n : ℕ} (slice : Fin n → F128) (index : ℕ) : F128 :=
  if h : index < n then slice ⟨index, h⟩ else 0

/-- **The position of a family's first draw**: the draws of the families before it in the list.

Read `ids.takeWhile (· != id)` as the families listed before `id`. In a list without repeats,
these are exactly the earlier families.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def drawOffset (id : PortId) : ℕ :=
  ((ids.takeWhile (· != id)).map fun earlier => (contracts earlier).drawCount).sum

/-- **The draws of one family**, read from the whole vector at the family's offset. The slice has
the family's own number of draws, so it ends where the next family's draws start.

Read `read` as the draw vector extended by zero, such as `drawOf contracts ids draws`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def familyDraws (read : ℕ → F128) (id : PortId) : Fin (contracts id).drawCount → F128 :=
  fun index => read (drawOffset contracts ids id + index.val)

/-- **The index of a family's first member among all hosted members.** The `preceding` earlier
members come first, then the members of the families before it.

The batch reads the family's fields from the output block at this index.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
def firstMember (preceding : ℕ) (id : PortId) : ℕ :=
  preceding + ((ids.takeWhile (· != id)).map fun earlier => (contracts earlier).shapes.length).sum

/-- **The hosted claims of the batch**: the earlier claims, then each family's claims in list
order. Each family sees its own draws and the index of its first member.

Read `read` as the draw vector extended by zero. The earlier claims `preceding` are the
record members that run in the same host.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::family_checks` -/
def portClaims (statement : S) (read : ℕ → F128) (preceding : List (HostedClaim O)) :
    List (HostedClaim O) :=
  preceding ++ ids.flatMap fun id =>
    (contracts id).claims statement (familyDraws contracts ids read id)
      (firstMember contracts ids preceding.length id)

/-- The shapes of one family's claims as a list map. -/
theorem claims_map_shape (id : PortId) (statement : S)
    (slice : Fin (contracts id).drawCount → F128) (first : ℕ) :
    ((contracts id).claims statement slice first).map HostedClaim.shape =
      (contracts id).shapes :=
  (contracts id).claims_shapes statement slice first

/-- **The draws change the claims but not the transcript shape.** The shapes are the earlier
shapes followed by `portShapes`. -/
theorem portClaims_shapes (statement : S) (read : ℕ → F128) (preceding : List (HostedClaim O)) :
    claimShapes (portClaims contracts ids statement read preceding) =
      claimShapes preceding ++ portShapes contracts ids := by
  simp only [portClaims, claimShapes, List.map_append, List.map_flatMap, claims_map_shape,
    portShapes]

/-- The members of the batch, indexed by the fixed host shape. -/
def hostMembers (statement : S) (read : ℕ → F128) (preceding : List (HostedClaim O)) :
    Hosted.HostedMembers O (claimShapes preceding ++ portShapes contracts ids) :=
  portClaims_shapes contracts ids statement read preceding ▸
    claimMembers (portClaims contracts ids statement read preceding)

/-- **One target per host coefficient**: the native targets first, then the earlier claims, then
the port claims.

`crates/binary-jolt-verifier/src/stages/engine.rs::verify` -/
def hostTargets {shape : Hosted.NativeShape} (statement : S) (read : ℕ → F128)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128) :
    Fin (shape.claimCount + (claimShapes preceding ++ portShapes contracts ids).length) → F128 :=
  portClaims_shapes contracts ids statement read preceding ▸
    batchTargets (shape := shape) nativeTargets (portClaims contracts ids statement read preceding)

/-- **The parameter phase**: one challenge with every late draw, or nothing without a family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def drawSpec : OracleProtocolSpec :=
  if ids.isEmpty then OracleProtocolSpec.done
  else OracleProtocolSpec.challenge (Draws contracts ids) OracleProtocolSpec.done

instance drawUniform : Choreo.HasUniformChallenges (drawSpec contracts ids) := by
  unfold drawSpec
  split <;> infer_instance

/-- **Draw the late parameters** without changing the oracles. An empty list outputs zeroes.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def drawProtocol :
    Choreo.OracleScript Unit O (Draws contracts ids) O (drawSpec contracts ids) Unit Unit := by
  unfold drawSpec
  split
  · exact protocol
      input _statement, oracles data
      output (fun _ => 0 : Draws contracts ids), oracles data
  · exact protocol
      input _statement, oracles data
      verifier sends challenge draws : Draws contracts ids
      output draws, oracles data

/-- **The loss of the parameter phase** in the challenge ledger: one relation per family with its
challenge groups, and zero without a family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::parameter_groups` -/
def drawLoss : ℕ :=
  if ids.isEmpty then 0
  else Ledger.phaseLoss (Ledger.parameterGroups (ids.map fun id => (contracts id).parameterGroups))

/-- **The data the next stage reads from the batch.** -/
structure PortOutput where
  /-- The vector drawn before the batch. -/
  draws : Draws contracts ids
  /-- All host challenges in round order. -/
  hostPoint : List F128
  /-- The fields of each listed family. Unlisted families have zeroes. -/
  fields : (id : PortId) → Fin (contracts id).fieldCount → F128

/-- The family's packet point: its `pointBits` trailing coordinates of the host point. -/
def PortOutput.point {contracts : PortId → PortFamilyContract O S} {ids : List PortId}
    (out : PortOutput contracts ids) (id : PortId) : Fin (contracts id).pointBits → F128 :=
  Hosted.tailPoint (contracts id).pointBits
    (Hosted.pointOfChallenges out.hostPoint.length out.hostPoint)

/-- **Extract each listed family's fields** from the block of its first member.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
def portOutput {shape : Hosted.NativeShape} (draws : Draws contracts ids)
    (preceding : List (HostedClaim O))
    (out : Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids)) :
    PortOutput contracts ids where
  draws := draws
  hostPoint := List.ofFn out.1
  fields id index :=
    if id ∈ ids then
      ((List.ofFn fun i => List.ofFn (out.2.2.2.1 i)).getD
        (firstMember contracts ids preceding.length id) []).getD index.val 0
    else 0

/-- The parameter phase, then one host over the earlier and the port members. -/
abbrev portProtocolSpec (nativeShape : Hosted.NativeShape) (preceding : List Hosted.MemberShape) :
    OracleProtocolSpec :=
  FreeM.append (drawSpec contracts ids) fun _ =>
    FreeM.append (Hosted.hostProtocolSpec nativeShape (preceding ++ portShapes contracts ids))
      fun _ => OracleProtocolSpec.done

/-- **The port reduction over a list of port families.**

1. The verifier draws the late parameters of all listed families as one vector.
2. One host runs the native claims, the earlier claims and every family's claims.
3. The verifier rejects if a port terminal deferred its final claim.

The output keeps the host result and the packet with each family's fields.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
def portProtocol {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128) :
    Choreo.OracleScript S O (PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ portShapes contracts ids)) O
      (portProtocolSpec contracts ids shape (claimShapes preceding)) Unit Unit :=
  protocol
    input statement
    run draws, oracles _first : O ← fun _ => drawProtocol contracts ids ()
    run result, oracles data : O ← fun _ =>
      Hosted.hostProtocol native
        (hostMembers contracts ids statement (drawOf contracts ids draws) preceding)
        (hostTargets (shape := shape) contracts ids statement (drawOf contracts ids draws)
          preceding nativeTargets)
    verifier checks "port terminal has no deferred claim" : result.2.2.2.2.isNone
    output (portOutput contracts ids draws preceding result, result), oracles data

end Batch

end BinaryJoltQed.Piop.Reduce.Ports.General
