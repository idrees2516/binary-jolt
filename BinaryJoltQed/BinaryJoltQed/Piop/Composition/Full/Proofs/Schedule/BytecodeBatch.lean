import BinaryJoltQed.Piop.Binary.Proofs.HostedSplit
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.BytecodeBatch
import BinaryJoltQed.Piop.Composition.Full.Interface.Slots

/-!
# The scheduled `memory.bytecode` batch has the hosted output language

`ScheduledBytecodeOutput` says that the bytecode batch hosts the native part, each enabled
add-on's claims in Rust's order, then the port claims. This file turns that fact into the
`BinaryHost.BytecodeBatch.HostedOutput` that the binary segments take. The record member sits
after the claims of the add-ons before its own, at its slot among its add-on's claims.

## Main definitions

* `ScheduledBytecodeOutput.recordIndex`: the record member's position among all members.
* `ScheduledBytecodeOutput.toHostedOutput`: the scheduled batch's hosted output language.

## Main results

* `scheduledClaims_eq_enabled`: the scheduled claims are the enabled add-ons' claims in Rust's
  order, then the port claims.
* `ScheduledBytecodeOutput.recordReadsSplit`: the scheduled batch's output claims split into the
  record member's reads and the rest.
* `bytecodeMembers_of_disabled`: a disabled add-on's slot hosts no claim in `memory.bytecode`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (MemberShape HostedMember)
open BinaryJoltQed.Piop.Reduce.Ports (HostedClaim claimShapes claimMembers)

/-- **Entry `n + i` of a joined list is entry `i` of one block.** The list joins the blocks
`f x` over `before ++ a :: after`, then `tail`. If the blocks before `a` have `n` entries, entry
`n + i` is entry `i` of `f a`. -/
theorem getElem?_flatMap_split {α β : Type _} (f : α → List β) (before after : List α) (a : α)
    (tail : List β) {n i : ℕ} (hn : (before.flatMap f).length = n) (hi : i < (f a).length) :
    ((before ++ a :: after).flatMap f ++ tail)[n + i]? = (f a)[i]? := by
  subst hn
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.append_assoc,
    List.getElem?_append_left hi]

/-- **Disabled add-ons add nothing to a join.** If every disabled add-on gives the empty list,
joining over a list of add-ons equals joining over its enabled add-ons. -/
theorem flatMap_filter_enabled {β : Type _} (cfg : Bytecode.Configuration)
    (memberOf : Addon → List β) (off : ∀ a, a.enabled cfg = false → memberOf a = [])
    (l : List Addon) :
    l.flatMap memberOf = (l.filter (·.enabled cfg)).flatMap memberOf := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : a.enabled cfg
    · simp [h, off a h, ih]
    · simp [h, ih]

variable {O : OracleBundle}

/-- **The scheduled claims are the enabled add-ons' claims in Rust's order, then the ports.**
The premise `off` says that a disabled add-on hosts no claim, as the add-on slots give. -/
theorem scheduledClaims_eq_enabled (cfg : Bytecode.Configuration)
    (memberOf : Addon → List (HostedClaim O)) (ports : List (HostedClaim O))
    (off : ∀ a, a.enabled cfg = false → memberOf a = []) :
    scheduledClaims memberOf ports =
      (bytecodeAddons.filter (·.enabled cfg)).flatMap memberOf ++ ports := by
  rw [scheduledClaims, flatMap_filter_enabled cfg memberOf off bytecodeAddons]

/-- Repacking a transported member with its shape and target gives back the claim. -/
private theorem packCast (c : HostedClaim O) (s : MemberShape) (same : s = c.shape) :
    (⟨s, Eq.mpr (congrArg (HostedMember O) same) c.member, c.target⟩ : HostedClaim O) = c := by
  subst same
  rfl

/-- **Member `i` of the cast member vector is claim `i`.** With its shape and some target, it
is claim `i` of the list. -/
theorem castMembers_getElem? (claims : List (HostedClaim O)) {shapes : List MemberShape}
    (h : claimShapes claims = shapes) (i : Fin shapes.length) :
    ∃ target, claims[i.val]? = some ⟨shapes.get i, castMembers claims h i, target⟩ := by
  subst h
  have hi : i.val < claims.length := by simpa [claimShapes] using i.isLt
  refine ⟨(claims[i.val]'hi).target, ?_⟩
  rw [List.getElem?_eq_getElem hi]
  change some _ =
    some (⟨(claimShapes claims).get i, claimMembers claims i, _⟩ : HostedClaim O)
  refine congrArg some (packCast _ _ ?_).symm
  rw [List.get_eq_getElem]
  simp [claimShapes]

/-- **Members that agree up to their shape have the same outputs.** The point and the read
index are moved along the shape equation. -/
theorem outputs_of_heq {s t : MemberShape} (hs : s = t) {m : HostedMember O s}
    {n : HostedMember O t} (hm : HEq m n) (data : O.Data) (point : Fin s.windowLength → F128)
    (read : Fin s.outputCount) (hw : t.windowLength = s.windowLength)
    (hc : s.outputCount = t.outputCount) :
    m.outputs data point read =
      n.outputs data (fun j => point (Fin.cast hw j)) (Fin.cast hc read) := by
  subst hs
  cases hm
  rfl

namespace ScheduledBytecodeOutput

variable {view : BinaryView O}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec} [Choreo.HasUniformChallenges bytecodeSpec]
  {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec}
  {cfg : Bytecode.Configuration} {batch : host.BytecodeBatch digits writes}
  {sigma : host.Output → Fin view.logRecords → F128} {lambdas : host.Output → Fin 5 → F128}
  {draws : (w : host.Output) → Fin (recordAt batch sigma lambdas w).drawCount → F128}
  (S : ScheduledBytecodeOutput cfg batch sigma lambdas draws)

/-- **The record member's position among all members**: after the members of the add-ons
before its own, at its slot. -/
def recordIndex : Fin (scheduledShapes S.addonShapes S.portShapes).length :=
  ⟨(S.before.flatMap S.addonShapes).length + S.slot, by
    have := S.slot_lt
    simp only [scheduledShapes, S.split, List.flatMap_append, List.flatMap_cons,
      List.length_append]
    omega⟩

/-- The claims of the add-ons before the record member's are as many as their shapes. -/
theorem before_length (w : host.Output) :
    (S.before.flatMap (S.memberOf w)).length = (S.before.flatMap S.addonShapes).length := by
  have h : (S.before.flatMap (S.memberOf w)).map HostedClaim.shape =
      S.before.flatMap S.addonShapes := by
    rw [List.map_flatMap]
    congr 1
    funext a
    exact S.memberOf_shapes w a
  rw [← h, List.length_map]

/-- **The shape at the record member's position** is the shape of its slot. -/
theorem recordIndex_shape :
    (scheduledShapes S.addonShapes S.portShapes).get S.recordIndex =
      (S.addonShapes S.product)[S.slot]'S.slot_lt := by
  have hlt : (S.before.flatMap S.addonShapes).length + S.slot <
      (scheduledShapes S.addonShapes S.portShapes).length := S.recordIndex.isLt
  have h : (scheduledShapes S.addonShapes S.portShapes)[
      (S.before.flatMap S.addonShapes).length + S.slot]? = (S.addonShapes S.product)[S.slot]? := by
    rw [scheduledShapes, S.split]
    exact getElem?_flatMap_split _ _ _ _ _ rfl S.slot_lt
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem S.slot_lt] at h
  exact Option.some.inj h

/-- **The member at the record member's position is the record member.** Its shape is the
record reduction's shape, and the member agrees with the record member. -/
theorem record_facts (w : host.Output) :
    (scheduledShapes S.addonShapes S.portShapes).get S.recordIndex =
        (recordAt batch sigma lambdas w).shape ∧
      HEq (scheduledMembers (S.memberOf_shapes w) (S.ports_shapes w) S.recordIndex)
        (recordMemberAt batch sigma lambdas draws w) := by
  obtain ⟨lt, target, hclaim⟩ := S.record_claim w
  obtain ⟨t, hpack⟩ := castMembers_getElem? (scheduledClaims (S.memberOf w) (S.ports w))
    (scheduledClaims_shapes (S.memberOf_shapes w) (S.ports_shapes w)) S.recordIndex
  have hsplit : (scheduledClaims (S.memberOf w) (S.ports w))[
      (S.before.flatMap S.addonShapes).length + S.slot]? = (S.memberOf w S.product)[S.slot]? := by
    rw [scheduledClaims, S.split]
    exact getElem?_flatMap_split _ _ _ _ _ (S.before_length w) lt
  change (scheduledClaims (S.memberOf w) (S.ports w))[
    (S.before.flatMap S.addonShapes).length + S.slot]? = _ at hpack
  rw [hsplit, List.getElem?_eq_getElem lt, hclaim, Option.some.injEq,
    Reduce.Ports.HostedClaim.mk.injEq] at hpack
  exact ⟨hpack.1.symm, hpack.2.1.symm⟩

/-- **The scheduled batch has the hosted output language.** Its members are the scheduled
members, and the record member sits at `recordIndex`. -/
def toHostedOutput : batch.HostedOutput sigma lambdas draws where
  shape := S.shape
  shapes := scheduledShapes S.addonShapes S.portShapes
  native := S.native
  members w := scheduledMembers (S.memberOf_shapes w) (S.ports_shapes w)
  hosted := S.hosted
  record := S.recordIndex
  window_eq := by
    rw [S.recordIndex_shape]
    exact S.window_eq
  count_eq w := congrArg MemberShape.outputCount (S.record_facts w).1
  record_outputs w data point read :=
    outputs_of_heq (S.record_facts w).1 (S.record_facts w).2 data point read _ _
  language_eq := S.language_eq

/-- **The hosted members are the enabled add-ons' claims in Rust's order, then the ports.** -/
theorem toHostedOutput_claims (w : host.Output) :
    scheduledClaims (S.memberOf w) (S.ports w) =
      (bytecodeAddons.filter (·.enabled cfg)).flatMap (S.memberOf w) ++ S.ports w :=
  scheduledClaims_eq_enabled cfg (S.memberOf w) (S.ports w) (S.off w)

/-- **The scheduled batch's output claims split off the record member's reads.** The rest is the
native claims, the other members' claims and the residual claim. This is the premise `hSplit`
of the binary segment theorems.
`crates/binary-jolt-verifier/src/stages/mod.rs::append_output_values` -/
theorem recordReadsSplit :
    batch.RecordReadsSplit S.toHostedOutput.Rest sigma lambdas draws S.toHostedOutput.point
      S.toHostedOutput.values :=
  S.toHostedOutput.recordReadsSplit

end ScheduledBytecodeOutput

/-- **A disabled add-on hosts no claim in `memory.bytecode`.** This gives the field `off` of
`ScheduledBytecodeOutput` for the members that an add-on's slots supply. -/
theorem bytecodeMembers_of_disabled {H : HostObjects} (e : ExtensionSlots H) (s : Shape)
    (off : e.semantics.enabled s.configuration = false) (i : H.Instance s)
    (early : e.contents.Early s) (registered : e.contents.Registered s)
    (certified : e.contents.Certified s) (recorded : e.contents.Recorded s)
    (v : H.Draws s .bytecode) :
    e.contents.bytecodeMembers s i early registered certified recorded v = [] :=
  (e.disabled_empty s off).bytecodeMembers i early registered certified recorded v

end BinaryJoltQed.Piop.Composition.Full.Schedule
