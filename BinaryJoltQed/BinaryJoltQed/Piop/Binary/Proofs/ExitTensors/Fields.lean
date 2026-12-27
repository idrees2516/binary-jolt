import BinaryJoltQed.Piop.Binary.Proofs.PortExit.UnlistedFamilies
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.RoutedFamily

/-!
# A port family's sent fields as tensor claims

Rust turns each sent field of a port family into one tensor claim of the cycle reduction
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`).
The claim's value is the sent value, plus a public term for the stored zero records
(`value += suffix * dead`, `claims.rs::tensor_claims_with`). Its weight is fixed by the family's
geometry, the draws and the point.

This file models that step for any family and proves that true field claims give the family's
member outputs.

## How to read the model

`FieldTensors` holds a family's weights and public value terms as functions of the port packet.
Its claims are one per sent field, in field order. The Lean port contracts are abstract, so the
weights are a parameter. `FieldTensors.Reads` is the law that ties them to the contract: the
weights, summed against the committed cells, give the first member's true outputs plus the
public term.

The cycle reduction's input reads both the port packet and the host output. The field claims
read the packet, while the member facts speak of the host output. An exit output is *linked*
when its packet is the one the port reduction extracts from its host output. Every run of the
port reduction returns a linked output. `LinkedExitOutput` is the type of such outputs.

## Main statements

* `portOwner_block`: a port member owned by a family sits inside that family's block.
* `outputs_on_first`: if only a family's first member has outputs, a member of its block with
  outputs is the first member.
* `familyMembersFromTensors_of_fields`: true field claims give the family's member outputs.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Hosted
open Reduce.Cycles (TableView BatchShape ConfiguredInput TensorClaim)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

variable {admitted : Verifier.Admitted} {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S)

section Block

/-- **A port member owned by a family sits in that family's block.** Let `portOwner ids k`
name the family `id`. Then `k` is the offset of `id`'s block plus some `r` below the block's
length. The `k`-th port shape is the `r`-th shape of `id`.

Why `nodup` is there. A repeated family would own two blocks. Rust lists each family once, in
key order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem portOwner_block {ids : List PortId} (nodup : ids.Nodup) {k : ℕ} {id : PortId}
    (owner : portOwner contracts ids k = some id) :
    ∃ r < (contracts id).shapes.length,
      k = ((ids.takeWhile (· != id)).map fun earlier => (contracts earlier).shapes.length).sum + r ∧
      (portShapes contracts ids)[k]? = (contracts id).shapes[r]? := by
  induction ids generalizing k with
  | nil => simp [portOwner] at owner
  | cons head rest ih =>
    simp only [portOwner] at owner
    split at owner
    · cases owner
      refine ⟨k, by assumption, by simp, ?_⟩
      simp only [portShapes, List.flatMap_cons]
      rw [List.getElem?_append_left (by assumption)]
    · rename_i outside
      have listed := portOwner_mem contracts rest _ id owner
      have fresh : head ≠ id := fun same => (List.nodup_cons.1 nodup).1 (same ▸ listed)
      obtain ⟨r, bound, offset, shape⟩ := ih (List.nodup_cons.1 nodup).2 owner
      refine ⟨r, bound, ?_, ?_⟩
      · simp [fresh]
        omega
      · simp only [portShapes, List.flatMap_cons] at shape ⊢
        rw [List.getElem?_append_right (by omega)]
        exact shape

/-- **A member with outputs is its family's first member.** Take a member of the block of `id`
with outputs. If only the first shape of `id` has outputs, the member is the first member, and
its shape heads `id`'s shapes.

Why each premise is there. `nodup`: each family owns one block. `restSilent`: in Rust only a
family's first member has outputs (`family_checks`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::family_checks` -/
theorem outputs_on_first {ids : List PortId} (nodup : ids.Nodup) {id : PortId}
    (restSilent : ∀ s ∈ (contracts id).shapes.tail, s.outputCount = 0)
    (preceding : List MemberShape) (member : Fin (preceding ++ portShapes contracts ids).length)
    (after : preceding.length ≤ member.val)
    (owner : portOwner contracts ids (member.val - preceding.length) = some id)
    (spoken : 0 < ((preceding ++ portShapes contracts ids).get member).outputCount) :
    member.val = firstMember contracts ids preceding.length id ∧
      ∃ rest, (contracts id).shapes = (preceding ++ portShapes contracts ids).get member :: rest := by
  obtain ⟨r, bound, offset, shape⟩ := portOwner_block contracts nodup owner
  have atMember : (preceding ++ portShapes contracts ids)[member.val]? =
      (contracts id).shapes[r]? := by
    rw [List.getElem?_append_right after]
    exact shape
  have getMember : (contracts id).shapes[r]? =
      some ((preceding ++ portShapes contracts ids).get member) := by
    rw [← atMember]
    simp
  cases r with
  | zero =>
    refine ⟨by unfold firstMember; omega, ?_⟩
    cases shapes : (contracts id).shapes with
    | nil => simp [shapes] at bound
    | cons first rest =>
      rw [shapes] at getMember
      simp only [List.getElem?_cons_zero, Option.some.injEq] at getMember
      exact ⟨rest, by rw [getMember]⟩
  | succ r =>
    exfalso
    cases shapes : (contracts id).shapes with
    | nil => simp [shapes] at bound
    | cons first rest =>
      rw [shapes] at getMember restSilent
      simp only [List.getElem?_cons_succ] at getMember
      have silent := restSilent _ (List.mem_of_getElem? getMember)
      omega

end Block

section Fields

variable (ids : List PortId) (view : TableView admitted O)

/-- **How a family's sent fields become tensor claims.** For a port packet `out` and a field
index `k`, `weight out k` is the cell weight and `offset out k` the public value term.

How to read it. Rust computes both from the family's geometry, the draws and the point
(`tensor_claims_with`). The Lean port contracts are abstract, so they are parameters here.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with` -/
structure FieldTensors (id : PortId) where
  /-- The cell weight of field `k`. -/
  weight : PortOutput contracts ids → ℕ →
    Fin (2 ^ admitted.logT) → Fin (256 * 2 ^ view.logCommittedSheets) → F128
  /-- The public term added to field `k`'s sent value: Rust's `suffix * dead`. -/
  offset : PortOutput contracts ids → ℕ → F128

variable {contracts ids view} {id : PortId}

/-- **The family's field claims**: one claim per sent field, in field order. The value is the
sent field plus the public term.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with` -/
def FieldTensors.claims (t : FieldTensors contracts ids view id) (out : PortOutput contracts ids) :
    List (TensorClaim view) :=
  List.ofFn fun k : Fin (contracts id).fieldCount =>
    ⟨t.weight out k.val, out.fields id k + t.offset out k.val⟩

/-- **The weights read the first member's true outputs.** At every statement, datum, packet and
host point, the weight of field `k` summed against the committed cells is the first member's
true output `k` plus the public term.

How to read it. `member` is the family's first member among all hosted members. The packet's
host point is `point`, so the member's own point is its tail.

Why it is a law and not a theorem. The Lean port contracts are abstract. Each concrete family
must prove that its weights compute its members' outputs. -/
def FieldTensors.Reads (shape : NativeShape) (preceding : List (HostedClaim O))
    (t : FieldTensors contracts ids view id) : Prop :=
  ∀ (statement : S) (data : O.Data) (out : PortOutput contracts ids)
    (point : Fin (hostRounds shape (claimShapes preceding ++ portShapes contracts ids)) → F128),
    out.hostPoint = List.ofFn point →
    ∀ member : Fin (claimShapes preceding ++ portShapes contracts ids).length,
      member.val = firstMember contracts ids preceding.length id →
      ∀ k : Fin ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount,
        ∑ j, ∑ z, t.weight out k.val j z * view.cells data j z =
          (membersAt contracts ids preceding statement out.draws member).outputs data
            (tailPoint ((claimShapes preceding ++ portShapes contracts ids).get member).windowLength
              point) k + t.offset out k.val

end Fields

section Linked

variable (ids : List PortId) (A : Type) (shape : NativeShape) (preceding : List (HostedClaim O))

/-- **An exit output whose packet the port reduction extracted from its host output.**

How to read it. The exit output is an earlier output `x.1`, the port packet `x.2.1` and the host
output `x.2.2`. The port reduction returns the packet `portOutput` of its host output.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
abbrev LinkedExitOutput : Type :=
  {x : A × (PortOutput contracts ids × HostOutput shape (claimShapes preceding ++
      portShapes contracts ids)) //
    x.2.1 = portOutput contracts ids x.2.1.draws preceding x.2.2}

variable {contracts ids A shape preceding}

/-- **A linked packet carries the host output's fields and point.** The field `k` of a listed
family is the sent output `k` of its first member. The host point is the host output's point. -/
theorem LinkedExitOutput.fields_eq (x : LinkedExitOutput contracts ids A shape preceding)
    {id : PortId} (listed : id ∈ ids)
    (member : Fin (claimShapes preceding ++ portShapes contracts ids).length)
    (first : member.val = firstMember contracts ids preceding.length id)
    (k : Fin ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount)
    (field : Fin (contracts id).fieldCount) (same : field.val = k.val) :
    x.val.2.1.fields id field = x.val.2.2.2.2.2.1 member k := by
  have linked := congrArg (fun out => out.fields id field) x.property
  refine linked.trans ?_
  simp only [portOutput, listed, ite_true, ← first, same]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have inside : member.val < (claimShapes preceding).length + (portShapes contracts ids).length := by
    simpa using member.isLt
  simp [inside]

/-- **A linked packet's host point is the host output's point.** -/
theorem LinkedExitOutput.hostPoint_eq (x : LinkedExitOutput contracts ids A shape preceding) :
    x.val.2.1.hostPoint = List.ofFn x.val.2.2.1 :=
  (congrArg PortOutput.hostPoint x.property).trans rfl

end Linked

section Members

variable {ids : List PortId} {A : Type} {shape : NativeShape} {preceding : List (HostedClaim O)}
  {view : TableView admitted O} {sh : BatchShape admitted}

/-- **True field claims give a family's member outputs.** Let a family's field claims be among
the cycle reduction's family claims. If those claims are true, and the weights read the first
member's outputs, every member of the family with outputs reports its true outputs.

How to read it. The outputs are the linked exit outputs. The conclusion is
`FamilyMembersFromTensors` for the family `id` on them.

Why each premise is there.
* `nodup`, `restSilent`: only the family's first member has outputs (`outputs_on_first`).
* `reads`: the weights compute the first member's outputs.
* `listed`: every field claim is one of the cycle reduction's family claims.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::new_fused` -/
theorem familyMembersFromTensors_of_fields (nodup : ids.Nodup) {id : PortId}
    (restSilent : ∀ s ∈ (contracts id).shapes.tail, s.outputCount = 0)
    (t : FieldTensors contracts ids view id) (reads : t.Reads shape preceding)
    (project : LinkedExitOutput contracts ids A shape preceding → ConfiguredInput view sh)
    (statement : A → S) (data : O.Data)
    (listed : ∀ x, ∀ c ∈ t.claims x.val.2.1, ∃ i, (project x).family i = c) :
    FamilyMembersFromTensors contracts ids preceding project (fun x => x.val.2.2)
      (fun x => membersAt contracts ids preceding (statement x.val.1) x.val.2.1.draws) data id := by
  unfold FieldTensors.Reads at reads
  intro member after owner spoken x claims
  have after' : (claimShapes preceding).length ≤ member.val := by
    simpa [claimShapes] using after
  have owner' : portOwner contracts ids (member.val - (claimShapes preceding).length) = some id := by
    simpa [claimShapes] using owner
  obtain ⟨first, rest, shapes⟩ :=
    outputs_on_first contracts nodup restSilent _ member after' owner' spoken
  have first' : member.val = firstMember contracts ids preceding.length id := by
    simpa [claimShapes] using first
  have idListed := portOwner_mem contracts ids _ id owner
  funext k
  have bound : k.val < (contracts id).fieldCount := by
    simp only [PortFamilyContract.fieldCount, shapes]
    exact k.isLt
  obtain ⟨i, found⟩ := listed x ⟨t.weight x.val.2.1 k.val,
      x.val.2.1.fields id ⟨k.val, bound⟩ + t.offset x.val.2.1 k.val⟩
    (List.mem_ofFn.2 ⟨⟨k.val, bound⟩, rfl⟩)
  have holds := claims i
  rw [found] at holds
  have truth := reads (statement x.val.1) data x.val.2.1 x.val.2.2.1 x.hostPoint_eq member first' k
  rw [x.fields_eq idListed member first' k ⟨k.val, bound⟩ rfl] at holds
  exact add_right_cancel (holds.symm.trans truth)

end Members

end BinaryJoltQed.Piop.Binary
