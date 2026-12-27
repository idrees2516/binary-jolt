import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Residual

/-!
# The contract of a ported family is lawful

The port reduction's soundness without a draw premise needs each family's contract lawful
(`PortFamilyContract.Lawful`): read the draws affinely, and every claim gap is a polynomial of
degree at most the family's ledger charge.

A ported family adds one term to its write member: $\mu'$ times the increment summand, with
target $\mu'\,c_{\Delta,P}$. That term adds $\mu'\,(I - c_{\Delta,P})$ to the write member's
gap, where $I$ is the increment summand's cube sum. This is affine in the draws. The family's
charge is at least one, since $\mu'$ sits in a nonempty linear group. So the contract is lawful
when the members without the residual term are lawful.

## Main definitions

* `PortedFamily.writePart`: the write member without the residual term.
* `PortedFamily.PartsLawful`: the members without the residual term are lawful.

## Main statements

* `PortedFamily.contract_lawful`: lawful parts make a lawful contract.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open General
open Integer.Records.DrawProof (Low)

variable {O : OracleBundle} {S : Type}

/-- Raising one entry of a list by `δ` raises its default read there by `δ`, and nowhere else. -/
theorem getD_append_cons_add (before after : List F128) (a δ : F128) (index : ℕ) :
    (before ++ (a + δ) :: after).getD index 0 =
      (before ++ a :: after).getD index 0 + if index = before.length then δ else 0 := by
  rcases lt_trichotomy index before.length with lt | rfl | gt
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left lt, lt.ne]
  · simp [List.getD_eq_getElem?_getD]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt gt
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_lt gt),
      show before.length + k + 1 - before.length = k + 1 by omega,
      show before.length + k + 1 ≠ before.length by omega]

/-- **The charge of a ported family is at least one**: the group of $\mu$ and $\mu'$ is never
empty, and a linear group charges one. -/
theorem one_le_familyCharge (protects : Bool) (tau bounds mirror : ℕ) :
    1 ≤ familyCharge (portedGroups protects tau bounds mirror) := by
  simp only [familyCharge, portedGroups, List.flatMap_cons, List.flatMap_nil, Ledger.group,
    Ledger.GroupKind.len]
  split_ifs <;> simp_all [Ledger.GroupKind.loss]

namespace PortedFamily

variable (family : PortedFamily O S)

/-- **The write member without the residual term**, with its target
$WA_P(a_{\rm ram}, b, r_5) + \mu\, WA_P(a_{\rm ram}, b, r_4)$. -/
def writePart (statement : S) (slice : Fin (groupDrawCount family.groups) → F128) (first : ℕ) :
    HostedClaim O :=
  ⟨family.writeShape, family.write statement slice first, family.writeTarget statement slice⟩

/-- **The members without the residual term are lawful.** Read the family's draws affinely from
any vector. Then every claim gap of the members before the write member, of the write member
without its residual term, and of the members after it, is a polynomial of degree at most the
family's ledger charge.

This is `PortFamilyContract.Lawful` for the family's members with the residual term left out. -/
def PartsLawful : Prop :=
  ∀ (statement : S) (first : ℕ) (data : O.Data) {n : ℕ}
    (slice : (Fin n → F128) → Fin (groupDrawCount family.groups) → F128),
    (∀ index, Low 1 fun x => slice x index) →
    ∀ index, Low (familyCharge family.groups) fun x =>
      ((family.before statement (slice x) first ++
          family.writePart statement (slice x) first :: family.after statement (slice x) first).map
        (claimGap data)).getD index 0

/-- The write member's gap is the gap without the residual term plus $\mu'(I - c_{\Delta,P})$. -/
theorem claimGap_writeClaim (statement : S) (slice : Fin (groupDrawCount family.groups) → F128)
    (first : ℕ) (data : O.Data) :
    claimGap data (family.writeClaim statement slice first) =
      claimGap data (family.writePart statement (family.clear slice) first) +
        slice family.muPrime *
          (Hosted.cubeSum (family.incrementSummand statement data) - family.residual statement) := by
  simp only [claimGap, writeClaim, writePart, residualClaim, cubeSum_add_C_mul,
    family.increment_summand]
  ring

/-- Clearing $\mu'$ keeps the draws affine. -/
theorem clear_low {n : ℕ} (slice : (Fin n → F128) → Fin (groupDrawCount family.groups) → F128)
    (affine : ∀ index, Low 1 fun x => slice x index) (index : Fin (groupDrawCount family.groups)) :
    Low 1 fun x => family.clear (slice x) index := by
  by_cases same : index = family.muPrime
  · subst same
    simpa [clear] using Low.const (n := n) (d := 1) 0
  · simpa [clear, Function.update_of_ne same] using affine index

/-- **The claim gaps of a ported family are low** when its parts are lawful: read the draws
affinely, and every gap of `PortedFamily.claims` has degree at most the family's charge. -/
theorem claims_gaps_low (parts : family.PartsLawful) (statement : S) (first : ℕ) (data : O.Data)
    {n : ℕ} (slice : (Fin n → F128) → Fin (groupDrawCount family.groups) → F128)
    (affine : ∀ index, Low 1 fun x => slice x index) (index : ℕ) :
    Low (familyCharge family.groups) fun x =>
      ((family.claims statement (slice x) first).map (claimGap data)).getD index 0 := by
  have split : ∀ x, ((family.claims statement (slice x) first).map (claimGap data)).getD
      index 0 = ((family.before statement (family.clear (slice x)) first ++
          family.writePart statement (family.clear (slice x)) first ::
            family.after statement (family.clear (slice x)) first).map (claimGap data)).getD index 0 +
        if index = family.beforeShapes.length then slice x family.muPrime *
          (Hosted.cubeSum (family.incrementSummand statement data) - family.residual statement)
        else 0 := by
    intro x
    have length_x : ((family.before statement (family.clear (slice x)) first).map
        (claimGap data)).length = family.beforeShapes.length := by
      rw [List.length_map, ← family.before_shapes statement (family.clear (slice x)) first,
        claimShapes, List.length_map]
    simp only [claims, List.map_append, List.map_cons, claimGap_writeClaim]
    rw [getD_append_cons_add, length_x]
  simp only [split]
  refine (parts statement first data (fun x => family.clear (slice x))
    (family.clear_low slice affine) index).add ?_
  split_ifs
  · exact ((affine family.muPrime).scale _).mono (one_le_familyCharge ..)
  · exact Low.const 0

/-- **Lawful parts make a lawful contract.** The residual term adds $\mu'\,(I - c_{\Delta,P})$
to the write member's gap. That is affine in the draws, and the family's charge is at least one.

`batch/draws.rs::family_parameter_groups` -/
theorem contract_lawful (parts : family.PartsLawful) : family.contract.Lawful :=
  fun statement first data _ slice affine index =>
    family.claims_gaps_low parts statement first data slice affine index

end PortedFamily

end BinaryJoltQed.Piop.Reduce.Ports.Ported
