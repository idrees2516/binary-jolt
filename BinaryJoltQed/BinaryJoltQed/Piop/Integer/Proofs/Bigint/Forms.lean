import BinaryJoltQed.Piop.Integer.Defs.Bigint.Front
import BinaryJoltQed.Piop.Integer.Records.Proofs.FormExpansion
import BinaryJoltQed.Piop.Bigint.Proofs.Class

/-!
# The Xbigint classes read their forms on decoded bits

The integer check sees a class only through the constants and bit coefficients of its forms.
This file shows that, for every Xbigint class, these read the class's equations on the views
decoded from the logical bits. It proves `BigintFormsDecode`.

Every slice of an Xbigint form is a limb of at most 64 bits of one view, and it stays inside
that view. Every view ends inside the record's logical bits, because the view widths add up to
the logical bits (`Bigint.sum_viewWidth`). `Records.LinearForm.expand_eq_eval` then does the
rest.

## Main statements

* `bigintFormsDecode`: proof of `BigintFormsDecode`.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (LinearForm RankOneEquation OperandFits)
open Ext.Bigint (Call)

/-- Every slice of the form fits the views of the class of `call`. -/
private def FormFits (call : Call) (form : LinearForm) : Prop :=
  ∀ t ∈ form.terms, OperandFits (Bigint.viewOffset call) (CatalogueClass.bigint call).viewWidthAt
    (Bigint.logicalBits call) t.operand

/-- The view before index `i` and the view at `i` fit in the whole list. -/
private theorem take_add_le {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (i : ℕ) (a : α), l[i]? = some a →
      ((l.take i).map f).sum + f a ≤ (l.map f).sum
  | [], _, _, h => by simp at h
  | b :: l, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.take_zero, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
    omega
  | b :: l, i + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    have := take_add_le f l i a h
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- A view of the class has its own width at its index. -/
private theorem viewWidthAt_viewIndex (call : Call) {kind : Bigint.ViewKind}
    (hk : kind ∈ Bigint.viewKinds call) :
    (CatalogueClass.bigint call).viewWidthAt (Bigint.viewIndex call kind) =
      Bigint.viewWidth call kind := by
  show (((Bigint.viewKinds call)[Bigint.viewIndex call kind]?).map (Bigint.viewWidth call)).getD 0 =
    Bigint.viewWidth call kind
  simp only [Bigint.viewIndex, List.getElem?_idxOf hk, Option.map_some, Option.getD_some]

/-- A view of the class ends inside the record's logical bits. -/
private theorem viewEnd_le (call : Call) {kind : Bigint.ViewKind}
    (hk : kind ∈ Bigint.viewKinds call) :
    Bigint.viewOffset call (Bigint.viewIndex call kind) + Bigint.viewWidth call kind ≤
      Bigint.logicalBits call := by
  rw [Bigint.viewOffset, Bigint.viewIndex, ← Bigint.sum_viewWidth call]
  exact take_add_le (Bigint.viewWidth call) _ _ _ (List.getElem?_idxOf hk)

/-- The form with no term fits. -/
private theorem fits_zero {call : Call} : FormFits call 0 :=
  fun _ ht => absurd ht List.not_mem_nil

/-- The constant one fits. -/
private theorem fits_oneForm {call : Call} : FormFits call Bigint.oneForm := by
  intro t ht
  obtain rfl : t = ⟨1, 0, .one⟩ := List.mem_singleton.mp ht
  trivial

/-- A sum of two fitting forms fits. -/
private theorem fits_add {call : Call} {f g : LinearForm} (hf : FormFits call f)
    (hg : FormFits call g) : FormFits call (f + g) :=
  fun t ht => (List.mem_append.mp ht).elim (hf t) (hg t)

/-- The negation of a fitting form fits: it keeps every operand. -/
private theorem fits_neg {call : Call} {f : LinearForm} (hf : FormFits call f) :
    FormFits call (-f) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hf s hs

/-- A difference of two fitting forms fits. -/
private theorem fits_sub {call : Call} {f g : LinearForm} (hf : FormFits call f)
    (hg : FormFits call g) : FormFits call (f - g) :=
  fits_add hf (fits_neg hg)

/-- A rescaled fitting form fits: it keeps every operand. -/
private theorem fits_scaleTerms {call : Call} {f : LinearForm} (hf : FormFits call f) (s : ℤ)
    (shift : ℕ) : FormFits call (Bigint.scaleTerms f s shift) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hf u hu

/-- A sum of fitting forms fits. -/
private theorem fits_formSum {call : Call} :
    ∀ forms : List LinearForm, (∀ f ∈ forms, FormFits call f) →
      FormFits call (Bigint.formSum forms)
  | [], _ => fits_zero
  | f :: fs, h => fits_add (h f List.mem_cons_self)
      (fits_formSum fs fun g hg => h g (List.mem_cons_of_mem f hg))

/-- A fitting form times a constant fits. -/
private theorem fits_scaleByConstant {call : Call} (n : ℕ) {f : LinearForm}
    (hf : FormFits call f) : FormFits call (Bigint.scaleByConstant f n) := by
  apply fits_formSum
  intro g hg
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
  dsimp only
  split
  · exact fits_zero
  · exact fits_scaleTerms hf _ _

/-- The form of a view of the class fits: each limb stays inside the view. -/
private theorem fits_viewForm (call : Call) {kind : Bigint.ViewKind}
    (hk : kind ∈ Bigint.viewKinds call) : FormFits call (Bigint.viewForm call kind) := by
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
  rw [List.mem_range] at hj
  show 64 * j + min 64 (Bigint.viewWidth call kind - 64 * j) ≤
      (CatalogueClass.bigint call).viewWidthAt (Bigint.viewIndex call kind) ∧
    Bigint.viewOffset call (Bigint.viewIndex call kind) +
      (CatalogueClass.bigint call).viewWidthAt (Bigint.viewIndex call kind) ≤
        Bigint.logicalBits call
  rw [viewWidthAt_viewIndex call hk]
  exact ⟨by omega, viewEnd_le call hk⟩

/-- Every side of every equation of the class fits. -/
private theorem sides_fit (call : Call) {eqn : RankOneEquation}
    (he : eqn ∈ Bigint.equations call) (side : FormSide) : FormFits call (eqn.side side) := by
  rcases call with m | m <;>
    simp only [Bigint.equations, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> cases side
  all_goals first
    | exact fits_viewForm _ (by simp [Bigint.viewKinds, Bigint.portKinds])
    | exact fits_zero
    | exact fits_oneForm
    | exact fits_add (fits_scaleByConstant _
        (fits_viewForm _ (by simp [Bigint.viewKinds, Bigint.portKinds])))
        (fits_viewForm _ (by simp [Bigint.viewKinds, Bigint.portKinds]))
    | exact fits_add (fits_scaleByConstant _
        (fits_viewForm _ (by simp [Bigint.viewKinds, Bigint.portKinds]))) fits_oneForm
    | exact fits_sub (fits_add (fits_viewForm _ (by simp [Bigint.viewKinds, Bigint.portKinds]))
        (fits_viewForm _ (by simp [Bigint.viewKinds, Bigint.portKinds])))
        (fits_scaleByConstant _ fits_oneForm)

/-- **Every Xbigint class reads its forms on decoded bits.** The constant of a side plus its bit
coefficients times the bits equals the side's form on the views decoded from the bits. This is
the Xbigint counterpart of `Records.class_form_eval` for the M classes.
`crates/binary-jolt-arith/src/integer/form.rs::LinearForm::visit_bits`,
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` -/
theorem bigintFormsDecode : BigintFormsDecode := by
  intro call equation eqn side bits he
  have he' : (Bigint.equations call)[equation]? = some eqn := he
  simp only [CatalogueClass.formConstant, CatalogueClass.bitCoefficient, Bigint.formConstant,
    Bigint.bitCoefficient, he', CatalogueClass.logicalBits]
  exact Records.LinearForm.expand_eq_eval (Bigint.viewOffset call)
    (CatalogueClass.bigint call).viewWidthAt (Bigint.logicalBits call) bits _
    (sides_fit call (List.mem_of_getElem? he') side)

end BinaryJoltQed.Piop.Integer
