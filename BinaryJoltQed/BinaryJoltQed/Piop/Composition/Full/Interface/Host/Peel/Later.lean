import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Product
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Straddle
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Split

/-!
# The later providers' registration stages at their own ledger rows

The ledger lists the registration rows of each occupied binary product and crossing family in
the slot section (`FullShape.slotRegistrationRows`), and only the last registered provider's
gather has the closing parts (`ReplayShape.finalProduct`, `ReplayShape.finalCrossing`). Every
other provider registered after the certified binary product's coefficients is a later provider
whose gather does not close the slot inputs:

* the second binary product, Zbc after Xgf128, when a crossing family follows
  (`finalProduct_eq_none_of_crossing`);
* the straddle load family, when the store family is occupied (`finalCrossing_ne_load`).

Rust registers the products one after the other, then each crossing family's value point,
values and gather (`verifier/commitments/stream.rs::read_body`). This file shows that a later
provider's registration is the peel step at its own ledger rows: a later product's gather phase is
`Schedule.productPeel_checkedAt`'s row (`Schedule.laterProductPeel_checkedAt`), and a later family's
value rows and gather phase are those of its value step and of `Schedule.straddlePeel_checkedAt`
(`Schedule.laterCrossingPeel_checkedAt`).

## Main results

* `finalProduct_eq_none_of_crossing`, `finalCrossing_ne_load`: which providers do not close.
* `Schedule.laterProductPeel_checkedAt`: a later product's gather step at its ledger row.
* `Schedule.laterCrossingPeel_checkedAt`: a later family's value and gather steps at its ledger
  rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive OracleComp
open Verifier.Transcript (F128)
open Ledger (group)
open Ledger.Full (FullShape lift)
open Piop.Binary (BinaryView)
open BinaryJoltQed.Spec (StraddleFamily)
open Schedule.SlotHandoff (productSigma productLambdas)
open scoped ENNReal

/-- **With an occupied crossing family no product closes the slot inputs**: the last family's
gather does. -/
theorem finalProduct_eq_none_of_crossing (shape : Ledger.Epoch1.ReplayShape)
    (crossing : shape.crossings ≠ []) : shape.finalProduct = none := by
  simp only [Ledger.Epoch1.ReplayShape.finalProduct, List.isEmpty_eq_false_iff.mpr crossing,
    Bool.false_eq_true, ↓reduceIte]

/-- **With the store family occupied the load family does not close the slot inputs**: the store
family registers after it (`ReplayShape.crossings`, load first). -/
theorem finalCrossing_ne_load (shape : Ledger.Epoch1.ReplayShape) (store : shape.store.isSome) :
    shape.finalCrossing ≠ some .load := by
  obtain ⟨records, same⟩ := Option.isSome_iff_exists.mp store
  simp only [Ledger.Epoch1.ReplayShape.finalCrossing, Ledger.Epoch1.ReplayShape.crossings, same,
    Option.toList_some, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.map_some, ne_eq, Option.some.injEq]
  decide

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **A later binary product's gather step is certified at its own ledger row.** Let the product
`product`, with record bits `dims.recordBits` equal to the view's, not close the slot inputs
(`later`). Its row in the slot section (`FullShape.slotRegistrationRows`) is then the gather
phase without the lane pair and the mix, at which the product's peel step is certified
(`productPeel_checkedAt`): from "the residual before the product is zero and its claims are
true" to "the residual through it is zero", at $m + 1$ losses.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
products' registrations), `bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem laterProductPeel_checkedAt (full : FullShape) (view : BinaryView B)
    (product : Ledger.Epoch1.Product) (dims : Ledger.Epoch1.ProductShape)
    (later : full.base.finalProduct ≠ some product) (bits : dims.recordBits = view.logRecords)
    (store : σ → (Fin (view.logRecords + 5) → F128) → σ) (i : I) (data : B.Data)
    (before through : σ → F128) (rhoOf : σ → Fin view.logRecords → F128)
    (valuesOf : σ → Fin 4 → F128) (claims : σ → Prop)
    (through_store : ∀ v c, through (store v c) = before v + view.gatherResidual (rhoOf v)
      (productSigma view c) (valuesOf v) (productLambdas view c) data)
    (membership : ∀ v, ¬ claims v → Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[
      view.GatherClaims (rhoOf v) sigma (valuesOf v) data] ≤ Ledger.nodeError view.logRecords) :
    (peelStep (view.logRecords + 5) store : Step I B σ).CheckedAt
      (lift (Ledger.Epoch1.draw (.binaryGather product) (.phase 2)
        (Ledger.Epoch1.gatherParts (group (.point dims.recordBits) 0) 5
          (full.base.finalProduct = some product))))
      i data (fun v => before v = 0 ∧ claims v) fun w => through w = 0 := by
  rw [bits, decide_eq_false later]
  exact productPeel_checkedAt view product store i data before through rhoOf valuesOf claims
    through_store membership

/-- **A later crossing family's registration is certified at its own ledger rows.** Let the
family `family` not close the slot inputs (`later`). Its rows in the slot section
(`FullShape.slotRegistrationRows`) are its value rows (the value point, the identity check and
the absorbed terms) and then its gather phase without the lane pair and the mix. Suppose its
value step is certified at the value rows from "the residual before the family is zero and
`start`" to "that residual is zero and the family's claims are true" (`value_checkedAt`, as
`keptStep_checkedAt` gives). Then the value step and the family's peel step
(`straddlePeel_checkedAt`) in sequence are certified at the family's rows, to "the residual
through the family is zero".
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (each
crossing family's value point, values and gather) -/
theorem laterCrossingPeel_checkedAt (full : FullShape) (family : StraddleFamily) (records : ℕ)
    (later : full.base.finalCrossing ≠ some family) (value : Step I B σ)
    (store : σ → (Fin 3 → F128) → σ) (i : I) (data : B.Data) {start : σ → Prop}
    (before through : σ → F128) (errors : σ → Fin 3 → F128)
    (value_checkedAt : value.CheckedAt
      (lift (Ledger.Epoch1.draw (.straddleValue family) (.phase 1)
          [group (.point (Ledger.Epoch1.straddleValueWidth family records)) 0] ++
        [.check (.valueIdentity family), .absorb (.straddleTerms family)]))
      i data (fun v => before v = 0 ∧ start v) fun w => before w = 0 ∧ errors w = 0)
    (through_store : ∀ v c, through (store v c) = before v + dotProduct c (errors v)) :
    (value.andThen (peelStep 3 store)).CheckedAt
      (lift (Ledger.Epoch1.draw (.straddleValue family) (.phase 1)
          [group (.point (Ledger.Epoch1.straddleValueWidth family records)) 0] ++
        [.check (.valueIdentity family), .absorb (.straddleTerms family)] ++
        Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
          (Ledger.Epoch1.gatherParts [] 3 (full.base.finalCrossing = some family))))
      i data (fun v => before v = 0 ∧ start v) fun w => through w = 0 := by
  rw [decide_eq_false later, Ledger.Full.lift_append]
  exact value_checkedAt.andThen
    (straddlePeel_checkedAt family store i data before through errors through_store)

end Schedule

end BinaryJoltQed.Piop.Composition.Full
