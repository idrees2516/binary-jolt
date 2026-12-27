import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Exchange

/-!
# The crossing value identities through the grouped slot exchange

`SlotExchange.input_through_exchange` keeps only the slot input and the earlier residual
sum from the closing certificates. Each closing certificate also proves the value identity
of its family, `AdaptiveClosing.Truth`. This module keeps that identity for every family
that reserves ranks. With no reserved rank the identity is vacuous.

## Main results

* `truth_through_exchange`: every grouped exchange tests the slot input, the earlier
  residual sum and the value identity of each reserved family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotTruth

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open CrossingRegistration Router.Cycles
open Router.Slots (Checked Errors)
open FinalGather (History)
open Commitment (Closing)
open BudgetSlots (along)
open Straddle (Family)
open GroupedSlots (Gs)
open ReservedExtraction.SlotExchange (Earlier Callback input_through_exchange)
open private ReservedExtraction.SlotExchange.aligned ReservedExtraction.SlotExchange.continuation
  ReservedExtraction.SlotExchange.lone from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Exchange

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {a : Admitted} {B : OracleBundle} {view : Reduce.Cycles.TableView a B}
    {s : Spec.Epoch1.Shape} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    {p : Placement view} {n : Memory.Bytecode.NativeConfiguration a} {d : B.Data}
    {c : Closing p} {cost : Errors q}
    {k : ∀ xs : Selections p.frame, SlotResult a p.frame (Gs p n c xs) →
      Script B .empty Unit q}

/-- The value identity of every family that reserves ranks. -/
def Truths (p : Placement view) (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data) : Prop :=
  ∀ f : Family, p.frame.ranks f ≠ 0 → AdaptiveClosing.Truth p n d f

/-- **Every grouped exchange tests the value identities.** It tests the slot input and the
earlier residual sum of `SlotExchange.input_through_exchange`. The closing certificate of each
reserved family also proves its value identity. The callback is the same. -/
theorem truth_through_exchange (i : Spec.Epoch1.Instance s) (aux : AdmittedShape.Auxiliary)
    (same : p.frame = i.frame) (active : ∀ u ∈ c.first.provider, u.gathers ≠ [])
    (present : c.first.provider.isSome = true)
    (stop : Script B .empty Unit OracleProtocolSpec.done)
    (sums : c.routing.SumsToClaim) (terms : c.routing.FinalValueMatches)
    (live : ∀ f, ∀ j < (p.frame.census f).live,
      c.route f j = ((Placed.table p d f).row j).cycle)
    (binary : ∀ j k, view.cells d j k = 0 ∨ view.cells d j k = 1)
    (later : Callback p n d c cost k) :
    Checked (GroupedSlots.run p n c active stop k) d (Earlier p d c ∧ Truths p n d)
      (fun _ _ => True) (BudgetSlots.wirePrice p.frame cost) := by
  by_cases bare : p.frame.ranks .load = 0 ∧ p.frame.ranks .store = 0
  · refine (input_through_exchange i aux same active present stop sums terms live binary
      later).weaken (fun e => ⟨e, fun f ne => ?_⟩) (fun _ _ ok => ok)
    cases f
    · exact (ne bare.1).elim
    · exact (ne bare.2).elim
  unfold GroupedSlots.run BudgetSlots.wirePrice
  by_cases l : p.frame.ranks .load = 0
  · have st : p.frame.ranks .store ≠ 0 := fun st => bare ⟨l, st⟩
    rw [dite_eq_left l, dite_eq_left l, dite_eq_right st, dite_eq_right st]
    have cert := AdaptiveClosing.closing_checked n d (GroupedSlots.resume p n c (.inr st) k)
      (fun _ _ => True) cost stop i aux same c (.storeOnly l st) sums terms (live .store)
      (fun _ => binary) (ReservedExtraction.SlotExchange.continuation (.inr st) later
        (.storeOnly l st))
    refine ReservedExtraction.SlotExchange.aligned (GroupedSlots.wire_store p.frame q l st) _ _
      (cert.weaken (fun state => ⟨ReservedExtraction.SlotExchange.lone (.storeOnly l st) rfl
        state, fun f ne => ?_⟩) (fun _ _ ok => ok))
    cases f
    · exact (ne l).elim
    · exact state.2
  · rw [dite_eq_right l, dite_eq_right l]
    by_cases st : p.frame.ranks .store = 0
    · rw [dite_eq_left st, dite_eq_left st]
      have cert := AdaptiveClosing.closing_checked n d (GroupedSlots.resume p n c (.inl l) k)
        (fun _ _ => True) cost stop i aux same c (.loadOnly l st) sums terms (live .load)
        (fun _ => binary) (ReservedExtraction.SlotExchange.continuation (.inl l) later
          (.loadOnly l st))
      refine ReservedExtraction.SlotExchange.aligned (GroupedSlots.wire_load p.frame q l st) _ _
        (cert.weaken (fun state => ⟨ReservedExtraction.SlotExchange.lone (.loadOnly l st) rfl
          state, fun f ne => ?_⟩) (fun _ _ ok => ok))
      cases f
      · exact state.2
      · exact (ne st).elim
    · rw [dite_eq_right st, dite_eq_right st]
      have cert := AdaptiveClosing.both_checked n d (GroupedSlots.resume p n c (.inl l) k)
        (fun _ _ => True) cost stop c l st i aux same sums terms live binary
        (fun sample => ReservedExtraction.SlotExchange.continuation (.inl l) later
          (.both l st sample))
      refine ReservedExtraction.SlotExchange.aligned (GroupedSlots.wire_both p.frame q l st) _ _
        (cert.weaken (fun state => ⟨⟨state.1.1.1, state.1.1.2⟩, fun f _ => ?_⟩)
          (fun _ _ ok => ok))
      cases f
      · exact state.2
      · exact state.1.2

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotTruth
