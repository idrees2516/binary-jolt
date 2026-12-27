import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Exchange
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.SlotCarry

/-!
# A slot polynomial through the grouped slot exchange

Take a polynomial of degree at most two in each slot variable. Every slot batch of the grouped
exchange restricts it at the slot point of its output. Without a crossing, the exchange runs the
configured slot batch on the M gathers. With a crossing, it runs the grouped batch of each
decoded reply. A failed decode stops the play before any slot batch.

## Main results

* `poly_through_exchange`: the exchange tests that the polynomial is zero, given a callback that
  tests its restriction at the slot point of the callback input.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open MvPolynomial
open CrossingRegistration Router.Cycles
open Router.Slots Router.Slots.Virtual
open ActualGather (Decoded triple)
open FinalGather (History)
open Commitment (Closing closingReply decodedReply)
open BudgetSlots (along)
open GroupedSlots
open Straddle (Family)

variable {s : Spec.Epoch1.Shape} {a : Admitted} {B : OracleBundle}
    {view : Reduce.Cycles.TableView a B} {p : Placement view}

/-- **The configured slot batch with gathers restricts a slot polynomial.** The lane draw keeps
the assertion. The slot prefix restricts the polynomial at the output slot point.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem configured_slot_tracks (frame : Spec.Epoch1.PlacedHeader)
    (routing : NativeRouting ⟨a.logT⟩ B) (g : RoutedGather B) (rest : List (RoutedGather B))
    (input : Input ⟨a.logT⟩) {m : ℕ} (poly : MvPolynomial (Fin 17 ⊕ Fin m) F128)
    (deg : ∀ j, poly.degreeOf (.inl j) ≤ 2) (data : B.Data) :
    Tracks (configuredProtocol ⟨a.logT⟩ routing (families frame).exitShape (g :: rest) input)
      data (poly = 0)
      (fun y _ => restrictSlots poly (inputOf a frame (g :: rest) y).slotPoint = 0)
      (configuredRoundError (families frame).exitShape (g :: rest)) := by
  show Tracks (batchProtocol ⟨a.logT⟩ routing (g :: rest) (families frame).exitShape input) data
    (poly = 0) (fun y _ => restrictSlots poly (inputOf a frame (g :: rest) y).slotPoint = 0)
    (batchRoundError (families frame).exitShape)
  unfold batchProtocol batchRoundError
  apply track_challenge
  intro c
  refine Tracks.bind (CrossingObligations.slot_prefix_tracks (slotsNative routing input c) a.logT
    (g :: rest) (families frame).exitShape poly deg (prefixClaims input c (g :: rest)) data) ?_
  exact fun _ _ => ⟨.done fun h => h⟩

/-- **A nonempty configured slot batch restricts a slot polynomial.** -/
theorem configured_slot_checked (frame : Spec.Epoch1.PlacedHeader)
    (routing : NativeRouting ⟨a.logT⟩ B) (gs : List (RoutedGather B)) (ne : gs ≠ [])
    (input : Input ⟨a.logT⟩) {m : ℕ} (poly : MvPolynomial (Fin 17 ⊕ Fin m) F128)
    (deg : ∀ j, poly.degreeOf (.inl j) ≤ 2) (data : B.Data) :
    Checked (configuredProtocol ⟨a.logT⟩ routing (families frame).exitShape gs input)
      data (poly = 0) (fun y _ => restrictSlots poly (inputOf a frame gs y).slotPoint = 0)
      (configuredRoundError (families frame).exitShape gs) := by
  obtain ⟨g, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  exact Checked.of_tracks
    (configured_slot_tracks frame routing g rest input poly deg data)

/-- **The bare slot price is the configured slot price.** Let M be present and the gather list
nonempty. The bare wire then carries the price of the configured slot batch. -/
theorem bare_slot_rate (frame : Spec.Epoch1.PlacedHeader)
    (present : frame.placement.integer.isSome = true) (gs : List (RoutedGather B)) (ne : gs ≠ [])
    (eq : configuredProtocolSpec (families frame).exitShape gs = bare frame) :
    along eq (BudgetSlots.plainPrice (families frame).exitShape frame.placement.integer.isSome) =
      configuredRoundError (families frame).exitShape gs := by
  obtain ⟨g, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  have key : ∀ b : Bool, b = true →
      ∀ eq : configuredProtocolSpec (families frame).exitShape (g :: rest) =
        (if b then batchProtocolSpec (families frame).exitShape else nilProtocolSpec),
      along eq (BudgetSlots.plainPrice (families frame).exitShape b) =
        configuredRoundError (families frame).exitShape (g :: rest) := by
    rintro _ rfl eq
    rfl
  exact key _ present eq

variable {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data) (cost : Errors q)
    (stop : Script B .empty Unit OracleProtocolSpec.done)

/-- **The grouped slot exchange restricts a slot polynomial.** Let the callback test the
restriction of the polynomial at the slot point of its input. Then the exchange tests that the
polynomial is zero. The price is that of `SlotCarry.fixed_through_exchange`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem poly_through_exchange (aux : AdmittedShape.Auxiliary) (i : Spec.Epoch1.Instance s)
    (frame : p.frame = i.frame) (present : p.frame.placement.integer.isSome = true)
    (c : Closing p) (active : ∀ u ∈ c.first.provider, u.gathers ≠ [])
    (ne : c.first.provider.toList.flatMap Join.Provider.gathers ≠ [])
    {m : ℕ} (poly : MvPolynomial (Fin 17 ⊕ Fin m) F128)
    (deg : ∀ j, poly.degreeOf (.inl j) ≤ 2)
    (k : ∀ xs : Selections p.frame, SlotResult a p.frame (Gs p n c xs) → Script B .empty Unit q)
    (later : ∀ xs y, Checked (k xs y) d
      (restrictSlots poly (inputOf a p.frame (Gs p n c xs) y).slotPoint = 0)
      (fun _ _ => True) cost) :
    Checked (GroupedSlots.run p n c active stop k) d (poly = 0) (fun _ _ => True)
      (BudgetSlots.wirePrice p.frame cost) := by
  have close (f : Family) (occ : p.frame.ranks .load ≠ 0 ∨ p.frame.ranks .store ≠ 0)
      (h : History p.frame f) :
      Checked (closingReply p n c h stop (resume p n c occ k)) d (poly = 0) (fun _ _ => True)
        (BudgetSlots.closingPrice p.frame f cost) := by
    refine CrossingObligations.closing_reply_checked n d (poly = 0) cost stop c h _ ?_
    intro x msg sent ok
    let u := decodedReply p n c h x msg sent ok
    have first := CrossingObligations.grouped_slot_checked aux i u frame d poly deg
    refine CrossingObligations.retained_reply_checked u d (resume p n c occ k) cost first ?_
    intro z v
    let xs := u.selections (triple z)
    let pack := result_eq p n c occ xs
    have eq := CrossingObligations.packed_slot_point (a := a) p.frame _ (nonempty p n c occ xs)
      pack v
    refine (later xs (cast pack v)).weaken ?_ (fun _ _ yes => yes)
    exact fun zero => (congrArg (restrictSlots poly) eq).symm.trans zero
  unfold GroupedSlots.run BudgetSlots.wirePrice
  by_cases l : p.frame.ranks .load = 0
  · rw [dite_eq_left l, dite_eq_left l]
    by_cases st : p.frame.ranks .store = 0
    · rw [dite_eq_left st, dite_eq_left st]
      let xs := absentSelections p.frame l st
      have filled : Gs p n c xs ≠ [] := by rw [bare_gathers]; exact ne
      have eq := bare_spec p n c active l st
      have same := wire_configured (q := q) p n c active l st
      rw [SlotCarry.bare_wire_price eq same (wire_neither p.frame q l st)
        (BudgetSlots.plainPrice (families p.frame).exitShape p.frame.placement.integer.isSome) cost,
        bare_slot_rate p.frame present _ filled eq]
      refine SlotCarry.checked_align_wire d (poly = 0) same _ _ ?_
      refine Checked.bind_evaluated (s := slots p n c xs) (k := k xs) (cost := cost)
        (configured_slot_checked p.frame c.routing _ filled c.input poly deg d) ?_
      intro tr _
      rw [(slots_eval p n c xs d tr).1]
      exact later xs _
    · rw [dite_eq_right st, dite_eq_right st]
      exact SlotCarry.checked_align_wire d (poly = 0) (wire_store p.frame q l st) _ _
        (close .store (.inr st) (.storeOnly l st))
  · rw [dite_eq_right l, dite_eq_right l]
    by_cases st : p.frame.ranks .store = 0
    · rw [dite_eq_left st, dite_eq_left st]
      exact SlotCarry.checked_align_wire d (poly = 0) (wire_load p.frame q l st) _ _
        (close .load (.inl l) (.loadOnly l st))
    · rw [dite_eq_right st, dite_eq_right st]
      exact SlotCarry.checked_align_wire d (poly = 0) (wire_both p.frame q l st) _ _
        (CrossingObligations.earlier_reply_checked n d (poly = 0)
          (BudgetSlots.closingPrice p.frame .store cost) stop p
          (fun sample => closingReply p n c (.both l st sample) stop (resume p n c (.inl l) k))
          (fun sample => close .store (.inl l) (.both l st sample)))

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly
