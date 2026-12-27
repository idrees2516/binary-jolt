import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdaptiveClosing
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

/-!
# Fixed assertions through the grouped slot exchange

An assertion about the input sheets can be verified after the slot report. Each successful
branch reaches the callback on the same sheets. A malformed crossing response fails before
the callback and uses no further rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SlotCarry

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open CrossingRegistration Router.Cycles
open Integer.Bridge.HostProofs (staticTree)
open Router.Slots (Checked Errors)
open ActualGather (Decoded Triple Unread exitOf triple)
open FinalGather (History)
open Commitment (Closing decodedReply afterClosing closingReply closingUniform bothReplies)
open BudgetSlots (closingRate closingPrice earlierRate earlierPrice along)
open Straddle (Family ValueFields)
open Memory.Bytecode.HostComposition (errors)
open private Router.Slots.Checked.rejected from
  BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {a : Admitted} {B : OracleBundle} {view : Reduce.Cycles.TableView a B}
    {p : Placement view} {f : Family} {q : OracleProtocolSpec}
    (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data) (state : Prop)

/-- **Transport a certificate along a schedule equality.** The aligned script keeps the state
and the prices move along the same equality. -/
theorem checked_align_wire {u v : OracleProtocolSpec} [hu : Choreo.HasUniformChallenges u]
    [hv : Choreo.HasUniformChallenges v] (eq : u = v) (script : Script B .empty Unit v)
    (rate : Errors v) (ok : Checked script d state (fun _ _ => True) rate) :
    Checked (GroupedSlots.align eq script) d state (fun _ _ => True) (along eq rate) := by
  subst v
  exact CrossingRegistration.rbrTree_change_sampler (u := hv) (v := hu) ok

/-- **Reindexing the bare slot prefix leaves the continuation price unchanged.** -/
theorem bare_wire_price {u v w : OracleProtocolSpec} (eq : u = v)
    (left : w = FreeM.append u (fun _ => q)) (right : w = FreeM.append v (fun _ => q))
    (rate : Errors v) (later : Errors q) :
    along right (errors rate later) = along left (errors (along eq rate) later) := by
  subst v
  rfl

variable [Choreo.HasUniformChallenges q] (cost : Errors q)

/-- The already evaluated prefix preserves the datum. No assertion about the
intermediate messages is needed to use the callback. -/
theorem fixed_through_bind {u : OracleProtocolSpec} [Choreo.HasUniformChallenges u]
    {X : Type} (first : Script B B X u) (k : X → Script B .empty Unit q)
    (rate : Errors u) (same : ∀ tr, (first.eval d tr).2.2 = d)
    (later : ∀ x, Checked (k x) d state (fun _ _ => True) cost) :
    Checked (first.bind k) d state (fun _ _ => True) (errors rate cost) := by
  have start : Checked first d state (fun _ _ => state) rate :=
    ⟨staticTree fun _ accepted => accepted.2⟩
  refine Checked.bind_evaluated (s := first) (k := k) (cost := cost) start ?_
  intro tr _
  rw [same tr]
  exact later _

variable (stop : Script B .empty Unit OracleProtocolSpec.done)
    (next : Selections p.frame → ActualGather.Result p → Script B .empty Unit q)

/-- A failed decoder records a false guard before the terminal return. -/
private theorem stopped :
    Checked (Choreo.check "misaligned value identity" false stop) d state
      (fun _ _ => True) (fun _ => 0) := by
  refine ⟨Router.Slots.Checked.rejected fun tr accepted => ?_⟩
  exact Bool.false_ne_true (accepted.1 _ List.mem_cons_self)

/-- Project the oracle equality before unfolding the closing reply and its
dependent history. -/
private theorem grouped_data (u : Decoded p f)
    (tr : OracleTranscript (FinalGather.groupedSpec (exitOf p))) :
    (u.grouped.eval d tr).2.2 = d := by
  have project {X Y : Type} (result : X × Y × B.Data) (x : X) (y : Y) (e : B.Data)
      (run : result = (x, y, e)) (same : e = d) : result.2.2 = d := by
    rw [run, same]
  have facts := u.slot_eval d tr.1 tr.2
  exact project _ _ _ _ facts.1 facts.2.1

/-- The closing reply samples the gather coefficients together with the lane pair.
The retained five-vector identifies the selection consumed by the callback. -/
private theorem message (c : Closing p) (h : History p.frame f)
    (later : ∀ xs y, Checked (next xs y) d state (fun _ _ => True) cost)
    (x : Point p.frame f) (m : Message f) (answer : Option (ValueFields F128))
    (ok : decode f m = answer) :
    letI := closingUniform (exitOf p) q answer
    Checked (afterClosing p n c h stop next x m answer ok) d state
      (fun _ _ => True) (closingRate f (exitOf p) cost answer) := by
  cases answer with
  | none => exact stopped d state stop
  | some sent =>
    let u := decodedReply p n c h x m sent ok
    refine fixed_through_bind d state cost u.grouped (fun y => next (u.selections (triple y.1)) y.2)
      (FinalGather.charges f (exitOf p)) (grouped_data d u) (fun _ => later _ _)

/-- The response may depend on the value point. The fixed assertion is the same
on all children and has zero probability of changing at that draw. -/
private theorem last (c : Closing p) (h : History p.frame f)
    (later : ∀ xs y, Checked (next xs y) d state (fun _ _ => True) cost) :
    Checked (closingReply p n c h stop next) d state (fun _ _ => True)
      (closingPrice p.frame f cost) := by
  let _ := @Choreo.HasUniformChallenges.message (Message f)
    (fun m => Commitment.closingChild (exitOf p) q (decode f m)) fun m =>
      closingUniform (exitOf p) q (decode f m)
  unfold closingReply Commitment.reply
  refine Checked.draw (fun _ => state)
    (fun bad => (prEvent_eq_zero_of_forall_not _ _ fun _ => bad).trans_le bot_le) ?_
  intro x
  refine ⟨.messageKeep fun m => ?_⟩
  exact Classical.choice (message n d state cost stop next c h later x m (decode f m) rfl)

/-- When both families are present the successful load message has a separate
triple. The next script uses that precise sample as the store history. -/
private theorem load_message (child : Sample p.frame .load → Script B .empty Unit q)
    (later : ∀ sample, Checked (child sample) d state (fun _ _ => True) cost)
    (x : Point p.frame .load) (m : Message .load) (answer : Option (ValueFields F128))
    (ok : decode .load m = answer) :
    letI := afterUniform q answer
    Checked (afterMessage stop child x m answer ok) d state (fun _ _ => True)
      (earlierRate cost answer) := by
  cases answer with
  | none => exact stopped d state stop
  | some sent =>
    exact Checked.draw (k := fun z : Triple => child ⟨x, m, sent, ok, z⟩)
      (err := BudgetSlots.drawRate Triple (Ledger.nodeError 1) cost) (fun _ => state)
      (fun bad => (prEvent_eq_zero_of_forall_not _ _ fun _ => bad).trans_le bot_le)
      (fun _ => later _)

/-- A successful first response reaches the closing store with no change to the
underlying sheet datum. -/
private theorem earlier (child : Sample p.frame .load → Script B .empty Unit q)
    (later : ∀ sample, Checked (child sample) d state (fun _ _ => True) cost) :
    Checked (Commitment.tripleReply p n .load stop child) d state (fun _ _ => True)
      (earlierPrice p.frame cost) := by
  let _ := @Choreo.HasUniformChallenges.message (Message .load)
    (fun m => afterSpec q (decode .load m)) fun m => afterUniform q (decode .load m)
  unfold Commitment.tripleReply Commitment.reply
  refine Checked.draw (fun _ => state)
    (fun bad => (prEvent_eq_zero_of_forall_not _ _ fun _ => bad).trans_le bot_le) ?_
  intro x
  refine ⟨.messageKeep fun m => ?_⟩
  exact Classical.choice (load_message (p := p) d state cost stop child later x m
    (decode .load m) rfl)

open GroupedSlots

/-- The four masks all use the same continuation rate. The bare branch uses
the configured slot reader with the earlier provider still registered. -/
theorem fixed_through_exchange (c : Closing p)
    (active : ∀ u ∈ c.first.provider, u.gathers ≠ [])
    (k : ∀ xs : Selections p.frame, SlotResult a p.frame (Gs p n c xs) → Script B .empty Unit q)
    (later : ∀ xs y, Checked (k xs y) d state (fun _ _ => True) cost) :
    Checked (GroupedSlots.run p n c active stop k) d state (fun _ _ => True)
      (BudgetSlots.wirePrice p.frame cost) := by
  unfold GroupedSlots.run BudgetSlots.wirePrice
  by_cases l : p.frame.ranks .load = 0
  · rw [dite_eq_left l, dite_eq_left l]
    by_cases st : p.frame.ranks .store = 0
    · rw [dite_eq_left st, dite_eq_left st]
      let xs := absentSelections p.frame l st
      let rate := BudgetSlots.plainPrice (families p.frame).exitShape p.frame.placement.integer.isSome
      have eq := bare_spec p n c active l st
      have same := wire_configured (q := q) p n c active l st
      rw [bare_wire_price eq same (wire_neither p.frame q l st) rate cost]
      exact checked_align_wire d state same _ _
        (fixed_through_bind d state cost (slots p n c xs) (k xs) (along eq rate)
          (fun tr => (slots_eval p n c xs d tr).1) (later xs))
    · rw [dite_eq_right st, dite_eq_right st]
      exact checked_align_wire d state (wire_store p.frame q l st) _ _
        (last n d state cost stop (resume p n c (.inr st) k) c (.storeOnly l st)
          (fun _ _ => later _ _))
  · rw [dite_eq_right l, dite_eq_right l]
    by_cases st : p.frame.ranks .store = 0
    · rw [dite_eq_left st, dite_eq_left st]
      exact checked_align_wire d state (wire_load p.frame q l st) _ _
        (last n d state cost stop (resume p n c (.inl l) k) c (.loadOnly l st)
          (fun _ _ => later _ _))
    · rw [dite_eq_right st, dite_eq_right st]
      let next := resume p n c (.inl l) k
      exact checked_align_wire d state (wire_both p.frame q l st) _ _
        (earlier (p := p) n d state (closingPrice p.frame .store cost) stop
          (fun sample => closingReply p n c (.both l st sample) stop next)
          (fun sample => last n d state cost stop next c (.both l st sample)
            (fun _ _ => later _ _)))

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SlotCarry
