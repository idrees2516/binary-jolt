import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Corrected
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Store
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.LoadMemory

/-!
# Slot and cycle checks by reservation

The last reserved family determines which memory check follows the slot
return. With only loads, the key links supply read separation before the
value proof. A reserved store also checks padding on unused ranks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Interactive Interaction Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle reader)
open CrossingRegistration
open CrossingRegistration.AdmittedShape (Auxiliary)
open CrossingRegistration.FinalGather (History)
open CrossingRegistration.ResumeCycles (placement localTail)
open Router.Slots (Checked)
open Straddle (Family ValueReads ValueHolds)
open Obligations
open NativeObligations (keyLink_of_empty)
open private NativeSlotReturn.checked_align from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
open private FitCycles.selection from BinaryJoltQed.Piop.Composition.Proofs.Reduction.FitCycles

variable {s : Shape} (off : s.placement.integer = none) (aux : Auxiliary)
    (i : Instance s) (D : (Bundle s).Data)

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

open SheetExtraction (rowAt)
open Straddle (TableKeyLinkAt)
open private sheets_of_links store_values store_keys sheet_reads trace_chunks at_return
  closing_keys failed_key sheet_keys from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.Store
open private load_return load_resume fixed_scale corrected_post from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Slots.LoadMemory

section Sheets

/-- Transfer the key sums to the admitted time dimension. The two cycle
functions need agree only on the summation range. -/
private theorem placed_keys
    (keys : ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun n => (rowAt i D.2 (Fin.ofNat _ n)).1.key) α b u) (f : Family) :
    ∀ α b u, TableKeyLinkAt (reader i).admitted.logT (Placed.table (placement i) D.2 f)
      (fun j => (Placed.cycle (placement i) (reader i).program D.2 j).key) α b u := by
  obtain ⟨table, _, atCycle⟩ := sheet_reads i D f
  rw [table]
  intro α b u
  have key := keys f α b u
  rw [(reader i).time] at key
  unfold TableKeyLinkAt Straddle.KeyLinkAt Straddle.keyCycleSum at key ⊢
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) key
  have eq := atCycle ⟨j, Finset.mem_range.mp hj⟩
  dsimp only at eq ⊢
  rw [eq]

/-- With no writer the load history is the whole closing exchange. The
key link rules out a native store at each virtual read. -/
private theorem load_values (load : i.frame.ranks .load ≠ 0) (store : i.frame.ranks .store = 0)
    (chunks : ChunksHold i D.2)
    (keys : ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun n => (rowAt i D.2 (Fin.ofNat _ n)).1.key) α b u) :
    LocalChecked off aux i D (∀ f, i.frame.ranks f ≠ 0 →
      AdaptiveClosing.Truth (placement i) (reader i).program D.2 f) := by
  apply localChecked_of_exchange
  refine fun tr _ => ?_
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let c := ResumedStore.closing off i D tr
  let route := RunSlots.routeAt i D.2
  let h : History i.frame .load := .loadOnly load store
  let next := GroupedSlots.resume (placement i) (reader i).program c (.inl load)
    (ResumeCycles.run off i route)
  obtain ⟨lo⟩ := FitCycles.selection i.frame .load
  obtain ⟨st⟩ := FitCycles.selection i.frame .store
  let src := (ResumeCycles.plan off i route ⟨lo, st⟩).source
  have sums : c.routing.SumsToClaim := Native.placed_initial src
  have terms : c.routing.FinalValueMatches := Native.placed_terminal src
  have later : AdaptiveClosing.Continuation (reader i).program D.2 next (fun _ _ => True)
      (CompressedBudget.cycleRate i aux) c h := by
    have price : CompressedBudget.cycleRate i aux = ResumedStore.rate i aux := by
      obtain ⟨_, head, allRows⟩ := CompressedBudget.cycles i aux off (localTail i).uniform
      exact head.symm.trans allRows
    rw [price]
    refine fun x m sent ok => ?_
    let u := Commitment.decodedReply (placement i) (reader i).program c h x m sent ok
    refine at_return D.2 next (ResumedStore.rate i aux) u ?_
    intro z v
    exact load_return off i aux D tr h (u.selections (ActualGather.triple z)) v store
      (trace_chunks i D chunks) (placed_keys i D keys)
  have cert := AdaptiveClosing.closing_checked (reader i).program D.2 next (fun _ _ => True)
    (CompressedBudget.cycleRate i aux) (ResumeCycles.stop i) i aux rfl c h sums terms
    (fun _ _ => rfl) (fun e => by cases e) later
  dsimp only [RunSlots.exchange, GroupedSlots.run]
  erw [dite_eq_right load, dite_eq_left store, CompressedBudget.load_only i aux load store]
  refine NativeSlotReturn.checked_align (GroupedSlots.wire_load i.frame (localTail i).spec
    load store) _ D.2 _ _ (Checked.weaken cert ?_ (fun _ _ ok => ok))
  intro facts f active
  cases f with
  | load => exact facts.2
  | store => exact (active store).elim

section LoadKeys

open Router.Cycles Ledger Ledger.Epoch1
open ResumeCycles (memoryTail)
open OpeningRows (memoryRows)
open BinaryDraws (price)
open ActualGather
open private CrossingRegistration.bound_projection CrossingRegistration.virtual_type from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot
open private CrossingRegistration.occupied_gathers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedBind
open private CrossingRegistration.checked_step from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private CrossingRegistration.cycle_data from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedOuter

/-- The load-only cycle return first tests the key links with the corrected
memory member. Neither read separation nor slot fold truth is assumed. -/
private theorem load_match (chunks : ChunksHold i D.2)
    (tr : OracleTranscript (IndexedOuter.spec s)) (h : History i.frame .load)
    (xs : Selections i.frame) (v : Result (placement i)) :
    let route := RunSlots.routeAt i D.2
    let c := ResumedStore.closing off i D tr
    letI : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
    Checked (GroupedSlots.resume (placement i) (reader i).program c (.inl h.closes.1)
      (ResumeCycles.run off i route) xs v) D.2
      (∀ f α u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
        (fun j => (rowAt i D.2 (Fin.ofNat _ j)).1.key) α
        (Protocol.EvalContext.slice v.claims.slotPoint 0 6) u)
      (fun _ _ => True) (CompressedBudget.cycleRate i aux) := by
  intro route c
  let _ : Choreo.HasUniformChallenges (memoryTail i).spec := ⟨(memoryTail i).uniform⟩
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let plan := ResumeCycles.plan off i route xs
  let occ := NoM.occupied h
  let stmt := NoM.statement plan occ v
  let access := Original.access i.frame (reader i).admitted
  let rows := memoryRows i aux
  have priceEq : CompressedBudget.cycleRate i aux = ResumedStore.rate i aux := by
    obtain ⟨_, head, allRows⟩ := CompressedBudget.cycles i aux off (localTail i).uniform
    exact head.symm.trans allRows
  rw [priceEq, load_resume off i aux D tr h xs v, ResumedStore.rate_eq i aux plan]
  by_cases valid : BadCycle.Valid (placement i) D.2
  case neg =>
    have reject := bad_cycle_staged_original plan stmt D.2 valid rows
      (OpeningRows.aligned i aux off route xs)
    exact Checked.weaken (p := (localTail i).spec) reject False.elim (fun _ _ yes => yes)
  have same : plan.host.exit = exitOf (placement i) :=
    congrArg Join.Families.exitShape plan.families
  have present := CrossingRegistration.occupied_gathers plan occ
  let pack := CrossingRegistration.virtual_type (domain := ⟨(reader i).admitted.logT⟩) same present
  have point : (plan.input stmt).slotPoint = v.claims.slotPoint :=
    congrArg Router.Cycles.Input.slotPoint
      (CrossingRegistration.bound_projection plan.binding same present pack v).1
  obtain ⟨scale, fixed⟩ := fixed_scale plan
  obtain ⟨members, terminal⟩ := corrected_routers plan scale
  let cells (s : plan.Statement) (x : Fin (reader i).admitted.logT → F128) (d : i.frame.Sheets) :=
    let orig := plan.opening (plan.input s) x d
    let z := scale s d * tableAt (reader i).admitted
      (Memory.Read.protectedResidual (readConfig plan.program) (plan.trace d))
      (Protocol.EvalContext.slice (plan.input s).slotPoint 0 6) x
    {orig with cells := Configured.LinkProof.adjust orig.cells z}
  have sources := selected_sources_agree (oracles := ResumeCycles.oracles i) (placement i)
    plan.program plan.configuration plan.scope plan.absent route xs
  have first := corrected_cycle plan plan.cycle_dimensions members cells terminal
    (fun joins l x d => corrected_sources plan (sources joins) l x d
      (scale l.statement d * tableAt (reader i).admitted
        (Memory.Read.protectedResidual (readConfig plan.program) (plan.trace d))
        (Protocol.EvalContext.slice (plan.input l.statement).slotPoint 0 6) x)) stmt D.2
  have prices := native_staged_prices plan rows plan rfl access
  let rest := withoutInteger plan.source plan.absent access
  refine Checked.weaken (CrossingRegistration.checked_step (q := (memoryTail i).spec)
    (schedule := (localTail i).spec) (plan.source.run stmt) plan.source.checkedPhases
    rest prices.1 (prices.2.1 stmt) D.2 (price rows) (NoM.tailPrice plan rows)
    prices.2.2.2 first ?_) ?_ (fun _ _ yes => yes)
  · intro body run _
    have kept : run.2.2 = D.2 := CrossingRegistration.cycle_data plan.source stmt D.2 body
    clear_value run
    have paid : price (s := (memoryTail i).spec) rows = MemoryCarry.cost plan :=
      TailBudget.memory_price i aux off route xs
    rw [kept, paid]
    let y := run.2.1
    by_cases good : ∀ address, BasePoint i.frame ((placement i).bit D.2) address
    · have cert := corrected_post plan y D.2 occ (RunSlots.routeAt_agrees off i xs D.2)
        valid good scale (fixed y D.2)
      exact cert (MemoryCarry.follows plan y)
    · have cert := GuardBases.checked_bases plan.source y plan.absent D.2
      exact Checked.weaken cert (fun all => (good all).elim) (fun _ _ yes => yes)
  · intro matching
    rw [← point]
    exact sheet_keys off i D chunks xs stmt matching

/-- A failed sheet identity at any bit point gives a fixed nonzero
polynomial. Every successful load callback must make its restriction zero. -/
private theorem load_keys (load : i.frame.ranks .load ≠ 0) (store : i.frame.ranks .store = 0)
    (chunks : ChunksHold i D.2)
    (f : Family) (α : Straddle.KeyCoefficients F128) (b : Fin 6 → F128)
    (u : Fin (i.frame.decodeTable D.2 f).logRecords → F128)
    (bad : ¬ TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun j => (rowAt i D.2 (Fin.ofNat _ j)).1.key) α b u) :
    LocalChecked off aux i D False := by
  obtain ⟨r, ne, deg, vanish⟩ := failed_key _ _ _ _ _ _ bad
  apply LocalChecked.mono off aux i D ne
  apply localChecked_of_exchange
  refine fun tr _ => ?_
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let c := ResumedStore.closing off i D tr
  let cost := CompressedBudget.cycleRate i aux
  let h : History i.frame .load := .loadOnly load store
  let next := GroupedSlots.resume (placement i) (reader i).program c (.inl load)
    (ResumeCycles.run off i (RunSlots.routeAt i D.2))
  dsimp only [RunSlots.exchange, GroupedSlots.run]
  erw [dite_eq_right load, dite_eq_left store, CompressedBudget.load_only i aux load store]
  refine NativeSlotReturn.checked_align (GroupedSlots.wire_load i.frame (localTail i).spec
    load store) _ D.2 _ _ (closing_keys i (reader i).program D.2 (ResumeCycles.stop i)
      cost c h next aux rfl r deg ?_)
  intro x m sent ok z v
  let reply := Commitment.decodedReply (placement i) (reader i).program c h x m sent ok
  exact Checked.weaken (load_match off aux i D chunks tr h (reply.selections (triple z)) v)
    (fun atPoint => vanish v.claims.slotPoint (atPoint f α u)) (fun _ _ yes => yes)

end LoadKeys

/-- First recover the load keys with the corrected router. Once the keys
hold, a virtual load cannot coincide with a native store. -/
private theorem load_slots (load : i.frame.ranks .load ≠ 0) (store : i.frame.ranks .store = 0)
    (lanes : LaneResidualZero i D) (chunks : ChunksHold i D.2) :
    LocalChecked off aux i D (SlotCycleHolds i D.2) := by
  by_cases key : ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun j => (rowAt i D.2 (Fin.ofNat _ j)).1.key) α b u
  · exact LocalChecked.mono off aux i D (sheets_of_links i D ⟨.load, load⟩ lanes chunks key)
      (load_values off aux i D load store chunks key)
  push Not at key
  obtain ⟨f, α, b, u, bad⟩ := key
  exact LocalChecked.mono off aux i D False.elim
    (load_keys off aux i D load store chunks f α b u bad)

/-- With no live rank a load has no residual term. A reserved store still
uses the closing proof on every physical rank. -/
private theorem idle_slots (idle : IdleCrossings i) (lanes : LaneResidualZero i D)
    (chunks : ChunksHold i D.2) : LocalChecked off aux i D (SlotCycleHolds i D.2) := by
  have link := sheets_of_links i D idle.1 lanes chunks
    (fun f α b u => keyLink_of_empty _ (idle.2 f) _ _ α b u)
  by_cases store : i.frame.ranks .store = 0
  · have absent (g : ℕ) : (i.frame.census .load).unrank g = none := by
      rw [← Option.not_isSome_iff_eq_none, (i.frame.census .load).unrank_isSome_iff, idle.2 .load]
      exact Nat.not_lt_zero _
    have load : AdaptiveClosing.Truth (placement i) (reader i).program D.2 .load := by
      apply AdaptiveClosing.of_identity
      intro x
      unfold AdaptiveClosing.residual Straddle.valuePoly
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun k _ => ?_
      refine mul_eq_zero_of_right _ ?_
      change (Placed.witness (placement i) (reader i).program D.2 .load).residual
        (shape i.frame .load) g k = 0
      simp [Straddle.ValueWitness.residual, shape, absent]
    refine ⟨Obligations.keep _ fun _ _ => link ?_⟩
    intro f active
    cases f with
    | load => exact load
    | store => exact (active store).elim
  exact LocalChecked.mono off aux i D link (store_values off aux i D store chunks)

/-- A reserved store opens the committed increments. Its selected cycle
check also protects every reserved family's key link. -/
private theorem store_slots (store : i.frame.ranks .store ≠ 0)
    (lanes : LaneResidualZero i D) (chunks : ChunksHold i D.2) :
    LocalChecked off aux i D (SlotCycleHolds i D.2) := by
  by_cases key : ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun j => (rowAt i D.2 (Fin.ofNat _ j)).1.key) α b u
  · exact LocalChecked.mono off aux i D (sheets_of_links i D ⟨.store, store⟩ lanes chunks key)
      (store_values off aux i D store chunks)
  push Not at key
  obtain ⟨f, α, b, u, bad⟩ := key
  exact LocalChecked.mono off aux i D False.elim (store_keys off aux i D store chunks f α b u bad)

end Sheets

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
