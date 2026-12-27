import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Exchange.Corrected
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Batches
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Tables
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Separation
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdaptiveClosing

/-!
# Passing sheet checks through crossing registration

The value messages select a history but do not change the sheets. A failed decode ends
the play. Every successful decode reaches one grouped slot batch. Its six shared and
eleven native rounds restrict the same polynomial, independently of the selected gathers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open Spec.Epoch1 (Instance Shape PlacedHeader)
open Commitment (Bundle reader Closing decodedReply afterClosing closingReply closingUniform)
open CrossingRegistration
open CrossingRegistration.AdmittedShape (Auxiliary)
open CrossingRegistration.FinalGather (History)
open CrossingRegistration.ActualGather (Decoded Result Five Triple triple lanes exitOf)
open CrossingRegistration.ResumeCycles (placement localTail)
open Router.Slots (Checked Errors Tracks restrictSlots)
open Straddle (Family ValueFields)
open Memory.Bytecode.HostComposition (errors)
open Obligations
open private NativeSlotReturn.checked_align NativeSlotReturn.finish from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {s : Shape} {a : Admitted} {B : OracleBundle} {v : Reduce.Cycles.TableView a B}
  {p : Placement v} {f : Family}

section Messages

variable {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data) (S : Prop) (cost : Errors q)
    (stop : Script B .empty Unit OracleProtocolSpec.done)

/-- **A fixed assertion passes a closing reply.** The value point draw keeps the assertion. A
failed decode stops the play. A decoded reply goes on to its retained slot batch.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem closing_reply_checked (c : Closing p) (h : History p.frame f)
    (next : Selections p.frame → Result p → Script B .empty Unit q)
    (later : ∀ x m sent ok,
      Checked ((decodedReply p n c h x m sent ok).retained next) d S (fun _ _ => True)
        (errors (p := FinalGather.groupedSpec (exitOf p)) (FinalGather.charges f (exitOf p)) cost)) :
    Checked (closingReply p n c h stop next) d S (fun _ _ => True)
      (BudgetSlots.closingPrice p.frame f cost) := by
  have step (x : Point p.frame f) (m : Message f) (answer : Option (ValueFields F128))
      (ok : decode f m = answer) :
      letI := closingUniform (exitOf p) q answer
      Checked (afterClosing p n c h stop next x m answer ok) d S (fun _ _ => True)
        (BudgetSlots.closingRate f (exitOf p) cost answer) := by
    cases answer with
    | none => exact AdaptiveClosing.stop_checked d (fun _ _ => True) stop S
    | some sent => exact later x m sent ok
  let _ := @Choreo.HasUniformChallenges.message (Message f)
    (fun m => Commitment.closingChild (exitOf p) q (decode f m)) fun m =>
      closingUniform (exitOf p) q (decode f m)
  unfold closingReply Commitment.reply
  refine Checked.draw (fun _ => S) (fun bad => by simp [bad]) fun x => ?_
  exact ⟨.messageKeep fun m => Classical.choice (step x m _ rfl)⟩

/-- **A fixed assertion passes the earlier load reply.** The point draw and the triple draw keep
the assertion. A failed decode stops the play.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem earlier_reply_checked (place : Placement v)
    (next : Sample place.frame .load → Script B .empty Unit q)
    (later : ∀ sample, Checked (next sample) d S (fun _ _ => True) cost) :
    Checked (Commitment.tripleReply place n .load stop next) d S (fun _ _ => True)
      (BudgetSlots.earlierPrice place.frame cost) := by
  have step (x : Point place.frame .load) (m : Message .load) (answer : Option (ValueFields F128))
      (ok : decode .load m = answer) :
      letI := afterUniform q answer
      Checked (afterMessage stop next x m answer ok) d S (fun _ _ => True)
        (BudgetSlots.earlierRate cost answer) := by
    cases answer with
    | none => exact AdaptiveClosing.stop_checked d (fun _ _ => True) stop S
    | some sent =>
      exact Checked.draw (k := fun z : Triple => next ⟨x, m, sent, ok, z⟩)
        (err := BudgetSlots.drawRate Triple (Ledger.nodeError 1) cost) (fun _ => S)
        (fun bad => by simp [bad]) (fun z => later ⟨x, m, sent, ok, z⟩)
  let _ := @Choreo.HasUniformChallenges.message (Message .load)
    (fun m => afterSpec q (decode .load m)) fun m => afterUniform q (decode .load m)
  unfold Commitment.tripleReply Commitment.reply
  refine Checked.draw (fun _ => S) (fun bad => by simp [bad]) fun x => ?_
  exact ⟨.messageKeep fun m => Classical.choice (step x m _ rfl)⟩

end Messages

variable (off : s.placement.integer = none) (aux : Auxiliary) (i : Instance s)
    (D : (Bundle s).Data) (tr : OracleTranscript (IndexedOuter.spec s))

private theorem occupied (cap : HasCrossingCapacity i) :
    i.frame.ranks .load ≠ 0 ∨ i.frame.ranks .store ≠ 0 := by
  obtain ⟨k, hk⟩ := cap
  cases k
  exacts [Or.inl hk, Or.inr hk]

private theorem through_exchange (cap : HasCrossingCapacity i) (S : Prop)
    (later :
      letI : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
      let c := ResumedStore.closing off i D tr
      let next := GroupedSlots.resume (placement i) (reader i).program c (occupied i cap)
        (ResumeCycles.run off i (RunSlots.routeAt i D.2))
      ∀ (k : Family) (h : History i.frame k) x m sent ok,
        Checked ((decodedReply (placement i) (reader i).program c h x m sent ok).retained next)
          D.2 S (fun _ _ => True) (errors (p := FinalGather.groupedSpec (exitOf (placement i)))
            (FinalGather.charges k (exitOf (placement i))) (CompressedBudget.cycleRate i aux))) :
    @Checked (Original.bundle i.frame) .empty Unit (RunSlots.exchangeWire i)
      (@GroupedSlots.wireUniform i.frame (localTail i).spec ⟨(localTail i).uniform⟩)
      (RunSlots.exchange off i (RunSlots.routeAt i D.2)
        (OuterBind.forward i ((IndexedOuter.run off i).eval D tr).2.1))
      D.2 S (fun _ _ => True) (CompressedBudget.exchangeRate i aux) := by
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let c := ResumedStore.closing off i D tr
  let next := GroupedSlots.resume (placement i) (reader i).program c (occupied i cap)
    (ResumeCycles.run off i (RunSlots.routeAt i D.2))
  have close (k : Family) (h : History i.frame k) :=
    closing_reply_checked (reader i).program D.2 S (CompressedBudget.cycleRate i aux)
      (ResumeCycles.stop i) c h next (later k h)
  unfold RunSlots.exchange
  dsimp only
  unfold GroupedSlots.run
  by_cases l : i.frame.ranks .load = 0
  · by_cases st : i.frame.ranks .store = 0
    · exact ((occupied i cap).elim (· l) (· st)).elim
    erw [CompressedBudget.store_only i aux l st, dite_eq_left l, dite_eq_right st]
    exact NativeSlotReturn.checked_align _ _ _ _ _ (close .store (.storeOnly l st))
  · by_cases st : i.frame.ranks .store = 0
    · erw [CompressedBudget.load_only i aux l st, dite_eq_right l, dite_eq_left st]
      exact NativeSlotReturn.checked_align _ _ _ _ _ (close .load (.loadOnly l st))
    erw [CompressedBudget.both i aux l st, dite_eq_right l, dite_eq_right st]
    refine NativeSlotReturn.checked_align _ _ _ _ _ ?_
    exact earlier_reply_checked (reader i).program D.2 S
      (BudgetSlots.closingPrice i.frame .store (CompressedBudget.cycleRate i aux))
      (ResumeCycles.stop i) (placement i)
      (fun prior => closingReply (placement i) (reader i).program c (.both l st prior)
        (ResumeCycles.stop i) next) (fun prior => close .store (.both l st prior))

section Slots

open MvPolynomial Router.Slots Router.Slots.Virtual
open Integer.Bridge (wordBits)
open private Router.Slots.track_scheduled Router.Slots.track_message
  Router.Slots.Tracks.start Router.Slots.head_degree Router.Slots.prefix_full from
  BinaryJoltQed.Piop.Router.Slots.Proofs.Carry

private theorem track_check {A : Type} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    {script : Script B B A q} {data : B.Data} {state : Prop}
    {post : A → B.Data → Prop} {err : Errors q} {name : String} {flag : Bool}
    (cert : Tracks script data state post err) :
    Tracks (Choreo.check name flag script) data state post err := cert

/-- **The slot prefix restricts a polynomial at its slot point.** Take a polynomial of degree at
most two in each slot variable. The six word-bit rounds and the native rounds of the prefix
restrict it to the output slot point.
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
theorem slot_prefix_tracks {m : ℕ} (native : Hosted.NativePart B slotsShape)
    (t : ℕ) (gs : List (RoutedGather B)) (e : VirtualOperands.ExitShape)
    (poly : MvPolynomial (Fin slotCount ⊕ Fin m) F128)
    (deg : ∀ j, poly.degreeOf (.inl j) ≤ 2) (claims : Weights) (data : B.Data) :
    Tracks (prefixProtocol native t gs e claims) data (poly = 0)
      (fun out _ => restrictSlots poly out.1 = 0) (prefixRoundError e) := by
  let r := fun _ : B.Data => poly
  unfold prefixProtocol prefixRoundError
  apply Tracks.bind (mid := fun _ _ => poly = 0)
  · refine ⟨.oracleChallenge (fun _ => poly = 0) ?_ (fun _ => .done fun h => h)⟩
    intro hn
    simp [hn]
  rintro ⟨target, weights, _⟩ d
  apply track_check
  apply Tracks.bind (mid := fun out _ => out.2.2.length + 0 ≠ wordBits ∨
    vanished poly ([] ++ out.2.2))
  · refine Router.Slots.Tracks.start (Router.Slots.track_scheduled (O := B) r (fun _ => deg) [] _ wordBits _
      (Router.Slots.head_degree [jointShape]) (by decide) _ d) ?_
    simp [r, vanished_nil]
  rintro ⟨claim, _, xs⟩ d
  by_cases hx : xs.length = wordBits
  case neg => exact Tracks.of_true (Or.inl hx)
  apply Router.Slots.track_message
  intro exitValue
  apply Router.Slots.track_message
  intro fields
  apply Tracks.bind (mid := fun out _ => out.2.2.length + 0 ≠ slotsShape.rounds - wordBits ∨
    vanished poly (xs ++ out.2.2))
  · have le : 2 ≤ Hosted.nativeMaxDegree slotsShape :=
      Finset.le_sup (f := slotsShape.degrees) (Finset.mem_univ (0 : Fin slotCount))
    refine Router.Slots.Tracks.start (Router.Slots.track_scheduled (O := B) r (fun _ => deg) xs _ _
      (Hosted.prefixTailDegreeSchedule slotsShape wordBits) (fun _ => le)
      (by rw [hx]; decide) _ d) ?_
    simp [r, hx]
  rintro ⟨finalClaim, _, ys⟩ d
  refine ⟨.messageKeep fun _ => .done fun hn hz => hn (Or.inr ?_)⟩
  exact Router.Slots.prefix_full poly xs ys hx (of_not_not fun h => hn (Or.inl h)) hz

include aux in
/-- **A grouped slot batch restricts a polynomial at its slot point.** The batch of a decoded
reply draws the lane pair. It then runs the slot prefix.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem grouped_slot_checked {m : ℕ} (u : Decoded p f) (same : p.frame = i.frame)
    (data : B.Data) (poly : MvPolynomial (Fin 17 ⊕ Fin m) F128)
    (deg : ∀ j, poly.degreeOf (.inl j) ≤ 2) :
    Checked u.grouped data (poly = 0)
      (fun y _ => restrictSlots poly y.2.claims.slotPoint = 0)
      (FinalGather.charges f (exitOf p)) := by
  obtain ⟨_, _, _, prices, _⟩ := FinalGather.prices i aux same u.history
  apply Checked.of_tracks
  unfold Decoded.grouped
  apply Router.Slots.track_challenge
  intro z
  rw [prices z]
  let gs := u.gathers (u.sample (triple z))
  refine Tracks.bind (slot_prefix_tracks (slotsNative u.routing u.input (lanes z)) a.logT gs
    (exitOf p) poly deg (prefixClaims u.input (lanes z) gs) data) ?_
  exact fun _ _ => ⟨.done fun h => h⟩

/-- **The retained reply continues from its slot batch.** Take a certificate of the grouped batch
and one of the continuation at each output. Together they give a certificate of the retained reply.
-/
theorem retained_reply_checked {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    (u : Decoded p f) (d : B.Data) (next : Selections p.frame → Result p → Script B .empty Unit q)
    (later : Errors q) {state : Prop} {mid : Five × Result p → B.Data → Prop}
    (first : Checked u.grouped d state mid (FinalGather.charges f (exitOf p)))
    (step : ∀ z v, Checked (next (u.selections (triple z)) v) d
      (mid (z, v) d) (fun _ _ => True) later) :
    Checked (u.retained next) d state (fun _ _ => True)
      (errors (p := FinalGather.groupedSpec (exitOf p)) (FinalGather.charges f (exitOf p)) later) := by
  unfold Decoded.retained
  with_reducible
    exact CrossingRegistration.ActualGather.NoM.bind_draw (B := B) (V := Result p)
      (e := exitOf p) (q := q) (fun z => u.slots (u.sample (triple z))) u.grouped
      (fun y => next (u.selections (triple y.1)) y.2) d state mid
      (FinalGather.charges f (exitOf p)) later
      (fun z v => v.claims.laneCoefficients = lanes z ∧
        v.count = (u.gathers (u.sample (triple z))).length)
      (fun _ _ => True) (u.slot_eval d) first (fun _ _ _ _ => trivial) (fun z v _ => step z v)

/-- **The packed slot result keeps the virtual slot point.** Let the gather list be nonempty. The
slot input of a cast virtual output then has that output's slot point. -/
theorem packed_slot_point (frame : PlacedHeader) (gs : List (RoutedGather B)) (ne : gs ≠ [])
    (pack : VirtualOutput ⟨a.logT⟩ (families frame).exitShape = SlotResult a frame gs)
    (out : VirtualOutput ⟨a.logT⟩ (families frame).exitShape) :
    (inputOf a frame gs (cast pack out)).slotPoint = out.claims.slotPoint := by
  cases gs with
  | nil => exact (ne rfl).elim
  | cons => rfl

end Slots

open MvPolynomial
open private CrossingRegistration.checked_step from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private CrossingRegistration.cycle_data from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedOuter

private theorem exchange_poly (cap : HasCrossingCapacity i)
    (q : MvPolynomial (Fin 17 ⊕ Fin (reader i).admitted.logT) F128)
    (deg : ∀ j, q.degreeOf j ≤ 2)
    (later : ∀ xs out,
      let route := RunSlots.routeAt i D.2
      let p := ResumeCycles.plan off i route xs
      let stmt := ResumeCycles.statement off i route xs out
      @Checked (Original.bundle i.frame) .empty Unit (localTail i).spec ⟨(localTail i).uniform⟩
        (ResumeCycles.run off i route xs out) D.2
        (restrictSlots q (p.host.native.view stmt).slotPoint = 0)
        (fun _ _ => True) (CompressedBudget.cycleRate i aux)) :
    ExchangeChecked off aux i D (q = 0) := by
  refine fun t _ => through_exchange off aux i D t cap (q = 0) ?_
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  intro c next k h x m sent ok
  let u := decodedReply (placement i) (reader i).program c h x m sent ok
  have first := grouped_slot_checked aux i u rfl D.2 q (fun j => deg (.inl j))
  refine retained_reply_checked u D.2 next (CompressedBudget.cycleRate i aux) first ?_
  intro z v
  let xs := u.selections (triple z)
  let pack := GroupedSlots.result_eq (placement i) (reader i).program c (occupied i cap) xs
  have point := ResumeCycles.input_eq off i (RunSlots.routeAt i D.2) xs (cast pack v)
  have eq := (congrArg (fun r : Router.Cycles.Input (reader i).admitted => r.slotPoint)
    point).trans (packed_slot_point (a := (reader i).admitted) i.frame _
      (GroupedSlots.nonempty (placement i) (reader i).program c (occupied i cap) xs) pack v)
  refine Checked.weaken (later xs (cast pack v)) ?_ (fun _ _ yes => yes)
  exact fun zero => (congrArg (restrictSlots q) eq).symm.trans zero

private theorem batches_at_exchange (cap : HasCrossingCapacity i) :
    ExchangeChecked off aux i D
      (Protocol.ChunksOneHot (reader i).admitted.widths
        (fieldTable ((ResumeCycles.oracles i).trace D.2)) ∧
        Protocol.EntryPc (reader i).admitted.widths (fieldTable ((ResumeCycles.oracles i).trace D.2))
          (reader i).program.pub ∧
        Constraints.Run.FinalRowHalts (reader i).program.configuration (reader i).admitted.widths
          (reader i).program.pub (reader i).admitted.statement.panic) := by
  let r := reader i
  obtain ⟨q, deg, recover, vanish⟩ :=
    NativeObligations.chunk_entry_polynomial r.program ((ResumeCycles.oracles i).trace D.2)
  have tree := exchange_poly off aux i D cap q deg
    (NativeObligations.resume_check off aux i (RunSlots.routeAt i D.2) D.2 q deg vanish)
  let _ : Choreo.HasUniformChallenges (RunSlots.exchangeWire i) :=
    @GroupedSlots.wireUniform i.frame (localTail i).spec ⟨(localTail i).uniform⟩
  exact fun t ok => Checked.weaken (tree t ok) recover (fun _ _ yes => yes)

private theorem checked_batches (cap : HasCrossingCapacity i) :
    LocalChecked off aux i D (ChunksHold i D.2 ∧ BytecodeHolds i D.2) := by
  let r := reader i
  refine LocalChecked.mono off aux i D ?_
    (localChecked_of_exchange off aux i D (batches_at_exchange off aux i D cap))
  intro facts
  have rows : HEq r.program.pub (SheetExtraction.selectedRows i) :=
    r.pub.trans (cast_heq (congrArg₂ Protocol.Tables.PublicRows i.selectedLayout.2.2.1.symm
      i.selectedLayout.2.2.2.symm) i.base.pub).symm
  obtain ⟨hot, entry, halt⟩ := NativeObligations.reindex_batch_facts r.program r.time r.widths rows
    (D.2 ⟨0, Nat.two_pow_pos _⟩) facts
  rw [r.config, r.panic] at halt
  obtain ⟨_, k, final, valid⟩ := halt
  refine ⟨hot, entry, ?_⟩
  intro j hj
  obtain rfl := Option.some.inj (hj.symm.trans final)
  exact valid

section Advice

open Memory
open NativeObligations (UnreservedAdviceHolds)
open private Constraints.Run.Epoch1.adviceAt from
  BinaryJoltQed.Piop.Ports.Proofs.Run.UnreservedAdvice
open private Router.Slots.mleAt_eq_eval from BinaryJoltQed.Piop.Router.Slots.Proofs.Relation
open private Memory.Bytecode.mle_bits from BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Language
open private Reduce.Ports.renamed_degree from BinaryJoltQed.Piop.Reduce.Ports.Proofs.ZicclsmDecode

private theorem advice_memory {f : PlacedHeader}
    {ht : f.logT = a.logT} {hr : f.logKRam = a.logKRam} {hw : f.widths = a.widths}
    (p : Native (Original.oracles f a ht) (Original.placement f a ht hr hw))
    (z : CycleResult p.host p.source.links (Original.placement f a ht hr hw))
    (d : f.Sheets) (enabled : p.program.configuration.m = true) :
    MemoryCarry.Protects p z d
      (Protocol.EvalContext.mleAt (p.host.cyclePoint z.after.output)
        (Protocol.Tables.fetch a.widths (fieldTable ((Original.oracles f a ht).trace d))
          (Bytecode.adviceRowTable p.program)) = 0) := by
  let S := Protocol.EvalContext.mleAt (p.host.cyclePoint z.after.output)
    (Protocol.Tables.fetch a.widths (fieldTable ((Original.oracles f a ht).trace d))
      (Bytecode.adviceRowTable p.program)) = 0
  unfold MemoryCarry.Protects
  let s := p.source
  let off := p.absent
  let _ : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec :=
    ⟨(MemoryCarry.moves p).uniform⟩
  let tail := BytecodeFinish.schedule s
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let g := portGeometry f
  let plan := (readPlan g).toPortPlan
  let sources := (Crossings.fromRouter z.after).sources s.records
  let reads := z.reads s.native
  let target := slotTarget g z.fields
  let hooks := readHooks (geometry := g) s.native sources
  let read := Read.Epoch1.readProtocol (readConfig s.native) (Original.bundle f) s.trace
    (readPlan g) hooks (reads.toInput, target)
  let view := valueView (geometry := g) s.native (Original.table f a) sources reads
  let value := fun u : Read.ConfiguredOutput (readConfig s.native) plan =>
    Value.recordProtocol _ view (Read.ConfiguredOutput.native plan u)
  let claim := fun (u : Read.ConfiguredOutput (readConfig s.native) plan)
      (v : Read.ReadOutput (readConfig s.native) ×
        Value.ValueClaims (valueTables (geometry := g) s.native (Original.table f a) sources)) =>
    (⟨reads, target, slotTarget_present g z.fields, u, v.2⟩ :
      MemoryClaims (geometry := g) s.native (Original.table f a) sources)
  let after := fun u => Batches.step (value u) (PhaseMap.hosted .memoryValue 2)
    (fun v => BytecodeFinish.batches s z (claim u v) off)
  let q := FreeM.append (Value.valueEvaluationProtocolSpec a.logT
    (Read.writerCount plan)) fun _ => tail.spec
  have runs : ∀ u, (after u).Follows q := fun u =>
    ⟨tail.spec, rfl, fun v => BytecodeFinish.follows s z (claim u v) off⟩
  let readCost := Read.configuredRoundError plan a.logKRam a.logT
  let valueCost := Value.valueEvaluationRoundError a.logT (Read.writerCount plan)
  let lastCost := BytecodeFinish.combinedErrors s
  have step : withoutInteger p.source p.absent (Original.access f a) z =
      Batches.step read (PhaseMap.hosted .memoryRead 3) after := rfl
  rw [step]
  intro rest h
  refine CrossingRegistration.checked_step (q := q) (schedule := (MemoryCarry.moves p).spec)
    read (PhaseMap.hosted .memoryRead 3) after runs h d
    (mid := fun _ _ => S) (err := readCost)
    (errors valueCost lastCost) (MemoryCarry.cost p) (fun _ => rfl) Obligations.held ?_
  intro trRead rd _readOk
  have kept : rd.2.2 = d := EpochReadChecked.read_stable (readConfig s.native)
    (Original.bundle f) s.trace (readPlan g) hooks reads.toInput target d trRead
  let r := Read.ConfiguredOutput.native plan rd.2.1
  refine CrossingRegistration.checked_step (q := tail.spec) (schedule := q)
    (value rd.2.1) (PhaseMap.hosted .memoryValue 2)
    (fun v => BytecodeFinish.batches s z (claim rd.2.1 v) off)
    (fun v => BytecodeFinish.follows s z (claim rd.2.1 v) off)
    (runs rd.2.1) rd.2.2 (mid := fun _ _ => S)
    (err := valueCost) lastCost (errors valueCost lastCost) (fun _ => rfl) Obligations.held ?_
  intro trValue vals _valueOk
  have stable := (RecordValueChecked.kept _ view r rd.2.2 trValue).2
  have same : vals.2.2 = d := by
    show @Eq (Original.bundle f).Data vals.2.2 d
    with_reducible exact stable.trans kept
  rw [same]
  let m := claim rd.2.1 vals.2.1
  refine Checked.weaken (BytecodeFinish.checked_bytecode_finish s z m off d) ?_ (fun _ _ ok => ok)
  rintro ⟨before, _⟩
  have adv : p.program.configuration.adv = true := by
    simp only [BinaryJoltQed.Bytecode.Configuration.adv_eq, enabled, Bool.true_or]
  have zero := Constraints.Run.Epoch1.adviceAt p.program (bytecodeOccupancy f)
    (s.bytecode z m) (s.trace d) adv off before.1.2.1
  rw [s.bytecode_cycle z m, Original.trace_eq f a ht hr hw s d] at zero
  unfold S
  rw [(s.output_points z.after.output).2.1]
  exact zero

private theorem checked_advice (cap : HasCrossingCapacity i) :
    LocalChecked off aux i D (UnreservedAdviceHolds i D.2) := by
  let d := D
  let r := reader i
  let b := (ResumeCycles.oracles i).trace d.2
  let f := Protocol.Tables.fetch r.admitted.widths (fieldTable b)
    (Memory.Bytecode.adviceRowTable r.program)
  let q : MvPolynomial (Fin 17 ⊕ Fin r.admitted.logT) F128 :=
    rename Sum.inr (MLE fun j => f (finFunctionFinEquiv j))
  have deg : ∀ j, q.degreeOf j ≤ 2 := by
    intro j
    exact (Reduce.Ports.renamed_degree Sum.inr_injective
      (MLE fun u => f (finFunctionFinEquiv u)) (fun _ => 1) (MLE_degreeOf _) j).trans one_le_two
  have evaluate (x : Fin 17 → F128) (z : Fin r.admitted.logT → F128) :
      eval (Sum.elim x z) q = Protocol.EvalContext.mleAt z f := by
    unfold q
    rw [eval_rename, Sum.elim_comp_inr, ← Router.Slots.mleAt_eq_eval]
    simp only [Equiv.apply_symm_apply]
  by_cases enabled : r.program.configuration.m = true
  · refine LocalChecked.mono off aux i d ?_
      (localChecked_of_exchange off aux i d (exchange_poly off aux i d cap q deg ?_))
    · intro vanish _
      have pub : HEq (SheetExtraction.selectedRows i) i.base.pub :=
        cast_heq (congrArg₂ Protocol.Tables.PublicRows i.selectedLayout.2.2.1.symm i.selectedLayout.2.2.2.symm) _
      refine ⟨r.admitted, r.program, r.time.symm, r.widths.symm, r.config, r.pub.trans pub.symm, ?_⟩
      refine fun j => ?_
      change f j = 0
      rw [← Memory.Bytecode.mle_bits j f, ← evaluate (fun _ => 0), vanish, map_zero]
    intro xs out route p stmt
    let tail := localTail i
    let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
    let _ : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec :=
      ⟨(MemoryCarry.moves p).uniform⟩
    let rest := withoutInteger p.source p.absent (Original.access i.frame r.admitted)
    have first := NativeObligations.cycle_batch_restricts p.source stmt d.2
      (Ledger.phaseLoss (AdmittedShape.replay i aux).linkGroups) q deg
    refine CrossingRegistration.checked_step (q := (MemoryCarry.moves p).spec) (schedule := tail.spec)
      (p.source.run stmt) p.source.checkedPhases rest (MemoryCarry.follows p)
      (ResumeCycles.follows off i route xs out) d.2
      (err := cycleWeightError p.source
        (Ledger.nodeError (Ledger.phaseLoss (AdmittedShape.replay i aux).linkGroups)))
      (MemoryCarry.cost p) (CompressedBudget.cycleRate i aux)
      (fun _ => CompressedBudget.staged i aux off route xs) first ?_
    refine fun body _ => ?_
    have kept := CrossingRegistration.cycle_data p.source stmt d.2 body
    generalize (p.source.run stmt).eval d.2 body = result at kept ⊢
    rw [kept]
    refine Checked.weaken (advice_memory p result.2.1 d.2 enabled (MemoryCarry.follows p result.2.1))
      (fun h => (evaluate _ _).trans h) (fun _ _ ok => ok)
  · have disabled : UnreservedAdviceHolds i d.2 := by
      intro on
      exact False.elim (enabled ((congrArg (fun cfg => cfg.m) r.config).trans on))
    exact ⟨Obligations.keep _ fun _ _ => disabled⟩

end Advice

section LoadKeys

open Router.Cycles (ConfiguredOracles linkDrawCount)
open Reduce.Ports (PortGeometry occupiedFamilies)
open Memory.Read (readFieldTable)
open Protocol.Tables (ofBool)
open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open private Straddle.pair_fields from BinaryJoltQed.Piop.Straddle.Proofs.KeyLink.Agreement
open private Straddle.decode_kind from BinaryJoltQed.Piop.Straddle.Proofs.Link
open private Memory.Bytecode.selected_variant from
  BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Configured
open private CrossingRegistration.reader_mem from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records
open private MatchingLoss.trace_live MatchingLoss.atCycle from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.MatchingLoss

private theorem kind_draw {g : PortGeometry} (t : ReservedTable g .load)
    (occ : Family.load ∈ occupiedFamilies g) {n : ℕ} (size : n = linkDrawCount (keyPhase g))
    (rank : ℕ) :
    ∃ r : Fin n → F128, keyCoefficients g (List.ofFn r) .load = ⟨1, 0⟩ ∧
      t.point (List.ofFn r) = Straddle.rankPoint t.table.logRecords rank := by
  let k := keyStart g .load
  have space : k + 2 + g.recordBits .load ≤ n := size.symm ▸ key_space occ
  let r : Fin n → F128 := fun j =>
    if j.val = k then 1 else if k + 2 ≤ j.val ∧ rank.testBit (j.val - (k + 2)) then 1 else 0
  have one : k < n := by omega
  have two : k + 1 < n := by omega
  refine ⟨r, ?_, ?_⟩
  · simp [keyCoefficients, Straddle.KeyCoefficients.ofVector, List.getD, ← show k = keyStart g .load from rfl,
      one, two, r, show ¬ k + 2 ≤ k + 1 by omega]
  · funext j
    have bound : k + 2 + j.val < n := by have := t.dimension; omega
    change (List.ofFn r).getD (k + 2 + j.val) 0 = _
    simp [List.getD, bound, r, show k + 2 + j.val ≠ k by omega, Straddle.rankPoint]

variable {o : ConfiguredOracles a} {view : Reduce.Cycles.TableView a o.bundle}
    {place : Placement view} (plan : Native o place)

private theorem at_rank (t : Straddle.Table .load) (code addr : ℕ → F128)
    (fits : t.census.live ≤ 2 ^ t.logRecords) (k : ℕ) (live : k < t.census.live) :
    Straddle.keyRecordSum t.records code addr ⟨1, 0⟩ (Straddle.rankPoint t.logRecords k) =
      code k := by
  change ∑ l ∈ Finset.range t.census.live, cubeWeight (Straddle.rankPoint t.logRecords k) l *
    ((1 : F128) * code l + 0 * addr l) = code k
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr live)]
  · rw [Straddle.cubeWeight_rankPoint (live.trans_le fits) (live.trans_le fits), ite_eq_left rfl]
    simp
  · intro l hl ne
    rw [Straddle.cubeWeight_rankPoint (live.trans_le fits) ((Finset.mem_range.mp hl).trans_le fits),
      ite_eq_right (Ne.symm ne), zero_mul]

private theorem kind_at_load (stmt : plan.Statement) (d : o.bundle.Data)
    (occ : Family.load ∈ occupiedFamilies (portGeometry place.frame))
    (matchKey : ∀ r, plan.source.KeyMatching stmt d r)
    (k : ℕ) (live : k < (plan.tables d .load).table.census.live)
    (j : Fin (2 ^ a.logT)) (time : ((plan.tables d .load).table.row k).cycle = j.val) :
    Protocol.Tables.fetch a.widths (fieldTable (plan.trace d))
      (Memory.Bytecode.straddleRowTable plan.program) j = (plan.tables d .load).table.recordCode k := by
  let g := portGeometry place.frame
  let t := plan.source.tables d .load
  let b := Protocol.EvalContext.slice (plan.input stmt).slotPoint 0 6
  let code := Protocol.Tables.fetch a.widths (fieldTable (plan.trace d))
    (Memory.Bytecode.straddleRowTable plan.program)
  let addr := fun j => addressValue a.widths b (plan.trace d j)
  have fit := matchesGeometry_of_families plan.host (geometry := .ofPlaced place.frame)
    plan.source.families
  obtain ⟨r, coeff, point⟩ := kind_draw t occ (congrArg linkDrawCount fit.phase) k
  have valid := plan.valid d .load
  have fits : t.table.census.live ≤ 2 ^ t.table.logRecords := valid.1.trans valid.2
  have eq := matchKey r .load occ
  change Straddle.linkTableTarget t.table (keyCoefficients g (List.ofFn r) .load) b
      (t.point (List.ofFn r)) = ∑ l : Fin (2 ^ a.logT),
      Straddle.pushWeight t.table.records (cubeWeight (t.point (List.ofFn r))) l.val *
        (keyCoefficients g (List.ofFn r) .load).combine (code l) (addr l) at eq
  rw [coeff, point, ← Straddle.keyRecordSum_eq_linkTableTarget t.table fits,
    MatchingLoss.trace_live t.table a.logT code addr _ _ (fun l _ => plan.cycle_bound d .load l)] at eq
  change (t.table.row k).cycle = j.val at time
  rw [at_rank t.table _ _ fits k live, at_rank t.table _ _ fits k live, time,
    MatchingLoss.atCycle, dite_eq_left j.isLt] at eq
  exact eq.symm

private theorem load_gate (n : Memory.Bytecode.NativeConfiguration a)
    (k : Fin (2 ^ a.logKBytecode)) {kind : Bytecode.AccessKind} (mem : kind ∈ Family.load.kinds)
    (eq : Memory.Bytecode.straddleRowTable n k = Straddle.kindCodeField kind) :
    n.pub.store k = false := by
  cases valid : n.pub.valid k with
  | false => exact (n.encoded.invalid k valid).2.2.2.2.2.1
  | true =>
    obtain ⟨q, v, hv, hq, _, _, _, _, store, _⟩ := n.encoded.kinds k valid
    unfold Memory.Bytecode.straddleRowTable at eq
    rw [Memory.Bytecode.selected_variant n k hv hq] at eq
    have actual := Straddle.decode_kind mem ((v.lineFor n.configuration).access.bind (·.kind)) eq
    refine store.trans ?_
    rw [Protocol.Configured.isStore, actual]
    cases kind <;> first | rfl | simp [Family.kinds] at mem

private theorem no_store (n : Memory.Bytecode.NativeConfiguration a) (B : BitTable a)
    (hot : Protocol.ChunksOneHot a.widths (readFieldTable B)) (j : Fin (2 ^ a.logT))
    {kind : Bytecode.AccessKind} (mem : kind ∈ Family.load.kinds)
    (code : Protocol.Tables.fetch a.widths (fieldTable B) (Memory.Bytecode.straddleRowTable n) j =
      Straddle.kindCodeField kind) :
    Protocol.Tables.store a.widths (readFieldTable B) n.pub j = 0 := by
  have : CharP F128 2 := Memory.Read.Epoch1.charP_of_two CharTwo.add_self_eq_zero
  have embed : ∀ j b, readFieldTable B j b = ofBool (B j b) := fun _ _ => rfl
  have chunks := Constraints.Run.hot_of_embed B a.widths embed hot
  obtain ⟨bound, fetch⟩ := Protocol.bytecodeRowSelected_bytecodeIndex (R := F128) a.widths
    B j (fun x hx => chunks j x (by simp [Protocol.Layout.constraintChunks, hx]))
  let slot : Fin (2 ^ a.logKBytecode) := ⟨_, bound⟩
  have eq : Memory.Bytecode.straddleRowTable n slot = Straddle.kindCodeField kind :=
    (fetch (Memory.Bytecode.straddleRowTable n)).symm.trans code
  have read : Protocol.Tables.store a.widths (readFieldTable B) n.pub j =
      ofBool (n.pub.store slot) := fetch (fun l => ofBool (n.pub.store l))
  rw [read, load_gate n slot mem eq]
  rfl

private theorem live_code {family : Family} (t : Straddle.Table family)
    (r : Ports.Epoch1.CommittedRecord)
    (hr : r ∈ t.live.map (fun row => Ports.Epoch1.ofCrossing row.1 row.2)) :
    ∃ l < t.census.live, (t.row l).cycle = r.cycle ∧
      ∃ kind ∈ family.kinds, t.recordCode l = Straddle.kindCodeField kind := by
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp hr
  obtain ⟨l, hl, found⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨flag, _⟩, tile, rfl⟩ := Option.map_eq_some_iff.mp found
  have kind := (Straddle.pair_fields (family := family)
    (pair := family.pair flag) (List.get_mem _ _)).1
  refine ⟨l, List.mem_range.mp hl, rfl, (family.pair flag).kind, kind, ?_⟩
  simp only [Straddle.Table.recordCode, Straddle.Table.pairAt, tile, Option.map_some,
    Option.getD_some]

private theorem live_gate (stmt : plan.Statement) (d : o.bundle.Data)
    (hot : Protocol.ChunksOneHot a.widths (readFieldTable (plan.trace d)))
    (matchKey : ∀ r, plan.source.KeyMatching stmt d r)
    (f : Family) (load : f = .load) (occ : f ∈ occupiedFamilies (portGeometry place.frame))
    (j : Fin (2 ^ a.logT)) (r : Ports.Epoch1.CommittedRecord)
    (hr : r ∈ plan.source.records f d) (time : r.cycle = j.val) :
    Protocol.Tables.store a.widths (readFieldTable (plan.trace d)) plan.program.pub j = 0 := by
  subst f
  obtain ⟨l, live, cycle, kind, mem, code⟩ := live_code (plan.tables d .load).table r hr
  have linked := kind_at_load plan stmt d occ matchKey l live j (cycle.trans time)
  exact no_store plan.program (plan.trace d) hot j mem (linked.trans code)

/-- Record read hooks see no native increment when no record of a reader lies at a cycle with
a native store increment. -/
private theorem records_disjoint {config : Memory.Read.ReadConfig} {oracle : OracleBundle}
    (plan : Memory.Read.Epoch1.ReadPlan)
    (reads : Fin (Memory.Read.accessorCount plan.toPortPlan) → oracle.Data →
      Memory.Read.Epoch1.FamilyReads)
    (writes : Fin (Memory.Read.writerCount plan.toPortPlan) → oracle.Data →
      List Ports.Epoch1.CommittedRecord)
    (bits : Memory.Read.ReadBits config) (data : oracle.Data)
    (miss : ∀ accessor (j : Fin (2 ^ config.logT)) bit, ∀ r ∈ (reads accessor data).records,
      r.cycle = j.val → Protocol.Tables.store config.widths (readFieldTable bits) config.pub j *
        Protocol.Tables.incTable (readFieldTable bits) bit j = 0) :
    Memory.Read.PortReadsDisjoint config (Memory.Read.Epoch1.recordHooks plan reads writes)
      bits data := by
  intro draws accessor k bit j
  rw [Memory.Read.Epoch1.readTable_toPortPlan plan, mul_assoc]
  exact mul_eq_zero_of_right _ (CrossingRegistration.share_separated (reads accessor data).records
    (reads accessor data).memoryWeight k.val j.val _ (miss accessor j bit))

private theorem load_separated (stmt : plan.Statement) (d : o.bundle.Data)
    (h : History place.frame .load)
    (hot : Protocol.ChunksOneHot a.widths (readFieldTable (plan.trace d)))
    (matchKey : ∀ r, plan.source.KeyMatching stmt d r)
    (y : CycleResult plan.host plan.source.links place) :
    Memory.Read.PortReadsDisjoint (readConfig plan.program)
      (readHooks (geometry := portGeometry place.frame) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records)) (plan.trace d) d := by
  let g := portGeometry place.frame
  refine records_disjoint (config := readConfig plan.program) (readPlan g) _ _ (plan.trace d) d
    fun accessor j bit r hr time => ?_
  let f := readerFamily g accessor
  have occ : f ∈ occupiedFamilies g := CrossingRegistration.reader_mem g accessor
  have load : f = .load := by
    cases e : f with
    | load => rfl
    | store =>
      rw [e] at occ
      exact (bne_iff_ne.mp (List.mem_filter.mp occ).2 (h.closes.2 rfl)).elim
  have records : r ∈ plan.source.records f d := hr
  exact mul_eq_zero_of_left (live_gate plan stmt d hot matchKey f load occ j r records time) _

end LoadKeys

section Outer

private theorem hot_trace (hot : Protocol.ChunksOneHot (reader i).admitted.widths
    (fieldTable ((ResumeCycles.oracles i).trace D.2))) (xs : Selections i.frame) :
    let p := ResumeCycles.plan off i (RunSlots.routeAt i D.2) xs
    Protocol.ChunksOneHot (reader i).admitted.widths (Memory.Read.readFieldTable (p.trace D.2)) := by
  intro p
  rw [← Original.trace_eq i.frame (reader i).admitted (reader i).time
    (reader i).ram (reader i).widths p.source D.2] at hot
  exact hot

open CrossingRegistration.ActualGather

/-- The live-memory step at an accepted cycle run of a selected plan `p`. With every base
point, the read and value checks protect the retained claims and the port fields. Without
one, the base check rejects. -/
private theorem live_memory {f : PlacedHeader} {a : Admitted} {ht : f.logT = a.logT}
    {hr : f.logKRam = a.logKRam} {hw : f.widths = a.widths}
    (base p : Native (Original.oracles f a ht) (Original.placement f a ht hr hw))
    (route : Family → ℕ → ℕ) (xs : Selections f) (same : NoM.selected base route xs = p)
    (occ : Reduce.Ports.occupiedFamilies (portGeometry f) ≠ [])
    (v : Result (Original.placement f a ht hr hw)) (d : f.Sheets) (routed : Route p.source d)
    (valid : BadCycle.Valid (Original.placement f a ht hr hw) d)
    (hot : Protocol.ChunksOneHot a.widths (Memory.Read.readFieldTable (p.trace d)))
    (tr : OracleTranscript p.source.checkedSpec)
    (passed : ∀ chk ∈ ((p.source.run (NoM.statement p occ v)).eval d tr).1, chk.holds = true)
    (separate : (∀ address, BasePoint f ((Original.placement f a ht hr hw).bit d) address) →
      MemoryCarry.Separated p ((p.source.run (NoM.statement p occ v)).eval d tr).2.1 d) :
    let y := ((p.source.run (NoM.statement p occ v)).eval d tr).2.1
    MemoryCarry.Protects p y d (True ∧ LivePost p.source y d ∧
      v.port = Router.Slots.Virtual.honestPortFields a.logT p.host.registered.gathers
        (exitOf (Original.placement f a ht hr hw)) v.alpha v.prefixPoint d) := by
  subst same
  intro y
  let _ : Choreo.HasUniformChallenges (MemoryCarry.moves (NoM.selected base route xs)).spec :=
    ⟨(MemoryCarry.moves (NoM.selected base route xs)).uniform⟩
  intro follows
  by_cases good : ∀ address, BasePoint f ((Original.placement f a ht hr hw).bit d) address
  · exact MemoryCarry.read_step _ y d occ (separate good) valid good (NativeSlotReturn.finish _ y d)
      (MemoryCarry.live_bridge _ y d True _ routed valid good fun input =>
        (ActiveExit.ram_and_ports base occ route xs v d valid good hot tr passed input).2) follows
  · exact Checked.weaken (GuardBases.checked_bases _ y (NoM.selected base route xs).absent d)
      (fun all => (good all).elim) (fun _ _ yes => yes)

private theorem load_memory (h : History i.frame .load) (xs : Selections i.frame)
    (v : Result (placement i)) :
    let d := D.2
    let route := RunSlots.routeAt i d
    let p := ResumeCycles.plan off i route xs
    let occ := NoM.occupied h
    letI : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec :=
      ⟨(MemoryCarry.moves p).uniform⟩
    BadCycle.Valid (placement i) d →
    Protocol.ChunksOneHot (reader i).admitted.widths (Memory.Read.readFieldTable (p.trace d)) →
    ((∀ address, BasePoint i.frame ((placement i).bit d) address) →
      ∀ t : OracleTranscript p.source.checkedSpec,
        let run := (p.source.run (NoM.statement p occ v)).eval d t
        (∀ chk ∈ run.1, chk.holds = true) → MemoryCarry.Separated p run.2.1 d) →
    NoM.AtLiveMemory p occ v d True
      (withoutInteger p.source p.absent (Original.access i.frame (reader i).admitted))
      (q := (MemoryCarry.moves p).spec) (MemoryCarry.follows p) (MemoryCarry.cost p) := by
  intro d route p occ
  let _ : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec := ⟨(MemoryCarry.moves p).uniform⟩
  intro valid hot separate
  unfold NoM.AtLiveMemory
  intro stmt ports body r y passed _kept _linked _split _coverage _alpha _ram
  have sep := fun good => separate good body passed
  have st := live_memory p p route xs rfl occ v d (RunSlots.routeAt_agrees off i xs d) valid hot
    body passed fun good => by with_reducible exact sep good
  unfold MemoryCarry.Protects at st
  show @Checked (Original.bundle i.frame) _ _ _ _ _ _ _ _ _
  with_reducible exact st _

private theorem load_of_separated (cap : HasCrossingCapacity i) (h : History i.frame .load)
    (xs : Selections i.frame) (v : Result (placement i)) :
    let route := RunSlots.routeAt i D.2
    let p := ResumeCycles.plan off i route xs
    let c := ResumedStore.closing off i D tr
    let next := GroupedSlots.resume (placement i) (reader i).program c (occupied i cap)
      (ResumeCycles.run off i route)
    let occ := NoM.occupied h
    Protocol.ChunksOneHot (reader i).admitted.widths (Memory.Read.readFieldTable (p.trace D.2)) →
    (BadCycle.Valid (placement i) D.2 →
      (∀ address, BasePoint i.frame ((placement i).bit D.2) address) →
      ∀ t : OracleTranscript p.source.checkedSpec,
        let run := (p.source.run (NoM.statement p occ v)).eval D.2 t
        (∀ chk ∈ run.1, chk.holds = true) → MemoryCarry.Separated p run.2.1 D.2) →
    @Checked (Original.bundle i.frame) .empty Unit (localTail i).spec ⟨(localTail i).uniform⟩
      (next xs v) D.2 ((v, D.2) ∈ Router.Slots.Virtual.outputLanguage c.routing
        (GroupedSlots.Gs (placement i) (reader i).program c xs) (exitOf (placement i)))
      (fun _ _ => True) (CompressedBudget.cycleRate i aux) := by
  intro route p c next occ hot separate
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let _ : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec := ⟨(MemoryCarry.moves p).uniform⟩
  let access := Original.access i.frame (reader i).admitted
  let rows := OpeningRows.memoryRows i aux
  let prices := native_staged_prices p rows p rfl access
  let stmt := NoM.statement p occ v
  have script : next xs v =
      (p.source.staged stmt (withoutInteger p.source p.absent access)).run
        (localTail i).spec (prices.2.1 stmt) := by
    let eq := GroupedSlots.result_eq (placement i) (reader i).program c (occupied i cap) xs
    have same : ResumeCycles.statement off i route xs (cast eq v) = stmt :=
      congrArg p.binding.statement (cast_cast eq (ResumeCycles.result_eq off i route xs) v)
    exact congrArg (fun st : p.host.Statement =>
      (p.source.staged st (withoutInteger p.source p.absent access)).run
        (localTail i).spec (prices.2.1 st)) same
  rw [script]
  by_cases valid : BadCycle.Valid (placement i) D.2
  case neg =>
    have paid := (CompressedBudget.cycles i aux off (localTail i).uniform).2
    have price : CompressedBudget.cycleRate i aux = ResumedStore.rate i aux :=
      paid.1.symm.trans paid.2
    rw [price, ResumedStore.rate_eq i aux p]
    exact Checked.weaken (bad_cycle_staged_original p stmt D.2 valid rows
      (OpeningRows.aligned i aux off route xs)) False.elim (fun _ _ yes => yes)
  have keys := selected_keys (oracles := ResumeCycles.oracles i) (placement i)
    (reader i).program p.configuration p.scope p.absent route xs
  have links := p.key_link_sound (FitCycles.dimensions i aux p)
    (p.key_matching_bound (shape := AdmittedShape.replay i aux))
  have memory := load_memory off i D h xs v valid hot (by with_reducible exact separate valid)
  have tree := CrossingRegistration.ActualGather.NoM.live_step p occ v D.2 True
    (withoutInteger p.source p.absent access)
    (q := (MemoryCarry.moves p).spec) (schedule := (localTail i).spec)
    (MemoryCarry.follows p) (prices.2.1 stmt)
    (Ledger.nodeError (Ledger.phaseLoss (AdmittedShape.replay i aux).linkGroups))
    (MemoryCarry.cost p) (CompressedBudget.cycleRate i aux)
    (fun _ => CompressedBudget.staged i aux off route xs) keys.1 links
    (by with_reducible exact memory)
  refine Checked.weaken tree ?_ (fun _ _ yes => yes)
  intro root
  have out := root.1
  rw [show p.host.registered.gathers = ResumeCycles.gathers off i route xs from
    ResumeCycles.gathers_eq off i route xs] at out
  exact out

open private CrossingRegistration.cycle_wire from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private Placed.entry_sample from BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedRoutes

private theorem reject_bad_key (cap : HasCrossingCapacity i)
    (h : History i.frame .load) (xs : Selections i.frame) (v : Result (placement i)) :
      let route := RunSlots.routeAt i D.2
      let c := ResumedStore.closing off i D tr
      let next := GroupedSlots.resume (placement i) (reader i).program c (occupied i cap)
        (ResumeCycles.run off i route)
      let p := ResumeCycles.plan off i route xs
      let stmt := NoM.statement p (NoM.occupied h) v
      BadCycle.Valid (placement i) D.2 →
      (∀ address, BasePoint i.frame ((placement i).bit D.2) address) →
      ¬ (∀ r, p.source.KeyMatching stmt D.2 r) →
      @Checked (Original.bundle i.frame) .empty Unit (localTail i).spec ⟨(localTail i).uniform⟩
        (next xs v) D.2 False (fun _ _ => True) (CompressedBudget.cycleRate i aux) := by
  intro route c next p stmt valid good bad
  let occ := NoM.occupied h
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let _ : Choreo.HasUniformChallenges (MemoryCarry.moves p).spec := ⟨(MemoryCarry.moves p).uniform⟩
  let access := Original.access i.frame (reader i).admitted
  let rows := OpeningRows.memoryRows i aux
  let prices := native_staged_prices p rows p rfl access
  have script : next xs v =
      (p.source.staged stmt (withoutInteger p.source p.absent access)).run
        (localTail i).spec (prices.2.1 stmt) := by
    let eq := GroupedSlots.result_eq (placement i) (reader i).program c (occupied i cap) xs
    have same : ResumeCycles.statement off i route xs (cast eq v) = stmt :=
      congrArg p.binding.statement (cast_cast eq (ResumeCycles.result_eq off i route xs) v)
    exact congrArg (fun st : p.host.Statement =>
      (p.source.staged st (withoutInteger p.source p.absent access)).run
        (localTail i).spec (prices.2.1 st)) same
  rw [script]
  have sources : ∀ g ∈ p.registered.crossings, ∀ d,
      g.source d = (Placed.fixed (placement i) p.program route).trace d g.family.valueSource := by
    intro g member data
    let src := ResumeCycles.sources i route
    change g ∈ (xs.load.entry src).toList ++ (xs.store.entry src).toList at member
    have selected : ∃ (f : Family) (sample : Sample i.frame f), g = sample.gather src := by
      rcases List.mem_append.mp member with load | store
      · exact Placed.entry_sample xs.load src load
      · exact Placed.entry_sample xs.store src store
    obtain ⟨f, sample, rfl⟩ := selected
    rfl
  obtain ⟨coeff, fixed⟩ := fixed_correction p stmt D.2
  have cycle := adjusted_cycle p coeff (FitCycles.dimensions i aux p) route sources stmt D.2 bad
  refine CrossingRegistration.checked_step (q := (MemoryCarry.moves p).spec)
    (schedule := (localTail i).spec) (p.source.run stmt) p.source.checkedPhases
    (withoutInteger p.source p.absent access) (MemoryCarry.follows p) (prices.2.1 stmt) D.2
    (err := cycleWeightError p.source
      (Ledger.nodeError (Ledger.phaseLoss (AdmittedShape.replay i aux).linkGroups)))
    (MemoryCarry.cost p) (CompressedBudget.cycleRate i aux)
    (fun _ => CompressedBudget.staged i aux off route xs) cycle ?_
  refine fun body passed => ?_
  have kept := CrossingRegistration.cycle_data p.source stmt D.2 body
  have wire := (CrossingRegistration.cycle_wire p.source stmt D.2 body passed).1
  generalize (p.source.run stmt).eval D.2 body = result at kept wire ⊢
  rw [kept]
  exact adjusted_memory p result.2.1 D.2 occ (RunSlots.routeAt_agrees off i xs D.2)
    valid good coeff (fixed result.2.1 wire) (MemoryCarry.follows p result.2.1)

private theorem checked_input (cap : HasCrossingCapacity i)
    (passed : ∀ chk ∈ ((IndexedOuter.run off i).eval D tr).1, chk.holds = true) :
    let c := ResumedStore.closing off i D tr
    @Checked (Original.bundle i.frame) .empty Unit (RunSlots.exchangeWire i)
      (@GroupedSlots.wireUniform i.frame (localTail i).spec ⟨(localTail i).uniform⟩)
      (RunSlots.exchange off i c.route c.input)
      D.2 ((c.input, D.2) ∈ Router.Slots.inputLanguage c.routing)
      (fun _ _ => True) (CompressedBudget.exchangeRate i aux) := by
  intro c
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  by_cases hot : Protocol.ChunksOneHot (reader i).admitted.widths
      (fieldTable ((ResumeCycles.oracles i).trace D.2))
  case neg =>
    exact Checked.weaken (batches_at_exchange off aux i D cap tr passed)
      (fun facts => (hot facts.1).elim) (fun _ _ yes => yes)
  refine through_exchange off aux i D tr cap ((c.input, D.2) ∈ Router.Slots.inputLanguage c.routing) ?_
  intro ctx next k h x m sent ok
  cases k with
  | store =>
    have price : CompressedBudget.cycleRate i aux = ResumedStore.rate i aux :=
      let paid := (CompressedBudget.cycles i aux off (localTail i).uniform).2
      paid.1.symm.trans paid.2
    rw [price]
    have cert := Separation.checked_grouped_without_separation off i aux D tr h x m sent ok
      (fun _ _ _ _ _ => hot_trace off i D hot _)
    exact Checked.weaken cert (fun root => root.1.1) (fun _ _ yes => yes)
  | load =>
    let u := decodedReply (placement i) (reader i).program c h x m sent ok
    let src := (ResumeCycles.plan off i c.route (u.selections 0)).source
    have first := (u.certificate D.2).mp (FinalGather.checked i aux (placement i) rfl
      (reader i).program c.first c.route h c.routing c.input (Native.placed_initial src)
      (Native.placed_terminal src) D.2 (fun _ _ => rfl) x m sent ok).2
    refine retained_reply_checked u D.2 next (CompressedBudget.cycleRate i aux)
      (first.weaken And.left (fun _ _ yes => yes)) ?_
    intro z v
    let xs := u.selections (triple z)
    let p := ResumeCycles.plan off i c.route xs
    let stmt := NoM.statement p (NoM.occupied h) v
    have chunks := hot_trace off i D hot xs
    by_cases keys : BadCycle.Valid (placement i) D.2 →
        (∀ address, BasePoint i.frame ((placement i).bit D.2) address) →
        ∀ r, p.source.KeyMatching stmt D.2 r
    · refine load_of_separated off aux i D tr cap h xs v chunks ?_
      exact fun valid good _ _ => load_separated p stmt D.2 h chunks (keys valid good) _
    obtain ⟨valid, rest⟩ := not_imp.mp keys
    obtain ⟨good, bad⟩ := not_imp.mp rest
    exact Checked.weaken (reject_bad_key off aux i D tr cap h xs v valid good bad) False.elim (fun _ _ yes => yes)

end Outer

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
