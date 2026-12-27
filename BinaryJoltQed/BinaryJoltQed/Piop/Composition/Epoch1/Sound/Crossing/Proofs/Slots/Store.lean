import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Link.Pipeline
import BinaryJoltQed.Piop.Router.Slots.Proofs.Carry
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Placement.Agreement
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoreMatching
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Native.Proofs.Blocks
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Separation
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdaptiveClosing

/-!
# Crossing values on the original sheets

The closing store sees the same trace as the earlier load. Its point tests
every physical increment, including those outside the live prefix. A failed
key identity fixes a polynomial before the slot rounds. Matching at the
selected return forces its restriction at the sampled slot point to vanish.
The packed control equation then gives coverage with multiplicity.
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
open private Native.digits_bound from BinaryJoltQed.Piop.Composition.Proofs.Reduction.Native
open private Separation.selected_checked from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Separation
open private NativeSlotReturn.checked_align from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NilSlotReturn
open private FitCycles.selection from BinaryJoltQed.Piop.Composition.Proofs.Reduction.FitCycles

variable {s : Shape} (off : s.placement.integer = none) (aux : Auxiliary)
    (i : Instance s) (D : (Bundle s).Data)

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

/-- The one-hot premise concerns sheet zero, independently of the selected replies. -/
private theorem trace_chunks (chunks : ChunksHold i D.2) :
    Protocol.ChunksOneHot (reader i).admitted.widths
      (Memory.Read.readFieldTable (Placed.trace (placement i) D.2)) := by
  have stored := Original.witness_eq i.frame (reader i).admitted (reader i).time
    (reader i).ram (reader i).widths D.2
  unfold Placed.trace
  rw [stored]
  have move (t : ℕ) (w : Protocol.Layout.ChunkWidths) (ht : t = s.logT)
      (hw : w = i.frame.widths) :
      Protocol.ChunksOneHot w (fun (j : Fin (2 ^ t)) c =>
        (Protocol.Tables.ofBool (D.2 ⟨0, Nat.two_pow_pos _⟩
          (Fin.cast (congrArg (2 ^ ·) ht) j) c) : F128)) := by
    subst t w
    exact chunks
  exact move _ _ (reader i).time.symm (reader i).widths.symm

open ActualGather (Result Decoded Five triple) in
/-- A certificate for every returned value applies to the actual slot
evaluation because the slot verifier preserves its incoming datum. -/
private theorem at_return {a : Admitted} {B : OracleBundle} {v : Reduce.Cycles.TableView a B}
    {p : Placement v} {f : Family} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    (d : B.Data) (next : Selections p.frame → Result p → Script B .empty Unit q)
    (cost : Router.Slots.Errors q) (u : Decoded p f)
    (later : ∀ (z : Five) (r : Result p), Checked (next (u.selections (triple z)) r) d
      (AdaptiveClosing.Mid d u (z, r) d) (fun _ _ => True) cost) :
    AdaptiveClosing.AtSlot d next (fun _ _ => True) cost u := by
  intro z t last run _ kept _ _
  rw [kept]
  exact later z run.2.1

/-- The combined cost at the public cut splits into the prices of the selected callback. -/
private theorem store_continuation (chunks : ChunksHold i D.2)
    (tr : OracleTranscript (IndexedOuter.spec s)) (h : History i.frame .store) :
    letI : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
    AdaptiveClosing.Continuation (reader i).program D.2 (ResumedStore.callback off i D tr h)
      (fun _ _ => True) (CompressedBudget.cycleRate i aux) (ResumedStore.closing off i D tr) h := by
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  have price : CompressedBudget.cycleRate i aux = ResumedStore.rate i aux := by
    obtain ⟨_, head, allRows⟩ := CompressedBudget.cycles i aux off (localTail i).uniform
    exact head.symm.trans allRows
  rw [price]
  refine fun x msg sent ok => ?_
  refine at_return D.2 (ResumedStore.callback off i D tr h) (ResumedStore.rate i aux)
    (ResumedStore.reply off i D tr h x msg sent ok) ?_
  intro z v
  refine Separation.selected_checked off i aux D tr h x msg sent ok z v ?_
  intro _ _
  exact trace_chunks i D chunks

/-- A store reservation checks the store equations and, when present, the
earlier load equations. The earlier load's triple precedes the store point. -/
private theorem store_values (store : i.frame.ranks .store ≠ 0) (chunks : ChunksHold i D.2) :
    LocalChecked off aux i D (∀ f, i.frame.ranks f ≠ 0 →
      AdaptiveClosing.Truth (placement i) (reader i).program D.2 f) := by
  apply localChecked_of_exchange
  refine fun tr _ => ?_
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let c := ResumedStore.closing off i D tr
  let route := RunSlots.routeAt i D.2
  obtain ⟨lo⟩ := FitCycles.selection i.frame .load
  obtain ⟨st⟩ := FitCycles.selection i.frame .store
  let src := (ResumeCycles.plan off i route ⟨lo, st⟩).source
  have sums : c.routing.SumsToClaim := Native.placed_initial src
  have terms : c.routing.FinalValueMatches := Native.placed_terminal src
  have binary := Original.binary i.frame (reader i).admitted D.2
  dsimp only [RunSlots.exchange, GroupedSlots.run]
  by_cases load : i.frame.ranks .load = 0
  · let h : History i.frame .store := .storeOnly load store
    have cert := AdaptiveClosing.closing_checked (reader i).program D.2
      (ResumedStore.callback off i D tr h) (fun _ _ => True) (CompressedBudget.cycleRate i aux)
      (ResumeCycles.stop i) i aux rfl c h sums terms (fun _ _ => rfl) (fun _ => binary)
      (store_continuation off aux i D chunks tr h)
    erw [dite_eq_left load, dite_eq_right store,
      CompressedBudget.store_only i aux load store]
    refine NativeSlotReturn.checked_align (GroupedSlots.wire_store i.frame (localTail i).spec
      load store) _ D.2 _ _ (Checked.weaken cert ?_ (fun _ _ ok => ok))
    intro facts f active
    cases f with
    | load => exact (active load).elim
    | store => exact facts.2
  · let next := GroupedSlots.resume (placement i) (reader i).program c (.inl load)
      (ResumeCycles.run off i route)
    have cert := AdaptiveClosing.both_checked (reader i).program D.2 next (fun _ _ => True)
      (CompressedBudget.cycleRate i aux) (ResumeCycles.stop i) c load store i aux rfl sums terms
      (fun _ _ _ => rfl) binary (fun sample =>
        store_continuation off aux i D chunks tr (.both load store sample))
    erw [dite_eq_right load, dite_eq_right store,
      CompressedBudget.both i aux load store]
    refine NativeSlotReturn.checked_align (GroupedSlots.wire_both i.frame (localTail i).spec
      load store) _ D.2 _ _ (Checked.weaken cert ?_ (fun _ _ ok => ok))
    intro facts f _
    cases f with
    | load => exact facts.2
    | store => exact facts.1.2

section Sheets

open Constraints.Run (laneRow crossingBit)
open Constraints.Run.Epoch1 (CrossingRow RowsStraddle DeltasMatch laneBase scanPairs
  selectedRowsOfFrame reconstruct)
open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open SheetExtraction (selectedRows rowAt)
open Straddle (TableKeyLinkAt linkCycleOf)
open private Obligations.selected_residual Obligations.live_update from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Proofs.Obligations
open private CrossingRegistration.reservation_enabled from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation
open private MachineProof.validSelection from BinaryJoltQed.Piop.Composition.Proofs.Machine.Entries

/-- The sheet indices used by the trace and the RAM scan are the reader's indices.
Only a live pointer needs agreement of the two extensions of the trace. -/
private theorem sheet_reads (f : Family) :
    let p := placement i
    let r := reader i
    let t := i.frame.decodeTable D.2
    let rows := (t .load).live ++ (t .store).live
    Placed.table p D.2 f = t f ∧
      Placed.oldPair p r.program D.2 f =
        scanPairs (D.2 ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f) ∧
      ∀ j : Fin (2 ^ r.admitted.logT), Placed.cycle p r.program D.2 j.val =
        (rowAt i D.2 (Fin.ofNat _ j.val)).1 := by
  intro p r t rows
  let cycles := fun n => (rowAt i D.2 (Fin.ofNat _ n)).1
  let B := D.2 ⟨0, Nat.two_pow_pos _⟩
  have stored : p.witness D.2 = D.2 :=
    Original.witness_eq i.frame r.admitted r.time r.ram r.widths D.2
  have tables (k : Family) : Placed.table p D.2 k = t k :=
    congrArg (fun d => i.frame.decodeTable d k) stored
  have history : Placed.rows p D.2 = rows := congrArg₂ List.append
    (congrArg Straddle.Table.live (tables .load)) (congrArg Straddle.Table.live (tables .store))
  have trace : Placed.trace p D.2 =
      fun j => B (Fin.cast (congrArg (2 ^ ·) r.time.symm) j) :=
    congrArg (fun d : i.frame.Sheets => fun j =>
      d ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) r.time.symm) j)) stored
  have pub : HEq (selectedRows i) i.base.pub :=
    cast_heq (congrArg₂ PublicRows i.selectedLayout.2.2.1.symm i.selectedLayout.2.2.2.symm) _
  have move (n : ℕ) (w : Protocol.Layout.ChunkWidths) (P : PublicRows (logKRam w) (logKBytecode w))
      (cfg : Bytecode.Configuration) (hn : n = s.logT) (hw : w = i.frame.widths)
      (hp : HEq P (selectedRows i)) (hc : cfg = s.configuration) :
      let b := fun j : Fin (2 ^ n) => B (Fin.cast (congrArg (2 ^ ·) hn) j)
      scanPairs b w P rows (t f) = scanPairs B i.frame.widths (selectedRows i) rows (t f) ∧
      ∀ j : Fin (2 ^ n), linkCycleOf cfg (laneRow cfg b w P j) (laneBase rows b w P j)
        (Protocol.laneParts b w j) = cycles j.val := by
    subst n w cfg
    obtain rfl := eq_of_heq hp
    refine ⟨rfl, fun j => ?_⟩
    have index : Fin.ofNat (2 ^ s.logT) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    exact congrArg Prod.fst (congrArg (rowAt i D.2) index.symm)
  obtain ⟨scan, atCycle⟩ := move _ _ r.program.pub _ r.time.symm r.widths.symm
    (r.pub.trans pub.symm) r.config
  have pair : Placed.oldPair p r.program D.2 f =
      scanPairs B i.frame.widths (selectedRows i) rows (t f) := by
    change scanPairs (Placed.trace p D.2) r.admitted.widths r.program.pub (Placed.rows p D.2)
      (Placed.table p D.2 f) = _
    rw [trace, history, tables]
    exact scan
  refine ⟨tables f, pair, fun j => ?_⟩
  unfold Placed.cycle
  have bound : j.val < 2 ^ (reader i).admitted.logT := j.isLt
  rw [dite_eq_left bound, trace, history]
  exact atCycle j

/-- Each live record points inside the trace, where the placed word equals
the sheet word. Padding equations continue to use the committed table. -/
private theorem sheet_value (f : Family)
    (truth : AdaptiveClosing.Truth (placement i) (reader i).program D.2 f) :
    let t := i.frame.decodeTable D.2
    let rows := (t .load).live ++ (t .store).live
    let cycles := fun n => (rowAt i D.2 (Fin.ofNat _ n)).1
    ∃ view v, ValueReads (t f) view cycles
      (scanPairs (D.2 ⟨0, Nat.two_pow_pos _⟩) i.frame.widths (selectedRows i) rows (t f)) v ∧
      ValueHolds (t f) view v := by
  intro t rows cycles
  let r := reader i
  let p := placement i
  obtain ⟨table, pair, atCycle⟩ := sheet_reads i D f
  have reads := Placed.reads p r.program D.2 f
  have holds := truth.equations
  rw [table, pair] at reads
  rw [table] at holds
  refine ⟨0, _, ⟨reads.pointer, ?_, reads.oldWords, reads.committed⟩, holds⟩
  intro g hg
  rw [reads.sources g hg]
  let j := ((t f).row g).cycle
  have inside : j < 2 ^ r.admitted.logT := by
    let read := fun digit => i.frame.readRecord D.2 (.crossing (.cycle f g digit))
    have bound := Native.digits_bound read (Spec.straddleWidths i.frame.logT) 0
    simp only [Nat.zero_add, pow_zero, Spec.straddleSum] at bound
    change Spec.readPointer (Spec.straddleWidths i.frame.logT) read < 2 ^ r.admitted.logT
    rw [← r.time, Spec.readPointer, Spec.pointerIndicators, List.map_map]
    exact bound
  have same : Placed.cycle p r.program D.2 j = cycles j := atCycle ⟨j, inside⟩
  rw [same]

section Keys

open Router.Cycles Reduce.Ports Protocol
open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open private Configured.StraddlePlacement.trace_address from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Placement.Agreement

/-- Projecting the joint draw onto one occupied family is surjective,
including when its record point has dimension zero. -/
private theorem key_draw {g : PortGeometry} {f : Family} {phase : Option LinkPhase}
    (same : phase = keyPhase g) (member : f ∈ occupiedFamilies g)
    (α : Straddle.KeyCoefficients F128) (u : Fin (g.recordBits f) → F128) :
    ∃ draws : Fin (linkDrawCount phase) → F128,
      keyCoefficients g (List.ofFn draws) f = α ∧ keyPoint g (List.ofFn draws) f = u := by
  let start := keyStart g f
  have fits : start + 2 + g.recordBits f ≤ linkDrawCount phase := by
    rw [same]
    cases h : g.occupied .load <;> cases k : g.occupied .store <;> cases f <;>
      simp [start, keyStart, keyPhase, crossingLinks, Join.CrossingLinks.phase,
        Join.CrossingLinks.present, Join.CrossingLinks.drawCount, Join.crossingDraws,
        linkDrawCount, occupiedFamilies, StraddleFamily.load, StraddleFamily.store,
        h, k] at member ⊢
    omega
  let draw (j : ℕ) := if j = start then α.kind else if j = start + 1 then α.address
    else EvalContext.coord u (j - (start + 2))
  let draws : Fin (linkDrawCount phase) → F128 := fun j => draw j.val
  have get (j : ℕ) (hj : j < linkDrawCount phase) :
      (List.ofFn draws).getD j 0 = draw j := by simp [List.getD, hj, draws]
  refine ⟨draws, ?_, ?_⟩
  · change (⟨(List.ofFn draws).getD (start + 0) 0,
      (List.ofFn draws).getD (start + 1) 0⟩ : Straddle.KeyCoefficients F128) = α
    rw [get _ (by omega), get _ (by omega)]
    simp [draw]
  · funext j
    change (List.ofFn draws).getD (start + 2 + j.val) 0 = _
    rw [get _ (by omega)]
    simp [draw, show start + 2 + j.val ≠ start by omega,
      show start + 2 + j.val ≠ start + 1 by omega, EvalContext.coord]

/-- The key members test every coefficient pair and record point at the
bit point inherited from the slot return. -/
private theorem keys_at_slot {a : Admitted} {o : ConfiguredOracles a}
    {v : Reduce.Cycles.TableView a o.bundle} {p : Placement v}
    (plan : Native o p) (stmt : plan.Statement) (d : o.bundle.Data)
    (matchAll : ∀ draws, plan.source.KeyMatching stmt d draws)
    (cycles : ℕ → Straddle.KeyCycle)
    (agree : ∀ j : Fin (2 ^ a.logT), (Placed.cycle p plan.program d j.val).key = cycles j.val)
    (one : ChunksOneHot a.widths (Memory.Read.readFieldTable (plan.trace d)))
    (f : Family) (α : Straddle.KeyCoefficients F128) (u : Fin (Placed.table p d f).logRecords → F128) :
    TableKeyLinkAt p.frame.logT (Placed.table p d f) cycles α
      (EvalContext.slice (plan.input stmt).slotPoint 0 6) u := by
  by_cases absent : p.frame.ranks f = 0
  · exact keyLink_of_empty _ (Nat.le_zero.mp ((p.frame.census_live_le_ranks f).trans_eq absent))
      _ _ α _ u
  let g := portGeometry p.frame
  let b := EvalContext.slice (plan.input stmt).slotPoint 0 6
  let t := Placed.table p d f
  have member : f ∈ occupiedFamilies g :=
    List.mem_filter.mpr ⟨by cases f <;> simp, bne_iff_ne.mpr absent⟩
  have phase : plan.host.phase = keyPhase g :=
    (matchesGeometry_of_families plan.host (geometry := .ofPlaced p.frame)
      plan.source.families).phase
  obtain ⟨draws, coeff, point⟩ := key_draw phase member α u
  have matched := matchAll draws f member
  let vector := List.ofFn draws
  change Straddle.linkTableTarget t (keyCoefficients g vector f) b (keyPoint g vector f) =
    ∑ j : Fin (2 ^ a.logT), Straddle.pushWeight t.records (cubeWeight (keyPoint g vector f)) j.val *
      (keyCoefficients g vector f).combine
        (Tables.fetch a.widths (fieldTable (plan.trace d)) (Memory.Bytecode.straddleRowTable plan.program) j)
        (addressValue a.widths b (plan.trace d j)) at matched
  rw [coeff, point] at matched
  have valid : t.Valid := plan.valid d f
  unfold TableKeyLinkAt Straddle.KeyLinkAt Straddle.keyCycleSum
  rw [p.trace, ← Fin.sum_univ_eq_sum_range,
    Straddle.keyRecordSum_eq_linkTableTarget t (valid.1.trans valid.2)]
  refine Eq.trans ?_ matched.symm
  have hot : Machine.Run.Hot a.widths (plan.trace d) :=
    Constraints.Run.hot_of_embed _ _ (fun _ _ => rfl) one
  have selected : BytecodeRowSelected a.widths (fieldTable (plan.trace d)) := by
    intro j
    obtain ⟨bound, fetch⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) a.widths (plan.trace d) j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    exact ⟨⟨_, bound⟩, fetch⟩
  have bound : a.logKRam ≤ 61 := by
    have := a.dims.ram.2
    show Tables.logKRam a.widths ≤ 61
    omega
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← agree j]
  unfold Placed.cycle
  simp only [dite_eq_left j.isLt]
  have code := variant_fetch plan.program (plan.trace d) selected j
    (Memory.Bytecode.straddleTag plan.program.configuration)
  have addr := Configured.StraddlePlacement.trace_address (bundle := o.bundle) plan.program
    plan.trace (fun _ => []) d j b bound
  exact congrArg (Straddle.pushWeight t.records (cubeWeight u) j.val * ·)
    (congrArg₂ α.combine code.symm addr.symm)

/-- The selected host and the public sheet give identical keys at every
cycle in the trace. This transport is independent of the selected gathers. -/
private theorem sheet_keys (chunks : ChunksHold i D.2) (xs : Selections i.frame)
    (stmt : (ResumeCycles.plan off i (RunSlots.routeAt i D.2) xs).Statement)
    (matching : ∀ draws, (ResumeCycles.plan off i (RunSlots.routeAt i D.2) xs).source.KeyMatching
      stmt D.2 draws) :
    let plan := ResumeCycles.plan off i (RunSlots.routeAt i D.2) xs
    ∀ f α u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun n => (rowAt i D.2 (Fin.ofNat _ n)).1.key) α
      (EvalContext.slice (plan.input stmt).slotPoint 0 6) u := by
  intro plan f
  obtain ⟨table, _, atCycle⟩ := sheet_reads i D f
  rw [← table]
  exact keys_at_slot plan stmt D.2 matching (fun n => (rowAt i D.2 (Fin.ofNat _ n)).1.key)
    (fun j => congrArg Straddle.LinkCycle.key (atCycle j))
    (trace_chunks i D chunks) f

open private CubeAffine CubeAffine.add CubeAffine.const CubeAffine.scale CubeAffine.sum from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.EndpointSums
open private Configured.StraddlePlacement.affine_word Configured.StraddlePlacement.affine_polynomial
  from BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Placement.Links
open private Configured.LinkProof.liftSlot from
  BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Link.Pipeline

/-- A sum over the live prefix interpolates separately in every word coordinate. -/
private theorem affine_range (n : ℕ) (g : ℕ → (Fin 6 → F128) → F128)
    (h : ∀ j, CubeAffine (g j)) :
    CubeAffine (fun b => ∑ j ∈ Finset.range n, g j b) := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  exact CubeAffine.sum fun j => h j.val

/-- A single failed key equality fixes a nonzero polynomial before the
slot rounds. Its only variables are the six word coordinates. -/
private theorem failed_key {f : Family} (t : Straddle.Table f) (n : ℕ)
    (cycles : ℕ → Straddle.KeyCycle) (α : Straddle.KeyCoefficients F128)
    (b : Fin 6 → F128) (u : Fin t.logRecords → F128)
    (bad : ¬ TableKeyLinkAt n t cycles α b u) :
    ∃ r : MvPolynomial (Fin 17 ⊕ Fin 0) F128, r ≠ 0 ∧
      (∀ j, r.degreeOf (.inl j) ≤ 2) ∧ ∀ x, TableKeyLinkAt n t cycles α
        (EvalContext.slice x 0 6) u → Router.Slots.restrictSlots r x = 0 := by
  let lhs := fun y => Straddle.keyCycleSum n t.records (fun j => (cycles j).code)
    (fun j => Protocol.lift (cycles j).address y) α u
  let rhs := fun y => Straddle.keyRecordSum t.records t.recordCode (t.recordAddress y) α u
  have left : CubeAffine lhs := by
    unfold lhs Straddle.keyCycleSum Straddle.KeyCoefficients.combine
    apply affine_range
    intro j
    apply CubeAffine.scale
    exact CubeAffine.add (CubeAffine.const _) (CubeAffine.scale _
      (Configured.StraddlePlacement.affine_word (cycles j).address))
  have right : CubeAffine rhs := by
    unfold rhs Straddle.keyRecordSum Straddle.KeyCoefficients.combine
    apply affine_range
    intro j
    apply CubeAffine.scale
    apply CubeAffine.add (CubeAffine.const _)
    apply CubeAffine.scale
    unfold Straddle.Table.recordAddress
    cases h : t.pairAt j with
    | none => exact CubeAffine.const 0
    | some pair =>
      exact CubeAffine.add
        (Configured.StraddlePlacement.affine_word (BitVec.ofNat 64 (8 * (t.row j).baseWord)))
        (Configured.StraddlePlacement.affine_word (BitVec.ofNat 64 pair.offset))
  obtain ⟨q, deg, value⟩ := Configured.StraddlePlacement.affine_polynomial _
    (CubeAffine.add left (CubeAffine.scale (-1) right))
  obtain ⟨r, degree, zero, restriction⟩ := Configured.LinkProof.liftSlot q deg
  refine ⟨r, ?_, degree, fun x link => restriction x ?_⟩
  · intro hr
    let x : Fin 17 → F128 := fun j => EvalContext.coord b j.val
    have slice : EvalContext.slice x 0 6 = b := by
      funext j
      simp [x, EvalContext.slice, EvalContext.coord, show j.val < 17 by omega]
    have eq := value x
    rw [zero hr, map_zero, slice, neg_one_mul, ← sub_eq_add_neg] at eq
    exact bad (sub_eq_zero.mp eq.symm)
  · rw [value, neg_one_mul, ← sub_eq_add_neg]
    exact sub_eq_zero.mpr link

end Keys

section Restriction

open OracleComp PFunctor FreeM
open Router.Slots (Tracks Errors slotsShape slotCount restrictSlots vanished vanished_nil)
open Router.Slots.Virtual (RoutedGather prefixProtocol prefixRoundError Weights jointShape)
open Integer.Bridge (wordBits)
open ActualGather (Decoded Result Five exitOf)
open private Router.Slots.track_scheduled Router.Slots.Tracks.start Router.Slots.prefix_full
  Router.Slots.track_message from BinaryJoltQed.Piop.Router.Slots.Proofs.Carry

variable {B : OracleBundle} {q : OracleProtocolSpec}

/-- The slot draws are recorded even on a transcript with a failed public check. -/
private theorem track_check {X : Type} [Choreo.HasUniformChallenges q]
    {body : Script B B X q} {d : B.Data} {state : Prop} {post : X → B.Data → Prop}
    {cost : Errors q} {name : String} {flag : Bool} (track : Tracks body d state post cost) :
    Tracks (Choreo.check name flag body) d state post cost := by
  obtain ⟨tree⟩ := track
  exact ⟨tree.weaken id fun _ h => h⟩

/-- A restriction tracked on every transcript also holds on each passing transcript. -/
private theorem checked_track {X : Type} [Choreo.HasUniformChallenges q]
    {body : Script B B X q} {d : B.Data} {state : Prop} {post : X → B.Data → Prop}
    {cost : Errors q} (track : Tracks body d state post cost) :
    Checked body d state post cost := by
  obtain ⟨tree⟩ := track
  exact ⟨tree.weaken id (fun _ h => h.2)⟩

/-- The virtual prefix records six shared rounds and eleven native rounds.
Neither of the two port exit messages changes the assigned coordinates. -/
private theorem prefix_keys (native : Hosted.NativePart B slotsShape) (n : ℕ)
    (gs : List (RoutedGather B)) (e : VirtualOperands.ExitShape) (claims : Weights)
    (d : B.Data) (r : MvPolynomial (Fin slotCount ⊕ Fin 0) F128)
    (deg : ∀ j, r.degreeOf (.inl j) ≤ 2) :
    Tracks (prefixProtocol native n gs e claims) d (r = 0)
      (fun out _ => restrictSlots r out.1 = 0) (prefixRoundError e) := by
  unfold prefixProtocol prefixRoundError
  apply Tracks.bind (mid := fun _ _ => r = 0)
  · refine ⟨.oracleChallenge (fun _ => r = 0) ?_ (fun _ => .done fun h => h)⟩
    intro hn
    simp [hn]
  rintro ⟨target, weights, _⟩ d
  apply track_check
  apply Tracks.bind (mid := fun out _ => out.2.2.length + 0 ≠ wordBits ∨
    vanished r ([] ++ out.2.2))
  · refine Router.Slots.Tracks.start (Router.Slots.track_scheduled (O := B) (fun _ => r) (fun _ => deg) [] _ wordBits
      (Hosted.prefixDegreeSchedule slotsShape [jointShape] wordBits)
      (fun j => (Router.Slots.Virtual.prefixDegreeSchedule_joint j).ge) (by decide) _ d) ?_
    simp [vanished_nil]
  rintro ⟨claim, _, xs⟩ d
  by_cases hx : xs.length = wordBits
  case neg => exact Tracks.of_true (Or.inl hx)
  apply Router.Slots.track_message
  intro exitValue
  apply Router.Slots.track_message
  intro port
  apply Tracks.bind (mid := fun out _ => out.2.2.length + 0 ≠ slotsShape.rounds - wordBits ∨
    vanished r (xs ++ out.2.2))
  · have le : 2 ≤ Hosted.nativeMaxDegree slotsShape :=
      Finset.le_sup (f := slotsShape.degrees) (Finset.mem_univ (0 : Fin slotCount))
    refine Router.Slots.Tracks.start (Router.Slots.track_scheduled (O := B) (fun _ => r) (fun _ => deg) xs _ _
      (Hosted.prefixTailDegreeSchedule slotsShape wordBits)
      (fun _ => le) (by rw [hx]; decide) _ d) ?_
    simp [hx]
  rintro ⟨finalClaim, _, ys⟩ d
  refine ⟨.messageKeep fun _ => .done fun hn hz => hn (Or.inr ?_)⟩
  exact Router.Slots.prefix_full r xs ys hx (of_not_not fun h => hn (Or.inl h)) hz

open scoped ENNReal in
/-- Retaining the draw and repacking the prefix report preserves every
tracked property that can be read from the repacked report. -/
private theorem drawn_prefix {X Y : Type} [Choreo.HasUniformChallenges q]
    (first : Five → Script B B X q) (pack : Five → X → Y)
    (d : B.Data) (state : Prop) (mid : X → B.Data → Prop) (post : Y → B.Data → Prop)
    (cost : Errors q)
    (err : Errors (OracleProtocolSpec.challenge Five
      (FreeM.append q fun _ => OracleProtocolSpec.done)))
    (child : ∀ z, errChild oracleRoles err z =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles q (fun _ => OracleProtocolSpec.done)
        cost fun _ _ => 0)
    (track : ∀ z, Tracks (first z) d state mid cost)
    (read : ∀ z x e, post (pack z x) e → mid x e) :
    let k : Five → Script B B Y (FreeM.append q fun _ => OracleProtocolSpec.done) :=
      fun z => (first z).bind fun x => Choreo.done (pack z x) (OracleMap.id B)
    Checked (Choreo.challenge Five k) d state post err := by
  intro k
  refine Checked.draw (k := k) (err := err) (fun _ => state) ?_ ?_
  · intro hn
    simp [hn]
  intro z
  rw [child z]
  unfold k
  refine Checked.bind (q := OracleProtocolSpec.done) (cost := fun _ => 0)
    (mid := mid) (checked_track (track z)) ?_
  exact fun x e => ⟨.done fun hn h => hn (read z x e h.2)⟩

include aux in
/-- Registration precedes the native slot mix. The same fixed polynomial
is tracked in every branch of the joint triple and lane draw. -/
private theorem grouped_keys {a : Admitted} {v : Reduce.Cycles.TableView a B}
    {p : Placement v} {f : Family} (same : p.frame = i.frame) (u : Decoded p f) (d : B.Data)
    (r : MvPolynomial (Fin slotCount ⊕ Fin 0) F128) (deg : ∀ j, r.degreeOf (.inl j) ≤ 2) :
    Checked u.grouped d (r = 0) (fun y _ => restrictSlots r y.2.claims.slotPoint = 0)
      (FinalGather.charges f (exitOf p)) := by
  obtain ⟨_, _, _, child, _⟩ := FinalGather.prices i aux same u.history
  let gs := fun z => u.gathers (u.sample (ActualGather.triple z))
  let lanes := ActualGather.lanes
  let claims := fun z => Router.Slots.Virtual.prefixClaims u.input (lanes z) (gs z)
  let native := fun z => Router.Slots.slotsNative u.routing u.input (lanes z)
  exact drawn_prefix (q := Router.Slots.Virtual.prefixProtocolSpec (exitOf p))
    (fun z => prefixProtocol (native z) a.logT (gs z) (exitOf p) (claims z))
    (fun z x => (z, Router.Slots.Virtual.virtualOutput u.input (lanes z) (gs z) x))
    d (r = 0) (fun x _ => restrictSlots r x.1 = 0)
    (fun y _ => restrictSlots r y.2.claims.slotPoint = 0)
    (prefixRoundError (exitOf p)) (FinalGather.charges f (exitOf p)) child
    (fun z => prefix_keys (native z) a.logT (gs z) (exitOf p) (claims z) d r deg)
    (fun _ _ _ h => h)

variable {a : Admitted} {v : Reduce.Cycles.TableView a B} {p : Placement v}
    {f : Family} [Choreo.HasUniformChallenges q]
    (n : Memory.Bytecode.NativeConfiguration a) (d : B.Data)
    (stop : Script B .empty Unit OracleProtocolSpec.done)
    (cost : Errors q)

/-- A fixed key discrepancy is independent of the value point and message.
Only the successful branch must resume at the chosen slot return. -/
private theorem closing_keys (c : Commitment.Closing p) (h : History p.frame f)
    (next : Selections p.frame → Result p → Script B .empty Unit q)
    (auxiliary : Auxiliary) (same : p.frame = i.frame)
    (r : MvPolynomial (Fin slotCount ⊕ Fin 0) F128) (deg : ∀ j, r.degreeOf (.inl j) ≤ 2)
    (later : ∀ (x : Point p.frame f) (m : Message f) (sent : Straddle.ValueFields F128)
        (ok : decode f m = some sent) (z : Five) (out : Result p),
      let u := Commitment.decodedReply p n c h x m sent ok
      Checked (next (u.selections (ActualGather.triple z)) out) d
        (restrictSlots r out.claims.slotPoint = 0) (fun _ _ => True) cost) :
    Checked (Commitment.closingReply p n c h stop next) d (r = 0) (fun _ _ => True)
      (BudgetSlots.closingPrice p.frame f cost) := by
  have branch (x : Point p.frame f) (m : Message f) (answer : Option (Straddle.ValueFields F128))
      (ok : decode f m = answer) :
      letI := Commitment.closingUniform (exitOf p) q answer
      Checked (Commitment.afterClosing p n c h stop next x m answer ok) d (r = 0)
        (fun _ _ => True) (BudgetSlots.closingRate f (exitOf p) cost answer) := by
    cases answer with
    | none => exact AdaptiveClosing.stop_checked d (fun _ _ => True) stop _
    | some sent =>
      let u := Commitment.decodedReply p n c h x m sent ok
      have first := grouped_keys auxiliary i same u d r deg
      refine Checked.bind_evaluated (s := u.grouped) (q := q) (cost := cost)
        (k := fun y => next (u.selections (ActualGather.triple y.1)) y.2) first ?_
      rintro ⟨z, t⟩ _
      have eq := u.slot_eval d z t
      rw [eq.1]
      dsimp only
      rw [eq.2.1]
      exact later x m sent ok z _
  let _ := @Choreo.HasUniformChallenges.message (Message f)
    (fun m => Commitment.closingChild (exitOf p) q (decode f m)) fun m =>
      Commitment.closingUniform (exitOf p) q (decode f m)
  unfold Commitment.closingReply Commitment.reply
  refine Checked.draw (fun _ => r = 0) (fun hn => ?_) ?_
  · simp [hn]
  intro x
  exact ⟨.messageKeep fun m => Classical.choice (branch x m (decode f m) rfl)⟩

/-- The earlier load fixes its outgoing triple before the store point.
The polynomial is fixed even before this load. -/
private theorem before_store_keys (state : Prop)
    (child : Sample p.frame .load → Script B .empty Unit q)
    (later : ∀ sample, Checked (child sample) d state (fun _ _ => True) cost) :
    Checked (Commitment.tripleReply p n .load stop child) d state (fun _ _ => True)
      (BudgetSlots.earlierPrice p.frame cost) := by
  have branch (x : Point p.frame .load) (m : Message .load)
      (answer : Option (Straddle.ValueFields F128)) (ok : decode .load m = answer) :
      letI := afterUniform q answer
      Checked (afterMessage stop child x m answer ok) d state
        (fun _ _ => True) (BudgetSlots.earlierRate cost answer) := by
    cases answer with
    | none => exact AdaptiveClosing.stop_checked d (fun _ _ => True) stop _
    | some sent =>
      exact Checked.draw (k := fun z : ActualGather.Triple => child ⟨x, m, sent, ok, z⟩)
        (err := BudgetSlots.drawRate ActualGather.Triple (Ledger.nodeError 1) cost)
        (fun _ => state) (fun hn => by simp [hn]) (fun z => later ⟨x, m, sent, ok, z⟩)
  let _ := @Choreo.HasUniformChallenges.message (Message .load)
    (fun m => afterSpec q (decode .load m)) fun m => afterUniform q (decode .load m)
  unfold Commitment.tripleReply Commitment.reply
  refine Checked.draw (fun _ => state) (fun hn => ?_) ?_
  · simp [hn]
  intro x
  exact ⟨.messageKeep fun m => Classical.choice (branch x m (decode .load m) rfl)⟩

end Restriction


section Selected

open Router.Cycles Ledger Ledger.Epoch1
open ActualGather
open Reduce.Ports (occupiedFamilies)
open BinaryDraws (price)
open OpeningRows (memoryRows)
open private CrossingRegistration.live_cycle ActualGather.NoM.resume_memory
  ActualGather.NoM.split_facts from BinaryJoltQed.Piop.Composition.Proofs.Reduction.PaddedCycles
open private CrossingRegistration.bound_projection CrossingRegistration.virtual_type
  CrossingRegistration.staged_split from BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot
open private CrossingRegistration.occupied_gathers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedBind
open private CrossingRegistration.checked_step CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind
open private CrossingRegistration.memoryMoves from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.UniformSchedule
open private Router.Slots.Checked.rejected from
  BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness
open private Separation.memory from BinaryJoltQed.Piop.Composition.Epoch1.Sound.Separation

/-- The cycle check transports the pending port and store facts to memory.
Its input already contains the key identity for every link draw. -/
private theorem key_step {a : Admitted} {o : ConfiguredOracles a}
    {view : Reduce.Cycles.TableView a o.bundle} {p : Placement view}
    (plan : Native o p) (occ : occupiedFamilies (portGeometry p.frame) ≠ [])
    (v : Result p) (d : o.bundle.Data) (prior : Prop)
    (rest : CycleResult plan.host plan.source.links p → Batches o.bundle)
    {q schedule : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    [Choreo.HasUniformChallenges schedule]
    (runs : ∀ y, (rest y).Follows q)
    (h : (plan.source.staged (NoM.statement plan occ v) rest).Follows schedule)
    (loss : ENNReal) (later : Router.Slots.Errors q) (cost : Router.Slots.Errors schedule)
    (prices : ∀ e : schedule = PFunctor.FreeM.append plan.source.checkedSpec (fun _ => q),
      (e ▸ cost : Router.Slots.Errors (PFunctor.FreeM.append plan.source.checkedSpec fun _ => q)) =
        Memory.Bytecode.HostComposition.errors (cycleWeightError plan.source loss) later)
    (terminal : (plan.source.checkedBatch.batch.withHosted a none).TerminalAgrees)
    (links : LinkPhaseSound loss plan.host.phase plan.source.checkedBatch.toNativeConfiguration none)
    (next : NoM.AtLiveMemory plan occ v d prior rest (q := q) runs later) :
    let stmt := NoM.statement plan occ v
    Checked ((plan.source.staged stmt rest).run schedule h) d
      ((plan.input stmt).slotPoint = v.claims.slotPoint ∧
        ∀ draws, plan.source.KeyMatching stmt d draws)
      (fun _ _ => True) cost := by
  dsimp only
  by_cases ok : plan.host.registered.splits (plan.host.slots (NoM.statement plan occ v)) = true
  · have same : plan.host.exit = exitOf p := congrArg Join.Families.exitShape plan.families
    have present := CrossingRegistration.occupied_gathers plan occ
    let pack := CrossingRegistration.virtual_type (domain := ⟨a.logT⟩) same present
    obtain ⟨split, alpha, _⟩ := ActualGather.NoM.split_facts plan occ same pack v d ok
    have point : (plan.input (NoM.statement plan occ v)).slotPoint = v.claims.slotPoint :=
      congrArg Router.Cycles.Input.slotPoint
        (CrossingRegistration.bound_projection plan.binding same present pack v).1
    let ports := v.port = Router.Slots.Virtual.honestPortFields a.logT
      plan.host.registered.gathers (exitOf p) v.alpha v.prefixPoint d
    have first := CrossingRegistration.carry_checked (CrossingRegistration.live_cycle
      plan.source (NoM.statement plan occ v) d loss terminal links) (ports ∧ prior)
    refine CrossingRegistration.checked_step (q := q) (schedule := schedule)
      (plan.source.run (NoM.statement plan occ v)) plan.source.checkedPhases rest runs h d
      (mid := fun y data => prior ∧ LivePost plan.source y data ∧ ports)
      (err := cycleWeightError plan.source loss) later cost prices
      (first.weaken (fun input => ⟨point, ((plan.key_input_iff _ d).mp input.1).2⟩)
        (fun _ _ facts => ⟨facts.2.1, facts.2.2, facts.1⟩)) ?_
    have split : plan.host.registered.split v.pending v.portExit =
        some (plan.host.joined (NoM.statement plan occ v)) := split
    exact ActualGather.NoM.resume_memory plan.source (NoM.statement plan occ v) rfl d v.alpha
      alpha split rest runs later (fun y data => prior ∧ LivePost plan.source y data ∧ ports) next
  · exact ⟨Router.Slots.Checked.rejected fun tr success => ok
      (CrossingRegistration.staged_split plan.source (NoM.statement plan occ v) rest h d tr
        success.1)⟩

/-- Keep the key equations at the input of the checked cycle batch. The
memory suffix supplies the same live postcondition as for the store opening. -/
private theorem selected_match {a : Admitted} {o : ConfiguredOracles a}
    {view : Reduce.Cycles.TableView a o.bundle} {p : Placement view}
    (base : Native o p) (rows : List (ℕ × Ledger.Epoch1.Node))
    (occ : occupiedFamilies (portGeometry p.frame) ≠ [])
    (route : Family → ℕ → ℕ) (access : Openings.ColumnAccess view)
    (xs : Selections p.frame) (v : Result p) (d : o.bundle.Data)
    (x : Point p.frame .store) (sent : Straddle.ValueFields F128)
    (next : NoM.LiveSuffix base rows occ route access xs v d x sent) :
    let plan := NoM.selected base route xs
    let stmt := NoM.statement plan occ v
    letI : Choreo.HasUniformChallenges (NoM.tail base).spec := ⟨(NoM.tail base).uniform⟩
    Checked (NoM.continuation base rows occ route access xs v) d
      ((plan.input stmt).slotPoint = v.claims.slotPoint ∧
        ∀ draws, plan.source.KeyMatching stmt d draws)
      (fun _ _ => True) (NoM.tailPrice base rows) := by
  intro plan stmt
  let suffix := CrossingRegistration.memoryMoves base.program p
  let _ : Choreo.HasUniformChallenges suffix.spec := ⟨suffix.uniform⟩
  let _ : Choreo.HasUniformChallenges (NoM.tail base).spec := ⟨(NoM.tail base).uniform⟩
  let rest := withoutInteger plan.source plan.absent access
  have prices := native_staged_prices base rows plan rfl access
  have keys := selected_keys (oracles := o) p base.program base.configuration
    base.scope base.absent route xs
  exact key_step plan occ v d (StoreOpening p d x sent) rest (q := suffix.spec)
    (schedule := (NoM.tail base).spec) prices.1 (prices.2.1 stmt)
    (nodeError (phaseLoss base.cycleProjection.linkGroups)) (price rows) (NoM.tailPrice base rows)
    prices.2.2.2 keys.1 keys.2 next

/-- On each selected store reply, matching holds at the original slot
point. Invalid cycle encodings are rejected at the same price. -/
private theorem store_match (chunks : ChunksHold i D.2)
    (tr : OracleTranscript (IndexedOuter.spec s)) (h : History i.frame .store)
    (x : Point i.frame .store) (m : Message .store) (sent : Straddle.ValueFields F128)
    (ok : decode .store m = some sent) (z : Five) (v : Result (placement i)) :
    let u := ResumedStore.reply off i D tr h x m sent ok
    let xs := u.selections (triple z)
    letI : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
    Checked (ResumedStore.callback off i D tr h xs v) D.2
      (∀ f α u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
        (fun j => (rowAt i D.2 (Fin.ofNat _ j)).1.key) α
        (Protocol.EvalContext.slice v.claims.slotPoint 0 6) u)
      (fun _ _ => True) (CompressedBudget.cycleRate i aux) := by
  intro u xs
  let _ : Choreo.HasUniformChallenges (localTail i).spec := ⟨(localTail i).uniform⟩
  let route := RunSlots.routeAt i D.2
  let base := ResumeCycles.plan off i route xs
  have priceEq : CompressedBudget.cycleRate i aux = ResumedStore.rate i aux := by
    obtain ⟨_, head, allRows⟩ := CompressedBudget.cycles i aux off (localTail i).uniform
    exact head.symm.trans allRows
  rw [priceEq]
  by_cases valid : BadCycle.Valid (placement i) D.2
  · rw [ResumedStore.resume_eq off i aux D tr h xs v, ResumedStore.rate_eq i aux base]
    have suffix := Separation.memory off i aux D tr h x m sent ok z v valid
      (by intro _ _; exact trace_chunks i D chunks)
    have cert := selected_match base (memoryRows i aux) (NoM.occupied h) route
      (Original.access i.frame (reader i).admitted) xs v D.2 x sent suffix
    refine Checked.weaken cert ?_ (fun _ _ yes => yes)
    rintro ⟨point, matchesAll⟩
    rw [← point]
    exact sheet_keys off i D chunks xs (NoM.statement base (NoM.occupied h) v) matchesAll
  exact Checked.weaken (p := (localTail i).spec)
    (ResumedStore.invalid off i aux D tr h xs v valid) False.elim (fun _ _ yes => yes)

/-- Lift matching from the selected return to all bit points. When both
families are reserved the first load sample determines the store history. -/
private theorem store_keys (store : i.frame.ranks .store ≠ 0) (chunks : ChunksHold i D.2)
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
  have close (h : History i.frame .store) :
      Checked (Commitment.closingReply (placement i) (reader i).program c h (ResumeCycles.stop i)
        (ResumedStore.callback off i D tr h)) D.2 (r = 0) (fun _ _ => True)
        (BudgetSlots.closingPrice i.frame .store cost) := by
    refine closing_keys i (reader i).program D.2 (ResumeCycles.stop i) cost c h
      (ResumedStore.callback off i D tr h) aux rfl r deg ?_
    intro x m sent ok z v
    exact Checked.weaken (store_match off aux i D chunks tr h x m sent ok z v)
      (fun atPoint => vanish v.claims.slotPoint (atPoint f α u)) (fun _ _ yes => yes)
  dsimp only [RunSlots.exchange, GroupedSlots.run]
  by_cases load : i.frame.ranks .load = 0
  · erw [dite_eq_left load, dite_eq_right store, CompressedBudget.store_only i aux load store]
    exact NativeSlotReturn.checked_align (GroupedSlots.wire_store i.frame (localTail i).spec
      load store) _ D.2 _ _ (close (.storeOnly load store))
  · erw [dite_eq_right load, dite_eq_right store, CompressedBudget.both i aux load store]
    have both := before_store_keys (p := placement i) (reader i).program D.2 (ResumeCycles.stop i)
      (BudgetSlots.closingPrice i.frame .store cost) (r = 0)
      (fun sample => Commitment.closingReply (placement i) (reader i).program c
        (.both load store sample) (ResumeCycles.stop i)
        (ResumedStore.callback off i D tr (.both load store sample)))
      (fun sample => close (.both load store sample))
    exact NativeSlotReturn.checked_align (GroupedSlots.wire_both i.frame (localTail i).spec
      load store) _ D.2 _ _ both

end Selected

open Constraints.Run Protocol in
/-- The packed control coefficient is the sum of the selector and the two
counts in the binary field. Equal pointers contribute with multiplicity. -/
private theorem control_count {t : ℕ} {w : Layout.ChunkWidths}
    {P : PublicRows (logKRam w) (logKBytecode w)} {cfg : Bytecode.Configuration}
    {low : Rv64i.Word} {prog : Rv64i.Program} (valid : ValidInstance cfg t w P low prog)
    (scope : cfg.InScope = true) (on : cfg.zicclsm = true)
    (B : Fin (2 ^ t) → Fin 256 → Bool) (occ : Bool) (rows : List CrossingRow)
    (straddling : RowsStraddle rows) (deltas : DeltasMatch B w P rows)
    (one : ChunksOneHot w fun j c => (ofBool (B j c) : F128))
    (lanes : ∀ row cycle, Tables.laneResidual Encoding.theta
      (Constraints.Run.Epoch1.routedWitness w (fun j c => ofBool (B j c)) rows P
        (Router.Slots.canonicalRoutes cfg w low occ)) row cycle = 0) (j : Fin (2 ^ t)) :
    (ofBool (crossingBit cfg B w P j) : F128) +
      (Rv64i.StraddleRecord.recordsAt (Constraints.Run.Epoch1.records B w P rows) j.val).length =
        0 := by
  let rs := Constraints.Run.Epoch1.records B w P rows
  let bits := fun j c => (ofBool (B j c) : F128)
  have counts := Constraints.Run.Epoch1.familyCount_eq (R := F128) B w P rows straddling
  have read := (Constraints.Run.Epoch1.history_eq_of_deltasMatch B w P rows straddling deltas bits).2.2
  have routes : Router.Slots.canonicalRoutes cfg w low occ = laneRoute cfg w low occ := by
    unfold Router.Slots.canonicalRoutes laneRoute
    congr 1
    funext r c u h
    cases r <;> cases occ <;> rfl
  let rt := laneRoute cfg w low occ
  have same : Constraints.Run.Epoch1.source w bits rows P cfg.zicclsm rt.straddleLoad =
      source w bits rs P cfg.zicclsm rt.straddleLoad := by
    funext r u k
    cases r <;> simp only [Constraints.Run.Epoch1.source, source, counts, read, rs]
  have routed : Constraints.Run.Epoch1.routedWitness w bits rows P rt =
      routedWitness w bits rs P rt := by
    unfold Constraints.Run.Epoch1.routedWitness routedWitness
    rw [same]
  rw [routes, routed] at lanes
  have hot : Machine.Run.Hot w B := hot_of_embed B w (fun _ _ => rfl) one
  obtain ⟨bound, fetch⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) w B j
    (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
  have hv := MachineProof.validSelection valid.encoded B rs rt j ⟨_, bound⟩ fetch (lanes 1 j)
  obtain ⟨_, bc, _, _, stored⟩ := valid.lists _ hv
  have control := canonical_crossing_control cfg
    ((Composition.Configured.inScope_iff_mask_le _).mp scope) on F128 w P low occ _ B rs j
    (hot j) ⟨⟨_, bound⟩, bc, rfl, stored⟩
  have bit (c : Fin 448) : Tables.IsBit (routedWitness w bits rs P rt c j) := by
    unfold bits
    rw [Tables.embed_eq_mapTable, Router.Slots.Routing.witness_map]
    exact Tables.isBit_bitHom _
  have zero := control.symm.trans (Composition.Configured.AccessProof.packedCrossing _ j bit
    (lanes 4 j))
  rw [crossingCorrection, ite_eq_left on, add_assoc, familyCount_sum] at zero
  exact zero

/-- Assemble the sheet identities after the separate key and value checks.
Reconstruction preserves the length of each cycle's list of live records. -/
private theorem sheets_of_links (capacity : HasCrossingCapacity i)
    (lanes : LaneResidualZero i D) (chunks : ChunksHold i D.2)
    (key : ∀ f α b u, TableKeyLinkAt i.frame.logT (i.frame.decodeTable D.2 f)
      (fun n => (rowAt i D.2 (Fin.ofNat _ n)).1.key) α b u)
    (truth : ∀ f, i.frame.ranks f ≠ 0 →
      AdaptiveClosing.Truth (placement i) (reader i).program D.2 f) :
    SlotCycleHolds i D.2 := by
  let B := D.2 ⟨0, Nat.two_pow_pos _⟩
  let w := i.frame.widths
  let P := selectedRows i
  let t := i.frame.decodeTable D.2
  let rows := (t .load).live ++ (t .store).live
  let cycles := fun n => (rowAt i D.2 (Fin.ofNat _ n)).1
  have values (f : Family) : ∃ view v, ValueReads (t f) view cycles
      (scanPairs B w P rows (t f)) v ∧ ValueHolds (t f) view v := by
    by_cases absent : i.frame.ranks f = 0
    · have empty := Nat.le_zero.mp ((i.frame.census_live_le_ranks f).trans_eq absent)
      exact ⟨0, NativeObligations.value_of_empty _ empty absent 0 _ _⟩
    exact sheet_value i D f (truth f absent)
  refine ⟨key, values, ?_⟩
  have index (j : Fin (2 ^ s.logT)) : Fin.ofNat (2 ^ s.logT) j.val = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have decoded (j : Fin (2 ^ s.logT)) : cycles j.val =
      linkCycleOf s.configuration (laneRow s.configuration B w P j)
        (laneBase rows B w P j) (Protocol.laneParts B w j) :=
    congrArg Prod.fst (congrArg (rowAt i D.2) (index j))
  have updates (row : CrossingRow) (mem : row ∈ rows) :
      Bytecode.straddles row.1.kind.width row.1.offset = true ∧
      (row.1.kind.isStore = true → ∀ r, reconstruct B w P rows row = some r →
        row.2.delta.getD 0 = Straddle.deltaPair r) := by
    obtain ⟨f, live⟩ : ∃ f, row ∈ (t f).live :=
      (List.mem_append.mp mem).elim (fun h => ⟨.load, h⟩) (fun h => ⟨.store, h⟩)
    exact Obligations.live_update B w P rows s.configuration cycles decoded (t f)
      ⟨i.frame.census_live_le_ranks f, i.frame.ranks_le_pow f⟩ (key f) (values f) row live
  have cross : RowsStraddle rows := fun row mem => (updates row mem).1
  have delta : DeltasMatch B w P rows := fun row mem => (updates row mem).2
  obtain ⟨f, reserved⟩ := capacity
  have enabled := CrossingRegistration.reservation_enabled i.frame f
    (List.mem_filter.mpr ⟨by cases f <;> simp, bne_iff_ne.mpr reserved⟩)
  obtain ⟨pub, low, _, _, valid⟩ := selectedRowsOfFrame i.frame i.base i.source
    i.sourceProgram rfl i.baseChecks.2.2.1 i.selectedLayout i.baseChecks.2.1
  rw [low] at valid
  intro j hj
  let k : Fin (2 ^ s.logT) := ⟨j, hj⟩
  have zero := control_count valid i.scope enabled B ((portGeometry i.frame).occupied .load)
    rows cross delta chunks (Obligations.selected_residual i D lanes pub) k
  change (ofBool (crossingBit s.configuration B w P k) : F128) +
    (Rv64i.StraddleRecord.recordsAt (Constraints.Run.Epoch1.records B w P rows) k.val).length =
      0 at zero
  rw [Constraints.Run.Epoch1.recordsAt_length_eq_coverCount B w P rows (t .load) (t .store)
    rfl cross, Nat.cast_add] at zero
  change Straddle.boolF (rowAt i D.2 (Fin.ofNat _ k.val)).2 +
    ([ (t .load).records, (t .store).records ].map fun T => Straddle.countTable T j).sum =
      (0 : F128)
  rw [index]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Straddle.countTable, Straddle.pushWeight, VirtualOperands.RecordTable.push, Finset.sum_boole]
  exact zero

end Sheets

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
