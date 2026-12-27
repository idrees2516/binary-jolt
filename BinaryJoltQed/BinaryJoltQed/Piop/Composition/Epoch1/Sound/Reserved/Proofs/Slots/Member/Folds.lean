import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Cycle
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReverseJoin

/-!
# Recovering the reserved slot output

The five cycle sums determine the native folds. M uses only trace products.
An occupied crossing also uses the memory field, which is present by the
selection dimension. Thus the joined sum and the ordered port fields recover
the scaled prefix residual even when the common multiplier is zero.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberFolds

open scoped ENNReal
open Interactive Interaction Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open EvalContext (mleAt)
open Router.Slots (Checked)
open Router.Slots.Virtual (RoutedGather VirtualOutput honestPortFields)
open private IntegerHost.routers IntegerHost.factors from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private cycle_sum selector_product from
  BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private Native.trace_fits Native.ram_fits from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NativeJoin
open private CrossingRegistration.virtual_projection from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot
open private CrossingRegistration.carry_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StagedBind

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {B : OracleBundle} {b : BridgeView B}
    (p : Placement (committedTable b)) (gs : List (RoutedGather B))

/-- Interpolation commutes with summing the weighted source-selector products of the
decoded rows. In particular the RAM factor uses the committed store increments. -/
private theorem fold (slots : Router.Slots.Output ⟨b.admitted.logT⟩) (data : B.Data)
    (trace : Placed.trace p data = b.trace data)
    (router : Protocol.Router) :
    (CoveredCycles.routing p).foldValue data slots.input.cyclePoint slots.claims.slotPoint router =
      let z := b.bytecode.configuration.zicclsm
      let x := fun i => slots.claims.slotPoint (Router.Slots.sourceSlot z router i)
      let y := fun i => slots.claims.slotPoint (Router.Slots.selectSlot router i)
      let bits := fieldTable (b.trace data)
      let src := Constraints.Run.Epoch1.source b.admitted.widths bits (Placed.rows p data)
        b.bytecode.pub z ((portGeometry p.frame).occupied .load) router.toLane
      ∑ j, Router.Slots.cycleWeight slots.input.cyclePoint j *
        mleAt x (fun i => src i j) *
        mleAt y (fun i => Tables.select b.admitted.widths bits b.bytecode.pub router.toLane i j) := by
  unfold Router.Slots.NativeRouting.foldValue
  rw [Router.Slots.eval_two_blocks]
  dsimp only [CoveredCycles.routing]
  rw [trace]
  exact Router.Slots.fold_product _ _ (Router.Slots.cycleWeight slots.input.cyclePoint)
    (Constraints.Run.Epoch1.source b.admitted.widths (fieldTable (b.trace data))
      (Placed.rows p data) b.bytecode.pub b.bytecode.configuration.zicclsm
      ((portGeometry p.frame).occupied .load) router.toLane)
    (Tables.select b.admitted.widths (fieldTable (b.trace data)) b.bytecode.pub router.toLane)

open CPoly in
/-- One cycle product gives the fold at the corresponding catalogue index. -/
private theorem reported_fold (linked : LinkedStatement (SlotResult b.admitted p.frame gs) (families p.frame).phase)
    (data : B.Data) (trace : Placed.trace p data = b.trace data)
    (sums : (linked, data) ∈ (IntegerHost.routers b p gs).toMemberBatch.inputLanguage) (index : Fin 5) :
    let slots := Join.slotOutput (domain := ⟨b.admitted.logT⟩) (exit := (families p.frame).exitShape)
      gs linked.statement
    let router := memberCatalogueRouter index
    slots.claims.folds router =
      (CoveredCycles.routing p).foldValue data slots.input.cyclePoint slots.claims.slotPoint router := by
  intro slots router
  let col := IntegerHost.factors b p (inputOf b.admitted p.frame gs linked.statement) index data
  have claim := sums index
  change (∑ v : Fin b.admitted.logT → Fin 2,
    (Router.Cycles.cycleProduct (FixedCycleCoordinates.initial b.admitted) col).eval
      (![0, 1] ∘ v)) = slots.claims.folds router at claim
  rw [← claim, cycle_sum, fold p slots data trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_five]
  let sel := selectors b.bytecode slots.claims.slotPoint (b.trace data) router.toLane
  change col 0 j * col 1 j * sel 0 j * sel 1 j * sel 2 j =
    col 0 j * col 1 j * mleAt (fun i => slots.claims.slotPoint (router.toLane.selectSlot i))
      (fun a => Tables.select b.admitted.widths (fieldTable (b.trace data))
        b.bytecode.pub router.toLane a j)
  rw [selector_product b.bytecode]
  simp only [sel, mul_assoc]

/-- The catalogue covers every native router. -/
private theorem reported_folds (linked : LinkedStatement (SlotResult b.admitted p.frame gs) (families p.frame).phase)
    (data : B.Data) (trace : Placed.trace p data = b.trace data)
    (sums : (linked, data) ∈ (IntegerHost.routers b p gs).toMemberBatch.inputLanguage) :
    (Join.slotOutput (exit := (families p.frame).exitShape) gs linked.statement, data) ∈
      Router.Slots.outputLanguage (CoveredCycles.routing p) := by
  intro router
  have order : memberCatalogueRouter (Router.Slots.routerIndex router) = router := by
    cases router <;> rfl
  let slots := Join.slotOutput (domain := ⟨b.admitted.logT⟩) (exit := (families p.frame).exitShape)
    gs linked.statement
  have h : slots.claims.folds (memberCatalogueRouter (Router.Slots.routerIndex router)) =
      (CoveredCycles.routing p).foldValue data slots.input.cyclePoint slots.claims.slotPoint
        (memberCatalogueRouter (Router.Slots.routerIndex router)) :=
    reported_fold p gs linked data trace sums (Router.Slots.routerIndex router)
  rw [order] at h
  exact h

variable {p}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

/-- A crossing RAM product is registered only when its family has a slot. -/
private theorem fits : ∀ g ∈ CoveredCycles.gathers front pointer route cov xs,
    g.Fits (families p.frame).exitShape := by
  rw [(CoveredCycles.registration front pointer route cov xs).2]
  intro g hg
  rcases List.mem_append.mp hg with first | last
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp first
    intro prod hp
    obtain rfl := List.mem_singleton.mp hp
    exact True.intro
  obtain ⟨c, mem, pair⟩ := List.mem_flatMap.mp last
  rcases List.mem_cons.mp pair with rfl | ram
  · exact Native.trace_fits c
  obtain rfl := List.mem_singleton.mp ram
  apply Native.ram_fits c
  let src := Placed.fixed p b.bytecode route
  change ((families p.frame).load.isSome || (families p.frame).store.isSome) = true
  rcases List.mem_append.mp mem with lo | st
  · have dim : (xs.load.entry src).map (·.table.logRecords) =
        (families p.frame).load := xs.load.dimension src
    rw [← dim, Option.mem_def.mp (Option.mem_toList.mp lo)]
    rfl
  · have dim : (xs.store.entry src).map (·.table.logRecords) =
        (families p.frame).store := xs.store.dimension src
    rw [← dim, Option.mem_def.mp (Option.mem_toList.mp st)]
    simp

/-- A successful split connects the cycle certificate to the prefix on the
same datum. The initial assertion is virtual output validity: `(v, d)` lies in the virtual
output language. The output test asks the suffix to establish `LivePost` and the port equality.
The port equality remains for the memory continuation to prove. The error is
`cycleWeightError src loss`. -/
theorem checked_output
    (pack : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape =
      CoveredCycles.Result front pointer route cov xs)
    (v : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape)
    (d : B.Data) (trace : Placed.trace p d = b.trace d) (loss : ℝ≥0∞) :
    let h := (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
    let src := (CoveredCycles.integer front fit pointer route cov xs).checked
    let stmt := cast pack v
    let ports := v.port = honestPortFields b.logT h.registered.gathers h.exit v.alpha v.prefixPoint d
    let target := (v, d) ∈ Router.Slots.Virtual.outputLanguage (CoveredCycles.routing p)
      h.registered.gathers h.exit
    (src.checkedBatch.batch.withHosted b.admitted none).TerminalAgrees →
    h.registered.ofOutput v = some (h.joined stmt) →
    Checked (src.run stmt) d target (fun y e => LivePost src y e ∧ ports)
      (cycleWeightError src loss) := by
  intro h src stmt ports target terminal split
  let state := fun st : h.Statement => fun e : B.Data => st = stmt → e = d → ports → target
  have project : ∀ linked data,
      (linked, data) ∈ h.native.batch.toMemberBatch.inputLanguage →
      (h.registered.joins = true → Join.claimValue (h.joined linked.statement) =
        Hosted.cubeSum (Join.joinSummand b.logT (h.joined linked.statement) data)) →
      state linked.statement data := by
    intro linked data native joint same eq fields
    subst data
    let gs := CoveredCycles.gathers front pointer route cov xs
    have folds := reported_folds p gs linked d trace native
    have slot := (CrossingRegistration.virtual_projection gs
      (CoveredCycles.registration front pointer route cov xs).1 pack v).1
    change (Join.slotOutput (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      gs (linked.statement : h.Statement), d) ∈ Router.Slots.outputLanguage
        (CoveredCycles.routing p) at folds
    rw [same] at folds joint
    change Join.slotOutput (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      gs stmt = v.toOutput at slot
    rw [slot] at folds
    refine ⟨folds, ?_⟩
    exact (Join.join_claim_iff (domain := ⟨b.logT⟩) (exit := h.exit)
      (joined := h.joined stmt) (fun x => CharTwo.add_self_eq_zero x) h.registered v d
      split (fits front pointer route cov xs) fields).mp
        (joint (CoveredCycles.joined_size front fit pointer route cov xs).1)
  have cert := MemberCycle.joined_checked src stmt d loss terminal state project
  exact (CrossingRegistration.carry_checked cert ports).weaken
    (fun valid => valid.1 rfl rfl valid.2) (fun _ _ valid => valid)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberFolds
