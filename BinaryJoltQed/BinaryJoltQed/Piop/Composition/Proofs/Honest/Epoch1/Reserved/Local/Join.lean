import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.NativeSlots
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReservedCharges

/-!
# The cycle input after the reserved slot batch

The M gathers use the trace exit. Each occupied crossing adds a trace gather
and a RAM gather. Their common prefix gives the joined sum, while the five
folds give the native claims. The live crossing rows supply the key links.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalJoin

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge Reduce.Ports
open Router.Slots.Virtual CrossingRegistration CrossingRegistration.IntegerHost
open EvalContext (mleAt)
open private cycle_sum selector_product from BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open Integer.Bridge.AdapterProofs
open private forall_append from BinaryJoltQed.Piop.Integer.Bridge.Proofs.Bridge.Adapter
open private Native.honest_parts Native.trace_fits Native.ram_fits Native.prefix_sum from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.NativeJoin
open private Native.live_row Native.row_keys from BinaryJoltQed.Piop.Composition.Proofs.Reduction.NativeSlots
open private CrossingRegistration.IntegerHost.counted_m from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReservedCharges
open private CrossingRegistration.IntegerHost.factors from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost

attribute [local instance] SpartanOuter.fieldComparison SpartanOuter.lawfulFieldComparison

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

open private placed_trace from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots

/-- A registered crossing implies that the memory exit exists. -/
private theorem memory {fs : Join.Families} {t : ℕ} (reg : Join.Registered B t fs)
    {c : Join.CrossingGather B} (mem : c ∈ reg.load.toList ++ reg.store.toList) :
    fs.exitShape.memory = true := by
  unfold Join.Families.exitShape VirtualOperands.ExitShape.slots
  rw [← reg.load_records, ← reg.store_records]
  rcases List.mem_append.mp mem with h | h
  · simp [Option.mem_def.mp (Option.mem_toList.mp h)]
  · simp [Option.mem_def.mp (Option.mem_toList.mp h)]

variable (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

open CoveredCycles

/-- The order of the registered gathers gives exactly the exits needed by the sum. -/
private theorem fits (g : RoutedGather B) (mem : g ∈ gathers front π ρ cov xs) :
    g.Fits (families p.frame).exitShape := by
  rw [(registration front π ρ cov xs).2] at mem
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    intro term ht
    obtain rfl := List.mem_singleton.mp ht
    exact True.intro
  · obtain ⟨c, hc, entry⟩ := List.mem_flatMap.mp h
    have active := memory (register (fromM front π cov) (Placed.fixed p b.bytecode ρ) xs) hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at entry
    rcases entry with rfl | rfl
    · exact Native.trace_fits c
    · exact Native.ram_fits c active

/-- At a successful split, the pending part is the input to the joined sum. -/
private theorem assigned {domain : Router.Slots.TraceDomain} {exit : VirtualOperands.ExitShape}
    {fs : Join.Families} (reg : Join.Registered B domain.logT fs)
    (route : Router.Slots.NativeRouting domain B)
    (out : ConfiguredOutput domain exit reg.gathers) (d : B.Data)
    (slot : VirtualOutput domain exit) (pre : Join.prefixOf reg.gathers out = some slot)
    (truth : (slot, d) ∈ honestOutputLanguage route reg.gathers exit)
    (fitsAll : ∀ g ∈ reg.gathers, g.Fits exit) (split : reg.splits out = true) :
    Join.claimValue (reg.joinedOf out) = Hosted.cubeSum (Join.joinSummand domain.logT
      (reg.joinedOf out) d) := by
  unfold Join.Registered.splits at split
  unfold Join.Registered.joinedOf
  rw [pre] at split ⊢
  exact Native.prefix_sum reg route slot d truth fitsAll split

/-- The trace residual assigned to M includes exactly the registered providers. -/
private theorem joint (out : Result front π ρ cov xs) (d : B.Data)
    (truth : (out, d) ∈ configuredHonestOutputLanguage (routing p)
      (families p.frame).exitShape (gathers front π ρ cov xs))
    (count : Native.Counted (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      (gathers front π ρ cov xs) out) :
    let h := (joined front fit π ρ cov xs).toJoinHost
    Join.claimValue (h.joined out) = Hosted.cubeSum (Join.joinSummand b.logT (h.joined out) d) := by
  intro h
  let m := joined front fit π ρ cov xs
  let provider := mProvider b
    (gatherWeight b.registration b.live cov.membershipPoint cov.coefficients)
    cov.gatherValues π
  have size : provider.gathers.length = b.sourceCount := by
    simp only [provider, mProvider, mGathers, List.length_ofFn]
  have positive : 0 < b.sourceCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) b.registration.adviceSource.isLt
  obtain ⟨split, slot, hp, _⟩ := CrossingRegistration.IntegerHost.counted_m
    (domain := ⟨b.logT⟩) (exit := h.exit) h.registered provider b.sourceCount positive size
    m.integer_eq rfl rfl rfl out count
  have prefixTruth := (Native.honest_parts (exit := h.exit)
    (routing p) h.registered.gathers out d truth).2 slot hp
  exact assigned (domain := ⟨b.logT⟩) (exit := h.exit) h.registered (routing p)
    out d slot hp prefixTruth (fits front π ρ cov xs) split

/-- Interpolation of a slot fold commutes with the sum over the committed cycles. -/
private theorem fold (p : Placement (committedTable b))
    (slots : Router.Slots.Output ⟨b.logT⟩) (data : B.Data) (router : Protocol.Router) :
    (routing p).foldValue data slots.input.cyclePoint slots.claims.slotPoint router =
      let z := b.bytecode.configuration.zicclsm
      let x := fun i => slots.claims.slotPoint (Router.Slots.sourceSlot z router i)
      let y := fun i => slots.claims.slotPoint (Router.Slots.selectSlot router i)
      let bits := fieldTable (b.trace data)
      let src := Constraints.Run.Epoch1.source b.admitted.widths bits (Placed.rows p data)
        b.bytecode.pub z ((portGeometry p.frame).occupied .load) router.toLane
      ∑ j, Router.Slots.cycleWeight slots.input.cyclePoint j *
        mleAt x (fun i => src i j) *
        mleAt y (fun i => Tables.select b.admitted.widths bits b.bytecode.pub router.toLane i j) := by
  rw [← placed_trace p data]
  unfold Router.Slots.NativeRouting.foldValue
  rw [Router.Slots.eval_two_blocks]
  exact Router.Slots.fold_product _ _ (Router.Slots.cycleWeight slots.input.cyclePoint)
    (Constraints.Run.Epoch1.source b.admitted.widths (fieldTable (Placed.trace p data))
      (Placed.rows p data) b.bytecode.pub b.bytecode.configuration.zicclsm
      ((portGeometry p.frame).occupied .load) router.toLane)
    (Tables.select b.admitted.widths (fieldTable (Placed.trace p data)) b.bytecode.pub router.toLane)

open CPoly in
/-- The native batch has five members even when both crossing families are present. -/
private theorem routers
    (linked : LinkedStatement (Result front π ρ cov xs) (families p.frame).phase)
    (data : B.Data)
    (reported : (Join.slotOutput (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      (gathers front π ρ cov xs) linked.statement, data) ∈ Router.Slots.outputLanguage (routing p)) :
    (linked, data) ∈ (joined front fit π ρ cov xs).toJoinHost.native.batch.toMemberBatch.inputLanguage := by
  intro index
  let slots := Join.slotOutput (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
    (gathers front π ρ cov xs) linked.statement
  let router := memberCatalogueRouter index
  let col := CrossingRegistration.IntegerHost.factors b p
    (Join.cycleInput b.admitted slots) index data
  have claim : slots.claims.folds router =
      (routing p).foldValue data slots.input.cyclePoint slots.claims.slotPoint router :=
    reported router
  change (∑ v : Fin b.logT → Fin 2,
    (Router.Cycles.cycleProduct (FixedCycleCoordinates.initial b.admitted) col).eval
      (![0, 1] ∘ v)) = slots.claims.folds router
  rw [cycle_sum, claim, fold]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_five]
  let sel := selectors b.bytecode slots.claims.slotPoint (b.trace data) router.toLane
  change col 0 j * col 1 j * sel 0 j * sel 1 j * sel 2 j =
    col 0 j * col 1 j * mleAt (fun i => slots.claims.slotPoint (router.toLane.selectSlot i))
      (fun a => Tables.select b.admitted.widths (fieldTable (b.trace data))
        b.bytecode.pub router.toLane a j)
  rw [selector_product b.bytecode]
  simp only [sel, mul_assoc]

/-- The checked input uses the crossing keys of the reconstructed history and
the actual slot statement, including the M provider's pending claim. -/
private theorem cycle_input (out : Result front π ρ cov xs) (d : B.Data)
    (truth : (out, d) ∈ configuredHonestOutputLanguage (routing p)
      (families p.frame).exitShape (gathers front π ρ cov xs))
    (count : Native.Counted (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      (gathers front π ρ cov xs) out)
    (selected : BytecodeRowSelected b.admitted.widths (fieldTable (Placed.trace p d)))
    (valid : Constraints.Run.Epoch1.StraddleRecordsHold b.bytecode.configuration b.admitted.widths
      (fieldTable (Placed.trace p d)) (Placed.rows p d) b.bytecode.pub)
    (bound : ∀ row ∈ Placed.rows p d, row.2.cycle < 2 ^ b.logT) :
    let h := (joined front fit π ρ cov xs).toJoinHost
    let source := (integer front fit π ρ cov xs).checked
    (out, d) ∈ Router.Cycles.configuredInputLanguage h.phase
      source.checkedBatch.toNativeConfiguration none := by
  intro h source
  have tables (f : Straddle.Family) : (Placed.table p d f).Valid :=
    ⟨p.frame.census_live_le_ranks f, p.frame.ranks_le_pow f⟩
  have rows (f : Straddle.Family) (i : ℕ) (hi : i < (p.frame.census f).live) :
      ∃ pair, (Placed.table p d f).pairAt i = some pair ∧
        (pair, (Placed.table p d f).row i) ∈ Placed.rows p d := by
    obtain ⟨pair, hit, mem⟩ := Native.live_row (Placed.table p d f) i hi
    refine ⟨pair, hit, ?_⟩
    cases f
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem
  have reported := (Native.honest_parts (exit := (families p.frame).exitShape)
    (routing p) (gathers front π ρ cov xs) out d truth).1
  refine source.input_of_native out d (fun f _ => tables f) (fun f _ => tables f)
    (fun f _ i hi => bound _ (rows f i hi).choose_spec.2) ?_ ?_
    (fun _ => joint front fit π ρ cov xs out d truth count)
  · intro family _ table point i hi j
    obtain ⟨pair, hit, mem⟩ := rows family i hi
    change (table.pairAt i) = some pair at hit
    simp only [Straddle.Table.recordCode, Straddle.Table.recordAddress, hit,
      Option.map_some, Option.getD_some]
    exact Native.row_keys b.bytecode (Placed.trace p d) (Placed.rows p d) selected valid
      (pair, table.row i) mem j rfl point
  · intro linked eq _
    subst out
    let P (a : F128) (m : CycleMember b.admitted B) :=
      ((a, FixedCycleCoordinates.initial b.admitted), d) ∈ m.toSummand.language ![0, 1] b.logT
    exact (forall_append P (h.native.batch.claim linked) (h.portLinks.claim linked)
      (h.native.batch.member linked) (h.portLinks.member linked)).mpr
        ⟨routers front fit π ρ cov xs linked d reported, fun i => Fin.elim0 i⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalJoin
