import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Target
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReservedCharges

/-!
# The slot memory field with an integer prefix

All M gathers are on the trace. In the presence of a crossing the second
provider gets the same coefficient as the first. Its two RAM lanes per
family account for the entire memory field of the slot exit.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalFold

open Interactive Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open CoveredCycles Router.Slots.Virtual
open VirtualOperands (ExitShape routedSum)
open Reduce.Ports (PortGeometry occupiedFamilies)
open private CrossingRegistration.IntegerHost.counted_m
  CrossingRegistration.IntegerHost.scalar_gathers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReservedCharges
open private CrossingRegistration.single_provider CrossingRegistration.slot_projection
  CrossingRegistration.occupied_exit from BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private CrossingRegistration.field_at from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.TransportedMemory
open private CrossingRegistration.Placed.entry_sample from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedRoutes
open private Native.honest_parts from BinaryJoltQed.Piop.Composition.Proofs.Reduction.NativeJoin
open private LocalTarget.ram_sum LocalTarget.folded from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Target

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

/-- Trace gathers do not contribute to the memory exit. -/
private theorem skip_trace (t : ℕ) (α : F128) (x : Fin 6 → F128) (d : B.Data)
    (ms gs : List (RoutedGather B)) (trace : ∀ g ∈ ms, ∀ prod ∈ g.products, prod.route = .trace) :
    routedSum (gatherParts t (ms ++ gs) α x d) .memory =
      routedSum (gatherParts t gs α x d) .memory := by
  have empty : (gatherParts t ms α x d).filter (·.1 == .memory) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro pair mem
    obtain ⟨g, hg, term⟩ := List.mem_flatMap.mp mem
    obtain ⟨prod, hp, rfl⟩ := List.mem_map.mp term
    simp [trace g hg prod hp]
  rw [show gatherParts t (ms ++ gs) α x d = gatherParts t ms α x d ++
    gatherParts t gs α x d by simp only [gatherParts, List.flatMap_append],
    routedSum, List.filter_append, empty,
    List.nil_append]
  rfl

/-- When a field exists, it is the single memory target. -/
private theorem field (g : PortGeometry) {e : ExitShape}
    (shape : e = memoryExitShape g) (fields : Fin (memoryExitShape g).fieldCount → F128)
    (parts : List (VirtualOperands.Route × F128))
    (sent : ∀ j, fields j = (VirtualOperands.honestExit e parts).fields.getD j.val 0)
    (present : occupiedFamilies g ≠ []) :
    (slotTarget g fields).getD 0 = routedSum parts .memory := by
  subst e
  have single := (CrossingRegistration.occupied_exit g present).2
  unfold slotTarget
  revert fields
  rw [single]
  intro fields sent
  exact sent ⟨0, by decide⟩

/-- M precedes the scalar provider. The last part's first coefficient is the
slot coefficient because each part takes a nonempty block of a constant vector. -/
private theorem scale {a : Admitted} {o : ConfiguredOracles a} (host : JoinHost a o)
    (stmt : host.Statement) (v : VirtualOutput ⟨a.logT⟩ host.exit)
    (m : Join.Provider o.bundle a.logT)
    (order : host.registered.joinProviders = m :: host.registered.scalar.toList)
    (present : host.registered.crossings ≠ [])
    (split : host.registered.split v.pending v.portExit = some (host.joined stmt)) :
    host.scalarAlpha stmt = v.alpha := by
  let reg := host.registered
  have providers := (Join.split_providers reg v.pending v.portExit split).trans order
  have parts := Join.split_parts reg v.pending v.portExit split
  have size : reg.scalar.toList.length = 1 :=
    CrossingRegistration.single_provider a.logT reg.load reg.store reg.load_kind reg.store_kind present
  rw [JoinHost.scalarAlpha, ite_eq_right (fun h => present (List.isEmpty_iff.mp h))]
  generalize host.joined stmt = xs at providers parts ⊢
  cases xs with
  | nil => cases providers
  | cons first rest =>
    have tail := (List.cons.inj providers).2
    have len := congrArg List.length tail
    rw [List.length_map, size] at len
    obtain ⟨pair, rfl⟩ := List.length_eq_one_iff.mp len
    have has := CrossingRegistration.IntegerHost.scalar_gathers reg.load reg.store pair.1
      (show pair.1 ∈ reg.scalar.toList by rw [← tail]; simp)
    obtain ⟨length, subset, _⟩ := parts pair (by simp)
    change pair.2.alphas.headD 0 = _
    cases eq : pair.2.alphas with
    | nil =>
      rw [eq] at length
      exact (has (List.eq_nil_of_length_eq_zero length.symm)).elim
    | cons b bs =>
      exact List.eq_of_mem_replicate (subset b (by rw [eq]; simp))

variable (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

/-- Only the placed old words enter the two memory lanes. -/
private theorem old_words :
    let h := (joined front fit π ρ cov xs).toJoinHost
    ∀ c ∈ h.registered.crossings, c.ramSources = Placed.ram p b.bytecode := by
  intro h c mem
  let src := Placed.fixed p b.bytecode ρ
  change c ∈ (xs.load.entry src).toList ++ (xs.store.entry src).toList at mem
  have chosen : ∃ (f : Straddle.Family) (s : Sample p.frame f), c = s.gather src := by
    rcases List.mem_append.mp mem with lo | st
    · exact CrossingRegistration.Placed.entry_sample xs.load src lo
    · exact CrossingRegistration.Placed.entry_sample xs.store src st
  obtain ⟨_, _, rfl⟩ := chosen
  rfl

/-- Reading the supported port field recovers the sum of the two RAM lanes
of every occupied crossing, even if some of their live prefixes are empty. -/
private theorem reads (d : B.Data) :
    let m := joined front fit π ρ cov xs
    let h := m.toJoinHost
    let source := (integer front fit π ρ cov xs).checked
    ∀ y : CycleResult h source.links p,
    let stmt := y.after.output.linked.statement
    let g := portGeometry p.frame
    let s := (Crossings.fromRouter y.after).sources source.records
    let hooks := readHooks (geometry := g) source.native s
    (stmt, d) ∈ configuredHonestOutputLanguage (routing p) h.exit h.registered.gathers →
    Native.Counted (domain := ⟨b.logT⟩) (exit := h.exit) h.registered.gathers stmt →
    Protocol.ChunksOneHot b.admitted.widths (fieldTable (source.trace d)) →
    CrossingWeight.Decode source d →
    Memory.Read.FoldedReadsHold (readConfig source.native) hooks (source.trace d) d
      (y.reads source.native).toInput.p (fun _ => (slotTarget g y.fields).getD 0) := by
  intro m h source y stmt g s hooks honest count hot dec
  let weights := gatherWeight b.registration b.live cov.membershipPoint cov.coefficients
  let provider := mProvider b weights cov.gatherValues π
  have size : provider.gathers.length = b.sourceCount := by
    simp only [provider, mProvider, mGathers, List.length_ofFn]
  have positive : 0 < b.sourceCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) b.registration.adviceSource.isLt
  obtain ⟨split, v, pre, _⟩ := CrossingRegistration.IntegerHost.counted_m (domain := ⟨b.logT⟩)
    (exit := h.exit) h.registered provider b.sourceCount positive size m.integer_eq
    rfl rfl rfl stmt count
  have sent : v.port = honestPortFields b.logT h.registered.gathers h.exit
      v.alpha v.prefixPoint d :=
    ((Native.honest_parts (exit := h.exit) (routing p) h.registered.gathers stmt d honest).2 v pre).2.2
  have projection := (CrossingRegistration.slot_projection _ _ _ pre).2
  have slots : h.native.batch.outputSlotPoint (h.nativeOut y.after.output) =
      v.claims.slotPoint :=
    congrArg (fun z : Router.Slots.Output ⟨b.logT⟩ => z.claims.slotPoint) projection
  have point : h.bitPoint y.after.output = v.prefixPoint := by
    rw [JoinHost.bitPoint, slots]
    funext j
    exact dite_eq_left (show j.val < 17 from lt_trans j.isLt (by decide : 6 < 17))
  have bit : (y.reads source.native).toInput.p = v.prefixPoint :=
    congrArg (fun r : Fin 17 → F128 => fun j : Fin 6 => r (Router.Slots.bitSlot j)) slots
  rw [bit]
  have chunks := Constraints.Run.hot_of_embed (source.trace d) b.admitted.widths
    (fun _ _ => rfl) hot
  refine LocalTarget.folded source y d
    (fun j c hc => chunks j c (List.mem_append_left _ hc)) dec v.prefixPoint _ ?_
  intro index
  have present : occupiedFamilies g ≠ [] := by
    intro empty
    have zero : Memory.Read.memoryReads (readPlan g).toPortPlan = 0 := by
      rw [Memory.Read.Epoch1.memoryReads_toPortPlan, readPlan, empty]
      rfl
    exact Nat.not_lt_zero index.val (index.isLt.trans_eq zero)
  have nonempty : h.registered.crossings ≠ [] := by
    intro nil
    have order : h.registered.crossings.map (·.family) = occupiedFamilies g := source.layout.1
    rw [nil, List.map_nil] at order
    exact present order.symm
  have valid : h.registered.split v.pending v.portExit = some (h.joined stmt) := by
    unfold Join.Registered.splits at split
    erw [pre] at split
    obtain ⟨parts, hp⟩ := Option.isSome_iff_exists.mp
      (show (h.registered.ofOutput v).isSome = true from split)
    change h.registered.ofOutput v = some (h.registered.joinedOf (domain := ⟨b.logT⟩)
      (exit := h.exit) stmt)
    unfold Join.Registered.joinedOf
    erw [pre]
    change h.registered.ofOutput v = some ((h.registered.ofOutput v).getD [])
    rw [hp]
    rfl
  have alpha := scale h stmt v provider rfl nonempty valid
  have shape : h.exit = memoryExitShape g :=
    (congrArg Join.Families.exitShape y.families).trans (cycleFamilies_exit _ _)
  refine (field g shape y.fields
    (gatherParts b.logT h.registered.gathers v.alpha v.prefixPoint d) ?_ present).trans ?_
  · intro j
    dsimp only [CycleResult.fields, Function.comp_apply]
    rw [CrossingRegistration.field_at]
    change ((Join.prefixOf (domain := ⟨b.logT⟩) (exit := h.exit) h.registered.gathers stmt).map
      (fun slot => slot.port (Fin.cast (congrArg ExitShape.fieldCount shape.symm) j))).getD 0 = _
    rw [pre, Option.map_some, Option.getD_some, sent]
    rfl
  · let gs : List (RoutedGather B) :=
      h.registered.crossings.flatMap (fun c => [c.gather, c.ram])
    have ordered : h.registered.gathers = provider.gathers ++ gs :=
      (registration front π ρ cov xs).2
    rw [ordered]
    refine (skip_trace (B := B) b.logT v.alpha v.prefixPoint d provider.gathers gs ?_).trans
      (LocalTarget.ram_sum source y d (old_words front fit π ρ cov xs) _ _ point alpha)
    intro gather mem prod hp
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
    obtain rfl := List.mem_singleton.mp hp
    rfl

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalFold
