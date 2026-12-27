import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

/-!
# Sources of the reserved join

The integer read plan never selects RAM. The history used for the RAM word
may therefore change without changing a single M term. The scalar crossing
provider uses the destination word and, for a load, the native increment.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalSources

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open EvalContext (mleAt slice)
open CrossingRegistration CrossingRegistration.IntegerHost
open CoveredCycles
open private Native.store_cell Native.load_cell Native.scalar_term Native.joined_part
  Native.scalar_only from BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement
open private CrossingRegistration.Placed.entry_sample from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedRoutes
open private CrossingRegistration.IntegerHost.opening from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private placed_trace from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
open private bridge_mle from BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private extend_constant from BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

/-- Only the seven non-RAM fields can be selected by an integer source. -/
private theorem unpack {adv lo st lo' st' : Bool} (ha : adv = true)
    (hl : lo' = lo) (hs : st' = st)
    (v : CycleValues adv lo st) (u : CycleValues true lo' st')
    (ram : F128) (base : v.base = { u.base with ramRead := ram })
    (advice : v.advice ha = u.advice rfl)
    (op : Integer.CycleSource) (read : ℕ → F128) (bit : Fin 6 → F128) :
    op.sourceId.nativeClaim (GatherSources.ofExpanded lo' st' v.expanded) read bit =
      op.sourceId.nativeClaim (GatherSources.ofExpanded lo' st' u.expanded) read bit := by
  subst adv lo' st'
  rw [(cycle_opening_order _ _ v).2, (cycle_opening_order _ _ u).2]
  cases op <;> simp only [Integer.CycleSource.sourceId, SourceId.nativeClaim,
    CycleValues.sources, base, advice]

/-- The ordinary router opens the native tables at the same low six coordinates. -/
private theorem ordinary (input : Input b.admitted) (point : Fin b.logT → F128)
    (data : B.Data) :
    NativeValuesAgree b data (slice input.slotPoint 0 6) point
      (routerValues b.bytecode b.trace b.straddles input
        b.straddleLoad true b.straddleStore point data).expanded := by
  refine ⟨routerValues b.bytecode b.trace b.straddles input
    b.straddleLoad true b.straddleStore point data, rfl, ?_⟩
  have at_bits (table : Fin (2 ^ wordBits) → Fin (2 ^ b.logT) → F128) :
      atBitPoint (slice input.slotPoint 0 6) table =
        fun cycle => mleAt (slice input.slotPoint 0 6) (fun bit => table bit cycle) := by
    funext cycle
    exact bridge_mle _ (fun bit => table bit cycle)
  simp only [bridge_mle, at_bits, BridgeView.nativeSource, extend_constant]
  rfl

variable (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

/-- Both evaluations use the same source index and the same additional reads. -/
private theorem compare_terms {P : Prop} [Decidable P] (left right : P → F128)
    (equal : ∀ h, left h = right h) :
    (if h : P then left h else 0) = (if h : P then right h else 0) := by
  rw [funext equal]

/-- The provider only inspects the native values through its registered source claims. -/
private theorem agree_of_claims (weights : Fin b.sourceCount → Fin (2 ^ b.logRecords) →
      Fin (2 ^ wordBits) → F128) (values : Fin b.sourceCount → F128)
    (pointer : ℕ → ℕ) (data : B.Data) (bit : Fin wordBits → F128)
    (point : Fin b.logT → F128) (left right : List F128)
    (correct : (mProvider b weights values pointer).SourcesAgree data bit point right)
    (ops : Fin b.sourceCount → Integer.CycleSource)
    (src : b.registration.source = fun j => (ops j).sourceId)
    (claims : ∀ (op : Integer.CycleSource) read,
      op.sourceId.nativeClaim (GatherSources.ofExpanded b.straddleLoad b.straddleStore left) read bit =
      op.sourceId.nativeClaim (GatherSources.ofExpanded b.straddleLoad b.straddleStore right) read bit) :
    (mProvider b weights values pointer).SourcesAgree data bit point left := by
  intro term
  refine Eq.trans ?_ (correct term)
  dsimp only [mProvider]
  refine compare_terms _ _ ?_
  intro ht
  rw [congrFun src ⟨term.val, ht⟩]
  exact claims (ops ⟨term.val, ht⟩) _

include front fit in
/-- The prepared composition identifies each native claim with an integer source. -/
private theorem integer_agrees (input : Input b.admitted) (point : Fin b.logT → F128)
    (data : B.Data) :
    (mProvider b (gatherWeight b.registration b.live cov.membershipPoint cov.coefficients)
      cov.gatherValues π).SourcesAgree data (slice input.slotPoint 0 6) point
        (CrossingRegistration.IntegerHost.opening b p input point data).cells.expanded := by
  have present : p.frame.placement.integer.isSome = true := congrArg Option.isSome front.selected
  have advice : (families p.frame).advice = true := by
    simp [families, cycleFamilies, Join.Families.advice, present]
  let v := (CrossingRegistration.IntegerHost.opening b p input point data).cells
  let u := routerValues b.bytecode b.trace b.straddles input
    b.straddleLoad true b.straddleStore point data
  have src : b.registration.source = fun j => (front.cyclePlan.source j).sourceId :=
    List.ofFn_injective front.cyclePlan.prepared.symm
  have correct := mProvider_sourcesAgree b
    (gatherWeight b.registration b.live cov.membershipPoint cov.coefficients)
    cov.gatherValues π data (slice input.slotPoint 0 6) point u.expanded
    (ordinary (b := b) input point data)
  refine agree_of_claims (b := b) _ _ π data (slice input.slotPoint 0 6) point
    v.expanded u.expanded correct front.cyclePlan.source src ?_
  intro op read
  exact unpack advice fit.load fit.store v u v.base.ramRead rfl rfl op read
    (slice input.slotPoint 0 6)

/-- Both crossing gathers read their words from the placed trace. -/
private theorem scalar_agrees (input : Input b.admitted) (point : Fin b.logT → F128)
    (data : B.Data) :
    let reg := (joined front fit π ρ cov xs).toJoinHost.registered
    (Join.crossingProvider (logT := b.logT) reg.load reg.store).SourcesAgree data
      (slice input.slotPoint 0 6) point (CrossingRegistration.IntegerHost.opening b p input point data).cells.expanded := by
  intro reg
  let src := Placed.fixed p b.bytecode ρ
  have sources : ∀ c ∈ reg.crossings, ∀ d, c.source d = src.trace d c.family.valueSource := by
    intro c member d
    change c ∈ (xs.load.entry src).toList ++ (xs.store.entry src).toList at member
    have selected : ∃ (f : Straddle.Family) (sample : Sample p.frame f), c = sample.gather src := by
      rcases List.mem_append.mp member with load | store
      · exact CrossingRegistration.Placed.entry_sample xs.load src load
      · exact CrossingRegistration.Placed.entry_sample xs.store src store
    obtain ⟨f, sample, rfl⟩ := selected
    rfl
  let bit := slice input.slotPoint 0 6
  let v := (CrossingRegistration.IntegerHost.opening b p input point data).cells
  intro term
  rcases Native.scalar_term reg.load reg.store data bit point v.expanded term with
    ⟨c, member, source, value⟩ | ⟨c, member, source, value⟩
  · have present : (families p.frame).load.isSome = true := by
      change (joined front fit π ρ cov xs).families.load.isSome = true
      rw [← reg.load_records]
      simp [Option.mem_def.mp member]
    have registered : c ∈ reg.crossings :=
      List.mem_append_left reg.store.toList (Option.mem_toList.mpr member)
    rw [value, source, sources c registered data, reg.load_kind c member,
      Native.load_cell v present]
    have h := Placed.load_source p b.bytecode ρ data bit point
    rw [placed_trace p data] at h
    exact h.symm
  · have registered : c ∈ reg.crossings :=
      List.mem_append_right reg.load.toList (Option.mem_toList.mpr member)
    rw [value, source, sources c registered data, reg.store_kind c member, Native.store_cell v]
    have h := Placed.store_source p b.bytecode ρ data bit point
    rw [placed_trace p data] at h
    exact h.symm

/-- The prefix splits into M and, if occupied, one scalar provider. -/
private theorem sources_agree :
    (joined front fit π ρ cov xs).toJoinHost.SourcesAgree := by
  let host := (joined front fit π ρ cov xs).toJoinHost
  intro linked point values data truth pair mem
  let input := inputOf b.admitted p.frame (gathers front π ρ cov xs) linked.statement
  change values = CrossingRegistration.IntegerHost.opening b p input point data at truth
  subst values
  obtain ⟨provider, bits⟩ := Native.joined_part (domain := ⟨b.logT⟩) (exit := host.exit)
    host.registered linked.statement pair mem
  change pair.1 ∈ mProvider b
    (gatherWeight b.registration b.live cov.membershipPoint cov.coefficients) cov.gatherValues π ::
      (Join.crossingScalar host.registered.load host.registered.store).toList at provider
  rw [bits]
  rcases List.mem_cons.mp provider with first | later
  · rw [first]
    exact integer_agrees front fit π cov input point data
  · rw [Native.scalar_only host.registered.load host.registered.store pair.1 later]
    exact scalar_agrees front fit π ρ cov xs input point data

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalSources
