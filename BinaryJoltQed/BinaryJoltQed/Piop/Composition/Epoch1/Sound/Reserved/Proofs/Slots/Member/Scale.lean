import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

/-!
# The common coefficient of the reserved prefix

The slot output contains one copy of its multiplier per gather. With an
occupied crossing the split has two parts. The second part always has a
trace gather, even when the placed table has no live rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberScale

open Interactive Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open Router.Slots.Virtual (VirtualOutput)
open private CrossingRegistration.bound_projection from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

/-- Once the split check passes, the same virtual output supplies both the
native input and the joined terms used by the verifier. -/
theorem projected
    (pack : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape =
      CoveredCycles.Result front pointer route cov xs)
    (v : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape) :
    let host := (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
    let stmt := cast pack v
    host.registered.splits (host.slots stmt) = true →
    host.native.view stmt = Join.cycleInput b.admitted v.toOutput ∧
      host.registered.ofOutput v = some (host.joined stmt) := by
  intro host stmt passed
  let bind := CrossingRegistration.binding (oracles := cycleOracles b) (fromM front pointer cov)
    (Placed.fixed p b.bytecode route) xs (IntegerHost.parts front pointer route cov xs)
  obtain ⟨input, check, parts⟩ := CrossingRegistration.bound_projection bind rfl
    (CoveredCycles.registration front pointer route cov xs).1 pack v
  have yes : (host.registered.ofOutput v).isSome := check.symm.trans passed
  obtain ⟨pairs, hp⟩ := Option.isSome_iff_exists.mp yes
  have same : host.joined stmt = (host.registered.ofOutput v).getD [] := parts
  exact ⟨input, by rw [same, hp]; rfl⟩

/-- The last provider's first coefficient is the common draw. The argument
uses the length and containment properties of the pending split. -/
private theorem last_alpha {a : Admitted} {o : ConfiguredOracles a}
    (host : JoinHost a o) (stmt : host.Statement) (v : VirtualOutput ⟨a.logT⟩ host.exit)
    (first last : Join.Provider o.bundle a.logT)
    (present : host.registered.crossings ≠ [])
    (order : host.registered.joinProviders = [first, last])
    (active : last.gathers ≠ [])
    (split : host.registered.ofOutput v = some (host.joined stmt)) :
    host.scalarAlpha stmt = v.alpha := by
  have providers := (Join.split_providers host.registered v.pending v.portExit split).trans order
  have parts := Join.split_parts host.registered v.pending v.portExit split
  rw [JoinHost.scalarAlpha, ite_eq_right (fun h => present (List.isEmpty_iff.mp h))]
  generalize host.joined stmt = xs at providers parts ⊢
  rcases xs with _ | ⟨head, _ | ⟨pair, tail⟩⟩
  · cases providers
  · cases providers
  simp only [List.map_cons, List.cons.injEq] at providers
  have shape := providers.2
  have empty : tail = [] := List.map_eq_nil_iff.mp shape.2
  subst tail
  have nonempty : pair.1.gathers ≠ [] := by rw [shape.1]; exact active
  obtain ⟨length, subset, _⟩ := parts pair (by simp)
  change pair.2.alphas.headD 0 = _
  cases eq : pair.2.alphas with
  | nil =>
    rw [eq] at length
    exact (nonempty (List.eq_nil_of_length_eq_zero length.symm)).elim
  | cons x tail =>
    exact List.eq_of_mem_replicate (subset x (by rw [eq]; simp))

/-- The registered RAM entries keep the prefix coefficient. The empty
registration has no entries to scale. -/
theorem ram_scale (v : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape) :
    let host := (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
    ∀ after : host.AfterBatch,
    host.registered.ofOutput v = some (host.joined after.output.linked.statement) →
    (host.crossingPrefix after).map (fun e => (e.ram, e.alpha)) =
      host.registered.ram.map (fun g => (g, v.alpha)) := by
  intro host after split
  rw [host.crossingPrefix_ram]
  by_cases empty : host.registered.crossings = []
  · rw [Join.Registered.ram, empty]
    rfl
  let weights := gatherWeight b.registration b.live cov.membershipPoint cov.coefficients
  let first : Join.Provider (cycleOracles b).bundle b.logT := mProvider b weights cov.gatherValues pointer
  let last := Join.crossingProvider (logT := b.logT) host.registered.load host.registered.store
  have order : host.registered.joinProviders = [first, last] := by
    change [first] ++ (Join.crossingScalar (logT := b.logT)
      host.registered.load host.registered.store).toList = [first, last]
    have scalar (lo st : Option (Join.CrossingGather (cycleOracles b).bundle)) (has : lo.toList ++ st.toList ≠ []) :
        Join.crossingScalar (logT := b.logT) lo st = some (Join.crossingProvider lo st) := by
      cases lo <;> cases st
      · exact (has rfl).elim
      all_goals rfl
    rw [scalar _ _ empty]
    rfl
  have active : last.gathers ≠ [] := fun h => empty (List.map_eq_nil_iff.mp h)
  rw [last_alpha host _ v first last empty order active split]

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberScale
