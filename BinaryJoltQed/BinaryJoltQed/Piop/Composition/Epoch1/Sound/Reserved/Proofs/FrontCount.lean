import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Position.Front
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PackedInput
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PublicLedger

/-!
# Charged length of the reserved arithmetic prefix

The two arithmetic windows and every layer of the exponent argument use the
dimensions recovered by the selected reader. A sampled modulus adds one
projection. An auxiliary oracle adds no charged challenge.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontCount

open Interactive Interaction PFunctor FreeM Integer Integer.Bridge Integer.Records Ledger Ledger.Epoch1
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary frontOf)
open private CrossingRegistration.AdmittedShape.selected_some
  CrossingRegistration.AdmittedShape.table from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdmittedShape
open private modular_ids round_ids exponent_spells exponent_ledger from
  BinaryJoltQed.Piop.Composition.Proofs.Position.Front

/-- A single part contributes one phase exactly when it has a coordinate. -/
private theorem vector (site : Site) (field : Ledger.Epoch1.Field) (g : List ChallengeGroup) :
    ((fieldDraw site field (.phase 1) [g]).flatMap Event.nodes).length =
      if coordinates g = 0 then 0 else 1 := by
  by_cases h : coordinates g = 0 <;>
    simp [fieldDraw, h, Event.nodes, Squeeze.nodes, Guard.priced]

/-- An empty native window has no event. Otherwise every degree gives one row. -/
private theorem rounds (s : Stage) (field : Ledger.Epoch1.Field) (n d : ℕ) :
    ((sumcheck ⟨s, field, n, d, [], [], []⟩).flatMap Event.nodes).length = n := by
  by_cases h : n = 0 <;>
    simp [rounds_native, h, Event.nodes, Window.nodes, Window.degrees, hostedDegrees]

/-- Count a layer before summing over all layers, including those with no parent variables. -/
private theorem layers {bits : ℕ} (sched : ExponentSchedule bits) (indices : List ℕ) :
    ((indices.flatMap fun layer =>
      sumcheck ⟨.exponentLayer layer, .binary, sched.parentVars layer, 4, [], [], []⟩ ++
        [.absorb (.exponentChildren layer), .check (.layerProduct layer)] ++
        draw (.exponentChild layer) (.phase 1) [group (.point 2) 0]).flatMap Event.nodes).length =
    (indices.flatMap fun layer =>
      roundPhases .bitzExponentLayer layer "bitz.exponent round"
        (List.replicate (sched.parentVars layer) (.binary 4)) ++
        drawPhases .bitzExponentLayer layer [binaryDraw "bitz.exponent child" 2]).length := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, Event.nodes,
      List.append_nil, List.length_append, rounds, draw, vector,
      group_coordinates, GroupKind.len, roundPhases, drawPhases, List.length_map,
      List.length_zipIdx, List.length_replicate, List.length_cons, List.length_nil]
    rfl

/-- Both optional points are omitted exactly at zero width. The leaf combination
has at least two coordinates for every level count. -/
private theorem exponent_length (f : FrontShape) :
    (f.exponentEvents.flatMap Event.nodes).length = (exponentPhases f.plan).length := by
  unfold FrontShape.exponentEvents exponentPhases
  cases f.plan.toExponentSchedule with
  | none => rfl
  | some sched =>
    have silent :
        ((if 0 < sched.nonterminalCount then [Event.absorb .exponentRoots] else []).flatMap
          Event.nodes) = [] := by split <;> rfl
    have pos : 3 * sched.nonterminalCount + 2 ≠ 0 := by omega
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_append, silent, Event.nodes, List.nil_append, List.length_append]
    rw [layers sched]
    simp only [draw, vector, group_coordinates, GroupKind.len, drawPhases, List.length_map,
      List.length_zipIdx, pos, ↓reduceIte, List.length_cons, List.length_nil]
    split_ifs <;> simp [Nat.add_assoc]

/-- The modular joint draw is optional. The terminal claim weights are present
because every admitted layout has at least one equation slot. -/
private theorem arithmetic_length (f : FrontShape) :
    (f.primeEvents.flatMap Event.nodes).length + (f.arithmeticEvents.flatMap Event.nodes).length =
      (arithmeticPhases f.capacities f.plan).length := by
  have pos := f.layout.equationCount_pos
  have joint : f.plan.logSlots + (f.layout.equationCount - 1) =
      f.plan.logSlots + f.layout.equationCount - 1 := by omega
  have weights : 3 * f.layout.equationCount ≠ 0 := by omega
  rw [PublicLedger.sampler_nodes]
  simp only [FrontShape.arithmeticEvents, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, Event.nodes, List.append_nil, List.length_append,
    rounds, vector, coords_append, group_coordinates, GroupKind.len, FrontShape.equations,
    joint, weights, ↓reduceIte, arithmeticPhases, drawPhases, roundPhases, List.length_map,
    List.length_zipIdx, List.length_cons, List.length_nil, List.length_replicate]
  unfold FrontShape.layout
  cases f.plan.prime <;> split_ifs <;> simp [Nat.add_assoc] <;> omega

variable {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s} {π : ℕ → ℕ}
    (k : PackedInput.Input i) (a : Auxiliary)

/-- The placement selection identifies both the bridge and the public front metadata. -/
theorem selected_bridge_table :
    (CrossingRegistration.AdmittedShape.replay i a).m = .reserved (AdmittedShape.bridgeOf (AdmittedShape.windows i k.u.integer k.a.plan))
      (frontOf s a k.a.plan) := by
  simp only [CrossingRegistration.AdmittedShape.replay, CrossingRegistration.AdmittedShape.table,
    CrossingRegistration.AdmittedShape.selected_some i k.reservation k.plan]

/-- Only the projection of the sampler is charged, and the commitment of the
auxiliary table has no row in this price list. -/
theorem front_charged_length :
    ((CrossingRegistration.AdmittedShape.replay i a).frontEvents.flatMap Event.nodes).length =
      ((arithmeticPhases s.integerCapacity k.a.plan ++ exponentPhases k.a.plan).map Phase.id).length := by
  rw [ReplayShape.frontEvents, selected_bridge_table k a]
  simp only [FrontShape.events, List.flatMap_append, PublicLedger.commit_nodes, List.append_nil,
    List.length_append, List.length_map, arithmetic_length, exponent_length]
  rfl

local notation "st" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)

/-- The reserved input supplies the same equation count as the bound M layout. -/
private theorem joint_count :
    k.u.layout.layout.logSlots + k.u.layout.layout.equationCount - 1 =
      (st).plan.system.jointDrawCount := by
  change _ = k.u.layout.layout.logSlots + (k.u.layout.layout.equationCount - 1)
  have pos := k.u.layout.layout.equationCount_pos
  omega

/-- A fixed prime spells the arithmetic phases. With a fixed prime, the modular argument
of the front draws its challenges under the identifiers of the arithmetic phases of the plan.
Read the Lean as follows. `Spells names ids` says that every branch of the schedule spells the
identifiers `ids` through `names`, omitting singleton draws. The premise `prime` selects the
fixed-prime branch, whose phase map is `PhaseMap.fixed`. -/
theorem fixed_prime_spells (prime : k.a.plan.prime = .fixed) :
    Spells (PhaseMap.fixed (st).plan.system k.a.plan.rank)
      ((arithmeticPhases s.integerCapacity k.a.plan).map Phase.id) := by
  have initial : Spells (spec := primeProtocolSpec (fixedSource k.a.plan.rank))
      (fun _ => none) [] := .done _
  have names := initial.append (modular_ids (st).plan.system false)
  have equations := (congrArg MLayout.equationCount k.layout).trans
    (k.a.plan.bound_equationCount _ _)
  have slots : k.a.plan.logSlots = k.u.layout.layout.logSlots := k.uses.2.2.1
  have bits : k.a.plan.logBits = k.u.layout.layout.logBits := k.uses.2.2.2.1
  simp only [arithmeticPhases, prime, ← equations, List.map_append, round_ids,
    List.length_replicate, List.append_assoc, slots, bits, joint_count k, List.nil_append]
  by_cases empty : (st).plan.system.jointDrawCount = 0 <;>
    simp only [empty, ↓reduceIte] at names ⊢ <;> exact names

/-- A sampled prime drawn by Rust's sampler spells the arithmetic phases. The verifier draws the
raw values of the sampler as one nontrivial challenge before the modular argument, in place of
the ideal sampler's prime, so the front still has one prime node and spells the identifiers of
the arithmetic phases of the plan, for every sampler work meter. The premise `prime` selects the
sampled branch with the interval `choice`, whose phase map is `PhaseMap.sampledRaw`.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
theorem sampled_raw_prime_spells {choice : Fin 5} (prime : k.a.plan.prime = .sampled choice)
    (work : SamplerWork) :
    Spells (PhaseMap.sampledRaw (st).plan.system (idealInterval k.a.plan.rank choice) work)
      ((arithmeticPhases s.integerCapacity k.a.plan).map Phase.id) := by
  have := rawDraws_nontrivial
  have initial : Spells (spec := primeProtocolSpec (.sampled (idealInterval k.a.plan.rank choice)
      work)) (fun _ => some ⟨.bitzArithmetic, 0, .draw 0⟩) [⟨.bitzArithmetic, 0, .draw 0⟩] :=
    .challenge rfl (.done _)
  have names := initial.append (modular_ids (st).plan.system true)
  have equations := (congrArg MLayout.equationCount k.layout).trans
    (k.a.plan.bound_equationCount _ _)
  have slots : k.a.plan.logSlots = k.u.layout.layout.logSlots := k.uses.2.2.1
  have bits : k.a.plan.logBits = k.u.layout.layout.logBits := k.uses.2.2.2.1
  simp only [arithmeticPhases, prime, ← equations, List.map_append, round_ids,
    List.length_replicate, List.append_assoc, slots, bits, joint_count k]
  by_cases empty : (st).plan.system.jointDrawCount = 0 <;>
    simp only [empty, ↓reduceIte] at names ⊢ <;> exact names

/-- The exponent checks spell the exponent phases. The exponent checks of the front draw
their challenges under the identifiers of the exponent phases of the arithmetic plan. This
needs no premise, because the front uses the very plan that the reader recovered. -/
theorem exponent_phase_spells :
    Spells (PhaseMap.exponent (st).levels (st).sources)
      ((exponentPhases k.a.plan).map Phase.id) := by
  rw [exponent_ledger _ _ _ _ k.a.recovered]
  exact exponent_spells _ _

/-- The selected script spells the same identifiers on every transcript.
A payload message precedes the exponent argument only on the multilevel branch. -/
theorem selected_identifiers :
    ∃ names : PhaseMap (SparseReport.selected k.u k.v k.a).moves.spec,
      Spells names ((arithmeticPhases s.integerCapacity k.a.plan ++
        exponentPhases k.a.plan).map Phase.id) := by
  have payload : Spells (spec := auxiliaryProtocolSpec (st).levels.Payload (st).levels.payloadInterface)
      (fun _ => none) [] := .oracle (.done _)
  have exp := exponent_phase_spells k
  rw [List.map_append]
  let spellsFront := fun r : SparseReport.Reader st =>
    ∃ names : PhaseMap r.moves.spec,
      Spells names ((arithmeticPhases s.integerCapacity k.a.plan).map Phase.id ++
        (exponentPhases k.a.plan).map Phase.id)
  change spellsFront (SparseReport.selected k.u k.v k.a)
  simp only [SparseReport.selected]
  split
  · cases h : k.a.plan.prime with
    | fixed => exact ⟨_, (fixed_prime_spells k h).append exp⟩
    | sampled _ =>
      exact ⟨_, (sampled_raw_prime_spells k h (sampledWork k.a.plan (st).plan.system
        k.u.cursor)).append exp⟩
  · cases h : k.a.plan.prime with
    | fixed => exact ⟨_, (fixed_prime_spells k h).append (payload.append exp)⟩
    | sampled _ =>
      exact ⟨_, (sampled_raw_prime_spells k h (sampledWork k.a.plan (st).plan.system
        k.u.cursor)).append (payload.append exp)⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontCount
