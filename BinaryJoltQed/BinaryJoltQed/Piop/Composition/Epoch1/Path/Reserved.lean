import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.OuterPrice
import BinaryJoltQed.Piop.Composition.Proofs.Position.Front
import BinaryJoltQed.Piop.Composition.Epoch1.Path.Unreserved

/-!
# The path bound of the epoch-1 PIOP with an integer reservation

With an integer reservation the public wire after the sheet message is
`CommonSchedule.reservedSpec`. Its compressed ledger is `reservedNodes s`, the public ledger
without the family coefficient rows of cycle reduction. The joint coefficient challenge of
cycle reduction reads the native row.

The fit of the reserved wire against these rows is stated here and proved later. The total
and the path bound follow from it.

## Main results

* `reserved_fits` gives every charged challenge of the reserved wire a separate row.
* `reserved_public_fits` moves that fit to the public wire.
* `total_filter_le` bounds the total of a filtered list of rows.
* `reserved_total_le` bounds the compressed rows by the ledger total.
* `nodeError_of_on` reads the node error from the compressed ledger with a reservation.
* `reserved_path_le` is the path bound on this branch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.PathBound

open scoped ENNReal
open Interactive Interaction PFunctor.FreeM
open Spec.Epoch1 (Shape Instance)
open PathBudget (Fits atNode)
open SheetExtraction (withSheetsError)

variable {s : Shape}

section Reservation

open PFunctor Ledger Ledger.Epoch1 Hosted
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary frontOf bridgeOf windows)
open Commitment (reader)
open Integer
open Integer.Records hiding Shape
open private modular_ids exponent_spells exponent_ids sparseDraws_zero sparseLoss_zero from
  BinaryJoltQed.Piop.Composition.Proofs.Position.Front
open private countVector countHost from BinaryJoltQed.Piop.Composition.Proofs.Position.Native
open private CommonSchedule.selectedSpec CommonSchedule.frontSpec CommonSchedule.after_eq
  CommonSchedule.cycles from BinaryJoltQed.Piop.Composition.Defs.Epoch1.CommonSchedule
open private IntegerHost.integerMoves IntegerHost.suffix
  IntegerHost.bytecodeMoves IntegerHost.finishMoves IntegerHost.lastMoves IntegerHost.columns from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerSchedule

local notation "replay" => AdmittedShape.replay
local notation "keepRow" => (fun n => !familyCoefficientRow n)
local notation "kept(" es ")" => (List.filter keepRow (List.flatMap Event.nodes es))
local notation "paid(" es ")" => (List.length kept(es))

variable {p q : OracleProtocolSpec} {xs ys : List Ledger.Epoch1.Node}

private theorem fit_length (u : Choreo.UniformChallenges p) (h : Fits u xs)
    (size : xs.length ≤ ys.length) : Fits u ys := by
  rw [PathBudget.fits_iff] at h ⊢
  exact fun c hc => (h c hc).trans_le size

private theorem append_fit {u : Choreo.UniformChallenges p} {v : Choreo.UniformChallenges q}
    (left : Fits u xs) (right : Fits v ys) :
    Fits (u.append fun _ => v) (xs ++ ys) := by
  induction u generalizing xs with
  | done => exact fit_length v right (by simp)
  | message _ _ ih => exact fun x => ih x (left x)
  | oracle _ _ _ ih => exact ih left
  | challenge X next ih =>
    rw [Fits] at left
    change Fits (@Choreo.UniformChallenges.challenge X _ _ (next.append fun _ => v)) _
    rw [Fits]
    split at left
    · rename_i single
      rw [ite_eq_left single]
      exact ih left
    · rename_i charged
      rw [ite_eq_right charged]
      cases xs with
      | nil => exact (Nat.lt_irrefl 0 left.1).elim
      | cons x xs => exact ⟨Nat.succ_pos _, ih left.2⟩

private theorem spelled_fit {labels : PhaseMap p} {ids : List PhaseId}
    (h : Spells labels ids) (u : Choreo.UniformChallenges p)
    (size : xs.length = ids.length) : Fits u xs := by
  refine (PathBudget.fits_iff u _).mpr fun c charged => ?_
  rw [← before_eq u c, size]
  by_contra! out
  exact charged ((h.lookup c).1.mp (((h.lookup c).2 charged).trans
    (List.getElem?_eq_none out)))

private theorem counted_fit {n : ℕ} (h : Count p n) (u : Choreo.UniformChallenges p)
    (size : xs.length = n) : Fits u xs :=
  spelled_fit (h.spells (fun _ => some (bridgeId .gather)) (fun _ => bridgeId .gather)
    (fun _ _ => rfl)) u (by rw [List.length_map, List.length_range, size])

private theorem paid_append (es fs : List Event) : paid(es ++ fs) = paid(es) + paid(fs) := by
  rw [List.flatMap_append, List.filter_append, List.length_append]

private theorem paid_draw (site : Site) (field : Ledger.Epoch1.Field) (guard : Guard)
    (gs : List ChallengeGroup) (shared : List (Subdraw × ℕ)) :
    paid(fieldDraw site field guard [gs] shared) =
      if coordinates gs = 0 then 0 else
      if guard.priced && !familyCoefficientRow ⟨.draw site 0, .binary 1⟩ then 1 else 0 := by
  have same (price : Price) : familyCoefficientRow ⟨.draw site 0, price⟩ =
      familyCoefficientRow ⟨.draw site 0, .binary 1⟩ := rfl
  by_cases h : coordinates gs = 0 <;> cases hg : guard.priced <;>
    simp [fieldDraw, h, Event.nodes, Squeeze.nodes, hg]
  simp only [List.filter_cons, same]
  cases familyCoefficientRow ⟨.draw site 0, .binary 1⟩ <;> rfl

private theorem paid_rounds (w : Ledger.Epoch1.Window) :
    paid(sumcheck w) = (hostedDegrees w.rounds w.degree w.members).length := by
  have keep : w.nodes.filter keepRow = w.nodes := by
    apply List.filter_eq_self.mpr
    intro n hn
    obtain ⟨⟨d, j⟩, _, rfl⟩ := List.mem_map.mp hn
    rfl
  unfold sumcheck
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    rfl
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Event.nodes, keep]
    simp only [Window.nodes, Window.degrees, List.length_map, List.length_zipIdx]

private theorem host_size (a : NativeShape) (ms : List MemberShape) (d : ℕ) :
    (hostedDegrees a.rounds d (ms.map fun m => List.ofFn m.degrees)).length =
      hostRounds a ms := by
  simp only [hostedDegrees, List.length_ofFn, hostRounds, List.foldr_map]

private theorem arithmetic_size (f : FrontShape) :
    paid(f.arithmeticEvents) =
      (if f.plan.logSlots + (f.equations - 1) = 0 then 0 else 1) +
      f.plan.logSlots + 1 + f.plan.logBits := by
  have pos : 3 * f.equations ≠ 0 := (Nat.mul_pos (by decide : 0 < 3)
    f.layout.equationCount_pos).ne'
  simp only [FrontShape.arithmeticEvents, paid_append, paid_draw, paid_rounds]
  simp only [coords_append, group_coordinates, GroupKind.len, pos, hostedDegrees,
    List.length_ofFn, List.foldr_nil, Guard.priced, familyCoefficientRow, Bool.not_false,
    Bool.and_true, ↓reduceIte]
  rfl

private theorem modular_fit (f : FrontShape) (system : IntegerSystem)
    (slots : f.plan.logSlots = system.logRecords) (bits : f.plan.logBits = system.logBits)
    (eqs : f.equations = system.equationCount) :
    Fits (modularMoves f.plan system).uniform kept(f.primeEvents ++ f.arithmeticEvents) := by
  have fit := spelled_fit (modular_ids system false) (modularFrontUniformChallenges system).uniform
    (xs := kept(f.arithmeticEvents)) (by
      rw [arithmetic_size, slots, bits, eqs]
      simp only [List.length_append, List.length_map, List.length_range,
        IntegerSystem.jointDrawCount]
      split <;> simp <;> omega)
  rw [List.flatMap_append, List.filter_append, PublicLedger.sampler_nodes, modularMoves]
  cases f.plan.prime with
  | fixed => exact fit
  | sampled choice =>
    let v := (Moves.batch (primeProtocolSpec (.sampled (idealInterval f.plan.rank choice)
      (sampledWork f.plan system ⟨0, 0⟩)))).uniform
    have first : Fits v [⟨.draw .primeSampler 0,
        .primeSample f.plan.rank choice f.layout.logBound⟩] := by
      have := rawDraws_nontrivial
      exact counted_fit (Count.challenge Count.done) v rfl
    exact append_fit first fit

private theorem layers_size {bits : ℕ} (ex : ExponentSchedule bits) (js : List ℕ) :
    paid(js.flatMap fun j =>
      sumcheck ⟨.exponentLayer j, .binary, ex.parentVars j, 4, [], [], []⟩ ++
        [.absorb (.exponentChildren j), .check (.layerProduct j)] ++
        draw (.exponentChild j) (.phase 1) [group (.point 2) 0]) =
    (js.flatMap fun j =>
      ((List.range (ex.parentVars j)).map fun k =>
        (⟨.bitzExponentLayer, j, .round k⟩ : PhaseId)) ++
        [⟨.bitzExponentLayer, j, .draw 0⟩]).length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons, List.flatMap_cons, paid_append, ih, paid_append, paid_append,
      paid_rounds, List.length_append, List.length_append, List.length_map, List.length_range]
    simp only [hostedDegrees, List.length_ofFn, List.foldr_nil]
    rfl

private theorem exponent_size (f : FrontShape) {sp : SparsePlan}
    {live : Fin Verifier.mClassCount → ℕ}
    (recovered : arithmeticPlan f.capacities live f.plan = some sp) :
    paid(f.exponentEvents) = (exponent_ids sp.schedule).length := by
  have covered := arithmeticPlan_covered recovered
  rw [arithmeticPlan, ite_eq_left covered] at recovered
  obtain ⟨ex, selected, rfl⟩ := Option.map_eq_some_iff.mp recovered
  have roots : paid(if 0 < ex.nonterminalCount then [.absorb .exponentRoots] else []) = 0 := by
    split <;> rfl
  have pos : 3 * ex.nonterminalCount + 2 ≠ 0 := by omega
  simp only [FrontShape.exponentEvents, selected, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, paid_append, roots, layers_size]
  simp only [draw, paid_draw]
  simp only [group_coordinates, GroupKind.len, Guard.priced, familyCoefficientRow,
    Bool.not_false, Bool.and_true, pos, ↓reduceIte]
  trans (exponent_ids ex).length
  · simp only [exponent_ids, List.length_append, List.length_cons, List.length_nil,
      Event.nodes, List.nil_append, List.filter_nil, Nat.zero_add, Nat.add_zero,
      Nat.add_assoc]
    split_ifs <;> rfl
  · rcases f with ⟨⟨kind, slots, bits, chain, rank, prime, reservation, rate⟩, caps, run, n, whir⟩
    cases kind <;> rfl

private theorem exponent_fit (sp : SparsePlan) (aux : Bool) (f : FrontShape)
    (size : paid(f.exponentEvents) = (exponent_ids sp.schedule).length) :
    Fits (if aux then Moves.batch (configuredPayloadProtocolSpec sp.schedule sp.leafSources)
      else Moves.batch (logicalArgumentProtocolSpec sp.schedule sp.leafSources)).uniform
      kept(f.exponentEvents) := by
  have h := exponent_spells sp.schedule sp.leafSources
  cases aux with
  | false => exact spelled_fit h _ size
  | true =>
    have initial : Spells (spec := auxiliaryProtocolSpec sp.schedule.Payload
        sp.schedule.payloadInterface) (fun _ => none) [] := .oracle (.done _)
    exact spelled_fit (initial.append h) _ size

variable {i : Instance s}

private theorem front_fit (k : PackedInput.Input i) (a : Auxiliary) :
    Fits (SparseReport.selected k.u k.v k.a).moves.uniform kept((frontOf s a k.a.plan).events) := by
  let sp := k.u.sparse k.a.levels
  let f := frontOf s a k.a.plan
  let system := sp.layout.toIntegerSystem k.u.layout.bounded
  have eqs : f.equations = system.equationCount :=
    ((congrArg MLayout.equationCount k.layout).trans
      (k.a.plan.bound_equationCount _ _)).symm
  have first := modular_fit f system k.uses.2.2.1 k.uses.2.2.2.1 eqs
  have last := exponent_fit sp (if sp.schedule.nonterminalCount = 0 then false else true)
    f (exponent_size f (CommonSchedule.recovered k))
  refine (fits_along (CommonSchedule.selectedSpec k.u k.v k.a) _
    (frontMoves k.a.plan sp k.u.layout.bounded
      (if sp.schedule.nonterminalCount = 0 then false else true)).uniform _).mpr ?_
  change Fits _ kept(f.events)
  rw [FrontShape.events, List.flatMap_append, List.flatMap_append,
    PublicLedger.commit_nodes, List.append_nil, List.filter_append]
  exact append_fit first last

private theorem sparse_zero (f : FrontShape) :
    coordinates f.sparseGroups = 0 ↔
      ∀ b ∈ f.blocks, SparseShape.hasDecoder b.opcode = false ∧
        SparseShape.comparisonDraws b = 0 ∧ SparseShape.signExtensionDraws b = 0 := by
  unfold FrontShape.sparseGroups
  conv_rhs => rw [← List.zipIdx_map_fst 0 f.blocks]
  generalize f.blocks.zipIdx = bs
  induction bs with
  | nil => simp [coordinates]
  | cons x xs ih =>
    obtain ⟨b, j⟩ := x
    rw [List.flatMap_cons, coords_append, Nat.add_eq_zero_iff, ih, List.map_cons,
      List.forall_mem_cons]
    apply and_congr_left'
    cases hc : SparseShape.hasComparison b.opcode <;>
      cases hd : SparseShape.hasDecoder b.opcode <;>
      cases hs : b.opcode.integerClass.signExtension.isSome <;>
      simp [SparseShape.comparisonDraws, SparseShape.signExtensionDraws, hc, hd, hs,
        coords_append, group_coordinates, GroupKind.len, show coordinates [] = 0 from rfl]

private theorem auxiliary_size (sp : SparsePlan) (f : FrontShape)
    {live : Fin Verifier.mClassCount → ℕ}
    (uses : sp.UsesPlan f.plan f.capacities live) :
    auxiliaryVariables f.plan = sp.shape.auxiliary.map AuxiliaryGeometry.variableCount := by
  unfold auxiliaryVariables
  rw [uses.2.2.2.2]
  simp only [SparsePlan.shape, SparsePlan.variableCount, SparsePlan.capacity,
    ExponentSchedule.levelCount]
  cases sp.schedule.nonterminalCount with
  | zero => rfl
  | succ n =>
    cases n <;> simp only [List.range_succ_eq_map, List.map_cons, List.map_nil,
      List.range_zero, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, Nat.succ_ne_zero,
      show Nat.succ 0 = 1 from rfl,
      Nat.succ.injEq, ↓reduceIte, Option.map_some, Option.getD_some, Option.some.injEq] <;>
      omega

private theorem sparse_alignment (sp : SparsePlan) (f : FrontShape)
    {live : Fin Verifier.mClassCount → ℕ} (valid : sp.Admitted)
    (uses : sp.UsesPlan f.plan f.capacities live) :
    (coordinates f.prologueGroups = 0 ↔ sp.shape.drawCount = 0) ∧
    f.outerMembers = (sparseWindows sp.shape).map fun m => List.ofFn m.degrees := by
  have caps : f.layout.capacities = sp.layout.capacities := by
    rw [uses.1, Spec.BitzPlan.bound_capacities, FrontShape.layout, Spec.BitzPlan.toMLayout]
    cases f.plan.layout with
    | primary => exact MLayout.capacity_map _ _ rfl
    | shared => rfl
  have aux := auxiliary_size sp f uses
  have empty : coordinates f.auxiliaryGroups = 0 ↔ auxiliaryVariables f.plan = none := by
    unfold FrontShape.auxiliaryGroups FrontShape.auxiliary auxiliaryVariables
    cases f.plan.levels with
    | nil => exact iff_of_true rfl rfl
    | cons x xs =>
      cases xs with
      | nil => exact iff_of_true rfl rfl
      | cons y ys => simp [group_coordinates, GroupKind.len]
  constructor
  · rw [FrontShape.prologueGroups, coords_append, Nat.add_eq_zero_iff, empty, sparse_zero,
      sparseDraws_zero sp valid, sparseLoss_zero, aux, and_comm]
    simp only [FrontShape.blocks, MLayout.classBlocks, caps, List.forall_mem_map,
      SparseShape.comparisonDraws, SparseShape.signExtensionDraws]
  · rw [FrontShape.outerMembers, Configured.sparse_window_degrees, aux]
    change f.blocks.flatMap sparseDegrees ++ _ = sp.layout.classBlocks.flatMap sparseDegrees ++ _
    simp only [FrontShape.blocks, MLayout.classBlocks, caps, List.flatMap_map]
    rfl

private theorem sparse_fit (f : FrontShape) (n : ℕ) (h : coordinates f.prologueGroups = 0 ↔ n = 0) :
    Fits (Moves.batch (sparseDrawProtocolSpec n)).uniform kept(f.sparseEvents) := by
  simp only [PublicLedger.sparse_nodes, h]
  cases n with
  | zero => exact trivial
  | succ n => exact counted_fit (countVector (Nat.succ_pos n) .done) _ rfl

private theorem outer_fit (r : ReplayShape) (f : FrontShape)
    (front : r.front = some f) (products : r.products = [])
    (sp : SparsePlan) (h : f.outerMembers =
      (sparseWindows sp.shape).map fun m => List.ofFn m.degrees) (t : ℕ) (ht : t = r.logT)
    (sparse : Fits (Moves.batch (sparseDrawProtocolSpec sp.shape.drawCount)).uniform
      kept(f.sparseEvents)) {tail : Moves} (rest : Fits tail.uniform ys) :
    Fits ((Moves.batch (sparseDrawProtocolSpec sp.shape.drawCount)).followedBy
      ((CoverageJoin.outerMoves t (sparseWindows sp.shape)).followedBy tail)).uniform
      (kept(r.outerEvents) ++ ys) := by
  subst t
  let ms := sparseWindows sp.shape
  let es := draw .f2 (.phase 1) [r.f2Groups] ++
    plainLinear (.batching .outer) (1 + r.outerMembers.length) ++
    sumcheck ⟨.outer, .binary, 6 + r.logT, 3, r.outerMembers, [], []⟩ ++ r.exit .outer
  have members : r.outerMembers = ms.map fun m => List.ofFn m.degrees := by
    simp only [ReplayShape.outerMembers, front, Option.map_some, Option.getD_some, products,
      List.map_nil, List.append_nil, h, ms]
  have host := countHost (outerShape r.logT) ms Nat.one_pos
  have joint := countVector (Nat.add_pos_left (by decide : 0 < 6) r.logT) host
  have size : paid(es) = 1 + (1 + hostRounds (outerShape r.logT) ms) := by
    have width : coordinates r.f2Groups = 6 + r.logT := by
      simp [ReplayShape.f2Groups, products, group_coordinates, GroupKind.len]
    have rounds := host_size (outerShape r.logT) ms 3
    change (hostedDegrees (6 + r.logT) 3 _).length = _ at rounds
    simp only [es, paid_append, paid_rounds, plainLinear, draw, paid_draw, width,
      members, rounds, show paid(r.exit .outer) = 0 from rfl]
    simp [group_coordinates, GroupKind.len, Guard.priced, familyCoefficientRow,
      Nat.add_eq_zero_iff]
    omega
  have split : kept(r.outerEvents) = kept(f.sparseEvents) ++ kept(es) := by
    simp only [ReplayShape.outerEvents, es, front, Option.map_some, Option.getD_some,
      List.flatMap_append, List.filter_append, List.append_assoc]
  rw [split, List.append_assoc]
  exact append_fit sparse (append_fit
    (counted_fit joint (CoverageJoin.outerMoves r.logT ms).uniform size) rest)

private theorem family_rows (groups : List (FamilyGroup × ℕ × ℕ)) :
    paid(groups.flatMap fun (family, tensor, deferred) =>
      draw (.familyGammas family) .plain [group (.linear (tensor + deferred)) 0]) = 0 := by
  induction groups with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨family, tensor, deferred⟩ := x
    rw [List.flatMap_cons, paid_append, ih]
    change paid(draw (.familyGammas family) .plain [group (.linear (tensor + deferred)) 0]) +
      0 = 0
    rw [draw, paid_draw]
    split <;> rfl

private theorem reduction_size (r : ReplayShape) : paid(r.reductionEvents) = 2 + r.logT := by
  have pos : r.reduceChallenges ≠ 0 := by unfold ReplayShape.reduceChallenges; omega
  have linear (stage : Site) (n : ℕ) (hn : n ≠ 0)
      (keeps : familyCoefficientRow ⟨.draw stage 0, .binary 1⟩ = false) :
      paid(plainLinear stage n) = 1 := by
    rw [plainLinear, draw, paid_draw, group_coordinates, GroupKind.len, ite_eq_right hn, keeps]
    rfl
  simp only [ReplayShape.reductionEvents, paid_append, family_rows,
    linear (.challenges .reduction) _ pos rfl, paid_rounds, show paid(r.exit .reduction) = 0 from rfl]
  have batch (n : ℕ) := linear (.batching .reduction) (4 + n) (by omega) rfl
  rw [batch]
  cases r.familyReduction <;> simp [hostedDegrees]

private theorem opening_size (r : ReplayShape) :
    paid(r.openingEvents) = if r.grows then 2 + (8 + r.logCommittedSheets) else 0 := by
  rw [PublicLedger.opening_nodes]
  cases r.grows with
  | false => rfl
  | true =>
    have keep (ds : List ℕ) :
        ((ds.zipIdx.map fun (d, j) =>
          (⟨.round .columns j, .binary d⟩ : Ledger.Epoch1.Node)).filter keepRow).length =
        ds.length := by
      rw [List.filter_eq_self.mpr, List.length_map, List.length_zipIdx]
      intro n hn
      obtain ⟨⟨d, j⟩, _, rfl⟩ := List.mem_map.mp hn
      rfl
    simp only [↓reduceIte, List.filter_append, List.length_append, keep, List.length_replicate]
    rfl

open Reduce.Ports.Epoch1 (crossingClaimCount crossingShapes)
open private BytecodeRows.late_count from BinaryJoltQed.Piop.Composition.Proofs.Reduction.BytecodeRows

private theorem finish_fit (i : Instance s) (a : Auxiliary) (w : NativeWindows)
    (t : w.cycles = (replay i a).logT) (trace : w.traceSheets = 0)
    (sheets : w.sheets = s.placement.logSheets) (cols : ℕ) (aux : Bool) :
    let r := replay i a
    let n := r.families.integer + crossingClaimCount (.ofPlaced i.frame)
    Fits (IntegerHost.lastMoves w cols n aux).uniform
      (kept(r.reductionEvents) ++ kept(r.openingEvents)) := by
  intro r n
  have red := counted_fit (w.count_reduction cols n) (w.reduction cols n).uniform
    (xs := kept(r.reductionEvents)) (by rw [reduction_size, t])
  have last := counted_fit (w.count_opening n aux) (w.opening n aux).uniform
    (xs := kept(r.openingEvents)) (by
      rw [opening_size, show w.deferred n = r.grows from
        PublicLedger.deferred_eq i a w trace sheets, sheets]
      rfl)
  have done : Fits Moves.done.uniform [] := trivial
  have both := append_fit red (append_fit last done)
  rw [List.append_nil] at both
  exact both

private theorem byte_members (i : Instance s) (a : Auxiliary) (w : RecordWindows)
    (present : (replay i a).reserved = some (bridgeOf w)) :
    (replay i a).bytecodeMembers =
      (w.member :: crossingShapes (BytecodeRows.geo i)).map fun m => List.ofFn m.degrees := by
  have products : (replay i a).products = [] := rfl
  rw [ReplayShape.bytecodeMembers, present, products, BytecodeRows.crossings, List.flatMap_map,
    crossingShapes]
  simp only [Option.toList_some, List.map_cons, List.map_flatMap, List.map_nil, List.flatMap_nil,
    List.append_nil, List.singleton_append, RecordWindows.member, List.ofFn_const,
    BridgePlan.degrees, bridgeOf]
  congr 1
  apply List.flatMap_congr
  intro f _
  exact BytecodeRows.family_members i a f

private theorem byte_fit (i : Instance s) (a : Auxiliary) (w : RecordWindows)
    (present : (replay i a).reserved = some (bridgeOf w)) (adv : Bool) :
    Fits (IntegerHost.bytecodeMoves (reader i).admitted i.frame adv w.member).uniform
      kept((replay i a).bytecodeEvents) := by
  let r := replay i a
  let g := BytecodeRows.geo i
  let ms := w.member :: crossingShapes g
  let b := BytecodeRows.native i
  have port := (BytecodeRows.late_count g).append ((countHost b ms Nat.one_pos).append Count.done)
  have all := countVector (Nat.add_pos_left (by decide : 0 < 17)
    (adv.toNat + (bytecodeOccupancy i.frame).straddle.toNat)) (port.append Count.done)
  refine counted_fit all _ ?_
  have late : paid(draw .ports (.phase 1) [r.portGroups]) = (BytecodeRows.hasPorts g).toNat := by
    rw [← PublicRows.rows_nodes, BytecodeRows.late_rows i a]
    unfold BytecodeRows.lateRows BytecodeRows.hasPorts g
    cases (Reduce.Ports.occupiedFamilies (BytecodeRows.geo i).ports).isEmpty <;> rfl
  have batch (empty : Bool) (n : ℕ) :
      paid(draw (.batching .bytecode) (if empty then .plain else .phase 1)
        [group (.linear (1 + n)) 0]) = 1 := by
    rw [draw, paid_draw, group_coordinates, GroupKind.len,
      ite_eq_right (Nat.add_pos_left Nat.one_pos n).ne']
    cases empty <;> rfl
  have first : paid(plainLinear (.challenges .bytecode) r.bytecodeChallenges) = 1 := by
    have pos : r.bytecodeChallenges ≠ 0 := by unfold ReplayShape.bytecodeChallenges; omega
    rw [plainLinear, draw, paid_draw, group_coordinates, GroupKind.len, ite_eq_right pos]
    rfl
  have rounds := host_size b ms 2
  have bits : b.rounds = r.logKBytecode := (TailShape.readerDimensions i).2.2.2.1
  rw [bits, ← show r.bytecodeMembers = ms.map fun m => List.ofFn m.degrees from
    byte_members i a w present] at rounds
  change paid(r.bytecodeEvents) = _
  simp only [ReplayShape.bytecodeEvents, show r.committed = false from rfl,
    show r.products = [] from rfl, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil,
    paid_append, first, late, batch, paid_rounds, rounds, show paid(r.exit .bytecode) = 0 from rfl,
    show paid([Event.check .publicHalt]) = 0 from rfl, List.filter_nil, List.length_nil]
  omega

private theorem memory_kept (i : Instance s) (a : Auxiliary) :
    let r := replay i a
    let es := r.readEvents ++ r.imageEvents ++ r.valueEvents
    kept(es) = es.flatMap Event.nodes := by
  intro r es
  have rounds (stage : Stage) (n d : ℕ) :
      ((PublicRows.roundRows stage n d).map Prod.snd).filter keepRow =
        (PublicRows.roundRows stage n d).map Prod.snd := by
    apply List.filter_eq_self.mpr
    intro node hn
    simp only [PublicRows.roundRows, PublicRows.roundNodes, List.mem_map] at hn
    obtain ⟨_, ⟨_, ⟨⟨x, j⟩, _, rfl⟩, rfl⟩, rfl⟩ := hn
    rfl
  unfold es r
  rw [MemoryBudget.image_empty, List.append_nil, List.flatMap_append,
    ← PublicRows.rows_nodes, ← PublicRows.rows_nodes, MemoryBudget.read_rows, MemoryBudget.value_rows]
  unfold MemoryBudget.readRows MemoryBudget.valueRows MemoryBudget.protection MemoryBudget.protectRow
  split <;> simp only [List.filter_append, List.map_cons, List.filter_cons, rounds] <;>
    simp only [familyCoefficientRow, Bool.not_false, ↓reduceIte]

private theorem suffix_fit (i : Instance s) (a : Auxiliary) (w : RecordWindows)
    (present : (replay i a).reserved = some (bridgeOf w))
    (count : (replay i a).families.integer = w.mirrors + 1 + w.advice) (adv aux : Bool)
    (ptr : List Event) (one : paid(ptr) = 1) :
    let r := replay i a
    Fits (IntegerHost.suffix (reader i).admitted i.frame adv s.placement.logSheets w aux).uniform
      (kept(ptr) ++ (kept(r.readEvents ++ r.imageEvents ++ r.valueEvents) ++
        (kept(r.bytecodeEvents) ++ (kept(r.reductionEvents) ++ kept(r.openingEvents))))) := by
  intro r
  let b := (reader i).admitted
  let nw : NativeWindows := ⟨b.logT, b.dims.trace.1, b.widths, b.dims.bytecode.1,
    adv, portGeometry i.frame, 0, s.placement.logSheets⟩
  let last := IntegerHost.finishMoves nw i.frame w aux
  let tail := (IntegerHost.bytecodeMoves b i.frame adv w.member).followedBy last
  have finish : Fits last.uniform (kept(r.reductionEvents) ++ kept(r.openingEvents)) := by
    have h := finish_fit i a nw (reader i).time.symm rfl rfl
      (IntegerHost.columns i.frame (if w.reads = 0 then 0 else 1)) aux
    dsimp only at h
    rw [count] at h
    exact h
  have paidTail := append_fit (byte_fit i a w present adv) finish
  let value := (Moves.batch (MemoryBudget.valueSpec i)).followedBy tail
  let memory := (Moves.batch (MemoryBudget.readSpec i)).followedBy value
  rw [memory_kept i a]
  exact append_fit (counted_fit w.count_preparation w.preparation.uniform one)
    ((MemoryBudget.prepend_memory i a tail.uniform value.uniform memory.uniform _).1 paidTail)

open Integer.Bridge Router.Cycles
open private configured_prices cycleRows_append from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.Prices
open private IntegerHost.joinedCore from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EnclosingInteger
open private CrossingRegistration.postMoves from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.UniformSchedule

private theorem cycles_draws (i : Instance s) (a : Auxiliary) (w : RecordWindows)
    (present : (replay i a).reserved = some (bridgeOf w)) :
    BinaryDraws (CommonSchedule.cycles w (reader i).admitted.logT (families i.frame)).spec
      (cycleRows (checkedCycleEvents (replay i a))) := by
  let r := replay i a
  let fs := families i.frame
  have crosses : fs.crossingCount = r.crossings.length := by
    change r.load.isSome.toNat + r.store.isSome.toNat = _
    rw [ReplayShape.crossings]
    cases r.load <;> cases r.store <;> rfl
  have members : 5 + r.cycleMembers.length =
      5 + 1 + (straddleFamilies fs.load.isSome fs.store.isSome).length := by
    have pending : r.pending = true := by rw [ReplayShape.pending, present]; rfl
    rw [ReplayShape.cycleMembers, List.length_replicate, pending, ← crosses, Join.Families.crossingCount]
    cases fs.load <;> cases fs.store <;> rfl
  have core (X : Type) : BinaryDraws
      (Router.Cycles.configuredProtocolSpec (reader i).admitted.logT fs.phase
        (5 + 1 + (straddleFamilies fs.load.isSome fs.store.isSome).length) X)
      (cycleRows (cycleBatchEvents r)) := by
    rw [← members, ← (reader i).time]
    exact configured_prices r X
  have weights : BinaryDraws (drawSpec fs.crossingCount)
      (cycleRows (plainLinear .straddleWeights r.crossings.length)) := by
    rw [crosses]
    exact crossing_prices _
  have post := (weights.append BinaryDraws.done).append BinaryDraws.done
  rw [List.append_nil, List.append_nil] at post
  rw [checkedCycleEvents, cycleRows_append]
  refine BinaryDraws.append (s := (IntegerHost.joinedCore (reader i).admitted.logT fs 5
    (w.sources + w.reads + fs.crossingCount)).spec)
    (t := ((CrossingRegistration.postMoves fs).followedBy .done).spec) ?_ post
  rw [← List.append_nil (cycleRows (cycleBatchEvents _))]
  exact (core _).append BinaryDraws.done

private theorem cycles_kept (r : ReplayShape) :
    kept(checkedCycleEvents r) = (cycleRows (checkedCycleEvents r)).map Prod.snd := by
  rw [cycleRows_nodes]
  apply List.filter_eq_self.mpr
  intro node hn
  have mem := List.mem_map_of_mem
    (f := fun n : Ledger.Epoch1.Node => cycleLabel (r.load.isSome || r.store.isSome) n.id) hn
  rw [cycle_phase_order] at mem
  obtain ⟨id, _, eq⟩ := List.mem_map.mp mem
  unfold familyCoefficientRow
  split
  · rename_i h
    rw [h] at eq
    cases eq
  · rfl

private theorem slot_kept (s : Spec.Epoch1.Shape) :
    ((PublicRows.slotRows s).map Prod.snd).filter keepRow =
      (PublicRows.slotRows s).map Prod.snd := by
  unfold PublicRows.slotRows
  split_ifs <;> rfl

private theorem planned_fit (i : Instance s) (a : Auxiliary) (ip : Spec.IntegerPlacement)
    (b : Spec.BitzPlan) (levels : ℕ)
    (present : (replay i a).reserved = some (bridgeOf (windows i ip b)))
    (count : (replay i a).families.integer =
      (windows i ip b).mirrors + 1 + (windows i ip b).advice) :
    let r := replay i a
    Fits (ReboundCoverage.plannedMoves (reader i).admitted i.frame ip
      (b.boundLayout s.integerCapacity i.header.integerCount) levels).uniform
      (kept(r.slotEvents) ++ (PublicRows.later r).filter keepRow) := by
  intro r
  let w := windows i ip b
  let bridge := bridgeOf w
  let ptr := draw .pointerCertificate (.phase 1) [bridge.sharedGroups]
    ((.recordCoefficients, bridge.sourceCount + 1) ::
      if bridge.readCount = 0 then [] else [(.columnReads, bridge.readCount)])
  have one : paid(ptr) = 1 := by
    have pos : coordinates bridge.sharedGroups ≠ 0 := by
      simp only [BridgePlan.sharedGroups, BridgePlan.pointerGroups, coords_append,
        group_coordinates, GroupKind.len]
      omega
    unfold ptr
    rw [draw, paid_draw, ite_eq_right pos]
    rfl
  let rest := IntegerHost.integerMoves (reader i).admitted i.frame ip
    (b.boundLayout s.integerCapacity i.header.integerCount) levels
  let tail := (CommonSchedule.cycles w (reader i).admitted.logT (families i.frame)).followedBy rest
  have suffix := suffix_fit i a w present count i.frame.registration.configuration.adv
    (if levels = 0 then false else true) ptr one
  have later : Fits tail.uniform ((PublicRows.later r).filter keepRow) := by
    have split : kept(r.cycleEvents) = kept(checkedCycleEvents r) ++ kept(ptr) := by
      simp only [ReplayShape.cycleEvents, show r.products = [] from rfl,
        show r.reserved = some bridge from present, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Event.nodes, List.nil_append, List.flatMap_append,
        List.filter_append, checkedCycleEvents, cycleBatchEvents, ptr]
    have cut : (PublicRows.later r).filter keepRow = kept(r.cycleEvents) ++
        (kept(r.readEvents ++ r.imageEvents ++ r.valueEvents) ++
          (kept(r.bytecodeEvents) ++ (kept(r.reductionEvents) ++ kept(r.openingEvents)))) := by
      simp only [PublicRows.later, List.flatMap_append, List.filter_append, List.append_assoc]
    rw [cut, split, cycles_kept, List.append_assoc]
    exact PathBudget.prepend_binary (p := (CommonSchedule.cycles w (reader i).admitted.logT
      (families i.frame)).spec) rest.uniform tail.uniform _ _ (cycles_draws i a w present) suffix
  let exchange := (@GroupedSlots.wireUniform i.frame tail.spec ⟨tail.uniform⟩).uniform
  have slots := (BudgetSlots.wire i a tail.uniform exchange _).1 later
  have start : kept(r.slotEvents) = PathBudget.coverageNodes w.logRecords ++
      (PublicRows.slotRows s).map Prod.snd := by
    rw [← PublicRows.rows_nodes, PublicRows.slots i a, PublicRows.coverage, present,
      List.map_append, List.filter_append, slot_kept]
    change ((PublicRows.coverageAt w.logRecords w.endpoints ++ []).map Prod.snd).filter keepRow ++
      _ = _
    cases w.logRecords <;> rfl
  rw [start, List.append_assoc]
  exact append_fit (PathBudget.coverage_fits w.logRecords w.endpoints) slots

private theorem reader_fit (k : PackedInput.Input i) (a : Auxiliary)
    (pos : 0 < Full.Epoch1.familyCapacity s.records .integerM) :
    Fits (SparseReport.moves k.host).uniform (reservedNodes s) := by
  obtain ⟨_, ip, b, hip, hb, _, _, _, table, present, count, _⟩ := AdmittedShape.reserved i a pos
  obtain rfl := Option.some.inj (hip.symm.trans k.reservation)
  obtain rfl := Option.some.inj (hb.symm.trans k.plan)
  let r := replay i a
  let f := frontOf s a k.a.plan
  let sp := k.u.sparse k.a.levels
  have front : r.front = some f := by rw [ReplayShape.front, table]
  have first : r.frontEvents = f.events := by rw [ReplayShape.frontEvents, table]
  have time : k.host.bridge.logT = r.logT :=
    (congrArg Verifier.Admitted.logT k.selected.admitted).trans (TailShape.readerDimensions i).1
  have after : Fits (ReboundCoverage.moves k.host.setup).uniform
      (kept(r.slotEvents) ++ (PublicRows.later r).filter keepRow) := by
    have eq := CommonSchedule.after_eq k
    change _ = (ReboundCoverage.plannedMoves (reader i).admitted i.frame k.u.integer
      k.u.layout.layout k.a.levels.nonterminalCount).spec at eq
    rw [k.layout] at eq
    exact (fits_along eq _ _ _).mpr (planned_fit i a _ _ _ present count)
  obtain ⟨draws, members⟩ := sparse_alignment sp f k.sparse k.uses
  have rest := outer_fit r f front rfl sp members _ time (sparse_fit f _ draws)
    (tail := ReboundCoverage.moves k.host.setup) after
  rw [reservedNodes, PublicRows.decomposition i a, List.flatMap_append,
    List.filter_append, List.filter_append, List.filter_append, first, List.append_assoc,
    List.append_assoc]
  exact append_fit (front_fit k a) rest

end Reservation

-- CHECK: crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer
/-- **The reserved wire fits the compressed ledger.** Each charged challenge of the reserved
wire finds a row of `reservedNodes s` at its position. A challenge is charged when it has more
than one possible value.

Read `Fits` along `CommonSchedule.reservedSpec s on` with its uniform draws. The premise `on`
selects the branch with an integer reservation, where this wire is defined. Each challenge
reads the row of its ledger site. The front, the sparse prologue, coverage and the pointer
certificate each draw one challenge for one row. Cycle reduction draws one joint challenge.
It reads the native row, because `reservedNodes` drops the family coefficient rows. The wire
does not depend on the lane cursor of the prime phase, so any cursor gives the same fit.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
theorem reserved_fits (on : s.placement.integer ≠ none) :
    Fits (CommonSchedule.reservedUniform s on).uniform (reservedNodes s) := by
  by_cases h : Nonempty (Instance s)
  · obtain ⟨i⟩ := h
    have pos := Nat.pos_of_ne_zero fun zero => on (i.placed.integer_none_iff.mpr zero)
    let k := PackedInput.input i pos ⟨0, 0⟩
    exact (fits_along (CommonSchedule.spec_eq on k) _ _ _).mpr
      (reader_fit k ⟨⟨0, 0⟩, 0, []⟩ pos)
  · exact (fits_along (CommonSchedule.spec_empty on h) _ .done _).mpr trivial

-- CHECK: crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer
/-- **The reserved fit holds along the public wire.** Every challenge after the sheet message
with more than one possible value finds a row of `reservedNodes s`.

Read `Fits` along `PublicVerifier.rest s` with its uniform draws. The premise `on` selects
the branch where `PublicVerifier.rest_on` identifies this wire with the reserved wire.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem reserved_public_fits (on : s.placement.integer ≠ none) :
    Fits (PublicVerifier.restUniform s).uniform (reservedNodes s) :=
  (fits_along (PublicVerifier.rest_on on) _ _ _).mpr (reserved_fits on)

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **Dropping rows lowers the total.** The rows kept by any filter total at most the
whole list.

Read `RowBlocks.total` as the sum of the errors of a list of rows. Every error is
nonnegative. The lemma thus needs no premise.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem total_filter_le (keep : Ledger.Epoch1.Node → Bool) :
    ∀ nodes : List Ledger.Epoch1.Node,
      RowBlocks.total (nodes.filter keep) ≤ RowBlocks.total nodes
  | [] => le_rfl
  | node :: nodes => by
    have rest := total_filter_le keep nodes
    rw [List.filter_cons]
    split
    · simp only [RowBlocks.total, List.map_cons, List.sum_cons] at rest ⊢
      exact add_le_add le_rfl rest
    · refine rest.trans ?_
      simp only [RowBlocks.total, List.map_cons, List.sum_cons]
      exact le_add_self

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The reserved compressed rows total at most the ledger total.** The compressed ledger
drops only the family coefficient rows. These rows keep nonnegative errors.

Read `RowBlocks.total` as the sum of the errors of a list of rows. The instance `i` is
needed because a shape with no admitted instance gets the base ledger. The bound holds on
both branches. No premise selects one.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem reserved_total_le (i : Instance s) :
    RowBlocks.total (reservedNodes s) ≤ binaryJoltError s := by
  rw [binaryJoltError_eq_publicError i]
  exact total_filter_le (fun node => !familyCoefficientRow node) (Configured.publicNodes s)

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **With an integer reservation, the node error reads `reservedNodes`.**

Read the right side as the lookup of `PathBudget.atNode` in `reservedNodes s`, after the
sheet message. The premise `on` selects the branch with an integer reservation.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem nodeError_of_on (on : s.placement.integer ≠ none) :
    binaryJoltNodeError s = withSheetsError s
      (atNode (PublicVerifier.restUniform s).uniform (reservedNodes s)) := by
  rw [binaryJoltNodeError, compressedNodes, ite_eq_right on]

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The path bound with an integer reservation.** On every path of an admitted shape, the
challenge errors sum to at most the ledger total.

Read `path` as one path through the protocol tree, with every prover message chosen
adaptively. The instance `i` is needed for the total of the compressed rows. The premise
`on` selects the branch with an integer reservation. The proof combines
`PathBudget.withSheets_path_le` with `reserved_public_fits` and `reserved_total_le`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem reserved_path_le (i : Instance s) (on : s.placement.integer ≠ none)
    (path : Path (binaryJoltProtocolSpec s)) :
    ∑ node ∈ challengeNodesOn oracleRoles (binaryJoltProtocolSpec s) path,
      binaryJoltNodeError s node ≤ binaryJoltError s := by
  rw [nodeError_of_on on]
  exact (PathBudget.withSheets_path_le s _ _ (reserved_public_fits on) path).trans
    (reserved_total_le i)

end BinaryJoltQed.Piop.Composition.Epoch1.PathBound
