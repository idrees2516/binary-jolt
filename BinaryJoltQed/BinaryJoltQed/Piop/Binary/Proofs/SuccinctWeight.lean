import BinaryJoltQed.Piop.Binary.Defs.SuccinctWeight
import BinaryJoltQed.Records.PublicTiles.Proofs.Mass

/-!
# The succinct gather weight is the multilinear extension

The record member's terminal reads the mixed gather weight as a multilinear extension
(`RecordReduction.terminal`). Rust evaluates it tensor by tensor (`Omega::evaluate`). This file
proves the two agree.

* The live windows' masses sum the two equality weights over the live prefix
  (`sum_liveWindows_pairMass`).
* Each claim weight's extension is its closed form (`BinaryView.multilinearAt_claimWeight`).
* Each gather weight's extension is its closed form (`BinaryView.multilinearAt_gatherWeight`).
* The mixed weight's extension mixes the extensions of the gather weights
  (`RecordReduction.multilinearAt_mixedWeight`). Rust mixes the tensors the same way.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (rawField wordBits)
open VirtualOperands (SourceId)
open Records.PublicTiles (Census Tile dyadicExponents dyadicStart dyadic_ranges)

variable {O : OracleBundle}

/-- The tile equality weight is the protocol's equality weight. -/
theorem publicCubeWeight_eq {m : ℕ} (x : Fin m → F128) (g : ℕ) :
    Records.PublicTiles.cubeWeight x g = cubeWeight x g := rfl

/-- The equality weight of bit 0 is the bit-zero selector. -/
theorem cubeWeight_zero (bitPoint : Fin wordBits → F128) :
    cubeWeight bitPoint 0 = bitZeroAt bitPoint := by
  simp [cubeWeight, bitZeroAt]

/-- **A sum over tiles by class**: weighting each tile by a function of its class is the sum over
classes of that function times the class's part of the sum. -/
theorem sum_map_classId (tiles : List (Tile (Fin 3))) (f : Fin 3 → F128)
    (g : Tile (Fin 3) → F128) :
    (tiles.map fun t => f t.classId * g t).sum =
      ∑ a, f a * ((tiles.filter (·.classId == a)).map g).sum := by
  induction tiles with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hSplit : ∀ a, f a * (((t :: ts).filter (·.classId == a)).map g).sum =
        (if t.classId = a then f a * g t else 0) +
          f a * ((ts.filter (·.classId == a)).map g).sum := by
      intro a
      by_cases h : t.classId = a <;> simp [h, mul_add]
    rw [Finset.sum_congr rfl fun a _ => hSplit a, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp

/-- **Picking a class by a sum**: summing $f(a)$ over the classes $a$ equal to an optional class
gives $f$ of that class, or zero. -/
theorem sum_class_ite (o : Option (Fin 3)) (f : Fin 3 → F128) (w : F128) :
    ∑ a, f a * (if o = some a then w else 0) = (o.map f).getD 0 * w := by
  cases o with
  | none => simp
  | some c => simp [mul_ite, Finset.sum_ite_eq]

/-- A sum over a concatenation of lists is the sum of the lists' sums. -/
theorem list_sum_flatMap (l : List ℕ) (f : ℕ → List F128) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- **The live windows cover the live prefix**: the windows' two-point masses at $x$ and $y$ sum
to $\sum_{g < \mathit{live}} \mathrm{eq}(x, g)\, \mathrm{eq}(y, g)$, when the live prefix fits
the $2^m$ slots. -/
theorem sum_liveWindows_pairMass {m live : ℕ} (hFits : live ≤ 2 ^ m) (x y : Fin m → F128) :
    ((liveWindows live).map fun w => w.pairMass x y).sum =
      ∑ g ∈ Finset.range live, cubeWeight x g * cubeWeight y g := by
  have hMem : ∀ j ∈ dyadicExponents live, ∀ i < 2 ^ j, dyadicStart live j + i < live := by
    intro j hj i hi
    have hIn : dyadicStart live j + i ∈ List.range live := by
      rw [← dyadic_ranges live]
      exact List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩
    exact List.mem_range.mp hIn
  have hWindow : ∀ j ∈ dyadicExponents live,
      (⟨(), dyadicStart live j, j, dyadicStart live j⟩ : Tile Unit).pairMass x y =
        ((List.range (2 ^ j)).map fun i =>
          cubeWeight x (dyadicStart live j + i) * cubeWeight y (dyadicStart live j + i)).sum := by
    intro j hj
    have hPos := Nat.two_pow_pos j
    have hLast := hMem j hj (2 ^ j - 1) (by omega)
    have hAligned : 2 ^ j ∣ dyadicStart live j :=
      Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.le_succ j)) _
    have hFit : dyadicStart live j + 2 ^ j ≤ 2 ^ m := by omega
    rw [Tile.pairMass_eq x y ⟨(), dyadicStart live j, j, dyadicStart live j⟩ hAligned hFit,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    simp only [publicCubeWeight_eq]
  have hRange : ∑ g ∈ Finset.range live, cubeWeight x g * cubeWeight y g =
      ((List.range live).map fun g => cubeWeight x g * cubeWeight y g).sum := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [liveWindows, List.map_map, Function.comp_def]
  rw [List.map_congr_left hWindow, hRange, ← dyadic_ranges live, List.map_flatMap,
    list_sum_flatMap]
  simp only [List.map_map, Function.comp_def]

namespace BinaryView

variable (view : BinaryView O)

/-- **A tiled view has the census's live count**: both count the records that have a class. -/
theorem live_eq_of_tiledBy (census : Census (Fin 3)) (hTiles : view.TiledBy census) :
    census.live = view.live := by
  have h : ∀ record, record < census.live ↔ record < view.live := fun record => by
    rw [← census.unrank_isSome_iff, ← view.classOf_isSome, hTiles, Option.isSome_map]
  rcases lt_trichotomy census.live view.live with hlt | heq | hgt
  · exact absurd ((h _).mpr hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((h _).mp hgt) (lt_irrefl _)

/-- **A sum over the record slots of a function that vanishes on dead records** is its sum over
the live records. -/
theorem sum_slots_eq_sum_live (f : ℕ → F128)
    (hDead : ∀ record, view.live ≤ record → f record = 0) :
    ∑ record : Fin (2 ^ view.logRecords), f record =
      ∑ record ∈ Finset.range view.live, f record := by
  rw [Fin.sum_univ_eq_sum_range f, ← Finset.sum_range_add_sum_Ico _ view.live_le,
    Finset.sum_eq_zero (s := Finset.Ico _ _) fun record h => hDead record (Finset.mem_Ico.mp h).1,
    add_zero]

/-- **A role weight read at the word-bit point**: the role coefficient of the record's class,
times $\mathrm{eq}(\rho, i)$, times the packed word row. -/
theorem bitWeight_roleWeight (rho : Fin view.logRecords → F128)
    (pick : ProductRoles → List RoleTerm) (source : SourceId) (bitPoint : Fin wordBits → F128)
    (record : ℕ) :
    RecordReduction.bitWeight (view.roleWeight rho pick source) bitPoint record =
      ((view.classOf record).map fun c => view.roleCoefficient pick c source).getD 0 *
        cubeWeight rho record * packingAt bitPoint := by
  unfold RecordReduction.bitWeight roleWeight packingAt
  cases view.classOf record with
  | none => simp
  | some c =>
    simp only [Option.map_some, Option.getD_some, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bit _ => ?_
    have hBit : bit.val < 64 := bit.isLt
    simp only [hBit, ↓reduceIte, roleCoefficient]
    ring

/-- **The `Advice` weight read at the word-bit point**: $\mathrm{eq}(\tau, i)$ on live records,
times the bit-zero selector. -/
theorem bitWeight_adviceWeight (tau : Fin view.logRecords → F128)
    (bitPoint : Fin wordBits → F128) (record : ℕ) :
    RecordReduction.bitWeight (view.adviceWeight tau) bitPoint record =
      (if record < view.live then cubeWeight tau record else 0) * bitZeroAt bitPoint := by
  unfold RecordReduction.bitWeight adviceWeight
  rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ wordBits))]
  · simp [cubeWeight_zero, mul_comm]
  · intro bit _ hBit
    have hNe : bit.val ≠ 0 := fun h => hBit (Fin.ext h)
    simp [hNe]
  · simp

/-- **The `Imm` weight read at the word-bit point**: $\mathrm{eq}(\tau, i)$ on live records,
times the packed word row. -/
theorem bitWeight_immWeight (tau : Fin view.logRecords → F128)
    (bitPoint : Fin wordBits → F128) (record : ℕ) :
    RecordReduction.bitWeight (view.immWeight tau) bitPoint record =
      (if record < view.live then cubeWeight tau record else 0) * packingAt bitPoint := by
  unfold RecordReduction.bitWeight immWeight packingAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun bit _ => ?_
  have hBit : bit.val < 64 := bit.isLt
  by_cases h : record < view.live
  · simp only [h, hBit, and_self, ↓reduceIte]
    ring
  · simp [h]

/-- **The live mass of the membership point, extended**: the extension at `point` of
$\mathrm{eq}(\tau, i)$ on live records, times a constant, is the windows' mass times it. -/
theorem multilinearAt_live_mul (tau point : Fin view.logRecords → F128) (c : F128) :
    multilinearAt point (fun record : Fin (2 ^ view.logRecords) =>
        (if record.val < view.live then cubeWeight tau record else 0) * c) =
      view.windowMass tau point * c := by
  rw [windowMass, sum_liveWindows_pairMass view.live_le, Finset.sum_mul, multilinearAt]
  refine (view.sum_slots_eq_sum_live (fun record => cubeWeight point record *
    ((if record < view.live then cubeWeight tau record else 0) * c)) fun record h => ?_).trans ?_
  · simp [not_lt.mpr h]
  · refine Finset.sum_congr rfl fun record h => ?_
    simp only [Finset.mem_range.mp h, ↓reduceIte, mul_assoc]

/-- **A role weight's extension is its closed form**: the class tiles' two-point masses, each
times its role coefficient and the packed word row. -/
theorem multilinearAt_roleWeight (census : Census (Fin 3)) (hTiles : view.TiledBy census)
    (rho : Fin view.logRecords → F128) (pick : ProductRoles → List RoleTerm) (source : SourceId)
    (bitPoint : Fin wordBits → F128) (point : Fin view.logRecords → F128) :
    multilinearAt point (fun record : Fin (2 ^ view.logRecords) =>
        RecordReduction.bitWeight (view.roleWeight rho pick source) bitPoint record) =
      view.roleWeightAt census rho pick source bitPoint point := by
  have hLive := view.live_eq_of_tiledBy census hTiles
  have hFits : census.live ≤ 2 ^ view.logRecords := hLive ▸ view.live_le
  have hMass : ∀ a, ((census.tiles.filter (·.classId == a)).map (Tile.pairMass point rho)).sum =
      ∑ g ∈ Finset.range census.live,
        if (census.unrank g).map Prod.fst = some a then cubeWeight point g * cubeWeight rho g
        else 0 :=
    fun a => census.classMass_eq hFits point rho a
  simp only [multilinearAt, view.bitWeight_roleWeight]
  refine (view.sum_slots_eq_sum_live (fun record => cubeWeight point record *
    (((view.classOf record).map fun c => view.roleCoefficient pick c source).getD 0 *
      cubeWeight rho record * packingAt bitPoint)) fun record h => ?_).trans ?_
  · have hNone : view.classOf record = none := by
      rw [← Option.not_isSome_iff_eq_none, view.classOf_isSome]
      omega
    simp [hNone]
  · rw [roleWeightAt, List.sum_map_mul_right, sum_map_classId census.tiles
      (fun a => view.roleCoefficient pick a source) (Tile.pairMass point rho)]
    simp only [hMass, Finset.mul_sum, Finset.sum_mul, hLive]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_mul, sum_class_ite, ← hTiles g]
    ring

/-- **A claim weight's extension is its closed form**: the multilinear extension at `point` of
claim `claim`'s weight on `source`, read at the word-bit point, is `claimWeightAt`.

The premise `hTiles` says that the view's classes come from the public census. -/
theorem multilinearAt_claimWeight (census : Census (Fin 3)) (hTiles : view.TiledBy census)
    (rho tau : Fin view.logRecords → F128) (claim : Fin 5) (source : SourceId)
    (bitPoint : Fin wordBits → F128) (point : Fin view.logRecords → F128) :
    multilinearAt point (fun record : Fin (2 ^ view.logRecords) =>
        RecordReduction.bitWeight (view.claimWeight rho tau claim source) bitPoint record) =
      view.claimWeightAt census rho tau claim source bitPoint point := by
  have hZero : multilinearAt point (fun record : Fin (2 ^ view.logRecords) =>
      RecordReduction.bitWeight (0 : VirtualOperands.Weight F128) bitPoint record) = 0 := by
    simp [multilinearAt, RecordReduction.bitWeight]
  unfold claimWeight claimWeightAt
  split_ifs
  · exact view.multilinearAt_roleWeight census hTiles rho _ source bitPoint point
  · simp only [view.bitWeight_adviceWeight]
    exact view.multilinearAt_live_mul tau point _
  · exact hZero
  · simp only [view.bitWeight_immWeight]
    exact view.multilinearAt_live_mul tau point _
  · exact hZero

/-- **A gather weight's extension is its closed form**: the multilinear extension at `point` of
the gather weight of `source`, read at the word-bit point, is what Rust's `Omega::evaluate`
computes for that gather.

The premise `hTiles` says that the view's classes come from the public census.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::Omega::evaluate` -/
theorem multilinearAt_gatherWeight (census : Census (Fin 3)) (hTiles : view.TiledBy census)
    (rho tau : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) (source : SourceId)
    (bitPoint : Fin wordBits → F128) (point : Fin view.logRecords → F128) :
    multilinearAt point (fun record : Fin (2 ^ view.logRecords) =>
        RecordReduction.bitWeight (view.gatherWeight rho tau lambdas source) bitPoint record) =
      view.gatherWeightAt census rho tau lambdas source bitPoint point := by
  rw [gatherWeightAt]
  simp only [← view.multilinearAt_claimWeight census hTiles rho tau _ source bitPoint point,
    multilinearAt, RecordReduction.bitWeight, gatherWeight, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun record _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bit _ => Finset.sum_congr rfl fun claim _ => ?_
  ring

end BinaryView

namespace RecordReduction

variable (R : RecordReduction O)

/-- **The mixed weight's extension mixes the gather weights' extensions.** Suppose `omegaAt`
gives, for each source and point, the extension of that source's weight at the word-bit point.
Then the extension of the mixed weight $\Omega_\mu$ is $\sum_s \mu_s$ times `omegaAt`.

With `BinaryView.multilinearAt_gatherWeight` as `hOmega`, this is the terminal's weight as Rust
evaluates it: the mixed tensors of all gathers.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordCheck::expected_final_claim` -/
theorem multilinearAt_mixedWeight (draws : Fin R.drawCount → F128)
    (bitPoint : Fin wordBits → F128) (omegaAt : SourceId → (Fin R.logRecords → F128) → F128)
    (hOmega : ∀ source point, multilinearAt point (fun record : Fin (2 ^ R.logRecords) =>
      bitWeight (R.weight source) bitPoint record) = omegaAt source point)
    (point : Fin R.logRecords → F128) :
    multilinearAt point (fun record : Fin (2 ^ R.logRecords) =>
        R.mixedWeight draws bitPoint record) =
      ∑ source, mixAt draws source * omegaAt R.sources[source] point := by
  simp only [← hOmega, multilinearAt, mixedWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun source _ => Finset.sum_congr rfl fun record _ => by ring

end RecordReduction

end BinaryJoltQed.Piop.Binary
