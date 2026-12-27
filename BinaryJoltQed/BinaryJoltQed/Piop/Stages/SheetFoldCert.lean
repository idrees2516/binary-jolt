import BinaryJoltQed.Piop.Stages.SheetFold

/-!
# The sheet fold is certified

The sheet fold (`sheetFoldStage`, `SheetFold.lean`) draws `s` challenges and halves the column
values after each. This file proves it complete and sound with error `s / |F|`.

Completeness rests on one identity (`foldedAt_succ`): binding sheet bit `k` of the true folded
values to `π` is the halving of the true values with one more free bit. Soundness rests on one
bound (`prob_halve_eq_le`): halving is affine in the challenge, so two different vectors of
`2^{n+1}` values halve to the same vector with probability at most `1 / |F|`. If `c ≠ t`, some
pair `(c_i, c_{i + 2^n})` differs from `(t_i, t_{i + 2^n})`, and at most one `π` makes
`(1 + π) c_i + π c_{i + 2^n} = (1 + π) t_i + π t_{i + 2^n}`.

The generic statements `drawMapStage_cert`, `passStage_cert`, `drawRounds_cert` and
`drawRounds_errBound` certify any stage of draws in sequence from a bound for one draw.

## Main statements

* `drawMapStage_cert`, `passStage_cert`: a draw that maps the claims, and the empty stage, are
  certified.
* `drawRounds_cert`, `drawRounds_errBound`: `n` certified draws in sequence are certified, with
  error `n ε`.
* `halve_zero`, `halve_one`: halving at `0` keeps the lower half and at `1` takes the upper half.
* `prob_halve_eq_le`: two different vectors halve to the same vector at a uniform challenge with
  probability at most `1 / |F|`.
* `foldedAt_succ`: binding the next sheet bit of the true values is a halving of them.
* `sheetFoldHolds_start`, `sheetFoldHolds_zero`: the claims of the fold before the first round
  are those of `reduce.cycles`, and after the last round they are `SheetFoldPost`.
* `sheetFoldStage_cert`, `sheetFoldStage_errBound`: the certificate, with error `s / |F|`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal

/-! ## Draws in sequence -/

section Rounds

variable {O : OracleBundle} {In Out : Type}

/-- **A draw that maps the claims is certified** when true input claims give true output claims
at every challenge, and from false input claims the challenge makes the output claims true with
probability at most `ε`. -/
theorem drawMapStage_cert {C : Type} [SampleableType C] {next : In → C → Out}
    {Pre : In → O.Data → Prop} {Post : Out → O.Data → Prop} {ε : ℝ≥0∞}
    (complete : ∀ x d c, Pre x d → Post (next x c) d)
    (sound : ∀ x d, ¬ Pre x d → Pr{let c ← $ᵗ C}[Post (next x c) d] ≤ ε) :
    (drawMapStage C next Pre Post ε).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun x d pre => ?_) (fun x d => ?_) fun path => ?_
  · exact CompleteAt.challenge fun c => completeAt_output ⟨rfl, complete x d c pre⟩
  · exact SoundAt.draw (fun c => Post (next x c) d) (sound x d) fun c => soundAt_output id
  · refine le_of_eq (?_ : ∑ _c ∈ challengeNodesOn oracleRoles
      (OracleProtocolSpec.challenge C OracleProtocolSpec.done) path, ε = ε)
    obtain ⟨_, ⟨⟩⟩ := path
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]

/-- **The empty stage is certified**: it passes true claims on and cannot make false ones true. -/
theorem passStage_cert (Holds : In → O.Data → Prop) : (passStage Holds).Cert :=
  Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun _ _ pre => completeAt_output ⟨rfl, pre⟩)
    (fun _ _ => soundAt_output id) fun _ => Finset.sum_const_zero.le

variable {State : ℕ → Type} {C : Type} [SampleableType C]
  {Holds : ∀ k, State k → O.Data → Prop} {next : ∀ k, State (k + 1) → C → State k} {ε : ℝ≥0∞}

/-- **`n` draws in sequence are certified** when each draw `k < n` is: from true claims
`Holds (k + 1)` every challenge gives true claims `Holds k`, and from false ones a uniform
challenge gives true ones with probability at most `ε`. -/
theorem drawRounds_cert (n : ℕ)
    (complete : ∀ k < n, ∀ x d c, Holds (k + 1) x d → Holds k (next k x c) d)
    (sound : ∀ k < n, ∀ x d, ¬ Holds (k + 1) x d →
      Pr{let c ← $ᵗ C}[Holds k (next k x c) d] ≤ ε) :
    (drawRounds C Holds next ε n).Cert := by
  induction n with
  | zero => exact passStage_cert (Holds 0)
  | succ k ih =>
    refine Stage.Cert.seq (drawMapStage_cert (complete k k.lt_succ_self) (sound k k.lt_succ_self))
      (ih (fun j hj => complete j (by omega)) fun j hj => sound j (by omega)) fun y d => ?_
    rw [drawRounds_pre]
    rfl

/-- **The error of `n` draws** is `n ε`. -/
theorem drawRounds_errBound (n : ℕ) : (drawRounds C Holds next ε n).errBound = n * ε := by
  induction n with
  | zero => exact (zero_mul ε).symm
  | succ k ih =>
    show ε + (drawRounds C Holds next ε k).errBound = _
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]

end Rounds

/-! ## Halving -/

section Halve

variable {n : ℕ}

/-- Halving at `0` keeps the lower half. -/
theorem halve_zero (v : Fin (2 ^ (n + 1)) → F128) (i : Fin (2 ^ n)) :
    halve 0 v i = v ⟨i, by have := i.isLt; rw [pow_succ]; omega⟩ := by
  simp only [halve, add_zero, one_mul, zero_mul]

/-- Halving at `1` takes the upper half, since `1 + 1 = 0` in a field of characteristic two. -/
theorem halve_one (v : Fin (2 ^ (n + 1)) → F128) (i : Fin (2 ^ n)) :
    halve 1 v i = v ⟨i + 2 ^ n, by have := i.isLt; rw [pow_succ]; omega⟩ := by
  simp only [halve, CharTwo.add_self_eq_zero, zero_mul, one_mul, zero_add]

/-- **Halving hides a difference with probability at most `1 / |F|`.** Let the challenge be the
coordinate `get v` of a uniform `v`, where `get` is linear and onto. If `c ≠ t`, then
`halve (get v) c = halve (get v) t` with probability at most `1 / |F|`: each entry of the
difference is affine in `get v`, and one of them is not identically zero. -/
theorem prob_halve_eq_le {V : Type} [AddCommGroup V] [Module F128 V] [SampleableType V]
    [Fintype V] (get : V → F128) (linear : ∀ a b t, get (a + t • b) = get a + t * get b)
    (onto : Function.Surjective get) {c t : Fin (2 ^ (n + 1)) → F128} (h : c ≠ t) :
    Pr{let v ← $ᵗ V}[∀ i, halve (get v) c i = halve (get v) t i] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  have get_zero : get 0 = 0 := by
    have h0 := linear 0 0 1
    rw [one_smul, add_zero, one_mul] at h0
    linear_combination -h0
  refine (prEvent_mono _ _ (fun v => ∀ i, halve (get v) c i - halve (get v) t i = 0)
    fun v hv i => sub_eq_zero.mpr (hv i)).trans
    (prob_forall_affine_zero (fun i v => halve (get v) c i - halve (get v) t i)
      (fun i a b s => ?_) fun zero => h (funext fun j => ?_))
  · simp only [halve, linear, get_zero]
    ring
  obtain ⟨v₀, h₀⟩ := onto 0
  obtain ⟨v₁, h₁⟩ := onto 1
  by_cases hj : (j : ℕ) < 2 ^ n
  · have e := zero ⟨j, hj⟩ v₀
    rw [h₀, halve_zero, halve_zero, sub_eq_zero] at e
    exact e
  · have hj' : (j : ℕ) - 2 ^ n < 2 ^ n := by
      have := lt_of_lt_of_eq j.isLt (pow_succ' 2 n)
      omega
    have e := zero ⟨j - 2 ^ n, hj'⟩ v₁
    rw [h₁, halve_one, halve_one, sub_eq_zero] at e
    have same : (⟨(j : ℕ) - 2 ^ n + 2 ^ n, by omega⟩ : Fin (2 ^ (n + 1))) = j :=
      Fin.ext (by simp only; omega)
    rw [same] at e
    exact e

end Halve

/-! ## The true folded values -/

/-- **Binding the next sheet bit is a halving.** With sheet bits `k + 1, …, k + m` bound by `p`,
binding bit `k` to `π` gives the halving at `π` of the values with bit `k` free. -/
theorem foldedAt_succ (m k : ℕ) (p : ℕ → F128) (π : F128) (T : ℕ → F128)
    (i : Fin (2 ^ (8 + k))) :
    foldedAt (m + 1) k (Function.update p k π) T i =
      halve (n := 8 + k) π (foldedAt m (k + 1) p T) i := by
  have point : (fun j : Fin (m + 1) => Function.update p k π (k + j)) =
      Fin.cons π fun j : Fin m => p (k + 1 + j) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero, add_zero, Function.update_self, Fin.cons_zero]
    · rw [Fin.cons_succ, Fin.val_succ, Function.update_of_ne (by omega), Nat.add_right_comm,
        Nat.add_assoc]
  rw [foldedAt, point, Exec.mleAt_cons]
  have low (w : ℕ) : (i : ℕ) + 2 ^ (8 + k) * (2 * w) = i + 2 ^ (8 + (k + 1)) * w := by
    ring
  have high (w : ℕ) : (i : ℕ) + 2 ^ (8 + k) * (2 * w + 1) =
      i + 2 ^ (8 + k) + 2 ^ (8 + (k + 1)) * w := by
    ring
  simp only [low, high]
  calc _ = mleAt (fun j : Fin m => p (k + 1 + j)) (fun w =>
        (1 + π) * T (i + 2 ^ (8 + (k + 1)) * w) +
          π * T (i + 2 ^ (8 + k) + 2 ^ (8 + (k + 1)) * w)) :=
        congrArg _ (funext fun _ => by ring)
    _ = _ := by rw [mleAt_add, mleAt_const_mul, mleAt_const_mul]; rfl

/-- With no bound sheet bit, a folded value is the value itself. -/
theorem foldedAt_zero (k : ℕ) (p : ℕ → F128) (T : ℕ → F128) (i : Fin (2 ^ (8 + k))) :
    foldedAt 0 k p T i = T i := by
  have const : (fun v : Fin (2 ^ 0) => T (i + 2 ^ (8 + k) * v)) = fun _ => T i := by
    funext v
    have hv : (v : ℕ) = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq v.isLt (pow_zero 2))
    rw [hv, mul_zero, add_zero]
  rw [foldedAt, const, mleAt_const]

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)

/-- **Before the first round the claims are those of `reduce.cycles`**: the columns are the
trace columns `C`, and the claims say `C_y = Trace(r₆, y)`. -/
theorem sheetFoldHolds_start (x : SheetFoldInput view) (d : O.Data) :
    SheetFoldHolds view _ x.start d ↔ SheetFoldPre view x d := by
  have value (i : Fin (2 ^ (8 + view.logTraceSheets))) :
      foldedAt (view.logTraceSheets - view.logTraceSheets) _ x.start.sheetPoint
        (traceAt view x.start.cyclePoint d) i =
        columnValuesAt view x.point d (Fin.cast (sheetCube_card view) i) := by
    rw [Nat.sub_self, foldedAt_zero, traceAt, dite_eq_left (by simpa [sheetCube_card] using i.isLt)]
    rfl
  constructor
  · intro h y
    have e := h (Fin.cast (sheetCube_card view).symm y)
    rw [value] at e
    exact e
  · intro h i
    rw [value]
    exact h _

/-- Reading at a point in one part of the variables and then the other commutes. -/
private theorem mleAt_comm {m n : ℕ} (x : Fin m → F128) (y : Fin n → F128)
    (f : Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    mleAt x (fun a => mleAt y (f a)) = mleAt y fun b => mleAt x fun a => f a b := by
  simp only [mleAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **After the last round the true values are the packed rows at the row point**: with all `s`
sheet bits bound, the folded value of column `i` is `foldedTrueColumns` at `r₆ ‖ p`. -/
theorem foldedAt_eq_foldedTrueColumns (r : Fin L.logT → F128) (p : ℕ → F128)
    (d : O.Data) (i : Fin 256) :
    foldedAt view.logTraceSheets 0 p (traceAt view r d) i =
      foldedTrueColumns view (Fin.append r fun j => p j) d i := by
  rw [foldedTrueColumns, mleAt_append_slice r (fun j : Fin view.logTraceSheets => p j)
      (fun a b => view.traceRow d a (packedColumn view i b)), mleAt_comm, foldedAt]
  refine congrArg₂ mleAt (funext fun j => by rw [Nat.zero_add]) (funext fun v => ?_)
  have h : (i : ℕ) + 2 ^ (8 + 0) * v < view.traceColumns := (packedColumn view i v).isLt
  rw [traceAt, dite_eq_left h]
  rfl

/-- **After the last round the claims are `SheetFoldPost`**: each of the 256 columns is the
packed trace rows at the row point. -/
theorem sheetFoldHolds_zero (x : SheetFoldState L 0) (d : O.Data) :
    SheetFoldHolds view 0 x d ↔ SheetFoldPost view x d := by
  simp only [SheetFoldHolds, SheetFoldPost, Nat.sub_zero]
  exact forall_congr' fun i => by rw [foldedAt_eq_foldedTrueColumns]; rfl

/-! ## The certificate -/

/-- **The claims after round `k`** hold exactly when the columns are the halving at `π` of the
true values before it. -/
private theorem sheetFoldHolds_foldStep {k : ℕ} (hk : k < view.logTraceSheets)
    (x : SheetFoldState L (k + 1)) (d : O.Data) (π : F128) :
    SheetFoldHolds view k (foldStep k x π) d ↔ ∀ i, halve π x.columns i =
      halve π (foldedAt (view.logTraceSheets - (k + 1)) (k + 1) x.sheetPoint
        (traceAt view x.cyclePoint d)) i := by
  have hm : view.logTraceSheets - k = view.logTraceSheets - (k + 1) + 1 := by omega
  simp only [SheetFoldHolds, foldStep, hm, foldedAt_succ]
  exact Iff.rfl

/-- **The sheet fold is certified.** From true claims each round gives true claims, by
`foldedAt_succ`. From false claims with `2^{8+k+1}` columns, the halved columns equal the halved
true values with probability at most `1 / |F|` (`prob_halve_eq_le`). -/
theorem sheetFoldStage_cert : (sheetFoldStage view).Cert := by
  refine drawRounds_cert _ (fun k hk x d π pre => ?_) fun k hk x d bad => ?_
  · rw [sheetFoldHolds_foldStep view hk]
    intro i
    rw [show x.columns = _ from funext pre]
  · refine (prEvent_mono _ _ _ fun π h => (sheetFoldHolds_foldStep view hk x d π).mp h).trans
      (prob_halve_eq_le id (fun _ _ _ => rfl) Function.surjective_id
        fun e => bad (congrFun e))

/-- **The error of the sheet fold** is `s / |F|`, one `1 / |F|` per sheet bit. -/
theorem sheetFoldStage_errBound :
    (sheetFoldStage view).errBound = view.logTraceSheets / Fintype.card F128 := by
  rw [sheetFoldStage, drawRounds_errBound, div_eq_mul_inv]

end BinaryJoltQed.Piop.Stages
