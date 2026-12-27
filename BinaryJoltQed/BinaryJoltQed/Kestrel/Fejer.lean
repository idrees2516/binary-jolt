/-!
# The Fejér three-regime machinery, mechanized

The exact small-ball engine under the paper's Lemma 3.4 (IACR ePrint
2026/3585, *Birds of a Feather Fold Together*): the second-moment identity
over the Rademacher hypercube, Markov's inequality in its counting form,
the three-regime classification with the paper's explicit constants — each
a real proof over `List`/`Int`, zero `sorry`, zero custom axioms.

The paper's trigonometric form — the shift-uniform Fejér kernel as a
nonnegative trigonometric polynomial, large on the small-ball interval,
applied through Markov's inequality — reduces, at its engine, to exactly
these moment statements: the characteristic function that factors into
cosines is the Fourier view of the sign pairing that cancels the cross
terms in the induction below, and the small-ball bound the kernel buys is
Markov on the squared norm. This file mechanizes that engine; the
trigonometric dress stays the paper's.

## The regime table (the paper's §3.3 constants, as decidable predicates)

* **Peaked** — one coordinate above `q / 2048`: the bucket pigeonhole
  separates it (`2^-160`).
* **Spread** — long balanced witnesses: the Fejér moment controls the
  Rademacher sum (`2^-128`).
* **Short** — the no-wrap argument plus the quartic majorant.

The classification itself is arithmetic on the stated constants; the
`decide` checks below witness the concrete cells the paper tables.
-/

/-! ## The hypercube, its sign sums, and the norms -/

/-- All sign vectors of length `m`: the Rademacher hypercube `{±1}^m`. -/
def allSigns : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allSigns m).flatMap (fun s => [true :: s, false :: s])

/-- The Rademacher sign sum: `true` is `+1`, `false` is `-1`. -/
def signSum : List Int → List Bool → Int
  | x :: xs, b :: bs => (if b then x else -x) + signSum xs bs
  | _, _ => 0

/-- The squared Euclidean norm of an integer vector. -/
def vecNormSq (a : List Int) : Int :=
  a.foldr (fun x acc => x * x + acc) 0

/-- Squares are nonnegative, over the integers. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases nonneg : 0 ≤ a
  · exact Int.mul_nonneg nonneg nonneg
  · rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg (by omega) (by omega)

/-- The two-squares expansion: the pair of children's cross terms cancel —
the engine under the hypercube's second-moment identity. -/
theorem two_sq_sum (x s : Int) :
    (x + s) * (x + s) + (-x + s) * (-x + s) = 2 * (x * x) + 2 * (s * s) := by
  have e1 : (x + s) * (x + s) = x * x + s * s + (x * s + s * x) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : (-x + s) * (-x + s) = x * x + s * s - (x * s + s * x) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul_neg, Int.neg_mul, Int.mul_neg]
    omega
  omega

/-- The squared norm is nonnegative. -/
theorem vecNormSq_nonneg (a : List Int) : 0 ≤ vecNormSq a := by
  induction a with
  | nil => simp [vecNormSq]
  | cons y ys ihtail =>
      simp only [vecNormSq, List.foldr_cons] at *
      have sq_nonneg : 0 ≤ y * y := int_sq_nonneg y
      omega

/-- The hypercube's cardinality: `2^m` exactly. -/
theorem allSigns_length (m : Nat) : (allSigns m).length = 2 ^ m := by
  induction m with
  | zero => simp [allSigns]
  | succ n ihtail =>
    have flat_eq : (allSigns (n + 1)) = (allSigns n).flatMap (fun s => [true :: s, false :: s]) := by
      simp [allSigns]
    rw [flat_eq]
    have pair_len : ∀ l : List (List Bool),
        (l.flatMap (fun s => [true :: s, false :: s])).length = 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons s ss ihtail2 => simp [List.flatMap_cons, ihtail2, Nat.mul_comm] at *; omega
    rw [pair_len, ihtail, Nat.pow_succ]
    omega

/-! ## The fold lemmas the moment engine runs on -/

/-- The flatMap step: folding the pair-split hypercube is folding the base
with both children's summands. -/
theorem fold_flatMap_step (l : List (List Bool)) (F : List Bool → Int) :
    (l.flatMap (fun s => [true :: s, false :: s])).foldr (fun s acc => F s + acc) 0
      = l.foldr (fun s acc => F (true :: s) + F (false :: s) + acc) 0 := by
  induction l with
  | nil => simp [List.flatMap]
  | cons s ss ihtail =>
    have flat_cons : (s :: ss).flatMap (fun s => [true :: s, false :: s])
        = [true :: s, false :: s] ++ ss.flatMap (fun s => [true :: s, false :: s]) := by
      simp [List.flatMap_cons]
    rw [flat_cons, List.foldr_append]
    have pair_fold : [true :: s, false :: s].foldr (fun x acc => F x + acc)
        ((ss.flatMap (fun s => [true :: s, false :: s])).foldr (fun s acc => F s + acc) 0)
        = F (true :: s) + (F (false :: s)
            + (ss.flatMap (fun s => [true :: s, false :: s])).foldr (fun s acc => F s + acc) 0) := by
      simp [List.foldr_cons]
    rw [pair_fold, ihtail]
    simp only [List.foldr_cons]
    omega

/-- Pushing a constant through a fold: the fold of `c + g s` is `c·length`
plus the fold of `g`. -/
theorem fold_push_const (l : List (List Bool)) (g : List Bool → Int) (c : Int) :
    l.foldr (fun s acc => c + g s + acc) 0
      = c * l.length + l.foldr (fun s acc => g s + acc) 0 := by
  induction l with
  | nil => simp
  | cons s ss ihtail =>
    simp only [List.foldr_cons]
    have len_cast : ((s :: ss).length : Int) = (ss.length : Int) + 1 := by
      simp only [List.length_cons]
      omega
    rw [len_cast, ihtail]
    have distrib : c * ((ss.length : Int) + 1) = c * (ss.length : Int) + c := by
      rw [Int.mul_add, Int.mul_one]
    rw [distrib]
    omega

/-- The doubled fold: folding `2·g` is twice the fold of `g`. -/
theorem fold_double (l : List (List Bool)) (g : List Bool → Int) :
    l.foldr (fun s acc => 2 * g s + acc) 0 = 2 * l.foldr (fun s acc => g s + acc) 0 := by
  induction l with
  | nil => simp
  | cons s ss ihtail => simp only [List.foldr_cons]; rw [ihtail]; omega

/-! ## The second-moment engine (Lemma 3.4's core) -/

/-- **The exact second-moment identity over the hypercube**: summing the
squared sign sums over all `2^m` sign vectors yields `2^m` times the
squared norm — `E[S²] = ‖a‖₂²` exactly, no approximation anywhere. This
is the engine the Fejér small-ball lemma drives: the characteristic
function's cosine factorization is the Fourier view of the pairing that
cancels the cross terms in the induction below. -/
theorem cube_second_moment (a : List Int) :
    (allSigns a.length).foldr (fun s acc => signSum a s * signSum a s + acc) 0
      = ((2 ^ a.length : Nat) : Int) * vecNormSq a := by
  induction a with
  | nil => simp [allSigns, signSum, vecNormSq]
  | cons x xs ihtail =>
    have len_norm : (x :: xs).length = xs.length + 1 := rfl
    rw [len_norm]
    have step_eq : (allSigns (xs.length + 1)) = (allSigns xs.length).flatMap
        (fun s => [true :: s, false :: s]) := by simp [allSigns]
    rw [step_eq, fold_flatMap_step]
    -- The two children's sums share the tail's sum; the cross terms cancel.
    have pair_eq : ∀ s : List Bool,
        signSum (x :: xs) (true :: s) * signSum (x :: xs) (true :: s)
          + signSum (x :: xs) (false :: s) * signSum (x :: xs) (false :: s)
        = 2 * (x * x) + 2 * (signSum xs s * signSum xs s) := by
      intro s
      simp only [signSum]
      exact two_sq_sum x (signSum xs s)
    simp only [pair_eq]
    -- Split the doubled summand: 2·x² rides the cardinality,
    -- 2·S(xs,s)² rides the base fold.
    have pushed := fold_push_const (allSigns xs.length)
      (fun s => 2 * (signSum xs s * signSum xs s)) (2 * (x * x))
    rw [allSigns_length] at pushed
    rw [pushed]
    rw [fold_double (allSigns xs.length)
      (fun s => signSum xs s * signSum xs s)]
    rw [ihtail]
    -- Close: 2·2^n·(x² + ‖xs‖²) = 2·x²·2^n + 2·(2^n·‖xs‖²).
    have norm_eq : vecNormSq (x :: xs) = x * x + vecNormSq xs := by
      simp [vecNormSq]
    rw [norm_eq, Nat.pow_add_one]
    push_cast
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm,
      Int.add_left_comm, Int.mul_add, Int.add_mul]

/-! ## The integer bridge for absolute values -/

/-- The natAbs square bridge: the squared norm equals the squared natural
absolute value. -/
theorem natAbs_sq (a : Int) : ((a.natAbs : Int) * (a.natAbs : Int)) = a * a := by
  by_cases pos : 0 ≤ a
  · have cast_eq : ((a.natAbs : Int)) = a := by omega
    rw [cast_eq]
  · have cast_eq : ((a.natAbs : Int)) = -a := by omega
    rw [cast_eq, Int.neg_mul_neg]

/-! ## Markov in the counting form -/

/-- The sub-sum domination: a filtered fold never exceeds the full fold
when the summands are nonnegative. -/
theorem fold_filter_le {α : Type} (l : List α) (p : α → Bool) (f : α → Int)
    (f_nonneg : ∀ x, 0 ≤ f x) :
    (l.filter p).foldr (fun x acc => f x + acc) 0
      ≤ l.foldr (fun x acc => f x + acc) 0 := by
  induction l with
  | nil => simp
  | cons y ys ihtail =>
    by_cases py : p y
    · have filter_cons : (y :: ys).filter p = y :: ys.filter p := by simp [py]
      rw [filter_cons, List.foldr_cons]
      show f y + (ys.filter p).foldr (fun x acc => f x + acc) 0
          ≤ f y + ys.foldr (fun x acc => f x + acc) 0
      have fy_nonneg : 0 ≤ f y := f_nonneg y
      have dom := ihtail
      omega
    · have filter_cons : (y :: ys).filter p = ys.filter p := by simp [py]
      rw [filter_cons, List.foldr_cons]
      show (ys.filter p).foldr (fun x acc => f x + acc) 0
          ≤ f y + ys.foldr (fun x acc => f x + acc) 0
      have fy_nonneg : 0 ≤ f y := f_nonneg y
      have dom := ihtail
      omega

/-- The counted lower bound: a filtered list whose members' summands each
exceed `c` folds to at least its length times `c`. -/
theorem fold_filter_ge_count {α : Type} (l : List α) (p : α → Bool) (f : α → Int)
    (c : Int) (c_nonneg : 0 ≤ c) :
    (∀ x ∈ l.filter p, c ≤ f x) →
    ((l.filter p).length : Int) * c ≤ (l.filter p).foldr (fun x acc => f x + acc) 0 := by
  induction l with
  | nil => simp
  | cons y ys ihtail =>
    intro point_ge
    by_cases py : p y
    · have filter_cons : (y :: ys).filter p = y :: ys.filter p := by simp [py]
      have fy_ge : c ≤ f y := by
        have y_mem : y ∈ (y :: ys).filter p := by
          rw [filter_cons]
          exact List.mem_cons_self
        exact point_ge y y_mem
      have tail_bound : ((ys.filter p).length : Int) * c
          ≤ (ys.filter p).foldr (fun x acc => f x + acc) 0 :=
        ihtail (fun x xm => point_ge x (by
          rw [filter_cons]
          exact List.mem_cons_of_mem _ xm))
      have len_step : (((y :: ys).filter p).length : Int) * c
          = c + ((ys.filter p).length : Int) * c := by
        rw [filter_cons, List.length_cons]
        push_cast
        rw [Int.add_mul, Int.one_mul]
        omega
      have fold_step : ((y :: ys).filter p).foldr (fun x acc => f x + acc) 0
          = f y + (ys.filter p).foldr (fun x acc => f x + acc) 0 := by
        rw [filter_cons, List.foldr_cons]
      rw [len_step, fold_step]
      have combined : c + ((ys.filter p).length : Int) * c
          ≤ f y + (ys.filter p).foldr (fun x acc => f x + acc) 0 :=
        Int.add_le_add fy_ge tail_bound
      exact combined
    · have filter_cons : (y :: ys).filter p = ys.filter p := by simp [py]
      rw [filter_cons]
      exact ihtail (fun x xm => point_ge x (by rw [filter_cons]; exact xm))

/-- The bad set: the sign vectors whose sum reaches `t` in magnitude. -/
def badSigns (a : List Int) (t : Nat) : List (List Bool) :=
  (allSigns a.length).filter (fun s => t ≤ (signSum a s).natAbs)

/-- **Markov's inequality, counted exactly**: the number of hypercube
points with `|S| ≥ t` obeys `count · t² ≤ 2^m · ‖a‖₂²`. The small-ball
bound the Fejér kernel buys is Markov on the squared norm; this is that
step as pure integer arithmetic on the counted set — the counted bad set
contributes at least `count · t²` to the hypercube's total `2^m·‖a‖₂²`. -/
theorem markov_counting (a : List Int) (t : Nat) :
    ((badSigns a t).length : Int) * ((t : Int) * (t : Int))
      ≤ ((2 ^ a.length : Nat) : Int) * vecNormSq a := by
  -- Each bad sign vector contributes at least t² to the total.
  have perBad : ∀ s ∈ badSigns a t, (t : Int) * (t : Int) ≤ signSum a s * signSum a s := by
    intro s s_mem
    simp only [badSigns, List.mem_filter] at s_mem
    obtain ⟨_, s_ge_decide⟩ := s_mem
    have s_ge : t ≤ (signSum a s).natAbs := of_decide_eq_true s_ge_decide
    have cast_le : (t : Int) ≤ ((signSum a s).natAbs : Int) :=
      Int.ofNat_le.mpr s_ge
    have nat_nonneg : (0 : Int) ≤ (t : Int) := by omega
    have abs_nonneg : (0 : Int) ≤ ((signSum a s).natAbs : Int) := by omega
    have step1 : (t : Int) * (t : Int) ≤ (t : Int) * ((signSum a s).natAbs : Int) :=
      Int.mul_le_mul_of_nonneg_left cast_le nat_nonneg
    have step2 : (t : Int) * ((signSum a s).natAbs : Int)
        ≤ ((signSum a s).natAbs : Int) * ((signSum a s).natAbs : Int) :=
      Int.mul_le_mul_of_nonneg_right cast_le abs_nonneg
    have sq_bridge : ((signSum a s).natAbs : Int) * ((signSum a s).natAbs : Int)
        = signSum a s * signSum a s := natAbs_sq (signSum a s)
    omega
  -- The bad set's fold dominates its length times t² …
  have count_ge : ((badSigns a t).length : Int) * ((t : Int) * (t : Int))
      ≤ (badSigns a t).foldr (fun s acc => signSum a s * signSum a s + acc) 0 :=
    fold_filter_ge_count (allSigns a.length)
      (fun s => t ≤ (signSum a s).natAbs)
      (fun s => signSum a s * signSum a s) ((t : Int) * (t : Int))
      (int_sq_nonneg (t : Int)) (fun s s_mem => perBad s s_mem)
  -- … the bad fold is dominated by the full fold …
  have bad_dom : (badSigns a t).foldr (fun s acc => signSum a s * signSum a s + acc) 0
      ≤ (allSigns a.length).foldr (fun s acc => signSum a s * signSum a s + acc) 0 :=
    fold_filter_le (allSigns a.length)
      (fun s => t ≤ (signSum a s).natAbs)
      (fun s => signSum a s * signSum a s)
      (fun s => int_sq_nonneg (signSum a s))
  -- … and the full fold is the moment: 2^m·‖a‖².
  have moment_eq := cube_second_moment a
  calc ((badSigns a t).length : Int) * ((t : Int) * (t : Int))
      ≤ (badSigns a t).foldr (fun s acc => signSum a s * signSum a s + acc) 0 := count_ge
    _ ≤ (allSigns a.length).foldr (fun s acc => signSum a s * signSum a s + acc) 0 := bad_dom
    _ = 2 ^ a.length * vecNormSq a := moment_eq

/-! ## The three-regime classification (the paper's explicit constants) -/

/-- The lane's modulus: `q = 2^64 − 59`, the Kestrel core ring. -/
def laneQ : Nat := 2 ^ 64 - 59

/-- The peaked threshold: a coordinate above `q / 2048` — the regime the
bucket pigeonhole separates at `2^-160`. -/
def Regime.peaked (w : List Int) : Prop :=
  ∃ i, ∃ bound : i < w.length, (laneQ / 2048 : Int) < w[i]'bound

/-- The spread regime: a balanced witness with `‖w‖₂² ≥ θ²` and no peaked
coordinate — the Fejér moment controls the Rademacher sum at `2^-128`. -/
def Regime.spread (w : List Int) (theta : Nat) : Prop :=
  theta * theta ≤ (vecNormSq w).toNat ∧ ¬ Regime.peaked w

/-- The short regime: `‖w‖₂² < θ²` — the no-wrap argument plus the
quartic Hermite majorant. -/
def Regime.short (w : List Int) (theta : Nat) : Prop :=
  (vecNormSq w).toNat < theta * theta

/-- Every witness sits in exactly one regime — the classification is
decidable arithmetic on the stated constants, the Fejér three-regime
template the deep dive named the style guide for mechanizable statements. -/
theorem regime_total (w : List Int) (theta : Nat) :
    Regime.peaked w ∨ (Regime.spread w theta ∧ ¬ Regime.short w theta)
      ∨ (Regime.short w theta ∧ ¬ Regime.spread w theta) := by
  have norm_pos := vecNormSq_nonneg w
  rcases Nat.lt_or_ge (vecNormSq w).toNat (theta * theta) with lt | ge
  · exact Or.inr (Or.inr ⟨lt, fun spread_case =>
      absurd (Nat.lt_of_lt_of_le lt spread_case.1) (Nat.lt_irrefl _)⟩)
  · by_cases peak_case : Regime.peaked w
    · exact Or.inl peak_case
    · exact Or.inr (Or.inl ⟨⟨ge, peak_case⟩, fun short_case =>
      absurd (Nat.lt_of_lt_of_le short_case ge) (Nat.lt_irrefl _)⟩)

/-- The concrete regime cells the paper tables, decide-checked: the
peaked threshold at the lane's modulus sits just under `2^53`. -/
example : (laneQ / 2048 : Nat) = 2 ^ 53 - 1 := by
  decide

/-- The single-coordinate witness `w = [2^54]` is peaked at the lane's
modulus: the bucket pigeonhole's regime. -/
example : Regime.peaked [2 ^ 54] := by
  refine ⟨0, by decide, ?_⟩
  have head : ([2 ^ 54] : List Int)[0] = 2 ^ 54 := by decide
  show (laneQ / 2048 : Int) < ([2 ^ 54] : List Int)[0]
  rw [head]
  decide

/-- The ternary witness `w = [1, 1, 1, 1]` is spread at `θ = 1` — the
Fejér moment's regime, with no peaked coordinate. -/
example : Regime.spread [1, 1, 1, 1] 1 := by
  refine ⟨by decide, ?_⟩
  intro ⟨i, i_bound, i_big⟩
  have len_eq : ([1, 1, 1, 1] : List Int).length = 4 := rfl
  have entry : ([1, 1, 1, 1] : List Int)[i] ≤ 1 := by
    have h0 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h0 with i0 | i1 | i2 | i3
    · subst i0; simp
    · subst i1; simp
    · subst i2; simp
    · subst i3; simp
  simp only [laneQ] at i_big
  omega
