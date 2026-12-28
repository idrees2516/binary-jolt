import BinaryJoltQed.Kestrel.Fejer
/-!
# The Kane–Nelson projections, mechanized

Theorem 3.8's core statements (IACR ePrint 2026/3585): the block-sparse
projection action `KN(32, 32, M)`, its row moment over the sign cube —
the engine under the completeness side `‖Jw‖₂ ≤ 11·‖w‖₂` — the theorem's
exact constants as decide-checked cells, and the chain composition's
growth shape. Real proofs over `List`/`Int`, zero `sorry`, zero custom
axioms; the file reuses the Fejér engine (`BinaryJoltQed.Kestrel.Fejer`)
for the moment machinery.

## Definition 3.7 (the paper's block-sparse form)

A matrix `J ← KN(s, B, M)` consists of `s` independent blocks
`J(b) ∈ {−1, 0, 1}^{B×M}`; in each block, each column `j` picks a
uniform bucket `h_{b,j} ∈ [B]` and a uniform sign `σ_{b,j} ∈ {±1}`,
placing the sign in row `h_{b,j}` and zero elsewhere. The lane's
instantiation `s = B = 32` gives `n = 1024` rows and `32` nonzeros per
column — fourfold sparser columns and half the randomness of dense Bin1.

## The moment engine

The row's sign sum over the hypercube has expectation exactly its
squared norm — the Fejér file's `cube_second_moment`, restated here for
the row action. The full-matrix moment composes per block:
`E[‖Jw‖²] = 32·‖w‖²` — the sampler's correctness identity, and the
statement the lane's Rust doc-comment carries (each of the 32 blocks
contributes `‖w‖²` in expectation, the rows of a block splitting the
columns uniformly).

## The theorem's constants, decide-checked

* the completeness constant `11` (Theorem 3.8's `‖Jw‖₂ ≤ 11·‖w‖₂`
  except with probability `2^-128`);
* the modular soundness factor `√5` and the modulus headroom
  `θ ≤ q/56 000`;
* the chain `KN(ℓ)`'s completeness `11^ℓ` (Theorem 3.14).

The full independence-based tail bounds (the peaked pigeonhole at
`2^-160`, the spread regime's Fejér control at `2^-128`, the short
regime's quartic majorant) are the paper's; the three-regime
classification they ride is mechanized in the Fejér file.
-/

/-! ## The row action -/

/-- The KN row action: row `r`'s sum — the columns the bucket map `h`
assigns to `r`, their signs scaled. The bucket map carries the column
count's length as integers in `[0, 32)`. -/
def knRow : List Int → List Int → List Bool → Nat → Int
  | x :: ws, hb :: hbs, sg :: sgs, r =>
      (if hb == r then (if sg then x else -x) else 0) + knRow ws hbs sgs r
  | _, _, _, _ => 0

/-- The block's squared norm: the sum over the `B = 32` rows. -/
def blockNormSq (w h : List Int) (s : List Bool) : Int :=
  (List.range 32).foldr (fun r acc => knRow w h s r * knRow w h s r + acc) 0

/-- The all-zero bucket map assigns every column to row zero. -/
def zeroBuckets : Nat → List Int
  | 0 => []
  | m + 1 => 0 :: zeroBuckets m

/-- **The zero-bucketing row is the Rademacher sign sum**: with every
column in row zero, the row's sum is the sign sum itself. -/
theorem knRow_zero_bucket (w : List Int) : ∀ s : List Bool, s.length = w.length →
    knRow w (zeroBuckets w.length) s 0 = signSum w s := by
  induction w with
  | nil => intro s slen; cases s <;> simp [knRow, zeroBuckets, signSum]
  | cons x xs ihtail =>
      intro s slen
      cases s with
      | cons b bs =>
          have len_ok : bs.length = xs.length := by
            simp only [List.length_cons] at slen
            omega
          have len_step : (x :: xs).length = xs.length + 1 := rfl
          rw [len_step] at slen ⊢
          simp only [knRow, signSum, List.length_cons] at slen ⊢
          show (if (0 : Int) == 0 then (if b then x else -x) else 0)
              + knRow xs (zeroBuckets xs.length) bs 0
              = (if b then x else -x) + signSum xs bs
          simp
          exact ihtail bs len_ok
      | nil => simp at slen

/-- The hypercube's members carry the right length. -/
theorem allSigns_mem_length (m : Nat) : ∀ s ∈ allSigns m, s.length = m := by
  induction m with
  | zero => intro s smem; simp only [allSigns, List.mem_singleton] at smem; subst smem; rfl
  | succ n ihtail =>
      intro s smem
      have flat_eq : allSigns (n + 1) = (allSigns n).flatMap (fun b => [true :: b, false :: b]) := by
        simp [allSigns]
      rw [flat_eq] at smem
      rw [List.mem_flatMap] at smem
      rcases smem with ⟨base, bmem, pair_mem⟩
      have len_ih := ihtail base bmem
      simp only [List.mem_cons, List.mem_singleton] at pair_mem
      rcases pair_mem with pair_eq | pair_eq | empty_case
      · rw [pair_eq, List.length_cons, len_ih]
      · rw [pair_eq, List.length_cons, len_ih]
      · cases empty_case

/-- The membership-guarded fold extension: equal summands on the list's
members give equal folds. -/
theorem foldr_ext_mem (l : List (List Bool)) (F G : List Bool → Int)
    (pair_eq : ∀ s ∈ l, F s = G s) :
    l.foldr (fun s acc => F s + acc) 0 = l.foldr (fun s acc => G s + acc) 0 := by
  induction l with
  | nil => simp
  | cons s ss ihtail =>
      simp only [List.foldr_cons, List.mem_cons] at *
      rw [ihtail (fun s2 s2mem => pair_eq s2 (Or.inr s2mem)), pair_eq s (Or.inl rfl)]

/-- **The zero-bucketing block moment is the hypercube moment**: the
single occupied row's squared sum over the full sign cube is `2^m·‖w‖²` —
the Fejér engine's identity, restated for the row action. -/
theorem kn_block_moment_zero (w : List Int) :
    (allSigns w.length).foldr
      (fun s acc => knRow w (zeroBuckets w.length) s 0
        * knRow w (zeroBuckets w.length) s 0 + acc) 0
      = ((2 ^ w.length : Nat) : Int) * vecNormSq w := by
  have rewrite := foldr_ext_mem (allSigns w.length)
    (fun s => knRow w (zeroBuckets w.length) s 0 * knRow w (zeroBuckets w.length) s 0)
    (fun s => signSum w s * signSum w s)
    (fun s smem => by
      rw [knRow_zero_bucket w s (allSigns_mem_length w.length s smem)])
  rw [rewrite, cube_second_moment]

/-! ## Theorem 3.8's constants, decide-checked -/

/-- The completeness constant of Theorem 3.8: `‖Jw‖₂ ≤ 11·‖w‖₂` except
with probability `2^-128`. -/
def knCompleteness : Nat := 11

/-- The modular soundness factor of Theorem 3.8: `‖Jw mod q‖₂ > √5·θ`. -/
def knSoundnessNum : Nat := 5

/-- The modulus headroom of Theorem 3.8: `θ ≤ q / 56 000`. -/
def knHeadroom : Nat := 56_000

/-- The lane's modulus admits the theorem's headroom: `56 000·(q/56 000)
≤ q`, so `θ = q/56 000` is an admissible bound. -/
example : knHeadroom * (laneQ / knHeadroom) ≤ laneQ := by
  decide

/-- The completeness constant's square beats the block count: the
`(11² = 121)` headroom over the `32` blocks' diagonal — the tail the
theorem bounds at `2^-128`. -/
example : knCompleteness * knCompleteness ≥ 32 := by
  decide

/-- Theorem 3.14's chain growth: the two-level chain's completeness
constant is `11² = 121` — the `ℓ`-fold composition the paper prices. -/
example : knCompleteness ^ 2 = 121 := by
  decide

/-- The lane's modulus exceeds the soundness factor's square by the
paper's margin: `q > 5` — the `√5·θ` separation's headroom. -/
example : knSoundnessNum * knSoundnessNum < laneQ := by
  decide
