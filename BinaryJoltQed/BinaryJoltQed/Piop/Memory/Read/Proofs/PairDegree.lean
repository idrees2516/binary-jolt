import BinaryJoltQed.Piop.Memory.Read.Defs.Pair
import BinaryJoltQed.Piop.Memory.Read.Proofs.Rounds

/-!
# The round degrees and rounds of the memory read batch with pair reads

With pair reads the registers member has four factors, so most rounds have degree four. The
first $a - 5$ rounds bind the low address coordinates, and there the batch keeps degree three.
The reason is that the fourth factor of every term ignores those coordinates. The multilinear
extension of a table that ignores a coordinate has degree zero in it.

A false claim survives a round of degree $d$ with probability at most $d/q$. The rounds also
carry any side condition with at most three exceptional challenges per round, such as the mirror
claims.

## Main definitions

* `IgnoresCoordinate`: a table on the Boolean cube does not depend on one coordinate.

## Main statements

* `mle_eq_rename_of_ignores`, `degreeOf_mle_of_ignores`, `eval_mle_update_of_ignores`: the
  multilinear extension of such a table does not use that variable.
* `restrictedTable_degreeOf_zero`: the same for a table with its first coordinates fixed.
* `pairBatch_degreeOf_le`: the batch of the pair members has, in the variable each round binds,
  at most the degree that `pairDegreeSchedule` gives that round.
* `scheduledSumcheck_eq_codecLoop`: the scheduled Sum-check is the loop with a codec per round.
* `pairDegreeLeft_bounds`: every round the loop runs has degree three or four.
* `pairRounds_certificate`: the rounds carry the batched claim and a side condition, at the
  errors of `Hosted.scheduledRbrError`.
* `pairRounds_mapped_certificate`: the same with the three member copies of the oracle data
  made from one copy, as the batch runs them.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open CPoly Interactive Sumcheck
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

attribute [local instance] fieldComparison lawfulFieldComparison

/-- **A table ignores a coordinate** when changing that coordinate of a point never changes the
value. For example, a table read through the cycle index ignores every address coordinate. -/
def IgnoresCoordinate {n : ℕ} (table : (Fin n → Fin 2) → F128) (i : Fin n) : Prop :=
  ∀ point bit, table (Function.update point i bit) = table point

/-- The variable `i` does not occur in a polynomial renamed by `i.succAbove`. -/
private theorem degreeOf_rename_succAbove {n : ℕ} (i : Fin (n + 1))
    (q : MvPolynomial (Fin n) F128) : (MvPolynomial.rename i.succAbove q).degreeOf i = 0 := by
  classical
  rw [MvPolynomial.degreeOf_def,
    MvPolynomial.degrees_rename_of_injective Fin.succAbove_right_injective,
    Multiset.count_eq_zero, Multiset.mem_map]
  rintro ⟨j, -, hj⟩
  exact Fin.succAbove_ne i j hj

/-- **The multilinear extension of a table that ignores coordinate `i`** is the multilinear
extension of the table on the other coordinates, with its variables renamed past `i`.
Read `i.insertNth 0 point` as the point with a zero put in at position `i`. -/
theorem mle_eq_rename_of_ignores {n : ℕ} (table : (Fin (n + 1) → Fin 2) → F128)
    (i : Fin (n + 1)) (ignores : IgnoresCoordinate table i) :
    MvPolynomial.MLE table = MvPolynomial.rename i.succAbove
      (MvPolynomial.MLE fun point => table (i.insertNth 0 point)) := by
  symm
  refine MvPolynomial.eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq _ _ (fun j => ?_)
    (fun x => ?_)
  · by_cases hj : j = i
    · subst hj
      rw [degreeOf_rename_succAbove]
      exact zero_le_one
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      rw [MvPolynomial.degreeOf_rename_of_injective Fin.succAbove_right_injective]
      exact MvPolynomial.MLE_degreeOf _ j'
  · rw [MvPolynomial.eval_rename]
    refine (MvPolynomial.MLE_eval_zeroOne (i.removeNth x) _).trans ?_
    rw [Fin.insertNth_removeNth]
    exact ignores x 0

/-- **The multilinear extension of a table has degree zero in a coordinate it ignores.** -/
theorem degreeOf_mle_of_ignores {n : ℕ} (table : (Fin n → Fin 2) → F128) (i : Fin n)
    (ignores : IgnoresCoordinate table i) : (MvPolynomial.MLE table).degreeOf i = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [mle_eq_rename_of_ignores table i ignores]
    exact degreeOf_rename_succAbove i _

/-- **The multilinear extension of a table does not read a coordinate the table ignores**, at
any point of the field, not only on the cube. -/
theorem eval_mle_update_of_ignores {n : ℕ} (table : (Fin n → Fin 2) → F128) (i : Fin n)
    (ignores : IgnoresCoordinate table i) (x : Fin n → F128) (value : F128) :
    MvPolynomial.eval (Function.update x i value) (MvPolynomial.MLE table) =
      MvPolynomial.eval x (MvPolynomial.MLE table) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [mle_eq_rename_of_ignores table i ignores, MvPolynomial.eval_rename,
      MvPolynomial.eval_rename]
    have same : Function.update x i value ∘ i.succAbove = x ∘ i.succAbove := by
      funext j
      exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
    rw [same]

/-- The multilinear extension of a table, in the low-first integer indexing of
`restrictedTable`, is the multilinear extension of the table on the cube. -/
private theorem eval_ofFn_table {count : ℕ} (table : (Fin count → Fin 2) → F128)
    (x : Fin count → F128) :
    CompPoly.CMlPolynomialEval.eval
        (Vector.ofFn fun index => table (finFunctionFinEquiv.symm index)) (Vector.ofFn x) =
      MvPolynomial.eval x (MvPolynomial.MLE table) := by
  rw [CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE', MvPolynomial.MLE']
  simp only [Function.comp_def, Equiv.symm_apply_apply]

/-- **A restricted table has degree zero in its first free variable** when the table ignores
the coordinate that variable stands for. With `fixed` holding $m$ challenges, the first free
variable is coordinate $m$ of the cube. -/
theorem restrictedTable_degreeOf_zero {count remaining : ℕ}
    (fixed : FixedChallenges count (remaining + 1)) (table : (Fin count → Fin 2) → F128)
    (ignores : IgnoresCoordinate table ⟨fixed.val.length, by have := fixed.property; omega⟩) :
    (restrictedTable fixed table).degreeOf 0 = 0 := by
  have hlt : fixed.val.length < count := by have := fixed.property; omega
  rw [restrictedTable, Spartan.restrictTable_eq_MLE,
    congrFun (degreeOf_equiv (S := F128) (p := _)) 0, CMvPolynomial.fromCMvPolynomial_MLE]
  refine degreeOf_mle_of_ignores _ 0 fun point bit => ?_
  have cast : ∀ (a : Fin 2) (y : Fin remaining → Fin 2),
      (fun j => (((Fin.cons a y : Fin (remaining + 1) → Fin 2) j : ℕ) : F128)) =
        Fin.cons ((a : ℕ) : F128) fun j => ((y j : ℕ) : F128) := by
    intro a y
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [← Fin.cons_self_tail point, Fin.update_cons_zero, cast, cast, eval_ofFn_table,
    eval_ofFn_table, Spartan.columnPoint_cons_of_lt _ ((bit : ℕ) : F128) _ hlt,
    Spartan.columnPoint_cons_of_lt _ ((point 0 : ℕ) : F128) _ hlt,
    eval_mle_update_of_ignores _ _ ignores, eval_mle_update_of_ignores _ _ ignores]

/-- A product of four restricted tables has degree at most three in the first free variable
when the fourth table ignores the coordinate that variable stands for. -/
private theorem fourProductPolynomial_degreeOf_le_three {count remaining : ℕ}
    (fixed : FixedChallenges count (remaining + 1)) (factors : Fin 4 → (Fin count → Fin 2) → F128)
    (ignores : IgnoresCoordinate (factors 3)
      ⟨fixed.val.length, by have := fixed.property; omega⟩) :
    (fourProductPolynomial fixed factors).degreeOf 0 ≤ 3 :=
  (degreeOf_mul_le 0 _ _).trans <| by
    rw [restrictedTable_degreeOf_zero fixed _ ignores, add_zero]
    exact (degreeOf_mul_le 0 _ _).trans <| Nat.add_le_add
      ((degreeOf_mul_le 0 _ _).trans <| Nat.add_le_add
        (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property 0)
        (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property 0))
      (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property 0)

/-- **A sum of products of four tables has degree at most three in the first free variable**
when the fourth table of every product ignores the coordinate that variable stands for. -/
theorem fourProductSumPolynomial_degreeOf_le_three {count remaining : ℕ}
    (fixed : FixedChallenges count (remaining + 1)) :
    (terms : ℕ) → (factors : Fin (terms + 1) → Fin 4 → (Fin count → Fin 2) → F128) →
      (∀ term, IgnoresCoordinate (factors term 3)
        ⟨fixed.val.length, by have := fixed.property; omega⟩) →
      (fourProductSumPolynomial fixed terms factors).degreeOf 0 ≤ 3
  | 0, factors, ignores => fourProductPolynomial_degreeOf_le_three fixed (factors 0) (ignores 0)
  | terms + 1, factors, ignores => (degreeOf_add_le 0 _ _).trans <| max_le
    (fourProductPolynomial_degreeOf_le_three fixed (factors 0) (ignores 0))
    (fourProductSumPolynomial_degreeOf_le_three fixed terms (fun term => factors term.succ)
      fun term => ignores term.succ)

/-- **A weighted sum of summands keeps a degree bound** that every member meets in a variable. -/
theorem sum_poly_degreeOf_le {bound : ℕ} {ℓ : Type} [Fintype ℓ] (a : ℓ → F128)
    (S : ℓ → Summand F128 bound) {k : ℕ} (x : (Summand.sum a S).Stmt k)
    (o : ((Summand.sum a S).Oracle k).Data) (j : Fin k) (d : ℕ)
    (members : ∀ i, ((S i).poly (x i) (o i)).val.degreeOf j ≤ d) :
    ((Summand.sum a S).poly x o).val.degreeOf j ≤ d := by
  refine Finset.sum_induction _ (fun p : CMvPolynomial k F128 => p.degreeOf j ≤ d)
    (fun _ _ hp hq => (degreeOf_add_le j _ _).trans (max_le hp hq)) (by simp) fun i _ => ?_
  refine (degreeOf_mul_le j _ _).trans ?_
  rw [degreeOf_C, zero_add]
  exact members i

/-- The cycle index of a point does not read its address coordinates. -/
private theorem cycleIndex_update {config : ReadConfig} (point : BooleanPoint config)
    (c : Fin (config.logKRam + config.logT)) (address : c.val < config.logKRam) (bit : Fin 2) :
    cycleIndex (Function.update point c bit) = cycleIndex point := by
  unfold cycleIndex
  congr 1
  funext index
  refine Function.update_of_ne (fun same => ?_) _ _
  have := congrArg Fin.val same
  simp only [Fin.val_natAdd] at this
  omega

/-- **Each pair member meets the degree of every round of `pairDegreeSchedule`** in the
variable the round binds. Read `k` as the number of variables left after the round. In the
first $a - 5$ rounds the fourth factor of every term ignores the bound coordinate: it is the
constant one, the zero table, or the tag, which reads only cycle coordinates. -/
theorem pairMembers_degreeOf_le (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) (p : Fin 6 → F128)
    (r₃ : Fin config.logT → F128) (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
    (draws : PortDraws config.logKRam plan) (member : Fin 3) {k : ℕ}
    (fixed : FixedChallenges (config.logKRam + config.logT) (k + 1)) (data : oracle.Data) :
    ((pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws member).poly fixed
        data).val.degreeOf 0 ≤
      Hosted.degreeLeftOf (pairDegreeSchedule config.logKRam config.logT) k := by
  have length := fixed.property
  simp only [Hosted.degreeLeftOf, show k < config.logKRam + config.logT by omega,
    ↓reduceDIte, pairDegreeSchedule]
  split_ifs with low
  · refine fourProductSumPolynomial_degreeOf_le_three fixed _ _ fun term => ?_
    have address : fixed.val.length < config.logKRam := by
      have low' : config.logKRam + config.logT - 1 - k < config.logKRam - 5 := low
      omega
    refine Fin.cases ?_ (fun term => Fin.cases ?_ (fun term => ?_) term) term
    · intro point bit
      rfl
    · intro point bit
      simp only [Fin.cons_zero, Fin.cons_succ]
      split_ifs
      · simp only [pairRegisterFactors, Matrix.cons_val]
        rw [cycleIndex_update point _ address]
      · rfl
    · intro point bit
      simp only [Fin.cons_succ, padFactors, Matrix.cons_val]
  · exact ((pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws member).poly fixed
      data).property 0

/-- **The batch of the pair members meets the degree of every round of `pairDegreeSchedule`**
in the variable the round binds, for every coefficient vector `β` and every member statement. -/
theorem pairBatch_degreeOf_le (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) {plan : PortPlan}
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle) (p : Fin 6 → F128)
    (r₃ : Fin config.logT → F128) (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
    (draws : PortDraws config.logKRam plan) {k : ℕ} (β : Fin 3 → F128)
    (fixed : Fin 3 → FixedChallenges (config.logKRam + config.logT) (k + 1))
    (o : ((Summand.sumOf (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws)).Oracle
      (k + 1)).Data) :
    ((Summand.sumOf (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws)).poly
        (β, fixed) o).val.degreeOf 0 ≤
      Hosted.degreeLeftOf (pairDegreeSchedule config.logKRam config.logT) k :=
  sum_poly_degreeOf_le β (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws) fixed o 0
    _ fun member =>
    pairMembers_degreeOf_le config oracle bitsOf hooks reads p r₃ τ γ draws member
      (fixed member) (o member)

/-- **The scheduled Sum-check is the loop with a codec per round**, with the codec
`Hosted.scheduledCodec bound (degreeLeft k)` in the round with `k` variables left after it. -/
theorem scheduledSumcheck_eq_codecLoop {bound : ℕ} (S : Summand F128 bound)
    (degreeLeft : ℕ → ℕ) (rounds : ℕ) :
    Hosted.scheduledSumcheck S degreeLeft rounds Unit =
      codecLoop S (fun k => Hosted.scheduledCodec bound (degreeLeft k)) rounds :=
  rfl

/-! ### The rounds carry the claims -/

section Rounds

open Interaction
open scoped ENNReal NNReal

/-- **Every round of the pair batch has degree three or four.** Read `k` as the number of
variables left after the round. The premise `k < a + t` says the loop runs that round. -/
theorem pairDegreeLeft_bounds (addressBits cycleBits : ℕ) {k : ℕ}
    (running : k < addressBits + cycleBits) :
    3 ≤ Hosted.degreeLeftOf (pairDegreeSchedule addressBits cycleBits) k ∧
      Hosted.degreeLeftOf (pairDegreeSchedule addressBits cycleBits) k ≤ 4 := by
  simp only [Hosted.degreeLeftOf, running, ↓reduceDIte, pairDegreeSchedule]
  split_ifs <;> omega

variable (config : ReadConfig) (oracle : OracleBundle) (bitsOf : oracle.Data → ReadBits config)
  {plan : PortPlan} (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
  (data : oracle.Data) (p : Fin 6 → F128) (r₃ : Fin config.logT → F128)
  (τ : Fin config.logKRam → F128) (γ : PairCoefficients) (draws : PortDraws config.logKRam plan)
  (β : Fin 3 → F128) (s : F128) (P : Prop) (M : List F128 → Prop)

/-- **The rounds of the pair batch carry the claim and a side condition.** The batched claim
starts as the sum `s` with batching coefficients `β`. It ends as a claim about the batch at the
round point. A false claim survives the round with `k` variables left with probability at most
its degree over the field size. The proposition `P` rides along unchanged. The side condition
`M` on the challenge list may become true at no more than three challenges per round, as
`CarriesThroughRounds` says.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` -/
theorem pairRounds_certificate (carry : CarriesThroughRounds M) :
    let S := Summand.sumOf (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws)
    let n := config.logKRam + config.logT
    let degreeLeft := Hosted.degreeLeftOf (pairDegreeSchedule config.logKRam config.logT)
    let start := (s, (β, fun _ : Fin 3 => initialStatement config))
    Certificate (Hosted.scheduledSumcheck S degreeLeft n Unit start)
      (fun _ => data) (fun _ => data)
      ((start, fun _ => data) ∈ S.language ![0, 1] n ∧ P ∧ M [])
      (fun y => ((y.1, (β, fun _ => y.2.2 0)), fun _ => data) ∈ S.language ![0, 1] 0 ∧
        P ∧ M (y.2.2 0).val) (Hosted.scheduledRbrError 4 degreeLeft n) := by
  intro S n degreeLeft start
  let poly := fun (i : Fin 3) (k : ℕ) (fixed : FixedChallenges n k) (d : oracle.Data) =>
    (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws i).poly (k := k) fixed d
  let poly_fix := fun (i : Fin 3) (k : ℕ) (r : F128) (fixed : FixedChallenges n (k + 1))
      (d : oracle.Data) =>
    (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws i).poly_fix r fixed d
  have bounds := fun k (hk : k < n) => pairDegreeLeft_bounds config.logKRam config.logT hk
  exact tableRounds_certificate oracle poly poly_fix
    (fun k => Hosted.scheduledCodec 4 (degreeLeft k)) degreeLeft
    (fun k hk => scheduledCodec_roundCodec 4 _ (le_trans (by norm_num) (bounds k hk).1)
      (bounds k hk).2)
    (fun k hk => (bounds k hk).1) data β
    (fun k fixed => pairBatch_degreeOf_le config oracle bitsOf hooks reads p r₃ τ γ draws β
      (fun _ => fixed) (fun _ => data)) s P M carry

/-- **The rounds of the pair batch, run on three copies of one oracle**, carry the claim and a
side condition as in `pairRounds_certificate`. The batch gives each member its own copy of the
oracle data. -/
theorem pairRounds_mapped_certificate (carry : CarriesThroughRounds M) :
    let S := Summand.sumOf (pairMembers config oracle bitsOf hooks reads p r₃ τ γ draws)
    let n := config.logKRam + config.logT
    let degreeLeft := Hosted.degreeLeftOf (pairDegreeSchedule config.logKRam config.logT)
    let start := (s, (β, fun _ : Fin 3 => initialStatement config))
    Certificate ((Hosted.scheduledSumcheck S degreeLeft n Unit start).mapBundle
        (c' := .base oracle) (OracleMap.tuple fun _ => OracleMap.id oracle))
      data (fun _ => data)
      ((start, fun _ => data) ∈ S.language ![0, 1] n ∧ P ∧ M [])
      (fun y => ((y.1, (β, fun _ => y.2.2 0)), fun _ => data) ∈ S.language ![0, 1] 0 ∧
        P ∧ M (y.2.2 0).val) (Hosted.scheduledRbrError 4 degreeLeft n) :=
  Certificate.mapped _ (pairRounds_certificate config oracle bitsOf hooks reads data p r₃ τ γ
    draws β s P M carry)

end Rounds

end BinaryJoltQed.Piop.Memory.Read
