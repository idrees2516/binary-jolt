import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.BatchSide
import BinaryJoltQed.Piop.Stages.TableEval

/-!
# The five cycle routers of `router.cycles`, for any native configuration

`router.slots` leaves, for each of the five lane routers `ρ`, a claim about its fold at the slot
point `x ∈ F^17`:
`Fold_ρ(x) = ∑_{y ∈ {0,1}^t} eq(r₁, y) · Source_ρ(x_src, y) · ∏_ℓ Select_{ρ,ℓ}(x, y)`.
`router.cycles` runs one batch of five Sum-checks over the `t` cycle variables, all rounds of
degree five. After the rounds the prover sends the native cells at the cycle point `r₃`: the
source words, the selector factors and, with a straddle family, the record counts and `Inc`.
From them the verifier computes each member's term
`eq(r₁, r₃) · Source_ρ(x_src, r₃) · ∏_ℓ Select_{ρ,ℓ}(x, r₃)`, the source as a combination of
the sent cells with weights that it computes from `x`.

The configurations differ only in the source of two routers, the cells that carry them and the
slot of the Memory word index:

* RV64I and RV64IM: the RV64I sources (the advice value of RV64IM is a sent cell outside every
  summand and is read only by the links);
* RV64I_Zicclsm: the Variant router adds `CountWeight(f) · StraddleCount(f)` for each declared
  family `f`, and the Memory router reads its word index at the two slots `x_9 x_10` and adds
  `WordWeight(2) · Inc` when the load family is declared.

This file defines the batch once, over `CycleRouters`: the cell type, each cell's table at `x`,
each router's source table at `x`, the verifier's source from the sent cells
(`sourceValue`), and each router's selector cells. The configuration-level part, the cells and
the verifier's sources, is `CycleRouterConfig`; an instance supplies the tables and proves that
the source table read at `r₃` is the verifier's source at the true cells
(`CycleRouters.source_mle`).

## Main definitions

* `CycleRouters`: the tables and the verifier's source of the five routers.
* `CycleRoutersInput`, `CycleRoutersOutput`: the input and output claims.
* `CycleRouters.batch`: the batch, with `t` rounds of degree five.
* `CycleRouters.bitPointSide`, `CycleRouters.keptSide`: side families of word-bit tables reduced
  to `(x_{0:6}, r₃)`, and of claims passed on unchanged.
* `RouterBaseCell`, `CycleRouterConfig`: the cells of a configuration and its verifier sources.

## Main statements

* `CycleRouters.batch_memberFacts`: the member facts.
* `CycleRouters.batch_rounds`, `CycleRouters.batch_degree`: `t` rounds of degree five.
* `CycleRouters.bitPointSide_zero_iff`, `CycleRouters.keptSide_zero_iff`: the side claims of the
  two side families.
* `mleAt_point`, `mleAt_selectWord`, `mleAt_selectPair`: the readings of an indicator, of a word
  selected by the high bits of its index and of a one-bit choice of two words.

## Implementation notes

At RV64I the batch is `routerCyclesBatch` of `Piop/Stages/Router/Cycles.lean` up to the type of
the sent values: there they are the eighteen fields of `Values`, here the function on the 18
base cells (`RouterBaseCell`), with `sourceValue` the function `routerSource` read through
that correspondence. The output here passes the whole input on, so that side families may read
its folds and its cycle point `r₁`.

## References

* `crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleVariantSymbolic`
  (`output_expression`, lines 117-172) and `RouterCycleMemorySymbolic`
  (`output_expression`, lines 316-345): the Variant counts and the Memory `Inc`.
* `crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::new`
  (lines 45-109): the word weights `eq(x_words, n)` and the constant weights.
* `crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::native_reads`
  (lines 166-172): the native cells, with the counts and `inc` under Zicclsm.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial (C eval eval_C degreeOf_C C_eq_zero MLE MLE_degreeOf MLE_eq_zero_iff)
open Interactive OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice eqAt)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The routers of a configuration -/

/-- **The five cycle routers**, over the oracle data of `O` and a trace of `2^t` cycles: the
native cells that the prover sends at `r₃`, the table of each cell and the source table of each
router at the slot point `x`, the verifier's source from the sent cells, and the selector cells
of each router, at most three, so that each member has degree at most five. -/
structure CycleRouters (O : OracleBundle) (t : ℕ) where
  /-- The native cells that the prover sends after the rounds. -/
  Cell : Type
  /-- The cells are finite. -/
  [cellFintype : Fintype Cell]
  /-- The table on the cycles of each cell at the slot point. -/
  table : O.Data → (Fin 17 → F128) → Cell → Fin (2 ^ t) → F128
  /-- The source table `y ↦ Source_ρ(x_src, y)` of each router at the slot point. -/
  source : O.Data → (Fin 17 → F128) → LaneRouter → Fin (2 ^ t) → F128
  /-- The source that the verifier computes from the sent cells and the slot point. -/
  sourceValue : (Fin 17 → F128) → LaneRouter → (Cell → F128) → F128
  /-- The selector cells of each router, in factor order. -/
  selectors : LaneRouter → List Cell
  /-- Each router has at most three selector factors. -/
  selectors_length : ∀ ρ, (selectors ρ).length ≤ 3
  /-- The source table read at `r` is the verifier's source at the cells read at `r`. -/
  source_mle : ∀ d x r ρ,
    mleAt r (source d x ρ) = sourceValue x ρ fun k => mleAt r (table d x k)

attribute [instance] CycleRouters.cellFintype

/-- **The input claims of the cycle routers**: the cycle point `r₁` of `spartan.outer`, the slot
point `x` of `router.slots` and the claimed fold of each router at `x`.
`crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::from_upstream` (lines 106-120) -/
structure CycleRoutersInput (t : ℕ) where
  /-- The cycle point `r₁`. -/
  r₁ : Fin t → F128
  /-- The slot point `x`. -/
  x : Fin 17 → F128
  /-- The claimed fold of each router. -/
  fold : LaneRouter → F128

/-- **The output claims of the cycle routers**: the input, passed on, the cycle point `r₃` of the
rounds and the sent cells. -/
structure CycleRoutersOutput (t : ℕ) (Cell : Type) where
  /-- The input claims. -/
  input : CycleRoutersInput t
  /-- The cycle point `r₃`. -/
  r₃ : Fin t → F128
  /-- The sent cells, claimed to be the cell tables read at `r₃`. -/
  values : Cell → F128

namespace CycleRouters

variable {O : OracleBundle} {t : ℕ} (R : CycleRouters O t)

/-- The factor tables of the member of router `ρ`: `eq(r₁, ·)`, the source and the selectors. -/
def factors (d : O.Data) (c : CycleRoutersInput t) (ρ : LaneRouter) :
    List (Fin (2 ^ t) → F128) :=
  (fun y => eq c.r₁ (bits y)) :: R.source d c.x ρ :: (R.selectors ρ).map (R.table d c.x)

/-- The true cells at `r₃`: each cell table read at `r₃`. -/
def honest (d : O.Data) (x : Fin 17 → F128) (r : Fin t → F128) : R.Cell → F128 :=
  fun k => mleAt r (R.table d x k)

/-- **The term of router `ρ`** from the sent cells `v`:
`eq(r₁, r₃) · sourceValue · ∏_ℓ v(Select_{ρ,ℓ})`.
`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::term`
(lines 136-152) -/
def term (c : CycleRoutersInput t) (r : Fin t → F128) (v : R.Cell → F128) (ρ : LaneRouter) :
    F128 :=
  eq c.r₁ r * R.sourceValue c.x ρ v * ((R.selectors ρ).map v).prod

/-- **The fold claims are true**: each fold is the cube sum of its member's factors. -/
def FoldsHold (c : CycleRoutersInput t) (d : O.Data) : Prop :=
  ∀ ρ, c.fold ρ = ∑ y, ((R.factors d c ρ).map fun f => f y).prod

/-- **The batch of the cycle routers**: five members on all `t` rounds of degree five, none
deferred; the honest prover sends the true cells, and the output claims say that the sent
cells are the true ones.
`crates/binary-jolt-verifier/src/stages/router/cycles/mod.rs::RouterCyclesBatchSumchecks`
(lines 40-46) -/
def batch : Batch O (CycleRoutersInput t) (CycleRoutersOutput t R.Cell) where
  Member := LaneRouter
  rounds := t
  window _ := .full
  degree _ := 5
  degree_pos _ := by omega
  deferred := none
  Points := Fin t → F128
  SentOut := R.Cell → F128
  points _ r := r
  claim c := c.fold
  term c r v ρ := R.term c r v ρ
  makeOutput c r _ v _ := ⟨c, r, v⟩
  summand c d ρ := onePartProd (R.factors d c ρ)
  honestSent c r d := R.honest d c.x r
  Pre c d := R.FoldsHold c d
  Post y d := y.values = R.honest d y.input.x y.r₃

/-- The batch has the `t` cycle rounds. -/
theorem batch_rounds : R.batch.rounds = t := rfl

/-- Every round of the batch has degree five. -/
theorem batch_degree (j : Fin R.batch.rounds) : R.batch.degree j = 5 := rfl

/-- The term of each router at the true cells is its member's value at `r₃`. -/
theorem term_honest (c : CycleRoutersInput t) (d : O.Data) (r : Fin t → F128) (ρ : LaneRouter) :
    R.term c r (R.honest d c.x r) ρ = eval r (onePartProd (R.factors d c ρ)) := by
  rw [eval_onePartProd]
  simp only [factors, List.map_cons, List.prod_cons, List.map_map, mleAt_eq, R.source_mle, term,
    mul_assoc]
  rfl

/-- **The member facts of the cycle routers**: the fold claims are the cube sums of the members,
each member has degree at most five, and the term of each member at the true cells is its
value at `r₃`; the output claims are exactly that the sent cells are the true ones. -/
theorem batch_memberFacts : R.batch.MemberFacts :=
  Batch.MemberFacts.ofHonest _ rfl
    (fun c d => forall_congr' fun ρ => by
      change _ = _ ↔ _ = Hosted.cubeSum (onePartProd (R.factors d c ρ))
      rw [cubeSum_onePartProd]
      exact Iff.rfl)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun c d ρ k => (degreeOf_onePartProd_le _ k).trans (by
      have := R.selectors_length ρ
      change (R.factors d c ρ).length ≤ 5
      simp only [factors, List.length_cons, List.length_map]
      omega))
    (fun c d r ρ => R.term_honest c d r ρ)

/-! ### Side families -/

variable {ι : Type}

/-- A table on the word bits and the cycles, read at the bit point `p` and then at `r`, is its
two-part reading at `(p, r)`. -/
private theorem mleAt_bitPoint (T : Fin 64 → Fin (2 ^ t) → F128) (p : Fin 6 → F128)
    (r : Fin t → F128) :
    mleAt r (fun j => mleAt p fun bit : Fin 64 => T bit j) = twoPartValue p r T := by
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The multilinear extension in the cycle variables of a word-bit table read at the bit point
`p`, `j ↦ T(p, j)`. -/
def bitPointPoly (T : Fin 64 → Fin (2 ^ t) → F128) (p : Fin 6 → F128) :
    MvPolynomial (Fin t) F128 :=
  MLE (onePart fun j => mleAt p fun bit : Fin 64 => T bit j)

/-- The extension is zero exactly when the table vanishes at the bit point at every cycle. -/
theorem bitPointPoly_eq_zero_iff (T : Fin 64 → Fin (2 ^ t) → F128) (p : Fin 6 → F128) :
    bitPointPoly T p = 0 ↔ ∀ j, mleAt p (fun bit : Fin 64 => T bit j) = 0 := by
  rw [bitPointPoly, MLE_eq_zero_iff]
  exact ⟨fun h j => by
    simpa only [onePart, Equiv.apply_symm_apply] using h (finFunctionFinEquiv.symm j),
    fun h _ => h _⟩

/-- **A side family of word-bit tables at the bit point**: for each index `i`, the multilinear
extension in the cycle variables of `j ↦ T_i(x_{0:6}, j)`, the table `table c d i` on the word
bits and the cycles read at the bit point `x_{0:6}`. Its side claim is that `T_i` vanishes at the
bit point at every cycle, the side output claim of `router.slots` for a word-bit table
(`bitSlotSide`), and its side output claim is that the two-part reading of `T_i` at
`(x_{0:6}, r₃)` vanishes. The polynomials are multilinear, so they add no error. -/
def bitPointSide (table : CycleRoutersInput t → O.Data → ι → Fin 64 → Fin (2 ^ t) → F128) :
    R.batch.Side ι where
  poly c d i := bitPointPoly (table c d i) (slice c.x 0 6)
  degree_le _ _ _ j := (MLE_degreeOf _ j).trans (by show 1 ≤ 5; omega)
  post y d := ∀ i, twoPartValue (slice y.input.x 0 6) y.r₃ (table y.input d i) = 0
  post_iff c d r _ _ _ := by
    show (∀ i, twoPartValue (slice c.x 0 6) r (table c d i) = 0) ↔ _
    exact forall_congr' fun i => Eq.congr_left
      ((mleAt_bitPoint (table c d i) (slice c.x 0 6) r).symm.trans (eval_MLE_onePart _ r).symm)

/-- The side claim of `bitPointSide` is that every table vanishes at the bit point at every
cycle. -/
theorem bitPointSide_zero_iff
    (table : CycleRoutersInput t → O.Data → ι → Fin 64 → Fin (2 ^ t) → F128)
    (c : CycleRoutersInput t) (d : O.Data) :
    (∀ i, (R.bitPointSide table).poly c d i = 0) ↔
      ∀ i j, mleAt (slice c.x 0 6) (fun bit : Fin 64 => table c d i bit j) = 0 :=
  forall_congr' fun i => bitPointPoly_eq_zero_iff (table c d i) (slice c.x 0 6)

/-- **A side family of claims passed on unchanged**: for each index `i`, the constant polynomial
`value c d i`. Its side claim and its side output claim are both `value = 0`, so it carries
through the rounds a claim that a later stage needs at every cycle, not only at `r₃`. Constant
polynomials add no error. -/
def keptSide (value : CycleRoutersInput t → O.Data → ι → F128) : R.batch.Side ι where
  poly c d i := C (value c d i)
  degree_le _ _ _ j := (degreeOf_C _ j).trans_le (Nat.zero_le _)
  post y d := ∀ i, value y.input d i = 0
  post_iff c d r _ _ _ := by
    show (∀ i, value c d i = 0) ↔ _
    simp only [eval_C]

/-- The side claim of `keptSide` is that every value is zero. -/
theorem keptSide_zero_iff (value : CycleRoutersInput t → O.Data → ι → F128)
    (c : CycleRoutersInput t) (d : O.Data) :
    (∀ i, (R.keptSide value).poly c d i = 0) ↔ ∀ i, value c d i = 0 := by
  simp only [keptSide, C_eq_zero]

end CycleRouters

/-! ## Readings of word-selected tables -/

section Reading

variable {n : ℕ}

/-- An indicator on the cube reads as the weight `eq(x, k)` of its index. -/
theorem mleAt_point (x : Fin n → F128) (k : ℕ) (hk : k < 2 ^ n) (c : F128) :
    mleAt x (fun j => if j.val = k then c else 0) = c * eqAt x k := by
  have h (j : Fin (2 ^ n)) : j.val = k ↔ j = ⟨k, hk⟩ := by rw [Fin.ext_iff]
  simp [mleAt, eqAt, Nat.mod_eq_of_lt hk, h, mul_comm]

/-- **A word selected by the high bits of its index** reads as `eq(y, k)` times the word read
at the low part `x`. -/
theorem mleAt_selectWord (x : Fin 6 → F128) (y : Fin n → F128) (k : ℕ) (hk : k < 2 ^ n)
    (word : Fin 64 → F128) :
    mleAt (Fin.append x y) (fun j =>
      (if (Tables.slice j 6 n).val = k then 1 else 0) * word (Tables.slice j 0 6)) =
      eqAt y k * mleAt x word := by
  let f := fun (a : Fin 64) (b : Fin (2 ^ n)) => (if b.val = k then 1 else 0) * word a
  change mleAt (Fin.append x y) (fun j => f (Tables.slice j 0 6) (Tables.slice j 6 n)) = _
  have hHigh (a : Fin 64) : mleAt y (f a) = eqAt y k * word a := by
    have := mleAt_point y k hk (word a)
    simp only [f, ite_mul, one_mul, zero_mul]
    rw [this, mul_comm]
  rw [mleAt_append_slice x y f]
  simp_rw [hHigh]
  exact mleAt_const_mul _ _ _

/-- **A one-bit choice of two words** reads as `eq(y, 0)` times the first word plus `eq(y, 1)`
times the second, each read at `x`. -/
theorem mleAt_selectPair (x : Fin 6 → F128) (y : Fin 1 → F128) (a b : Fin 64 → F128) :
    mleAt (Fin.append x y) (fun j =>
      let u : F128 := Tables.ofBool ((Tables.slice j 6 1).val = 1)
      (1 + u) * a (Tables.slice j 0 6) + u * b (Tables.slice j 0 6)) =
      eqAt y 0 * mleAt x a + eqAt y 1 * mleAt x b := by
  rw [← mleAt_selectWord x y 0 (by decide), ← mleAt_selectWord x y 1 (by decide), ← mleAt_add]
  apply congrArg (mleAt _)
  funext j
  generalize Tables.slice j 6 1 = digit
  fin_cases digit <;> simp [Tables.ofBool, CharTwo.add_self_eq_zero]

end Reading

/-! ## The cells and sources of a configuration -/

/-- **The 18 native cells of RV64I**, the fields of `Values`: the eight source words `D_n`
(Rs1, Rs2, RdPre, Imm, FT, PCImm, PC, NextPC) at `(x_{0:6}, r₃)`, `VariantBits`, the
selector factors `Variant`, `ShiftKind`, `Pos₀`, `Pos₁`, `AccessKind`, `KeyKind`, `Branch`, `SB`,
and the word `RamRead`.
`crates/binary-jolt-verifier/src/claims/router_cycle.rs::RouterCycleVariantOutputClaims`
(lines 58-78) -/
inductive RouterBaseCell where
  /-- Source word `D_n`. -/
  | word (n : Fin 8)
  /-- `VariantBits(x_{0:10}, r₃)`. -/
  | variantBits
  /-- `Variant(x_{10:16}, r₃)`. -/
  | variant
  /-- `ShiftKind(x_{12:15}, r₃)`. -/
  | shiftKind
  /-- `Pos_δ(x_{6+3δ:9+3δ}, r₃)`. -/
  | pos (δ : Fin 2)
  /-- `RamRead(x_{0:6}, r₃)`. -/
  | ramRead
  /-- `AccessKind(x_{11:15}, r₃)`. -/
  | accessKind
  /-- `KeyKind(x_{14:17}, r₃)`. -/
  | keyKind
  /-- `Branch(r₃)`. -/
  | branch
  /-- `SB(r₃)`. -/
  | shouldBranch
  deriving DecidableEq, Fintype

/-- **The native cell configuration of `router.cycles`**: the count cells (one per declared
straddle family, none outside Zicclsm) with the Variant source index of each, whether `Inc` is a
Memory source word, and the number of slots of the Memory word index (one under RV64I and
RV64IM, two under Zicclsm, `routes::word_slots_for`).
`crates/binary-jolt-verifier/src/public/routes.rs::RouterSlots::word_bits` (lines 136-147) -/
structure CycleRouterConfig where
  /-- The count cells. -/
  Count : Type
  /-- The count cells are finite. -/
  [countFintype : Fintype Count]
  /-- The Variant source index of each count, `64 · 13` for loads and `64 · 14` for stores
  (`VARIANT_COUNT_SOURCES`). -/
  countSource : Count → ℕ
  /-- `Inc` is the third Memory source word. -/
  inc : Bool
  /-- The slots of the Memory word index, from `x_9`. -/
  memoryBits : ℕ

attribute [instance] CycleRouterConfig.countFintype

namespace CycleRouterConfig

variable (cfg : CycleRouterConfig)

/-- **The cells of a configuration**: the 18 base cells, the count cells, and `Inc` when it is a
source word. -/
abbrev Cell : Type := RouterBaseCell ⊕ cfg.Count ⊕ {_u : Unit // cfg.inc = true}

/-- A base cell. -/
abbrev base (k : RouterBaseCell) : cfg.Cell := .inl k

/-- **The verifier's source of each router** from the sent cells `v`, with the weights that it
computes from `x`:
* Variant: `∑_{n<8} eq(x_{6:10}, n) D_n + VariantBits + eq(x_{0:10}, 768)
  + ∑_f eq(x_{0:10}, s_f) Cnt_f`;
* Shift: `Rs2`;
* Memory: `eq(x_w, 0) RamRead + eq(x_w, 1) RdPre (+ eq(x_w, 2) Inc)`, with `x_w` the
  `memoryBits` slots from `x_9`;
* Compare: `∑_{n<3} eq(x_{12:14}, n) U_n + eq(x_{0:6}, 0) eq(x_{12:14}, 3)`, with
  `U = (Rs1, Rs2, Imm)`;
* Branch: `eq(x_6, 0) FT + eq(x_6, 1) PCImm`.

`crates/binary-jolt-verifier/src/stages/router/cycles/router_cycle.rs::CycleGeometry::new`
(lines 45-109) and `RouterCycleVariantSymbolic::derive_output_term` (lines 309-330) -/
def sourceValue (x : Fin 17 → F128) : LaneRouter → (cfg.Cell → F128) → F128
  | .variant, v =>
      (∑ n : Fin 8, eqAt (slice x 6 4) n.val * v (cfg.base (.word n))) +
        v (cfg.base .variantBits) + eqAt (slice x 0 10) 768 +
        ∑ f : cfg.Count, eqAt (slice x 0 10) (cfg.countSource f) * v (.inr (.inl f))
  | .shift, v => v (cfg.base (.word 1))
  | .memory, v =>
      eqAt (slice x 9 cfg.memoryBits) 0 * v (cfg.base .ramRead) +
        eqAt (slice x 9 cfg.memoryBits) 1 * v (cfg.base (.word 2)) +
        if h : cfg.inc = true then eqAt (slice x 9 cfg.memoryBits) 2 * v (.inr (.inr ⟨(), h⟩))
        else 0
  | .compare, v =>
      eqAt (slice x 12 2) 0 * v (cfg.base (.word 0)) +
        eqAt (slice x 12 2) 1 * v (cfg.base (.word 1)) +
        eqAt (slice x 12 2) 2 * v (cfg.base (.word 3)) +
        eqAt (slice x 0 6) 0 * eqAt (slice x 12 2) 3
  | .branch, v =>
      eqAt (slice x 6 1) 0 * v (cfg.base (.word 4)) + eqAt (slice x 6 1) 1 * v (cfg.base (.word 5))

/-- **The selector cells of each router**: Variant `[Variant]`, Shift `[Pos₀, Pos₁, ShiftKind]`,
Memory `[Pos₀, AccessKind]`, Compare `[Pos₀, Pos₁, KeyKind]`, Branch `[Branch, SB]`. -/
def selectors : LaneRouter → List cfg.Cell
  | .variant => [cfg.base .variant]
  | .shift => [cfg.base (.pos 0), cfg.base (.pos 1), cfg.base .shiftKind]
  | .memory => [cfg.base (.pos 0), cfg.base .accessKind]
  | .compare => [cfg.base (.pos 0), cfg.base (.pos 1), cfg.base .keyKind]
  | .branch => [cfg.base .branch, cfg.base .shouldBranch]

/-- Each router has at most three selector cells. -/
theorem selectors_length (ρ : LaneRouter) : (cfg.selectors ρ).length ≤ 3 := by
  cases ρ <;> simp [selectors]

/-- **The routers of a configuration**, from the cell tables and the source tables of an
instance and the proof that each source table read at `r` is the verifier's source. -/
def routers {O : OracleBundle} {t : ℕ} (table : O.Data → (Fin 17 → F128) → cfg.Cell →
    Fin (2 ^ t) → F128) (source : O.Data → (Fin 17 → F128) → LaneRouter → Fin (2 ^ t) → F128)
    (source_mle : ∀ d x r ρ,
      mleAt r (source d x ρ) = cfg.sourceValue x ρ fun k => mleAt r (table d x k)) :
    CycleRouters O t where
  Cell := cfg.Cell
  table := table
  source := source
  sourceValue := cfg.sourceValue
  selectors := cfg.selectors
  selectors_length := cfg.selectors_length
  source_mle := source_mle

end CycleRouterConfig

end BinaryJoltQed.Piop.Stages
