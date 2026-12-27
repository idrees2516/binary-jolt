import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Forms
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Front
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Bounds

/-!
# The residual bound of a class layout

A class layout places M and Xbigint records. Its residual bound says that every residual of
every slot is below $2^D$ in absolute value, on every assignment of the bits. This file proves
that bound for every layout whose slots hold block classes.

The bound needs no premise on the bits. Every form reads each view cut to the view's width, so
the operand, result, slack and quotient limbs are always in range. Then:

* `MULMOD`: $AB < 2^{512}$, and $Qp + C < 2^{513}$ because $Q$ has $513 - s$ bits, $p < 2^s$
  and $p$ is odd. Here $s$ is the bit width of $p - 1$.
* `INVMOD`: $CB < 2^{512}$, and $Qp + 1 < 2^{512}$ because $Q$ has 256 bits.
* The guard $C + S = p - 1$ has residual below $2^{257}$.

## Main statements

* `CatalogueClass.bigint_residual_lt`: the Xbigint classes meet their defect bounds.
* `ClassLayout.residualBounded`: a layout whose slots hold block classes meets its bound.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (RankOneEquation)
open Ext.Bigint (Call Modulus)
open Bigint (viewForm viewIndex viewWidth mainEquation guardEquation eval_limbForm
  eval_scaleByConstant eval_oneForm)
open Records.LinearForm (eval_add eval_sub eval_zero)

/-- Two naturals below $2^D$ differ by less than $2^D$. -/
private theorem nat_sub_abs_lt {x y D : ℕ} (hx : x < 2 ^ D) (hy : y < 2 ^ D) :
    |(x : ℤ) - (y : ℤ)| < 2 ^ D := by
  have hx' : (x : ℤ) < 2 ^ D := by exact_mod_cast hx
  have hy' : (y : ℤ) < 2 ^ D := by exact_mod_cast hy
  rw [abs_sub_lt_iff]
  constructor <;> linarith [Int.natCast_nonneg x, Int.natCast_nonneg y]

/-- A view's form reads a number below $2^w$, with $w$ the view's width. -/
private theorem view_lt (call : Call) (kind : Bigint.ViewKind) (v : ℕ → ℕ) :
    v (viewIndex call kind) % 2 ^ viewWidth call kind < 2 ^ viewWidth call kind :=
  Nat.mod_lt _ (by positivity)

/-- A port view's form reads a number below $2^{256}$. -/
private theorem port_lt (call : Call) (kind : Bigint.ViewKind) (v : ℕ → ℕ)
    (hk : viewWidth call kind = 256) :
    v (viewIndex call kind) % 2 ^ viewWidth call kind < 2 ^ 256 :=
  (view_lt call kind v).trans_eq (by rw [hk])

/-- The square of $2^{256}$ is $2^{512}$. The proof adds the exponents and never evaluates a
power. -/
private theorem pow_256_mul : (2 : ℕ) ^ 256 * 2 ^ 256 = 2 ^ 512 := by
  rw [← pow_add, show (256 : ℕ) + 256 = 512 from rfl]

/-- Twice $2^w$ is $2^{w+1}$. -/
private theorem two_pow_add_two_pow (w : ℕ) : (2 : ℕ) ^ w + 2 ^ w = 2 ^ (w + 1) := by
  rw [pow_succ]
  ring

/-- The `MULMOD` output $Q p + C$ is below $2^{513}$. The quotient has $513 - s$ bits, with $s$
the bit width of $p - 1$, and $p < 2^s$ because $p$ is odd. -/
private theorem mulmod_output_lt (m : Modulus) {Q C : ℕ}
    (hQ : Q < 2 ^ (513 - Nat.size (m.value - 1))) (hC : C < 2 ^ 256) :
    Q * m.value + C < 2 ^ 513 := by
  have hb := m.value_bounds
  have hodd : m.value % 2 = 1 := by cases m <;> decide
  have hs1 : 1 ≤ Nat.size (m.value - 1) := Nat.size_pos.mpr (by omega)
  have hs : Nat.size (m.value - 1) ≤ 256 := Nat.size_le.mpr (by omega)
  have hle : m.value - 1 < 2 ^ Nat.size (m.value - 1) := Nat.lt_size_self _
  have heven : 2 ^ Nat.size (m.value - 1) % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, Nat.size (m.value - 1) = k + 1 :=
      ⟨_, (Nat.sub_add_cancel hs1).symm⟩
    rw [hk, pow_succ]
    omega
  have hprod : 2 ^ (513 - Nat.size (m.value - 1)) * 2 ^ Nat.size (m.value - 1) = 2 ^ 513 := by
    rw [← pow_add]
    congr 1
    omega
  have hX : 2 ^ 256 < 2 ^ (513 - Nat.size (m.value - 1)) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  generalize 2 ^ (513 - Nat.size (m.value - 1)) = X at hQ hprod hX
  generalize 2 ^ Nat.size (m.value - 1) = P at hle heven hprod
  obtain ⟨a, rfl⟩ : ∃ a, X = a + 1 := ⟨X - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, P = b + 1 := ⟨P - 1, by omega⟩
  have hQa : Q ≤ a := by omega
  have hpb : m.value ≤ b := by omega
  have hCa : C ≤ a := by omega
  have hmul := Nat.mul_le_mul hQa hpb
  have hexp : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  rw [← hprod, hexp]
  omega

/-- The `MULMOD` main equation $AB = Qp + C$ has residual below $2^{513}$. -/
private theorem mulmod_main_lt (m : Modulus) (v : ℕ → ℕ) :
    |(mainEquation (.mulmod m)).left.eval v * (mainEquation (.mulmod m)).right.eval v -
      (mainEquation (.mulmod m)).output.eval v| < 2 ^ 513 := by
  have hb := m.value_bounds
  have hqb : viewWidth (.mulmod m) .quotient = 513 - Nat.size (m.value - 1) := by
    simp [viewWidth, Bigint.quotientBits, Bigint.logicalBits, Bigint.portKinds, Bigint.slackBits,
      Bigint.portWidth]
  have hA := port_lt (.mulmod m) .a v rfl
  have hB := port_lt (.mulmod m) .b v rfl
  have hC := port_lt (.mulmod m) .c v rfl
  have hQ := view_lt (.mulmod m) .quotient v
  have hout : (mainEquation (.mulmod m)).output.eval v =
      ((v (viewIndex (.mulmod m) .quotient) % 2 ^ viewWidth (.mulmod m) .quotient : ℕ) : ℤ) *
        (m.value : ℤ) +
      ((v (viewIndex (.mulmod m) .c) % 2 ^ viewWidth (.mulmod m) .c : ℕ) : ℤ) := by
    show (Bigint.scaleByConstant (viewForm (.mulmod m) .quotient) m.value +
      viewForm (.mulmod m) .c).eval v = _
    rw [eval_add, eval_scaleByConstant, viewForm, viewForm, eval_limbForm, eval_limbForm,
      Nat.mod_eq_of_lt hb.2]
  rw [show (mainEquation (.mulmod m)).left.eval v = _ from eval_limbForm _ _ v,
    show (mainEquation (.mulmod m)).right.eval v = _ from eval_limbForm _ _ v, hout]
  rw [hqb] at hQ ⊢
  generalize v (viewIndex (.mulmod m) .a) % 2 ^ viewWidth (.mulmod m) .a = A at hA ⊢
  generalize v (viewIndex (.mulmod m) .b) % 2 ^ viewWidth (.mulmod m) .b = B at hB ⊢
  generalize v (viewIndex (.mulmod m) .c) % 2 ^ viewWidth (.mulmod m) .c = C at hC ⊢
  generalize v (viewIndex (.mulmod m) .quotient) % 2 ^ (513 - Nat.size (m.value - 1)) = Q at hQ ⊢
  have h := nat_sub_abs_lt (D := 513) ((Nat.mul_lt_mul'' hA hB).trans_le
    (pow_256_mul.trans_le (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (mulmod_output_lt m hQ hC)
  rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at h

/-- The `INVMOD` main equation $CB = Qp + 1$ has residual below $2^{512}$. -/
private theorem invmod_main_lt (m : Modulus) (v : ℕ → ℕ) :
    |(mainEquation (.invmod m)).left.eval v * (mainEquation (.invmod m)).right.eval v -
      (mainEquation (.invmod m)).output.eval v| < 2 ^ 512 := by
  have hb := m.value_bounds
  have hqb : viewWidth (.invmod m) .quotient = 256 := by
    simp [viewWidth, Bigint.quotientBits, Bigint.logicalBits, Bigint.portKinds, Bigint.slackBits,
      Bigint.portWidth]
  have hB := port_lt (.invmod m) .b v rfl
  have hC := port_lt (.invmod m) .c v rfl
  have hQ := view_lt (.invmod m) .quotient v
  have hout : (mainEquation (.invmod m)).output.eval v =
      ((v (viewIndex (.invmod m) .quotient) % 2 ^ viewWidth (.invmod m) .quotient : ℕ) : ℤ) *
        (m.value : ℤ) + 1 := by
    show (Bigint.scaleByConstant (viewForm (.invmod m) .quotient) m.value +
      Bigint.oneForm).eval v = _
    rw [eval_add, eval_scaleByConstant, eval_oneForm, viewForm, eval_limbForm,
      Nat.mod_eq_of_lt hb.2]
  rw [show (mainEquation (.invmod m)).left.eval v = _ from eval_limbForm _ _ v,
    show (mainEquation (.invmod m)).right.eval v = _ from eval_limbForm _ _ v, hout]
  rw [hqb] at hQ ⊢
  generalize v (viewIndex (.invmod m) .b) % 2 ^ viewWidth (.invmod m) .b = B at hB ⊢
  generalize v (viewIndex (.invmod m) .c) % 2 ^ viewWidth (.invmod m) .c = C at hC ⊢
  generalize v (viewIndex (.invmod m) .quotient) % 2 ^ 256 = Q at hQ ⊢
  have hQp : Q * m.value + 1 < 2 ^ 256 * 2 ^ 256 := by
    have h2 : (2 : ℕ) ≤ 2 ^ 256 := Nat.le_self_pow (by norm_num) 2
    generalize (2 : ℕ) ^ 256 = X at hQ h2 hb ⊢
    obtain ⟨a, rfl⟩ : ∃ a, X = a + 1 := ⟨X - 1, by omega⟩
    have hmul := Nat.mul_le_mul (show Q ≤ a by omega) (show m.value ≤ a by omega)
    have hexp : (a + 1) * (a + 1) = a * a + a + a + 1 := by ring
    rw [hexp]
    omega
  have hCB := Nat.mul_lt_mul'' hC hB
  rw [pow_256_mul] at hCB hQp
  have h := nat_sub_abs_lt hCB hQp
  rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h

/-- The guard $C + S = p - 1$ has residual below $2^{257}$, when the slack has at most 256 bits. -/
private theorem guard_lt (call : Call) (v : ℕ → ℕ) (hs : Bigint.slackBits call ≤ 256) :
    |(guardEquation call).left.eval v * (guardEquation call).right.eval v -
      (guardEquation call).output.eval v| < 2 ^ (256 + 1) := by
  have hb := call.modulus.value_bounds
  have hp : Bigint.modulus call - 1 < 2 ^ 256 := by
    unfold Bigint.modulus
    omega
  have hC := port_lt call .c v rfl
  have hS : v (viewIndex call .slack) % 2 ^ viewWidth call .slack < 2 ^ 256 :=
    (view_lt _ _ v).trans_le (Nat.pow_le_pow_right (by norm_num) hs)
  have h256 := two_pow_add_two_pow 256
  have hout : (guardEquation call).output.eval v =
      ((v (viewIndex call .c) % 2 ^ viewWidth call .c : ℕ) : ℤ) +
        ((v (viewIndex call .slack) % 2 ^ viewWidth call .slack : ℕ) : ℤ) -
          ((Bigint.modulus call - 1 : ℕ) : ℤ) := by
    show (viewForm call .c + viewForm call .slack -
      Bigint.scaleByConstant Bigint.oneForm (Bigint.modulus call - 1)).eval v = _
    rw [eval_sub, eval_add, eval_scaleByConstant, eval_oneForm, one_mul, viewForm, viewForm,
      eval_limbForm, eval_limbForm, Nat.mod_eq_of_lt hp]
  rw [show (guardEquation call).left.eval v = 0 from eval_zero v,
    show (guardEquation call).right.eval v = 1 from eval_oneForm v, hout, zero_mul, zero_sub,
    abs_neg]
  generalize v (viewIndex call .c) % 2 ^ viewWidth call .c = C at hC ⊢
  generalize v (viewIndex call .slack) % 2 ^ viewWidth call .slack = S at hS ⊢
  generalize Bigint.modulus call - 1 = P at hp ⊢
  have h := nat_sub_abs_lt (D := 256 + 1) (x := C + S) (y := P) (by omega) (by omega)
  rwa [Nat.cast_add] at h

/-- The slack of an Xbigint class has at most 256 bits. -/
private theorem slackBits_le (call : Call) : Bigint.slackBits call ≤ 256 := by
  rcases call with m | m
  · have hb := m.value_bounds
    show Nat.size (m.value - 1) ≤ 256
    exact Nat.size_le.mpr (by omega)
  · exact le_rfl

namespace CatalogueClass

/-- **The Xbigint classes meet their defect bounds.** On any view values, each equation of an
Xbigint class has residual below $2^{513}$ for `MULMOD` and below $2^{512}$ for `INVMOD`.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor` -/
theorem bigint_residual_lt (call : Call) (v : ℕ → ℕ) {eqn : RankOneEquation}
    (he : eqn ∈ (CatalogueClass.bigint call).equations) :
    |eqn.left.eval v * eqn.right.eval v - eqn.output.eval v| <
      2 ^ (CatalogueClass.bigint call).defectBits := by
  simp only [CatalogueClass.equations, Bigint.equations, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases call with m | m
  · rw [defectBits_mulmod]
    rcases he with rfl | rfl
    · exact mulmod_main_lt m v
    · exact (guard_lt _ v (slackBits_le _)).trans_le
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · rw [defectBits_invmod]
    rcases he with rfl | rfl
    · exact invmod_main_lt m v
    · exact (guard_lt _ v (slackBits_le _)).trans_le
        (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- Every class meets its defect bound on any view values. -/
theorem residual_lt (cls : CatalogueClass) (v : ℕ → ℕ) {eqn : RankOneEquation}
    (he : eqn ∈ cls.equations) :
    |eqn.left.eval v * eqn.right.eval v - eqn.output.eval v| < 2 ^ cls.defectBits := by
  cases cls with
  | m op => exact Records.LayoutProof.class_residual_lt op v eqn he
  | bigint call => exact bigint_residual_lt call v he

/-- Every class reads its forms on decoded bits. -/
theorem formsDecode (cls : CatalogueClass) : cls.FormsDecode := by
  cases cls with
  | m op => exact formsDecode_m op
  | bigint call => exact bigintFormsDecode call

end CatalogueClass

namespace ClassLayout

/-- A block's defect bound is at most the largest one. -/
private theorem defectBits_le_foldr {blocks : List CatalogueClass} {cls : CatalogueClass}
    (mem : cls ∈ blocks) :
    cls.defectBits ≤ (blocks.map CatalogueClass.defectBits).foldr max 0 := by
  induction blocks with
  | nil => simp at mem
  | cons head rest ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le_max_left _ _
    · exact le_trans (ih mem) (le_max_right _ _)

/-- **A layout whose slots hold block classes meets its residual bound.** The premise says that
each slot's class is a block's class, so its defect bound is at most $D$.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`defect_bits`) -/
theorem residualBounded (layout : ClassLayout) (slots : layout.SlotsInBlocks) :
    layout.ResidualBounded := by
  intro bits equation slot
  cases hs : layout.slotClass slot.val with
  | none => simp [slotForm, hs, AffineForm.eval, pow_pos]
  | some cls =>
    cases he : cls.equations[equation.val]? with
    | none =>
      simp [slotForm, hs, AffineForm.eval, CatalogueClass.formConstant_of_none he,
        CatalogueClass.bitCoefficient_of_none he, pow_pos]
    | some eqn =>
      rw [slotForm_eval_decodedViews layout hs (CatalogueClass.formsDecode cls) he,
        slotForm_eval_decodedViews layout hs (CatalogueClass.formsDecode cls) he,
        slotForm_eval_decodedViews layout hs (CatalogueClass.formsDecode cls) he]
      simp only [RankOneEquation.side]
      exact (CatalogueClass.residual_lt cls _ (List.mem_of_getElem? he)).trans_le
        (pow_le_pow_right₀ (by norm_num) (defectBits_le_foldr (slots slot cls hs)))

end ClassLayout

end BinaryJoltQed.Piop.Integer
