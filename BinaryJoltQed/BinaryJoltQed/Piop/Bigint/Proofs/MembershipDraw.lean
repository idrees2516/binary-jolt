import BinaryJoltQed.Piop.Bigint.Defs.MembershipDraw
import BinaryJoltQed.Piop.Binary.Proofs.Component
import BinaryJoltQed.Piop.Memory.Read.Proofs.DrawBounds
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# The probability bounds behind the Xbigint membership draws

This file proves the two bounds that the membership certificates of `Proofs/PhaseDraws.lean`
use. That file states the certificates in Rust's draw shape.

The registration point $\tau$ of a class goes from "the class's membership holds" to "both of
its membership sums close at $\tau$". If the membership fails, the two sums close for at most
$m q^{m-1}$ of the $q^m$ points (`ClassRecords.card_sumsClose_le`). So the error is $m/q$
(`ClassRecords.prob_sumsClose_le`).

The coefficients $\gamma_A$, $\gamma_I$ of all classes go from "every class's sums close" to
"the router's sum closes". The router's sum is affine in the coefficients, with the classes'
defects as slopes (`membershipGathersClose_iff`). So the error is $1/q$
(`prob_membershipGathersClose_le`).

## Main statements

* `ClassRecords.card_sumsClose_le`: the count of bad registration points for one class.
* `ClassRecords.prob_sumsClose_le`: the bound for one class's registration point.
* `membershipGathersClose_iff`: the router's sum as an affine function of the coefficients.
* `prob_membershipGathersClose_le`: the bound for the class coefficients.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Interaction OracleComp Verifier.Transcript
open scoped ENNReal
open Integer (cubeWeight)
open Integer.Bridge (rawField liveMass)
open VirtualOperands (Weight RecordTable pair)
open Router.Slots.Virtual (RoutedGather Product)

/-- **Pairing a pushed weight, record by record**: each live record's weight against the
source row at its cycle.

Why the premise: `hValid` says every live record points inside the trace. -/
theorem pair_push_eq (logT : ℕ) (T : RecordTable) (W S : Weight F128)
    (hValid : ∀ record < T.live, T.pointer record < 2 ^ logT) :
    pair logT (T.push W) S = ∑ record ∈ Finset.range T.live,
      ∑ bit ∈ Finset.range 64, W record bit * S (T.pointer record) bit := by
  simp only [pair, RecordTable.push, Finset.sum_mul]
  conv_lhs => arg 2; ext cycle; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun record hRecord => ?_
  rw [Finset.sum_eq_single (T.pointer record)]
  · simp
  · intro cycle _ hCycle
    simp [Ne.symm hCycle]
  · intro h
    exact absurd (Finset.mem_range.mpr (hValid record (Finset.mem_range.mp hRecord))) h

/-- **Pairing a scaled weight** is the scale times the pairing. -/
theorem pair_push_scale (logT : ℕ) (T : RecordTable) (scale : F128) (W S : Weight F128) :
    pair logT (T.push fun record bit => scale * W record bit) S =
      scale * pair logT (T.push W) S := by
  simp only [pair, RecordTable.push]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

/-- A difference of two list sums is the sum of the differences. -/
private theorem list_sum_sub {α : Type} (L : List α) (f g : α → F128) :
    (L.map f).sum - (L.map g).sum = (L.map fun a => f a - g a).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

namespace ClassRecords

variable {O : OracleBundle} (c : ClassRecords O)

/-- **The `Advice` trace side, record by record**: $\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)
\, A(p_i, 0)$, for the cycle $p_i$ of record $i$. -/
theorem adviceTrace_eq (logT : ℕ) (advice : Weight F128) (tau : Fin c.reduction.logRecords → F128)
    (hValid : ∀ record < c.reduction.live, c.pointer record < 2 ^ logT) :
    c.adviceTrace logT advice tau = ∑ record ∈ Finset.range c.reduction.live,
      cubeWeight tau record * advice (c.pointer record) 0 := by
  rw [adviceTrace, pair_push_eq _ _ _ _ hValid]
  refine Finset.sum_congr rfl fun record hRecord => ?_
  rw [Finset.sum_eq_single 0]
  · simp [table, RecordReduction.adviceGatherWeight, Finset.mem_range.mp hRecord]
  · intro bit _ hBit
    simp [RecordReduction.adviceGatherWeight, hBit]
  · simp

/-- **The `Imm` trace side, record by record**: $\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)
\, w(p_i)$, for the packed `Imm` word $w$ of the row at the cycle $p_i$. -/
theorem immTrace_eq (logT : ℕ) (imm : Weight F128) (tau : Fin c.reduction.logRecords → F128)
    (hValid : ∀ record < c.reduction.live, c.pointer record < 2 ^ logT) :
    c.immTrace logT imm tau = ∑ record ∈ Finset.range c.reduction.live,
      cubeWeight tau record * immWord imm (c.pointer record) := by
  rw [immTrace, pair_push_eq _ _ _ _ hValid]
  refine Finset.sum_congr rfl fun record hRecord => ?_
  rw [immWord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bit hBit => ?_
  simp only [RecordReduction.immGatherWeight, table, Finset.mem_range.mp hRecord,
    Finset.mem_range.mp hBit, and_self, ↓reduceIte]
  ring

/-- A live-prefix sum of record terms is a prefix sum over the whole record cube. -/
private theorem live_sum_eq (tau : Fin c.reduction.logRecords → F128) (f : ℕ → F128) :
    ∑ record ∈ Finset.range c.reduction.live, cubeWeight tau record * f record =
      Records.PublicTiles.prefixSum tau
        (fun record => if record < c.reduction.live then f record else 0)
        (2 ^ c.reduction.logRecords) := by
  have hLive : c.reduction.live ≤ 2 ^ c.reduction.logRecords :=
    c.reduction.live_le.trans (_root_.BinaryJoltQed.Full.le_two_pow_clog2 _)
  rw [Records.PublicTiles.prefixSum, ← Finset.sum_range_add_sum_Ico _ hLive,
    Finset.sum_eq_zero (s := Finset.Ico c.reduction.live (2 ^ c.reduction.logRecords)), add_zero]
  · exact Finset.sum_congr rfl fun record hRecord => by
      rw [ite_eq_left (Finset.mem_range.mp hRecord)]; rfl
  · intro record hRecord
    simp [not_lt.mpr (Finset.mem_Ico.mp hRecord).1]

open Classical in
/-- **A false membership survives the registration point rarely.** If some live record breaks
the membership relation, both membership sums close for at most $m q^{m-1}$ of the $q^m$
points $\tau$.

How to read it: the tables and pointers are fixed before $\tau$ is drawn, as in Rust.

Why the premise: `hValid` says every live record points inside the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem card_sumsClose_le (logT : ℕ) (advice imm : Weight F128)
    (hValid : ∀ record < c.reduction.live, c.pointer record < 2 ^ logT)
    (hFalse : ¬ c.MembershipHolds advice imm) :
    (Finset.univ.filter fun tau => c.SumsClose logT advice imm tau).card ≤
      c.reduction.logRecords * Fintype.card F128 ^ (c.reduction.logRecords - 1) := by
  obtain ⟨i, hi, hBad⟩ : ∃ i < c.reduction.live,
      ¬ (advice (c.pointer i) 0 = 1 ∧ immWord imm (c.pointer i) = c.code) := by
    by_contra h
    exact hFalse fun j hj => Classical.not_not.mp fun hj' => h ⟨j, hj, hj'⟩
  have hCube : i < 2 ^ c.reduction.logRecords :=
    hi.trans_le (c.reduction.live_le.trans (_root_.BinaryJoltQed.Full.le_two_pow_clog2 _))
  by_cases hAdvice : advice (c.pointer i) 0 = 1
  · let g : ℕ → F128 := fun j => immWord imm (c.pointer j) - c.code
    have hEq : ∀ tau, c.immTrace logT imm tau - c.code * c.reduction.registrationMass tau =
        Records.PublicTiles.prefixSum tau (fun j => if j < c.reduction.live then g j else 0)
          (2 ^ c.reduction.logRecords) := fun tau => by
      rw [c.immTrace_eq logT imm tau hValid, RecordReduction.registrationMass, liveMass,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← c.live_sum_eq tau g]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine le_trans (Finset.card_le_card fun tau hs => ?_)
      (Straddle.card_prefixSum_zero_le (fun j => if j < c.reduction.live then g j else 0)
        ⟨i, hCube, ?_⟩)
    · rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [← hEq, hs.2.2, sub_self]⟩
    · simp only [hi, ↓reduceIte, ne_eq, g, sub_eq_zero]
      exact fun h => hBad ⟨hAdvice, h⟩
  · let g : ℕ → F128 := fun j => advice (c.pointer j) 0 - 1
    have hEq : ∀ tau, c.adviceTrace logT advice tau - c.reduction.registrationMass tau =
        Records.PublicTiles.prefixSum tau (fun j => if j < c.reduction.live then g j else 0)
          (2 ^ c.reduction.logRecords) := fun tau => by
      rw [c.adviceTrace_eq logT advice tau hValid, RecordReduction.registrationMass, liveMass,
        ← Finset.sum_sub_distrib, ← c.live_sum_eq tau g]
      exact Finset.sum_congr rfl fun j _ => (mul_sub_one _ _).symm
    refine le_trans (Finset.card_le_card fun tau hs => ?_)
      (Straddle.card_prefixSum_zero_le (fun j => if j < c.reduction.live then g j else 0)
        ⟨i, hCube, ?_⟩)
    · rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [← hEq, hs.2.1, sub_self]⟩
    · simp only [hi, ↓reduceIte, ne_eq, g, sub_eq_zero]
      exact hAdvice

/-- **A false membership survives the registration point with probability at most $m/q$.** -/
theorem prob_sumsClose_le (logT : ℕ) (advice imm : Weight F128)
    (hValid : ∀ record < c.reduction.live, c.pointer record < 2 ^ logT)
    (hFalse : ¬ c.MembershipHolds advice imm) :
    Pr{let tau ← $ᵗ (Fin c.reduction.logRecords → F128)}[c.SumsClose logT advice imm tau] ≤
      (c.reduction.logRecords : ℝ≥0∞) / Fintype.card F128 := by
  classical
  refine Binary.prob_vector_le_div _ _ (le_trans ?_
    (c.card_sumsClose_le logT advice imm hValid hFalse)) id
  exact Finset.card_le_card fun tau h => by simpa using h

/-- **The defects vanish exactly when the sums close.** -/
theorem defects_eq_zero_iff (logT : ℕ) (advice imm : Weight F128)
    (tau : Fin c.reduction.logRecords → F128) :
    c.defects logT advice imm tau = 0 ↔ c.SumsClose logT advice imm tau := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (congrFun h 0), sub_eq_zero.mp (congrFun h 1)⟩
  · intro h
    funext s
    fin_cases s
    · exact sub_eq_zero.mpr h.1
    · exact sub_eq_zero.mpr h.2

end ClassRecords

variable {O : OracleBundle}

/-- **The `Advice` gather's residual** is $\sum_k \gamma_{A,k}$ times class $k$'s `Advice`
defect. -/
theorem adviceGather_residual (L : List (MemberClass O)) (advice : O.Data → Weight F128)
    (logT : ℕ) (data : O.Data) :
    (adviceGather L advice).residual logT data = (L.map fun k => k.gather.advice *
      (k.adviceTrace logT (advice data) k.gather.tau -
        k.reduction.registrationMass k.gather.tau)).sum := by
  simp only [RoutedGather.residual, adviceGather, List.map_map]
  rw [list_sum_sub]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  show pair logT (k.table.push fun record bit =>
      k.gather.advice * k.reduction.adviceGatherWeight k.gather.tau record bit) (advice data) -
    k.adviceValue = _
  rw [pair_push_scale, MemberClass.adviceValue, ClassRecords.adviceTrace]
  ring

/-- **The `Imm` gather's residual** is $\sum_k \gamma_{I,k}$ times class $k$'s `Imm` defect. -/
theorem immGather_residual (L : List (MemberClass O)) (imm : O.Data → Weight F128)
    (logT : ℕ) (data : O.Data) :
    (immGather L imm).residual logT data = (L.map fun k => k.gather.imm *
      (k.immTrace logT (imm data) k.gather.tau -
        k.code * k.reduction.registrationMass k.gather.tau)).sum := by
  simp only [RoutedGather.residual, immGather, List.map_map]
  rw [list_sum_sub]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  show pair logT (k.table.push fun record bit =>
      k.gather.imm * k.reduction.immGatherWeight k.gather.tau record bit) (imm data) -
    k.immValue = _
  rw [pair_push_scale, MemberClass.immValue, ClassRecords.immTrace]
  ring

/-- **The router's sum is affine in the coefficients**: it closes exactly when
$\sum_j \sum_s \gamma_j(s)\, d_j(s) + \mathit{other} = 0$, for the defects $d_j$ of class $j$.
-/
theorem membershipGathersClose_iff {n : ℕ} (logT : ℕ) (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (data : O.Data) (other : F128) (gammas : Fin n → Fin 2 → F128) :
    MembershipGathersClose logT classes taus advice imm data other gammas ↔
      (∑ j, ∑ s, gammas j s *
        (classes j).defects logT (advice data) (imm data) (taus j) s) + other = 0 := by
  rw [MembershipGathersClose, adviceGather_residual, immGather_residual, drawnClasses,
    List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, ← Finset.sum_add_distrib]
  simp only [Fin.sum_univ_two, ClassRecords.defects, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply]

/-- **One false class makes the router's sum close rarely**: with probability at most $1/q$
over the coefficients, whatever the rest's residual `other`. -/
theorem prob_membershipGathersClose_le {n : ℕ} (logT : ℕ) (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (data : O.Data) (other : F128)
    (bad : ∃ j, ¬ (classes j).SumsClose logT (advice data) (imm data) (taus j)) :
    Pr{let gammas ← $ᵗ (Fin n → Fin 2 → F128)}[
      MembershipGathersClose logT classes taus advice imm data other gammas] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  obtain ⟨j, hj⟩ := bad
  obtain ⟨s, hs⟩ : ∃ s, (classes j).defects logT (advice data) (imm data) (taus j) s ≠ 0 := by
    by_contra h
    push Not at h
    exact hj (((classes j).defects_eq_zero_iff _ _ _ _).mp (funext h))
  let f := fun gammas : Fin n → Fin 2 → F128 => (∑ j, ∑ s, gammas j s *
    (classes j).defects logT (advice data) (imm data) (taus j) s) + other
  calc Pr{let gammas ← $ᵗ (Fin n → Fin 2 → F128)}[
        MembershipGathersClose logT classes taus advice imm data other gammas]
      = Pr{let gammas ← $ᵗ (Fin n → Fin 2 → F128)}[f gammas = 0] := by
        have hEvent : MembershipGathersClose logT classes taus advice imm data other =
            fun gammas => f gammas = 0 := funext fun gammas =>
          propext (membershipGathersClose_iff logT classes taus advice imm data other gammas)
        rw [hEvent]
    _ ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
      refine Memory.Read.prob_affine_zero f ?_ ?_
      · intro x y t
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, add_sub_cancel_right, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
        ring
      · intro hAll
        have h0 := hAll 0
        let e : Fin n → Fin 2 → F128 := Pi.single j (Pi.single s 1)
        have h1 := hAll e
        simp only [f, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h0
        have hSum : (∑ j', ∑ s', e j' s' *
            (classes j').defects logT (advice data) (imm data) (taus j') s') =
            (classes j).defects logT (advice data) (imm data) (taus j) s := by
          rw [Finset.sum_eq_single j, Finset.sum_eq_single s]
          · simp [e]
          · intro s' _ hs'
            simp [e, Pi.single_eq_of_ne hs']
          · simp
          · intro j' _ hj'
            simp [e, Pi.single_eq_of_ne hj']
          · simp
        simp only [f, h0, add_zero] at h1
        rw [hSum] at h1
        exact hs h1

end BinaryJoltQed.Piop.Bigint
