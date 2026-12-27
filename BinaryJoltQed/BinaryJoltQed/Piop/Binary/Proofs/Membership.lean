import BinaryJoltQed.Piop.Binary.Proofs.Gather
import BinaryJoltQed.Piop.Straddle.Proofs.ValueCheck.Zippel

/-!
# The membership point of the binary gather

Rust draws the membership point $\sigma$ in the `BinaryGather` phase, after the product
endpoint $\rho$ and before the five gather coefficients. The zero-check point $\tau$ is a
separate, earlier draw. The tables are fixed before $\sigma$ is drawn.

This file bounds the loss at $\sigma$: if some live record breaks the membership relation, the
two membership claims are both true at $\sigma$ for at most $m q^{m-1}$ of the $q^m$ points
(`card_membershipBad_le`). The five gather coefficients then add $1/q$, so the phase costs
$(m + 1)/q$, the charge of the ledger's `binaryGather` row.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary.BinaryView

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Bridge (rawField liveMass)
open VirtualOperands (SourceId RecordTable)

variable {O : OracleBundle} (view : BinaryView O)

/-- **The `Advice` membership total** with honest pointers: the live records' advice
selectors, weighted by $\mathrm{eq}(\sigma, i)$. -/
theorem claimTrace_advice_eq (rho sigma : Fin view.logRecords → F128) (pointer : ℕ → ℕ)
    (data : O.Data) (hPointers : view.PointersAgree data pointer) :
    view.claimTrace rho sigma pointer data 3 = ∑ i ∈ Finset.range view.live,
      cubeWeight sigma i * view.source data .advice (view.pointer data i) 0 := by
  have hL := view.kind.sources_nodup
  have hInside : ∀ i < view.live, pointer i < 2 ^ view.logT := fun i hi => (hPointers i hi).2
  have hWeight : ∀ source, view.claimWeight rho sigma 3 source =
      if source = .advice then view.adviceWeight sigma else 0 := fun _ => by simp [claimWeight]
  simp only [claimTrace, hWeight]
  rw [← List.sum_toFinset _ hL, Finset.sum_eq_single SourceId.advice
    (fun s _ hs => by rw [ite_eq_right hs, pair_push_zero])
    (fun h => absurd (List.mem_toFinset.mpr (view.kind.claimSource_mem 3)) h), ite_eq_left rfl,
    RecordTable.pair_push (T := ⟨view.logRecords, view.live, pointer⟩) hInside]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [adviceWeight, hb]) (by simp)]
  simp [adviceWeight, hi', (hPointers i hi').1]

/-- **The `Imm` membership total** with honest pointers: the live records' immediates,
weighted by $\mathrm{eq}(\sigma, i)$. -/
theorem claimTrace_imm_eq (rho sigma : Fin view.logRecords → F128) (pointer : ℕ → ℕ)
    (data : O.Data) (hPointers : view.PointersAgree data pointer) :
    view.claimTrace rho sigma pointer data 4 = ∑ i ∈ Finset.range view.live,
      cubeWeight sigma i * view.sourceWord data .imm i := by
  have hL := view.kind.sources_nodup
  have hInside : ∀ i < view.live, pointer i < 2 ^ view.logT := fun i hi => (hPointers i hi).2
  have hWeight : ∀ source, view.claimWeight rho sigma 4 source =
      if source = .imm then view.immWeight sigma else 0 := fun _ => by simp [claimWeight]
  simp only [claimTrace, hWeight]
  rw [← List.sum_toFinset _ hL, Finset.sum_eq_single SourceId.imm
    (fun s _ hs => by rw [ite_eq_right hs, pair_push_zero])
    (fun h => absurd (List.mem_toFinset.mpr (view.kind.claimSource_mem 4)) h), ite_eq_left rfl,
    RecordTable.pair_push (T := ⟨view.logRecords, view.live, pointer⟩) hInside]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  simp only [sourceWord, wordValue]
  rw [← (hPointers i hi').1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bit hb => ?_
  simp [immWeight, hi', Finset.mem_range.mp hb, mul_assoc]

/-- A live-prefix sum of record terms is a prefix sum over the whole cube. -/
private theorem range_live_eq (sigma : Fin view.logRecords → F128) (f : ℕ → F128) :
    ∑ i ∈ Finset.range view.live, cubeWeight sigma i * f i =
      Records.PublicTiles.prefixSum sigma (fun i => if i < view.live then f i else 0)
        (2 ^ view.logRecords) := by
  rw [Records.PublicTiles.prefixSum, ← Finset.sum_range_add_sum_Ico _ view.live_le,
    Finset.sum_eq_zero (s := Finset.Ico view.live (2 ^ view.logRecords)), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_left (Finset.mem_range.mp hi)]
      rfl
  · intro i hi
    simp [not_lt.mpr (Finset.mem_Ico.mp hi).1]

/-- **A false membership survives the membership point rarely.** With honest pointers, if some
live record breaks the membership relation, both membership claims are true at $\sigma$ for at
most $m q^{m-1}$ of the $q^m$ points. So a false membership passes with probability at most
$m/q$, before the five claims are mixed.

How to read it: the tables are fixed before $\sigma$ is drawn, which is the Rust order.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem card_membershipBad_le (rho : Fin view.logRecords → F128) (pointer : ℕ → ℕ)
    (data : O.Data) (hPointers : view.PointersAgree data pointer)
    (hFalse : ¬ view.MembershipHolds data) :
    (Finset.univ.filter fun sigma : Fin view.logRecords → F128 =>
      view.claimTrace rho sigma pointer data 3 = liveMass sigma view.live ∧
        view.claimTrace rho sigma pointer data 4 = view.immValue sigma).card ≤
      view.logRecords * Fintype.card F128 ^ (view.logRecords - 1) := by
  obtain ⟨i, hi, hBad⟩ : ∃ i < view.live,
      ¬ (view.source data .advice (view.pointer data i) 0 = 1 ∧ view.sourceWord data .imm i =
        ((view.classOf i).map fun c => rawField (view.kind.modeCode c)).getD 0) := by
    by_contra h
    exact hFalse fun j hj => Classical.not_not.mp fun hj' => h ⟨j, hj, hj'⟩
  have hCube : i < 2 ^ view.logRecords := hi.trans_le view.live_le
  by_cases hAdvice : view.source data .advice (view.pointer data i) 0 = 1
  · let g : ℕ → F128 := fun j => view.sourceWord data .imm j -
      ((view.classOf j).map fun c => rawField (view.kind.modeCode c)).getD 0
    have hEq : ∀ sigma, view.claimTrace rho sigma pointer data 4 - view.immValue sigma =
        Records.PublicTiles.prefixSum sigma (fun j => if j < view.live then g j else 0)
          (2 ^ view.logRecords) := fun sigma => by
      rw [claimTrace_imm_eq view rho sigma pointer data hPointers, immValue,
        ← Finset.sum_sub_distrib, ← range_live_eq view sigma g]
      exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
    refine le_trans (Finset.card_le_card fun sigma hs => ?_)
      (Straddle.card_prefixSum_zero_le (fun j => if j < view.live then g j else 0)
        ⟨i, hCube, ?_⟩)
    · rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [← hEq, hs.2.2, sub_self]⟩
    · simp only [hi, ↓reduceIte, ne_eq, g, sub_eq_zero]
      exact fun h => hBad ⟨hAdvice, h⟩
  · let g : ℕ → F128 := fun j => view.source data .advice (view.pointer data j) 0 - 1
    have hEq : ∀ sigma, view.claimTrace rho sigma pointer data 3 - liveMass sigma view.live =
        Records.PublicTiles.prefixSum sigma (fun j => if j < view.live then g j else 0)
          (2 ^ view.logRecords) := fun sigma => by
      rw [claimTrace_advice_eq view rho sigma pointer data hPointers, liveMass,
        ← Finset.sum_sub_distrib, ← range_live_eq view sigma g]
      exact Finset.sum_congr rfl fun j _ => (mul_sub_one _ _).symm
    refine le_trans (Finset.card_le_card fun sigma hs => ?_)
      (Straddle.card_prefixSum_zero_le (fun j => if j < view.live then g j else 0)
        ⟨i, hCube, ?_⟩)
    · rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [← hEq, hs.2.1, sub_self]⟩
    · simp only [hi, ↓reduceIte, ne_eq, g, sub_eq_zero]
      exact hAdvice

end BinaryJoltQed.Piop.Binary.BinaryView
