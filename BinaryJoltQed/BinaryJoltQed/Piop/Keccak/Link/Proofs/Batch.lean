import BinaryJoltQed.Piop.Keccak.Link.Proofs.MergedWeights
import ArkLib.Data.Probability.Instances

/-!
# One false Keccak RAM endpoint passes the batch with probability at most `1/q`

Rust draws one fresh coefficient per RAM endpoint, after the endpoints are fixed. The two
gathers' residual is then a linear form in the coefficients, plus the residual of the rest of
the router. When some endpoint residual is nonzero, the linear form is nonzero. A nonzero linear
form plus a constant vanishes on exactly one point in `q` of the coefficient space. So the
router's sum closes with probability at most `1/q`, where `q` is the size of the field.

## Main statements

* `affine_eq_zero_le`: a nonzero linear form plus a constant vanishes with probability `1/q`.
* `registerGathers_batch`: a false endpoint closes the gathers with probability at most `1/q`.
* `mergedGathers_batch`, `ramMergedGathers_batch`: the same bound for Rust's merged gathers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open OracleComp
open scoped ENNReal
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (RoutedGather RamSources)
open Ledger.Full (KeccakShape)

variable {bundle : Interactive.OracleBundle}

/-- **A nonzero linear form plus a constant vanishes with probability at most `1/q`.** The
coefficients `c` are uniform. Adding a fixed vector `v` with `d · v = other` turns the event into
`d · (c + v) = 0`, and `c + v` is again uniform. -/
theorem affine_eq_zero_le {n : ℕ} (d : Fin n → F128) (hd : d ≠ 0) (other : F128) :
    Pr{let c ← $ᵗ (Fin n → F128)}[(∑ i, d i * c i) + other = 0] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.1 hd
  set v : Fin n → F128 := Pi.single j (other / d j) with hv_def
  have hv : ∑ i, d i * v i = other := by
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hv_def, Pi.single_eq_of_ne hi, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h), hv_def, Pi.single_eq_same, mul_div_cancel₀ _ hj]
  have shift : ∀ c : Fin n → F128, ∑ i, d i * (c + v) i = ∑ i, d i * c i + other := by
    intro c
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv]
  have key : (Finset.univ.filter fun c : Fin n → F128 => ∑ i, d i * c i + other = 0).card =
      (Finset.univ.filter fun c : Fin n → F128 => ∑ i, d i * c i = 0).card := by
    refine Finset.card_bij (fun c _ => c + v) (fun c hc => ?_) (fun a _ b _ h => ?_)
      (fun c hc => ⟨c - v, ?_, by simp⟩)
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, shift] using hc
    · simpa using h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [← shift, sub_add_cancel, hc]
  have h := Probability.prob_dotProduct_eq_zero_eq_inv_card d hd
  rw [SampleableType.prEvent_uniformSample] at h ⊢
  rw [key, h]

/-- The weighted residual is the residual vector's linear form in the coefficients. -/
theorem weightedResidual_eq_dot (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (coefficients : Fin endpoints.length → F128) :
    weightedResidual sources data endpoints coefficients =
      ∑ i, endpoints[i].residual sources data * coefficients i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A false endpoint makes the residual vector nonzero. -/
theorem residuals_ne_zero (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (bad : ∃ e ∈ endpoints, e.residual sources data ≠ 0) :
    (fun i : Fin endpoints.length => endpoints[i].residual sources data) ≠ 0 := by
  obtain ⟨e, he, hne⟩ := bad
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact fun h => hne (congrFun h ⟨i, hi⟩)

/-- **Soundness of the gathers for the whole batch.** Suppose some endpoint does not close. Draw
one uniform coefficient per endpoint. Then the gathers' residual plus `other` vanishes with
probability at most `1/q`.

Read `other` as the residual of the rest of the router. The premise behind the bound is that
the endpoints, the data and `other` are fixed before the draw. Rust draws the coefficients
after the GKR fixes the endpoints, and no other gather reads them.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:192-197`, `register_port_gathers_with` -/
theorem registerGathers_batch (logT : ℕ) (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (other : F128)
    (bad : ∃ e ∈ endpoints, e.residual sources data ≠ 0) :
    Pr{let c ← $ᵗ (Fin endpoints.length → F128)}[
      ((registerGathers sources endpoints c).map fun g => g.residual logT data).sum + other =
        0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  simp only [registerGathers_residual, weightedResidual_eq_dot]
  exact affine_eq_zero_le _ (residuals_ne_zero sources data endpoints bad) other

/-- **The batch bound for Rust's merged gathers.** Merging keeps the residual, so the bound of
`registerGathers_batch` holds. The premise says each provider reads one record table.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:190-218`, `register_port_gathers_with` -/
theorem mergedGathers_batch (logT : ℕ) (sources : RamSources bundle) (data : bundle.Data)
    (endpoints : List Endpoint) (other : F128) (tableOf : ℕ → RecordTable)
    (h : ∀ e ∈ endpoints, TablesOf tableOf e.weights)
    (bad : ∃ e ∈ endpoints, e.residual sources data ≠ 0) :
    Pr{let c ← $ᵗ (Fin endpoints.length → F128)}[
      ((mergedGathers sources endpoints c).map fun g => g.residual logT data).sum + other =
        0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  simp only [mergedGathers_residual logT sources endpoints _ data tableOf h,
    weightedResidual_eq_dot]
  exact affine_eq_zero_le _ (residuals_ne_zero sources data endpoints bad) other

/-- **The batch bound for the Keccak RAM gathers as Rust stores them.** If one Keccak RAM
endpoint does not close, the router's sum closes with probability at most `1/q`.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::register_ram` -/
theorem ramMergedGathers_batch (logT : ℕ) (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) (sources : RamSources bundle)
    (data : bundle.Data) (other : F128)
    (bad : ∃ e ∈ ramEndpoints keccak tables low outputs r, e.residual sources data ≠ 0) :
    Pr{let c ← $ᵗ (Fin (ramEndpoints keccak tables low outputs r).length → F128)}[
      ((mergedGathers sources (ramEndpoints keccak tables low outputs r) c).map
        fun g => g.residual logT data).sum + other = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ :=
  mergedGathers_batch logT sources data _ other (cornerTable keccak tables)
    (ramEndpoints_tablesOf keccak tables low outputs r) bad

end BinaryJoltQed.Piop.Keccak.Link
