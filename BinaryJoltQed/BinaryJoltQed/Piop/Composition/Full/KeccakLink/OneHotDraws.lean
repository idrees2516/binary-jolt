import BinaryJoltQed.Piop.Composition.Full.KeccakLink.MirrorCheck
import BinaryJoltQed.Piop.Composition.Full.KeccakLink.StackedCells
import BinaryJoltQed.Piop.Memory.Read.Proofs.DrawBounds
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.GroupFlagsDraw

/-!
# The `OneHot` member of a Keccak record, from its accepted sum to one-hot indicators

`cornerLinkInputs_cycleColumn_oneHot` takes as a premise that a corner record's committed
indicators of a cycle chunk are one-hot. This file derives that premise, for every record of the
corner, from the `OneHot` member's zero sum, through the three draws that Rust makes between the
commitment and the member's check.

## Rust's order

1. The router's cycle stage draws the record point $r_{\rm link}$ in its link phase
   (`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs:187-207`, `draw_flag`).
2. The cycle batch of the same stage then binds the cycle point $r_3$
   (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:41`,
   `cycles.output.r_3()`).
3. The bytecode stage draws the partition's link block: $\rho_0, \rho_1$, the prefix, then per
   cycle chunk its mirror coefficient $\beta_u$, when the chunk needs one, and its padding
   coefficient
   (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws`).
4. The bytecode reduction checks the `OneHot` member, whose summand is
   $\mathrm{eq}(r_{\rm link}, x) \cdot (\sum_u \beta_u (A_u \bar A_u + c_u) + \text{padding})$ and
   whose claimed sum is zero
   (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264`).

## The argument

For a record $x$ and a certified chunk $u$, let $R_{u,x}$ be the chunk's mirror residual, a
polynomial in the cycle point (`cornerMirrorResidual`). It is zero exactly when the record's
indicators of the chunk are one-hot (`Binary.mirrorResidual_ne_zero`). Since $r_3$ is drawn after
$r_{\rm link}$, the zero check over $r_{\rm link}$ acts on the coefficients of the polynomials:

* at $r_{\rm link}$, the combination $\sum_x \mathrm{eq}(r_{\rm link}, x) R_{u,x}$ is the zero
  polynomial unless a coefficient's table has a nonzero extension that vanishes at
  $r_{\rm link}$: error $m/q$ (`cornerMirrorLink_checked`);
* at $r_3$, a nonzero combination of total degree at most $2 w_u$ vanishes on at most
  $2 w_u / q$ of the points: error $2 \log T / q$ (`cornerMirrorCycle_checked`);
* at the link block, a nonzero value of some chunk's combination survives the random
  coefficient $\beta_u$: error $1/q$ (`cornerMirrorBlock_checked`).

A chunk of one bit has no mirror. Its committed cell is a bit of the committed sheets, so the
chunk is one-hot for either value (`cornerChunkIndicators_oneHot`;
`crates/binary-jolt-arith/src/mirror.rs:32-35`, `DigitZero::needs_mirror`).

## What stays a premise

* `PortBatchTestsOneHot`: the bytecode reduction tests the `OneHot` member's sum. It is
  unproved, as `Keccak.Stages.PortBatchTestsGroupFlags` is for `GroupFlags`.
* The block step takes the member's sum as an affine form of the block whose coefficient at the
  mirror slot of a certified chunk is that chunk's combination at $(r_{\rm link}, r_3)$
  (`affine`, `coefficient`). `LinkDraws.lean` discharges both from a model of
  `parse_link_draws`, and `MemberSum.lean` proves the shape for the member as Rust builds it
  (`cornerMirrorBlock_checked_member`).
* In Rust, $r_3$ is the cycle batch's sumcheck point, drawn one round at a time.
  `cornerMirrorCycle_checked` charges it as one uniform draw, as `card_cornerMirrorHolds_le` does.

## Main definitions

* `cornerMirrorResidual`, `cornerMirrorCombination`: a record's residual of a chunk, and its
  combination over the records at $r_{\rm link}$.
* `CornerCycleOneHot`, `CornerMirrorsCancel`, `CornerMirrorsVanish`: the states before
  $r_{\rm link}$, before $r_3$ and before the block.
* `PortBatchTestsOneHot`: the unproved test of the member by the bytecode reduction.

## Main statements

* `cornerMirrorLink_checked`, `cornerMirrorCycle_checked`, `cornerMirrorBlock_checked`: the
  three draws as soundness steps.
* `cornerChunkIndicators_oneHot`: one-hot indicators of the certified chunks and committed
  cells give the premise of `cornerLinkInputs_cycleColumn_oneHot` for every chunk and record.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open scoped ENNReal
open Interactive Interaction OracleComp MvPolynomial
open Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Protocol.EvalContext (mleAt)

variable {logT : ℕ} (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
  (view : Cycles.SizedTable logT (committedBundle s)) (data : (committedBundle s).Data)

/-! ### The residuals and the states -/

/-- **The mirror residual of chunk `u` at the record of rank `rank`**, as a polynomial in the
cycle point: $D \bar D - \prod_h q_h (1 + q_h)$ on the chunk's coordinates, for the record's
committed indicators. Its value at $r_3$ is the record's cycle column times its mirrored column,
minus the chunk's target (`eval_cornerMirrorResidual`).

`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`) -/
def cornerMirrorResidual (u : Fin (keccakCycleWidths logT).length) (rank : ℕ) :
    MvPolynomial (Fin logT) F128 :=
  rename (keccakCycleCoordinate logT u) (OneHotMirror.mirrorResidual (Binary.digitTable
    (affineStoredTable (keccakCycleChunk logT u) (keccakCycleChunk_width_succ logT u)
      (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank
        (keccakCycleChunk logT u)))))

/-- **The combination of chunk `u`'s residuals at the record point `r`**:
$\sum_x \mathrm{eq}(r, x) R_{u,x}$ over the $2^m$ records. This is chunk `u`'s part of the
`OneHot` sum, before $r_3$ and $\beta_u$ are drawn. -/
def cornerMirrorCombination {m : ℕ} (r : Fin m → F128) (u : Fin (keccakCycleWidths logT).length) :
    MvPolynomial (Fin logT) F128 :=
  ∑ i : Fin (2 ^ m),
    C (Protocol.eq r (Protocol.bits i)) * cornerMirrorResidual s keccak c view data u i.val

/-- **Every record below `2 ^ m` is one-hot on every certified chunk.** This is the state that
the `OneHot` member tests. -/
def CornerCycleOneHot (m : ℕ) : Prop :=
  ∀ rank < 2 ^ m, ∀ k : Fin (keccakCycleCertified logT).length,
    ∃ v ≤ (keccakCycleChunk logT ((keccakCycleCertified logT)[k])).width,
      cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank
        (keccakCycleChunk logT ((keccakCycleCertified logT)[k])) = affineOneHot _ v

/-- **At the record point `r`, every certified chunk's combination is the zero polynomial.** -/
def CornerMirrorsCancel {m : ℕ} (r : Fin m → F128) : Prop :=
  ∀ k : Fin (keccakCycleCertified logT).length,
    cornerMirrorCombination s keccak c view data r ((keccakCycleCertified logT)[k]) = 0

/-- **At the record point `r` and the cycle point `point`, every certified chunk's combination
vanishes.** -/
def CornerMirrorsVanish {m : ℕ} (r : Fin m → F128) (point : Fin logT → F128) : Prop :=
  ∀ k : Fin (keccakCycleCertified logT).length,
    eval point (cornerMirrorCombination s keccak c view data r ((keccakCycleCertified logT)[k])) =
      0

/-- **The residual at the cycle point** is the cycle read times the mirrored read, minus the
chunk's mirror target, on the record's indicators. -/
theorem eval_cornerMirrorResidual (u : Fin (keccakCycleWidths logT).length) (rank : ℕ)
    (point : Fin logT → F128) :
    eval point (cornerMirrorResidual s keccak c view data u rank) =
      (cycleDirectRead point u).chunkValue _
          (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank
            (keccakCycleChunk logT u)) *
        (cycleMirrorRead point u).chunkValue _
          (cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank
            (keccakCycleChunk logT u)) -
      Protocol.mirrorTarget (keccakCycleChunkPoint point u) := by
  rw [cornerMirrorResidual, eval_rename, Binary.eval_mirrorResidual]
  simp only [cycleDirectRead, cycleMirrorRead, keccakCycleChunkPoint_eq_comp,
    affineDigitRead_chunkValue _ (keccakCycleChunk_width_succ logT u)]

/-- **A record that is not one-hot on chunk `u` has a nonzero residual.** -/
theorem cornerMirrorResidual_ne_zero (u : Fin (keccakCycleWidths logT).length) (rank : ℕ)
    (hNot : ¬ ∃ v ≤ (keccakCycleChunk logT u).width,
      cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank
        (keccakCycleChunk logT u) = affineOneHot _ v) :
    cornerMirrorResidual s keccak c view data u rank ≠ 0 :=
  (map_ne_zero_iff _ (rename_injective _ (keccakCycleCoordinate_injective logT u))).mpr
    (Binary.mirrorResidual_ne_zero _ fun hot => hNot (exists_affineOneHot_of_table _ _ _ hot))

/-- **A digit's mirror residual has total degree at most $2w$.** -/
theorem totalDegree_digitMirrorResidual_le {width : ℕ} (stored : Fin (2 ^ width) → F128) :
    (OneHotMirror.mirrorResidual (Binary.digitTable stored)).totalDegree ≤ 2 * width := by
  have h := totalDegree_le_card_mul_of_mem_restrictDegree _ 2
    ((mem_restrictDegree_iff_degreeOf_le _ _).mpr
      (OneHotMirror.degreeOf_mirrorResidual_le (Binary.digitTable stored)))
  rw [Fintype.card_fin] at h
  omega

/-- **A residual has total degree at most $2 w_u$.** -/
theorem totalDegree_cornerMirrorResidual_le (u : Fin (keccakCycleWidths logT).length)
    (rank : ℕ) :
    (cornerMirrorResidual s keccak c view data u rank).totalDegree ≤
      2 * (keccakCycleWidths logT)[u] :=
  (totalDegree_rename_le _ _).trans (totalDegree_digitMirrorResidual_le _)

/-- **A combination has total degree at most $2 w_u$.** -/
theorem totalDegree_cornerMirrorCombination_le {m : ℕ} (r : Fin m → F128)
    (u : Fin (keccakCycleWidths logT).length) :
    (cornerMirrorCombination s keccak c view data r u).totalDegree ≤
      2 * (keccakCycleWidths logT)[u] :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]
    exact totalDegree_cornerMirrorResidual_le s keccak c view data u _))

/-! ### The record point $r_{\rm link}$ -/

/-- **A record that is not one-hot leaves the combinations nonzero, except at $m/q$ of the record
points.** Some coefficient of its residual is nonzero, and the combination's coefficient is the
extension of that coefficient's table at $r_{\rm link}$. -/
theorem prob_cornerMirrorsCancel_le {m : ℕ}
    (hNot : ¬ CornerCycleOneHot s keccak c view data m) :
    Pr{let r ← $ᵗ (Fin m → F128)}[CornerMirrorsCancel s keccak c view data r] ≤
      (m : ℝ≥0∞) / Fintype.card F128 := by
  classical
  unfold CornerCycleOneHot at hNot
  push Not at hNot
  obtain ⟨rank, lt, k, hk⟩ := hNot
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp (cornerMirrorResidual_ne_zero s keccak c view
    data _ rank fun ⟨v, le, h⟩ => hk v le h)
  let f : Fin (2 ^ m) → F128 := fun i =>
    (cornerMirrorResidual s keccak c view data ((keccakCycleCertified logT)[k]) i.val).coeff α
  have bound : Pr{let r ← $ᵗ (Fin m → F128)}[mleAt r f = 0] ≤
      (m : ℝ≥0∞) / Fintype.card F128 :=
    Memory.Read.prob_mle_zero f fun zero => hα (zero ⟨rank, lt⟩)
  refine le_trans (prEvent_mono _ _ _ fun r cancel => ?_) bound
  have h := congrArg (fun q : MvPolynomial (Fin logT) F128 => q.coeff α) (cancel k)
  simp only [cornerMirrorCombination, coeff_sum, coeff_C_mul, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h
  rw [mleAt]
  exact h

/-- **The record point as a soundness step for the one-hot indicators.** The verifier draws the
record point `r` and continues with `k`. Suppose that each continuation is sound from cancelling
combinations at `r`. Then the whole script is sound from one-hot indicators on the $2^m$ records,
at a price of $m/q$ for the draw.

Why each premise is there:
* `price`: the error at the draw covers the points where a nonzero coefficient table has a
  vanishing extension (`Memory.Read.prob_mle_zero`).
* `branches`: the rest of the run, which must test the cancellation.

`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs:203-205` (`draw_flag`, `r_link`) -/
theorem cornerMirrorLink_checked {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] (m : ℕ)
    {k : (Fin m → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin m → F128) p)}
    (price : (m : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ r, Checked (k r) d (CornerMirrorsCancel s keccak c view data r) post
      (errChild oracleRoles err r)) :
    Checked (.challenge _ k) d (CornerCycleOneHot s keccak c view data m) post err :=
  Checked.draw _ (fun bad => (prob_cornerMirrorsCancel_le s keccak c view data bad).trans price)
    branches

/-! ### The cycle point $r_3$ -/

/-- A chunk's width is at most $\log T$. -/
theorem keccakCycleWidths_getElem_le (u : Fin (keccakCycleWidths logT).length) :
    (keccakCycleWidths logT)[u] ≤ logT := by
  have := keccakCycleChunk_end_le logT u
  omega

/-- **A count of at most $d q^{n}$ points among $q^n$, times $q$, is a share of at most
$d/q$.** -/
theorem share_le_of_card_mul_le {n d count : ℕ}
    (h : count * Fintype.card F128 ≤ d * Fintype.card F128 ^ n) :
    (count : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ^ n ≤ (d : ℝ≥0∞) / Fintype.card F128 := by
  have q := fieldCard_ne_zero
  have qTop : (Fintype.card F128 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (count : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ^ n
      = ((count * Fintype.card F128 : ℕ) : ℝ≥0∞) /
          ((Fintype.card F128 : ℝ≥0∞) ^ n * Fintype.card F128) := by
        push_cast
        rw [ENNReal.mul_div_mul_right _ _ q qTop]
    _ ≤ ((d * Fintype.card F128 ^ n : ℕ) : ℝ≥0∞) /
          ((Fintype.card F128 : ℝ≥0∞) ^ n * Fintype.card F128) :=
        ENNReal.div_le_div_right (Nat.cast_le.mpr h) _
    _ = (d : ℝ≥0∞) / Fintype.card F128 := by
        push_cast
        rw [mul_comm ((Fintype.card F128 : ℝ≥0∞) ^ n), ENNReal.mul_div_mul_right _ _
          (pow_ne_zero _ q) (ENNReal.pow_ne_top qTop)]

/-- **A combination that is not the zero polynomial vanishes at few cycle points**: at most
$2 \log T / q$ of them (Schwartz–Zippel). -/
theorem prob_cornerMirrorsVanish_le {m : ℕ} (r : Fin m → F128)
    (hNot : ¬ CornerMirrorsCancel s keccak c view data r) :
    Pr{let point ← $ᵗ (Fin logT → F128)}[CornerMirrorsVanish s keccak c view data r point] ≤
      ((2 * logT : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  classical
  unfold CornerMirrorsCancel at hNot
  push Not at hNot
  obtain ⟨k, hk⟩ := hNot
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine share_le_of_card_mul_le ?_
  have bound := schwartz_zippel_counting _ hk (fun _ => Finset.univ) _ (Fintype.card F128)
    (totalDegree_cornerMirrorCombination_le s keccak c view data r _) (fun _ => le_rfl)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Finset.prod_const, Fintype.card_fin]
    at bound
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun point hPoint => ?_))
    (bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (keccakCycleWidths_getElem_le _))))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hPoint ⊢
  exact hPoint k

/-- **The cycle point as a soundness step.** The record point `r` is fixed. The verifier draws
the cycle point and continues with `k`. Suppose that each continuation is sound from vanishing
combinations at `(r, point)`. Then the whole is sound from cancelling combinations at `r`, at a
price of $2 \log T / q$.

In Rust the cycle point is the cycle batch's sumcheck point; this step charges it as one draw.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:41` (`r_3`) -/
theorem cornerMirrorCycle_checked {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {m : ℕ} (r : Fin m → F128)
    {k : (Fin logT → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin logT → F128) p)}
    (price : ((2 * logT : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ point, Checked (k point) d (CornerMirrorsVanish s keccak c view data r point)
      post (errChild oracleRoles err point)) :
    Checked (.challenge _ k) d (CornerMirrorsCancel s keccak c view data r) post err :=
  Checked.draw _ (fun bad => (prob_cornerMirrorsVanish_le s keccak c view data r bad).trans price)
    branches

/-! ### The link block -/

/-- **The link block as a soundness step.** The record and cycle points are fixed. The verifier
draws the block `values` of `n` field elements and continues with `k`. Suppose that each
continuation is sound from a zero `OneHot` sum. Then the whole is sound from vanishing
combinations, at a price of $1/q$.

How to read it. `sum values` is the member's sum with the coefficients parsed from `values`.
`slot k` is the block entry of the mirror coefficient $\beta_u$ of the `k`-th certified chunk.

Why each premise is there:
* `affine`, `coefficient`: the sum is an affine form of the block, with chunk `u`'s combination
  at `(r, point)` as the coefficient of $\beta_u$. Every summand of `OneHot` is linear in the
  mirror and padding coefficients, the constant is $\sum_u \beta_u c_u$, and the term
  $(1 + \mathit{used}) \cdot v$ has no block coefficient
  (`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618-639`, `residual`).
  `LinkDraws.lean` discharges both from the model of `parse_link_draws`
  (`cornerMirrorBlock_checked_parsed`).
* `price`: the error covers the block's zeros of a nonzero linear form
  (`Memory.Read.prob_dot_eq`).
* `branches`: the rest of the run, which must test the sum (`PortBatchTestsOneHot`).

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws` -/
theorem cornerMirrorBlock_checked {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {m : ℕ} (r : Fin m → F128) (point : Fin logT → F128) {n : ℕ}
    (slot : Fin (keccakCycleCertified logT).length → Fin n) (sum : (Fin n → F128) → F128)
    (w : Fin n → F128) (a : F128) (affine : ∀ values, sum values = values ⬝ᵥ w + a)
    (coefficient : ∀ k, w (slot k) = eval point
      (cornerMirrorCombination s keccak c view data r ((keccakCycleCertified logT)[k])))
    {k : (Fin n → F128) → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin n → F128) p)}
    (price : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ values, Checked (k values) d (sum values = 0) post
      (errChild oracleRoles err values)) :
    Checked (.challenge _ k) d (CornerMirrorsVanish s keccak c view data r point) post err := by
  classical
  refine Checked.draw _ (fun bad => ?_) branches
  unfold CornerMirrorsVanish at bad
  push Not at bad
  obtain ⟨j, hj⟩ := bad
  have nonzero : w ≠ 0 := fun zero => hj (by rw [← coefficient, zero, Pi.zero_apply])
  refine (prEvent_mono _ _ (fun values => values ⬝ᵥ w + a = 0) fun values h => ?_).trans
    ((Memory.Read.prob_affine_zero _ (fun x y t => ?_) fun zero => nonzero ?_).trans price)
  · rw [← affine, h]
  · simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul]
    ring
  · funext i
    have at_zero := zero 0
    have at_single := zero (Pi.single i 1)
    simp only [zero_dotProduct, zero_add] at at_zero
    rw [single_dotProduct, one_mul, at_zero, add_zero] at at_single
    exact at_single

/-- **The bytecode reduction tests the `OneHot` sum.** After the link block `values` is drawn,
the rest of the run `rest values` is sound from the claim that the member's sum `sum values` is
zero.

This statement is unproved, as `Keccak.Stages.PortBatchTestsGroupFlags` is for `GroupFlags`. A
proof must take `sum` to be the `OneHot` member's sum over the records committed in `d`, which
the bytecode reduction reads, and `post` to include that the early outputs read after the
reduction are those records' columns at the reduced point. `portBatchTestsOneHot_of_hosted`
(`PortBatchTests.lean`) proves it when the rest tests its hosted claims, as the port batch does
(`Schedule.portBatchScript_tests`), and hosts the member at target zero.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:187-196` (the early inputs),
`:208` (the batch),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:240-264` (the `OneHot`
member) -/
def PortBatchTestsOneHot {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {n : ℕ} (sum : (Fin n → F128) → F128)
    (rest : (Fin n → F128) → Choreo .oracle (.base O) M Unit Unit A p) (d : O.Data)
    (post : A → M.Data → Prop) (err : Errors (OracleProtocolSpec.challenge (Fin n → F128) p)) :
    Prop :=
  ∀ values, Checked (rest values) d (sum values = 0) post (errChild oracleRoles err values)

/-! ### From the state to the premise of the cycle columns -/

/-- **A committed cycle cell is a bit.** The table reads the committed cells, so each stored
indicator of a corner record is 0 or 1.

Why each premise is there. `hSheets`, `hCells`: the table reads the committed cells, as in
`viewReadsFlagCells_of_committedCell`. -/
theorem cornerChunkIndicators_bit (view : Cycles.SizedTable s.core.logT (committedBundle s))
    (hSheets : view.logCommittedSheets = s.core.placement.logSheets)
    (hCells : ∀ data j z, view.cells data j z =
      Binary.committedCell s data j (Fin.cast (by rw [hSheets]) z))
    (rank : ℕ) (chunk : PointerChunkPlace) (i : Fin chunk.width) :
    cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank chunk i = 0 ∨
      cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) rank chunk i =
        1 := by
  unfold cornerChunkIndicators cornerCycleCell
  split_ifs
  · split
    · rw [cellValue_stackedCellPlace_cast hSheets _ _ (hCells data),
        cellValue_committedCell_stackedCellPlace]
      split_ifs
      · exact .inr rfl
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- **One-hot certified chunks and committed cells make every chunk one-hot.** At every record
vertex of the corner, the indicators of every cycle chunk are those of one digit. This is the
premise `oneHot` of `cornerLinkInputs_cycleColumn_oneHot` and
`cornerLinkInputs_mirrorColumn_oneHot`.

Why each premise is there. `hOneHot`: the state that the three draws above certify, on the
corner's record cube. `hSheets`, `hCells`: a one-bit chunk has no mirror, and its cell is a
committed bit (`crates/binary-jolt-arith/src/mirror.rs:32-35`, `DigitZero::needs_mirror`). -/
theorem cornerChunkIndicators_oneHot (view : Cycles.SizedTable s.core.logT (committedBundle s))
    (hOneHot : CornerCycleOneHot s keccak c view data
      (keccakRecordBits (cornerCapacity keccak s.records c)))
    (hSheets : view.logCommittedSheets = s.core.placement.logSheets)
    (hCells : ∀ data j z, view.cells data j z =
      Binary.committedCell s data j (Fin.cast (by rw [hSheets]) z))
    (u : Fin (keccakCycleWidths s.core.logT).length)
    (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    ∃ v ≤ (keccakCycleChunk s.core.logT u).width,
      cornerChunkIndicators s keccak c view.logCommittedSheets (view.cells data) (vertexIndex x)
        (keccakCycleChunk s.core.logT u) = affineOneHot _ v := by
  have lt : vertexIndex x < 2 ^ keccakRecordBits (cornerCapacity keccak s.records c) := by
    rw [vertexIndex_eq]
    exact (finFunctionFinEquiv x).isLt
  by_cases certified : u ∈ keccakCycleCertified s.core.logT
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem certified
    exact hOneHot _ lt ⟨k, hk⟩
  · have one : (keccakCycleWidths s.core.logT)[u] = 1 := by
      by_contra h
      exact certified (List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true h⟩)
    have width : (keccakCycleChunk s.core.logT u).width = 1 := by
      have := keccakCycleChunk_width_succ s.core.logT u
      rw [one] at this
      omega
    exact exists_affineOneHot_of_width_one _ width _
      (cornerChunkIndicators_bit s keccak c data view hSheets hCells _ _ _)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
