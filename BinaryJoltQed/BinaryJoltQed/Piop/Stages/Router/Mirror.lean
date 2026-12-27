import BinaryJoltQed.Piop.Stages.Memory.Mirror

/-!
# The mirror residuals at the cycle point of `router.cycles`

A chunk `c` of an address, of `k_c` bits, is one-hot at every cycle exactly when its batched
mirror residual `Q_c(Y, U) = ∑_j eq(Y, j) M_{c,j}(U)` is the zero polynomial, where
`M_{c,j}(U) = ẽ_{c,j}(U) ẽ_{c,j}(1 + U) - ∏_h U_h (1 + U_h)` is the mirror residual of the digit
vector of `c` at cycle `j`, which the paper writes `P_{e^{(j)}}` (§4)
(`OneHotMirror.batchedResidual_eq_zero_iff`). The memory stages and `reduce.cycles` test the
claim `Q_c(r₃, ·) = 0` at the cycle point `r₃` that the rounds of `router.cycles` draw. This
file writes that claim as a side family of the router batch (`Batch.Side`): polynomials in the
cycle variables alone, so that the rounds bind them.

For each chunk `c` and each digit monomial `s`, the side polynomial `h_{c,s}(Y)` is the
multilinear extension in the `t = log T` cycle variables of `j ↦ [U^s] M_{c,j}`, the coefficient
of `U^s` in the cycle residual. Then:

* every `h_{c,s}` is the zero polynomial exactly when every chunk is one-hot
  (`cycleMirrorCoeff_eq_zero_iff`);
* every `h_{c,s}` vanishes at `r₃` exactly when every `Q_c(r₃, ·)` is the zero polynomial in the
  digit variables (`forall_eval_cycleMirrorCoeff_iff`), the claim `ChunkMirrorsRestricted`. It
  gives the restricted claims `RamMirrorRestricted` and `BytecodeMirrorRestricted` of the memory
  stages, and `Q_c(r₃, u) = 0` at every digit point `u`.

The side polynomials are multilinear, so each round of `router.cycles`, of degree five, charges
them no added error.

## Main definitions

* `MirrorMonomialOf`, `MirrorMonomial`: a chunk and a monomial in its digit variables, the index
  of the side family.
* `cycleMirrorCoeff`: the side polynomial `h_{c,s}`.
* `ChunkMirrorsRestricted`: every batched mirror residual vanishes at `r₃`.

## Main statements

* `cycleMirrorCoeff_eq_zero_iff`: the side claim is that every chunk is one-hot.
* `forall_eval_cycleMirrorCoeff_iff`: the side output claim is `ChunkMirrorsRestricted`.
* `ChunkMirrorsRestricted.ram`, `ChunkMirrorsRestricted.bytecode`,
  `ChunkMirrorsRestricted.eval_eq_zero`: what the memory stages and `reduce.cycles` read of it.

## Implementation notes

The family covers every chunk, while Rust tests the chunks of more than one bit
(`crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks`, lines 699-706). The side
family is a device of the proof, not of the verifier, which it leaves unchanged; the claim that
every chunk is one-hot is the honest prover's, and it lets the side output claim give the mirror
identity of every chunk at every digit point, whatever the digit point that `reduce.cycles`
reads.

## References

* `crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic` (lines 69-71):
  the summand of the mirror identity.
* `crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::Output::r_3` (lines 93-96):
  `r₃` is the point of the rounds of `router.cycles`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial CoreDefinitions
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier
open BinaryJoltQed.Verifier.Transcript (F128)

variable {L : StageLayout} {widths : Layout.ChunkWidths}

variable (widths) in
/-- A chunk `c` of the chunk partition `widths` and a monomial `U^s` in its `k_c` digit
variables. -/
abbrev MirrorMonomialOf : Type :=
  Σ c : Fin (Layout.constraintChunks widths).length,
    Fin ((Layout.constraintChunks widths)[c]).2 →₀ ℕ

variable (L) in
/-- **The index of the mirror side family**: a chunk `c` of the address layout and a monomial
`U^s` in its `k_c` digit variables. -/
abbrev MirrorMonomial : Type := MirrorMonomialOf L.widths

/-- **The side polynomial `h_{c,s}`** of the witness `bits`: the multilinear extension in the
cycle variables of `j ↦ [U^s] M_{c,j}`, the coefficient of the digit monomial `s` in the mirror
residual of chunk `c` at cycle `j`. The row exponent `n` and the chunk widths are read off the
table and the index, which carry the layout's at every use. -/
def cycleMirrorCoeff {n : ℕ} (bits : Fin (2 ^ n) → Fin 256 → Bool)
    (i : MirrorMonomialOf widths) :
    MvPolynomial (Fin n) F128 :=
  MLE fun j =>
    (OneHotMirror.mirrorResidual (mirrorFamily widths (bitsField bits) i.1 j)).coeff i.2

variable (L) in
/-- **The batched mirror residual of every chunk vanishes at `r₃`**: for each chunk `c`,
`Q_c(r₃, ·)`, the residual with its cycle variables set to `r₃`, is the zero polynomial in the
digit variables. -/
def ChunkMirrorsRestricted {n : ℕ} (r₃ : Fin n → F128) (bits : Fin (2 ^ n) → Fin 256 → Bool) :
    Prop :=
  ∀ c, bind₁ (Sum.elim (C ∘ r₃) X)
    (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)) = 0

/-- A batched residual with its cycle variables set to `r` is `∑_j eq(r, j) M_j`. -/
private theorem bind₁_batchedResidual {m k : ℕ} (e : (Fin m → Fin 2) → (Fin k → Fin 2) → F128)
    (r : Fin m → F128) :
    bind₁ (Sum.elim (C ∘ r) X) (OneHotMirror.batchedResidual e) =
      ∑ j, C (eqGenerator F128 m r j) * OneHotMirror.mirrorResidual (e j) := by
  simp only [← aeval_eq_bind₁, OneHotMirror.batchedResidual, map_sum, map_mul, aeval_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_X_left_apply, aeval_C_comp_left,
    eqGenerator_eq_eval]
  rfl

/-- **`h_{c,s}(r)` is the coefficient of `U^s` in `Q_c(r, ·)`**: both are `∑_j eq(r, j) [U^s]
M_{c,j}`. -/
theorem eval_cycleMirrorCoeff {n : ℕ} (bits : Fin (2 ^ n) → Fin 256 → Bool)
    (i : MirrorMonomialOf widths) (r : Fin n → F128) :
    eval r (cycleMirrorCoeff bits i) = (bind₁ (Sum.elim (C ∘ r) X)
      (OneHotMirror.batchedResidual (mirrorFamily widths (bitsField bits) i.1))).coeff
        i.2 := by
  rw [bind₁_batchedResidual, coeff_sum, cycleMirrorCoeff, MLE_eval]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, eqGenerator_eq_eval]; rfl

/-- **The side output claim is `ChunkMirrorsRestricted`**: every `h_{c,s}` vanishes at `r`
exactly when every `Q_c(r, ·)` is the zero polynomial, since `h_{c,s}(r)` is its coefficient of
`U^s`. -/
theorem forall_eval_cycleMirrorCoeff_iff {n : ℕ} (bits : Fin (2 ^ n) → Fin 256 → Bool)
    (r : Fin n → F128) :
    (∀ i : MirrorMonomial L, eval r (cycleMirrorCoeff bits i) = 0) ↔
      ChunkMirrorsRestricted L r bits := by
  simp only [eval_cycleMirrorCoeff, ChunkMirrorsRestricted, Sigma.forall, MvPolynomial.ext_iff,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- **The side claim is that every chunk is one-hot**: every `h_{c,s}` is the zero polynomial
exactly when every cycle residual `M_{c,j}` is, which holds exactly when the digit vector of
every chunk at every cycle is an indicator (`OneHotMirror.mirror_iff`). -/
theorem cycleMirrorCoeff_eq_zero_iff {n : ℕ} (bits : Fin (2 ^ n) → Fin 256 → Bool) :
    (∀ i : MirrorMonomial L, cycleMirrorCoeff bits i = 0) ↔
      ChunksOneHot L.widths (bitsField bits) := by
  rw [chunksOneHot_iff_mirrorResidual]
  refine Sigma.forall.trans (forall_congr' fun c => ?_)
  simp only [cycleMirrorCoeff, MLE_eq_zero_iff, OneHotMirror.batchedResidual_eq_zero_iff]
  rw [forall_comm]
  refine forall_congr' fun j => ?_
  rw [← OneHotMirror.mirror_iff, ← sub_eq_zero]
  simp only [OneHotMirror.mirrorResidual, MvPolynomial.ext_iff, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- **Each side polynomial is multilinear** in the cycle variables. -/
theorem degreeOf_cycleMirrorCoeff_le {n : ℕ} (bits : Fin (2 ^ n) → Fin 256 → Bool)
    (i : MirrorMonomialOf widths) (k : Fin n) : (cycleMirrorCoeff bits i).degreeOf k ≤ 1 :=
  MLE_degreeOf _ k

variable {r₃ : Fin L.logT → F128} {bits : L.BitTable}

/-- **The restricted RAM mirror claim of `memory.read`** holds when every chunk's residual
vanishes at `r₃`. -/
theorem ChunkMirrorsRestricted.ram (h : ChunkMirrorsRestricted L r₃ bits) :
    RamMirrorRestricted L r₃ bits :=
  fun c _ => h c

/-- **The restricted bytecode mirror claim of `memory.bytecode`** holds when every chunk's
residual vanishes at `r₃`. -/
theorem ChunkMirrorsRestricted.bytecode (h : ChunkMirrorsRestricted L r₃ bits) :
    BytecodeMirrorRestricted L r₃ bits :=
  fun c _ => h c

/-- **The residual of a chunk vanishes at `r₃` and every digit point `u`**: `Q_c(r₃, u)` is
`Q_c(r₃, ·)` read at `u`. -/
theorem ChunkMirrorsRestricted.eval_eq_zero (h : ChunkMirrorsRestricted L r₃ bits)
    (c : Fin (Layout.constraintChunks L.widths).length)
    (u : Fin ((Layout.constraintChunks L.widths)[c]).2 → F128) :
    eval (Sum.elim r₃ u)
      (OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c)) = 0 := by
  have point : (fun i => aeval u (Sum.elim (C ∘ r₃) X i)) = Sum.elim r₃ u :=
    funext fun i => by cases i <;> simp
  have zero := congrArg (aeval u) (h c)
  rw [aeval_bind₁, point, map_zero] at zero
  exact zero

end BinaryJoltQed.Piop.Stages
