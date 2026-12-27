import BinaryJoltQed.Piop.Stages.Cycles.Reduce
import BinaryJoltQed.Piop.Stages.Cycles.Tables
import BinaryJoltQed.Piop.Stages.Memory.Mirror

/-!
# The mirror identities of `reduce.cycles`

`reduce.cycles` tests that the one-hot chunks are well formed through one mirror identity per
chunk `c` of the mirror set, `∑_j eq(r₃, j) Chunk_c(u_c, j) Flip_c(u_c, j) = ∏_p u_{c,p}
(1 + u_{c,p})`, a field of `CycleInputClaims`. `memory.read` states its claim about the RAM
chunks in another form: the batched one-hot mirror residual of each RAM chunk of
`ramMirrorChunks` vanishes at `r₃` and the chunk's slice of `a_ram` (`RamMirrorPending`). This
file proves that the two forms agree: each identity is the vanishing of the chunk's residual at
`(r₃, u_c)`, since in characteristic two the residual there is the left side minus the right
side; and the digit point `u_c` of a RAM chunk is its slice of `a_ram`.

The residual term at `r₃`: a chunk that is not one-hot at some cycle has a nonzero batched
residual, multilinear in the `t = log T` cycle variables, so with its cycle variables set to a
uniform `r₃` it is still nonzero except with probability at most `t / |F|`
(`prob_fixedMirror_eq_zero_le`). Then `RamMirrorRestricted`, the claim that `memory.read`
reduces to `RamMirrorPending`, fails. The bound is per chunk, and one bad chunk is enough. In the
protocol `r₃` is the point of the `t` rounds of `router.cycles`, which carries the mirror
residuals as deferred residuals (`Router.Cycles.RouterCyclesCarriesProtectedAndMirrorResiduals`)
and charges `1 / |F|` in each round within its round error `5 / |F|`, so no error changes. The
bound holds for the restricted claim, not for the pending claim at a fixed `a_ram`: a residual
can vanish at `(r₃, a_c)` for every `r₃` when every cycle residual vanishes at `a_c`.

## Main statements

* `mirrorSum_eq_iff`: a mirror identity is the vanishing of the chunk's mirror residual.
* `ramMirror_iff_pending`: the mirror identities of the RAM chunks of `ramMirrorChunks` are the
  claim `RamMirrorPending`, when `Bits₀` is the committed bit table.
* `prob_fixedMirror_eq_zero_le`: a nonzero batched residual vanishes at a uniform cycle point
  with probability at most `t / |F|`.
* `prob_ramMirrorRestricted_le`: if a tested RAM chunk is not one-hot, `RamMirrorRestricted`
  holds at a uniform `r₃` with probability at most `t / |F|`.

## References

* `crates/binary-jolt-verifier/src/claims/chunk_mirror.rs::ChunkMirrorSymbolic` (lines 69-71):
  the summand of the identity.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror`
  (`new_shared`, lines 50-95): the digit point of a RAM chunk is its slice of `a_ram`.
* `crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::Output::r_3` (lines 93-96):
  `r₃` is the point of the rounds of `router.cycles`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)
  (shape : CycleBatchShape L)

/-- **The `k`-th mirror identity of `CycleInputClaims` is the vanishing of the mirror residual**:
`mirrorSum = ∏_p u_{c,p} (1 + u_{c,p})` holds for the `k`-th chunk `c` of the mirror set exactly
when the batched one-hot mirror residual of `c` on `Bits₀` vanishes at `(r₃, u_c)`
(`mirrorIdentity_iff_eval_residual`). -/
theorem mirrorSum_eq_iff (x : CycleInput view shape) (d : O.Data)
    (k : Fin shape.mirror.chunks.card) :
    (mirrorSum view shape x d k = ∏ p, digitPoint x.base (mirrorIndex shape.mirror k) p *
        (1 + digitPoint x.base (mirrorIndex shape.mirror k) p)) ↔
      MvPolynomial.eval
        (Sum.elim (pointOf x.base.r₃) (digitPoint x.base (mirrorIndex shape.mirror k)))
        (OneHotMirror.batchedResidual (mirrorFamily L.widths (tableBits view d)
          (mirrorIndex shape.mirror k))) = 0 :=
  mirrorIdentity_iff_eval_residual L.widths (tableBits view d) _ _ _

/-- The digit point of a RAM chunk is its slice of `a_ram`. -/
private theorem digitPoint_eq_ramAddressSlice (record : CycleRecord L)
    (c : Fin (Layout.constraintChunks L.widths).length) (ram : IsRamChunk L c) :
    digitPoint record c = ramAddressSlice L c (pointOf record.aRam) := by
  obtain ⟨lo, hi⟩ := ram
  obtain ⟨i, rfl⟩ : ∃ i, ramChunk L.widths i = c :=
    ⟨⟨c.val - L.widths.bytecode.length, by omega⟩, Fin.ext (Nat.add_sub_of_le lo)⟩
  funext h
  rw [digitPoint_ramChunk]
  simp only [ramAddressSlice, EvalContext.coord, ramChunk, Nat.add_sub_cancel_left]

/-- Each chunk of `ramMirrorChunks` is a chunk of the mirror set, since it is wider than one bit. -/
private theorem exists_mirrorIndex (c : Fin (Layout.constraintChunks L.widths).length)
    (hc : c ∈ ramMirrorChunks L) : ∃ k, mirrorIndex shape.mirror k = c := by
  have wide := (List.mem_filter.mp (List.mem_filter.mp hc).1).2
  have mem : c ∈ shape.mirror.chunks := by
    by_contra out
    exact absurd (shape.mirror.digitWidth_eq_one_of_not_mem c out) (bne_iff_ne.mp wide)
  have range : c ∈ Set.range (mirrorIndex shape.mirror) := by
    simpa only [mirrorIndex, Finset.range_orderEmbOfFin, Finset.mem_coe] using mem
  exact range

/-- **The RAM mirror identities are the claim `RamMirrorPending`.** When `Bits₀` is the
committed bit table `bits` read as field elements, the mirror identities of the RAM chunks of
`ramMirrorChunks` hold exactly when the claim `RamMirrorPending` that `memory.read` leaves holds at
`r₃` and `a_ram`: the digit point of each such chunk is its slice of `a_ram`, and the chunk is in
the mirror set because it is wider than one bit. -/
theorem ramMirror_iff_pending (x : CycleInput view shape) (d : O.Data) (bits : L.BitTable)
    (hbits : tableBits view d = (bitsField bits)) :
    (∀ k, mirrorIndex shape.mirror k ∈ ramMirrorChunks L →
        mirrorSum view shape x d k = ∏ p, digitPoint x.base (mirrorIndex shape.mirror k) p *
          (1 + digitPoint x.base (mirrorIndex shape.mirror k) p)) ↔
      RamMirrorPending L (pointOf x.base.r₃) (pointOf x.base.aRam) bits := by
  constructor
  · intro h c hc
    obtain ⟨k, rfl⟩ := exists_mirrorIndex shape c hc
    have residual := (mirrorSum_eq_iff view shape x d k).1 (h k hc)
    rwa [hbits, digitPoint_eq_ramAddressSlice x.base _ (isRamChunk_of_mem_ramMirrorChunks _ hc)]
      at residual
  · intro h k hk
    refine (mirrorSum_eq_iff view shape x d k).2 ?_
    rw [hbits, digitPoint_eq_ramAddressSlice x.base _ (isRamChunk_of_mem_ramMirrorChunks _ hk)]
    exact h _ hk

/-! ## The draw of `r₃` -/

section Draw

open MvPolynomial OracleComp CoreDefinitions
open scoped ENNReal

/-- A batched residual with its cycle variables set to `r` is the combination
`∑_j eq(r, j) M_j` of the cycle residuals `M_j = A_j(u) A_j(1 + u) - target(u)`. -/
private theorem fixedMirror_eq_sum {m k : ℕ} (e : (Fin m → Fin 2) → (Fin k → Fin 2) → F128)
    (r : Fin m → F128) :
    bind₁ (Sum.elim (C ∘ r) X) (OneHotMirror.batchedResidual e) =
      ∑ j, C (eqGenerator F128 m r j) * OneHotMirror.mirrorResidual (e j) := by
  simp only [← aeval_eq_bind₁, OneHotMirror.batchedResidual, map_sum, map_mul, aeval_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_X_left_apply, aeval_C_comp_left,
    eqGenerator_eq_eval]
  rfl

/-- **A nonzero batched residual stays nonzero at a uniform cycle point, except with probability
at most `m / |F|`** (Schwartz–Zippel in the `m` cycle variables). The residual is multilinear in
the cycle variables (`OneHotMirror.degreeOf_batchedResidual_left_le`), so each coefficient of a
digit monomial is a multilinear polynomial of total degree at most `m` in them, and some
coefficient is nonzero. -/
theorem prob_fixedMirror_eq_zero_le {m k : ℕ}
    (e : (Fin m → Fin 2) → (Fin k → Fin 2) → F128) (h : OneHotMirror.batchedResidual e ≠ 0) :
    Pr{let r ← $ᵗ (Fin m → F128)}[
      bind₁ (Sum.elim (C ∘ r) X) (OneHotMirror.batchedResidual e) = 0] ≤
      (m : ℝ≥0∞) / Fintype.card F128 := by
  obtain ⟨j, hj⟩ : ∃ j, OneHotMirror.mirrorResidual (e j) ≠ 0 := by
    by_contra! zero
    exact h (Finset.sum_eq_zero fun j _ => by rw [zero j, map_zero, mul_zero])
  obtain ⟨s, hs⟩ := ne_zero_iff.mp hj
  let v : (Fin m → Fin 2) → F128 := fun j => (OneHotMirror.mirrorResidual (e j)).coeff s
  have nonzero : v ≠ 0 := fun zero => hs (congrFun zero j)
  refine (prEvent_mono _ _ _ fun r zero => ?_).trans
    (prob_dotProduct_eqGenerator_eq_zero_le v nonzero)
  have value : (bind₁ (Sum.elim (C ∘ r) X) (OneHotMirror.batchedResidual e)).coeff s = 0 := by
    rw [zero]
    rfl
  rw [fixedMirror_eq_sum, MvPolynomial.coeff_sum] at value
  simpa only [MvPolynomial.coeff_C_mul, dotProduct] using value

/-- **A RAM chunk that is not one-hot passes the restricted mirror claim at `r₃` with probability
at most `t / |F|`**, for a uniform `r₃` of `t = log T` coordinates. If some tested RAM chunk has a
cycle whose digit vector is not an indicator, its batched residual is nonzero
(`OneHotMirror.batchedResidual_eq_zero_iff`), and `RamMirrorRestricted` needs it to vanish at
`r₃` (`prob_fixedMirror_eq_zero_le`); one bad chunk suffices, so the bound does not grow with the
number of chunks. `memory.read` reduces `RamMirrorRestricted` to `RamMirrorPending`, which
`ramMirror_iff_pending` identifies with the mirror identities of `reduce.cycles`.

In the protocol `r₃` is not one uniform draw: it is the point of the `t` rounds of
`router.cycles`, which carries the mirror residuals as its side family `routerMirrorSide` and
charges `1 / |F|` per round within its round error (`routerCyclesStage_cert`). -/
theorem prob_ramMirrorRestricted_le (bits : L.BitTable)
    (bad : ¬ ∀ c ∈ ramMirrorChunks L,
      OneHotMirror.batchedResidual (mirrorFamily L.widths (bitsField bits) c) = 0) :
    Pr{let r₃ ← $ᵗ (Fin L.logT → F128)}[RamMirrorRestricted L r₃ bits] ≤
      (L.logT : ℝ≥0∞) / Fintype.card F128 := by
  obtain ⟨c, hc⟩ := not_forall.mp bad
  obtain ⟨mem, h⟩ := Classical.not_imp.mp hc
  exact (prEvent_mono _ _ _ fun _ holds => holds c mem).trans (prob_fixedMirror_eq_zero_le _ h)

end Draw

end BinaryJoltQed.Piop.Stages
