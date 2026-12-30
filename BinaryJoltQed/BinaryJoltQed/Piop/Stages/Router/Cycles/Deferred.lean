import BinaryJoltQed.Piop.Stages.Keeps
import BinaryJoltQed.Piop.Stages.Router.Slots.Deferred
import BinaryJoltQed.Piop.Stages.Router.ToCycles

/-!
# `router.cycles` with the claims it binds at its cycle point

Three claims about the committed witness reach the verifier only through tables read at the
cycle point `r₃` that the rounds of `router.cycles` draw:

* the address chunks are one-hot: the batched mirror residual `Q_c(r₃, ·)` (the notation of
  `routerMirrorSide`) of each RAM and bytecode chunk of more than one bit is the zero polynomial
  in its digit variables (`RamMirrorRestricted`, `BytecodeMirrorRestricted`);
* no store changes a protected word: the protected-write residual `P(p, r₃)` vanishes at the bit
  point `p = x_{0:6}` (the claim `protectedWrites` of `memory.read`);
* the position chunks are one-hot: the batched mirror residual of `Pos_δ` vanishes at
  `(r₃, x_{6+3δ : 9+3δ})` (`PosMirrorAtCycle`).

`router.slots` already bound the last two at `x` (`ProtectedAtSlot`, `PosMirrorAtSlot`): for
fixed `x` each is a table on the cycles that is zero. The claim that the table is zero is bound
while `r₃` is drawn: its multilinear extension in the cycle variables is a side family of the
router batch (`Batch.Side`), which `Batch.stageWithSide` turns into the claim that it vanishes at
`r₃`. The address side family is the mirror side family of `router.cycles` (`routerMirrorSide`)
restricted to the chunks of more than one bit, which `reduce.cycles` tests. All three families
are multilinear, below the degree five of the rounds, so they add no error.

Two more claims, `EntryAt` and `OutputsAt`, read only `x`. The rounds of `router.cycles` pass `x`
on unchanged, so these claims pass beside the stage (`Stage.besideKept`).

The stage `routerCyclesDeferredStage` runs the script of `routerCyclesStage`
(`routerCyclesDeferredStage_script`). The block `routerCycles` writes it as follows
(`routerCycles_eq_script`), with `B = routerCyclesBatch admitted bitsOf`. The code writes the
terminal check as `B.Terminal c e.point β e.value v`, which is the equation shown
(`eval_routerCycles`, as in `Router/Cycles.lean`):

```
protocol
  input c
  verifier sends challenge β : LaneRouter → F128
  run e, oracles o ← fun _ => sumcheckWithSchedule (B.combinedPoly c β) B.degree
    ⟨B.combinedClaim c β⟩
  prover sends v : Values := routerOpenings (bitsOf o) c.x e.point
  verifier checks "terminal" : e.value = ∑ ρ, β_ρ · routerTerm c e.point v ρ
  output ⟨c.x, e.point, v⟩, oracles o
```

The verifier draws `β_ρ` for each router, the `t = log T` rounds of degree five reduce
`∑_ρ β_ρ Fold_ρ` to `v'` at the cycle point `r₃`, the prover sends the 18 factor values `v`, and
the verifier checks `v' = eq(r₁, r₃) · ∑_ρ β_ρ Source_ρ Select_ρ` (`eval_routerCycles`). The side families
add no line. The error is that of `router.cycles`, `(5t + 1) / |F|`. The input claims are the fold
claims, `AddressChunksOneHot`, and `ProtectedAtSlot`, `PosMirrorAtSlot`, `EntryAt`, `OutputsAt`
at `x`. The output claims, at the slot point `x` and the cycle point `r₃`, are the openings of the
router factors, the restricted address mirror claims, `P(x_{0:6}, r₃) = 0`, the position mirror
claims, and `EntryAt`, `OutputsAt` at `x`: the claims about the witness that the tail reads at
these points.

As in `Router/Slots/DeferredDefs.lean`, a *deferred* claim is one that Rust tests only after the
stage that draws its point: the stage binds it at its point, no later stage of the front chain
checks it, and so the input claims of the chain must carry it. The side families of this file
bind the deferred claims at `r₃`.

`ChunksOneHot` splits into the claims bound here and in `router.slots`
(`chunksOneHot_iff_pos_and_address`): a chunk of one bit is one-hot on every bit table, so the
chunks that Rust does not test hold by themselves. The front chain `spartan.outer`, then
`router.slots`, then `router.cycles`, with the side families of `Router/Slots/Deferred.lean` and
of this file, is certified under the
address one-hot claim (`frontChain_cert`).

## Main definitions

* `AddressChunksOneHot`: the tested RAM and bytecode chunks are one-hot.
* `protectedCyclePoly`, `posMirrorCyclePoly`: the protected-write and position mirror tables at
  `x` as polynomials in the cycle variables.
* `PosMirrorAtCycle`: the batched mirror residuals of `Pos₀`, `Pos₁` vanish at
  `(r₃, x_{6+3δ : 9+3δ})`.
* `addressMirrorSide`, `protectedCycleSide`, `posMirrorCycleSide`, `cyclesDeferredSide`: the side
  families.
* `routerCyclesDeferredStage`: `router.cycles` with the side families, beside `EntryAt` and
  `OutputsAt`.
* `frontChain`: `spartan.outer`, `router.slots` and `router.cycles` with the claims that
  `router.slots` binds at `x` and `router.cycles` binds at `r₃`.

## Main statements

* `addressMirrorSide_zero_iff`, `protectedCycleSide_zero_iff`, `posMirrorCycleSide_zero_iff`,
  `cyclesDeferredSide_zero_iff`: the side polynomials are zero exactly when the claims hold.
* `eval_protectedCyclePoly`, `posMirrorAtCycle_iff_eval`: what the side polynomials say at `r₃`.
* `protectedCyclePoly_eq_zero_iff`, `posMirrorCyclePoly_eq_zero_iff`: the polynomials in the
  cycle variables are zero exactly when the claims at `x` hold.
* `cyclesDeferredSide_keeps`: the batch passes `x` on.
* `routerCyclesDeferredStage_script`, `routerCyclesDeferredStage_errBound`,
  `routerCyclesDeferredStage_pre`, `routerCyclesDeferredStage_post`,
  `routerCyclesDeferredStage_cert`.
* `chunksOneHot_iff_pos_and_address`: the split of `ChunksOneHot`.
* `routerCyclesDeferredStage_pre_iff_slots_post`, `frontChain_pre`, `frontChain_cert`: the seam
  from `router.slots` and the certificate of the chain.

## Implementation notes

Rust tests the three claims after `router.cycles`. `reduce.cycles` tests the mirror identities of
the chunks of more than one bit (`crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks`,
lines 699-706), at the cycle point `r₃` and, for `Pos₀` and `Pos₁`, at the digit points that it
slices from `x`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`,
lines 67-77). `memory.read` folds the protected writes at `(x_{0:6}, r₃)` into its RAM claim with
the coefficient `γ_p`
(`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`,
lines 158-216). The side families add no message and no check: the verifier is that of
`router.cycles`.

## References

* `sections/04_piop.tex` of the paper, subsection "Routers" (`sec:piop-routers`), and the one-hot
  mirror identity of §4.
* `crates/binary-jolt-verifier/src/stages/router/cycles/verify.rs::Output::r_3` (lines 93-96):
  `r₃` is the point of the rounds of `router.cycles`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-! ## Reading lemmas -/

section Reading

/-- A batched mirror residual read at `(r, u)` is the extension in the cycle variables, at `r`,
of the cycle residuals read at `u`. -/
private theorem eval_batchedResidual_eq_eval_MLE {m k : ℕ}
    (e : (Fin m → Fin 2) → (Fin k → Fin 2) → F128) (r : Fin m → F128) (u : Fin k → F128) :
    eval (Sum.elim r u) (OneHotMirror.batchedResidual e) =
      eval r (MLE fun j => eval u (OneHotMirror.mirrorResidual (e j))) := by
  simp only [OneHotMirror.batchedResidual, MLE_eval, eval_sum, eval_mul, eval_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr, eqTilde]

/-- Reading a two-part table at `a` and then at `r` is its two-part extension at `(a, r)`. -/
private theorem mleAt_mleAt_twoPartValue {m n : ℕ} (r : Fin n → F128) (a : Fin m → F128)
    (F : Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    (mleAt r fun j => mleAt a fun i => F i j) = twoPartValue a r F := by
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- **A chunk of one bit is one-hot on a bit table**: its stored indicator `e₁` is `0` or `1`,
and its restored digit zero is `1 + e₁`, so exactly one of the two is `1`. -/
private theorem restoredEntry_oneHot_of_width_one {T : ℕ} (b : Fin T → Fin 256 → Bool)
    (col : ℕ → ℕ) {k : ℕ} (hk : k = 1) (j : Fin T) :
    ∃ v : Fin (2 ^ k), ∀ w : Fin (2 ^ k),
      Tables.restoredEntry (fun j y => (Tables.ofBool (b j y) : F128)) col k w j =
        if w = v then 1 else 0 := by
  subst hk
  have bit : Tables.column (fun j y => (Tables.ofBool (b j y) : F128)) j (col 1) = 0 ∨
      Tables.column (fun j y => (Tables.ofBool (b j y) : F128)) j (col 1) = 1 := by
    unfold Tables.column Tables.ofBool
    split_ifs <;> simp
  rcases bit with h | h
  · exact ⟨0, fun w => by fin_cases w <;> simp [Tables.restoredEntry, h]⟩
  · exact ⟨1, fun w => by
      fin_cases w <;> simp [Tables.restoredEntry, h, CharTwo.add_self_eq_zero]⟩

end Reading

variable (admitted : Admitted)

/-! ## The address chunks -/

section Address

variable {admitted}

/-- **The mirror side polynomials of one chunk are zero exactly when the chunk is one-hot**: the
per-chunk form of `cycleMirrorCoeff_eq_zero_iff`. -/
private theorem cycleMirrorCoeff_chunk_zero_iff (bits : BitTable admitted)
    (c : Fin (Layout.constraintChunks admitted.widths).length) :
    (∀ s, cycleMirrorCoeff bits ⟨c, s⟩ = 0) ↔ ∀ j, ∃ v, ∀ w,
      Tables.mirrorChunk admitted.widths (fieldTable bits) c w j = if w = v then 1 else 0 := by
  simp only [cycleMirrorCoeff, MLE_eq_zero_iff, bitsField_eq_fieldTable]
  rw [forall_comm]
  refine (forall_congr' fun j => (?_ : _ ↔ ∃ u,
    mirrorFamily admitted.widths (fieldTable bits) c j = OneHotMirror.indicator u)).trans
      ⟨fun h j => ?_, fun h j => ?_⟩
  · rw [← OneHotMirror.mirror_iff, ← sub_eq_zero]
    simp only [OneHotMirror.mirrorResidual, MvPolynomial.ext_iff, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  · obtain ⟨u, hu⟩ := h (finFunctionFinEquiv.symm j)
    refine ⟨finFunctionFinEquiv u, fun w => ?_⟩
    have := congrFun hu (finFunctionFinEquiv.symm w)
    simpa [mirrorFamily, OneHotMirror.indicator, Equiv.symm_apply_eq] using this
  · obtain ⟨v, hv⟩ := h (finFunctionFinEquiv j)
    refine ⟨finFunctionFinEquiv.symm v, funext fun w => ?_⟩
    simp [mirrorFamily, OneHotMirror.indicator, hv, Equiv.eq_symm_apply]

/-- A bytecode or RAM chunk that Rust does not test has a one-bit digit. -/
private theorem width_eq_one_of_untested (c : Fin (Layout.constraintChunks admitted.widths).length)
    (hc : c.val < admitted.widths.bytecode.length + admitted.widths.ram.length)
    (hr : c ∉ ramMirrorChunks admitted) (hb : c ∉ bytecodeMirrorChunks admitted) :
    ((Layout.constraintChunks admitted.widths)[c]).2 = 1 := by
  by_contra hw
  have hmem : c ∈ certifiedIndices (Layout.constraintChunks admitted.widths) :=
    List.mem_filter.mpr ⟨List.mem_finRange c, bne_iff_ne.mpr hw⟩
  by_cases hbc : c.val < admitted.widths.bytecode.length
  · exact hb (List.mem_filter.mpr ⟨hmem, decide_eq_true hbc⟩)
  · exact hr (List.mem_filter.mpr
      ⟨hmem, decide_eq_true (show IsRamChunk admitted c from ⟨Nat.le_of_not_lt hbc, hc⟩)⟩)

/-- A chunk past the bytecode and RAM chunks is a position chunk. -/
private theorem eq_positionChunk (c : Fin (Layout.constraintChunks admitted.widths).length)
    (hc : ¬c.val < admitted.widths.bytecode.length + admitted.widths.ram.length) :
    ∃ δ, c = positionChunk admitted.widths δ := by
  have len := Batches.length_constraintChunks admitted.widths
  have := c.isLt
  refine ⟨⟨c.val - (admitted.widths.bytecode.length + admitted.widths.ram.length), by omega⟩,
    Fin.ext ?_⟩
  simp only [positionChunk, Layout.bytecodeChunks, Layout.ramChunks, List.length_map,
    List.length_finRange]
  omega

end Address

/-- **The tested address chunks are one-hot**: at every cycle `j`, the restored digit vector of
each RAM and bytecode chunk of more than one bit (`ramMirrorChunks`, `bytecodeMirrorChunks`) is
the indicator vector of one digit. This is the part of `ChunksOneHot` that `reduce.cycles` tests
at `r₃` and its address points `a_bc`, `a_ram`
(`crates/binary-jolt-arith/src/layout.rs::Layout::certified_chunks`, lines 699-706). -/
def AddressChunksOneHot (bits : BitTable admitted) : Prop :=
  ∀ c, c ∈ ramMirrorChunks admitted ∨ c ∈ bytecodeMirrorChunks admitted → ∀ j, ∃ v, ∀ w,
    Tables.mirrorChunk admitted.widths (fieldTable bits) c w j = if w = v then 1 else 0

/-- **The batched mirror residuals of the position chunks vanish at `(r₃, x_{6+3δ : 9+3δ})`**:
the mirror identity of `Pos_δ` that `reduce.cycles` tests at the digit point sliced from the slot
point `x`. -/
def PosMirrorAtCycle (x : Fin 17 → F128) (r₃ : Fin admitted.logT → F128)
    (bits : BitTable admitted) : Prop :=
  ∀ δ : Fin 2, eval (Sum.elim r₃ (slice x (6 + 3 * δ.val) _))
    (OneHotMirror.batchedResidual
      (mirrorFamily admitted.widths (fieldTable bits) (positionChunk admitted.widths δ))) = 0

/-- **`ChunksOneHot` is the one-hot claim of the position chunks and of the tested address
chunks.** Every chunk is a position chunk, a tested address chunk, or an address chunk of one
bit, and a chunk of one bit is one-hot on every bit table: its restored digit zero is one plus
its stored bit. -/
theorem chunksOneHot_iff_pos_and_address (bits : BitTable admitted) :
    ChunksOneHot admitted.widths (fieldTable bits) ↔
      PosChunksOneHot admitted bits ∧ AddressChunksOneHot admitted bits := by
  refine ⟨fun h => ⟨fun δ => h _, fun c _ => h c⟩, fun ⟨hp, ha⟩ c => ?_⟩
  by_cases tested : c ∈ ramMirrorChunks admitted ∨ c ∈ bytecodeMirrorChunks admitted
  · exact ha c tested
  by_cases hc : c.val < admitted.widths.bytecode.length + admitted.widths.ram.length
  · rw [not_or] at tested
    exact restoredEntry_oneHot_of_width_one bits _
      (width_eq_one_of_untested c hc tested.1 tested.2)
  · obtain ⟨δ, rfl⟩ := eq_positionChunk c hc
    exact hp δ

/-- **The index of the address mirror side family**: a monomial of the mirror side family whose
chunk is a tested RAM or bytecode chunk. -/
abbrev AddressMirrorMonomial : Type :=
  {i : MirrorMonomial admitted // i.1 ∈ ramMirrorChunks admitted ∨
    i.1 ∈ bytecodeMirrorChunks admitted}

/-! ## The side polynomials -/

section Polys

variable {admitted}

/-- **The address mirror side polynomials vanish at `r` exactly when the restricted address
mirror claims hold at `r`**: `h_{c,s}(r)` is the coefficient of `U^s` in `Q_c(r, ·)` (the
notation of `routerMirrorSide`). -/
private theorem addressMirror_post_iff (bits : BitTable admitted) (r : Fin admitted.logT → F128) :
    RamMirrorRestricted admitted r bits ∧ BytecodeMirrorRestricted admitted r bits ↔
      ∀ i : AddressMirrorMonomial admitted, eval r (cycleMirrorCoeff bits i.1) = 0 := by
  refine ⟨fun ⟨hr, hb⟩ i => ?_, fun h => ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · rw [eval_cycleMirrorCoeff]
    rcases i.2 with hc | hc
    · rw [hr _ hc]
      rfl
    · rw [hb _ hc]
      rfl
  · exact MvPolynomial.ext _ _ fun s =>
      (eval_cycleMirrorCoeff bits ⟨c, s⟩ r).symm.trans (h ⟨⟨c, s⟩, .inl hc⟩)
  · exact MvPolynomial.ext _ _ fun s =>
      (eval_cycleMirrorCoeff bits ⟨c, s⟩ r).symm.trans (h ⟨⟨c, s⟩, .inr hc⟩)

/-- **The protected-write polynomial in the cycle variables**: the extension of
`j ↦ P(x_{0:6}, j)`, the protected-write residual read at the bit point of `x`. -/
def protectedCyclePoly (x : Fin 17 → F128) (bits : BitTable admitted) :
    MvPolynomial (Fin admitted.logT) F128 :=
  MLE fun j => mleAt (slice x 0 6) fun i => protectedResidual bits i (finFunctionFinEquiv j)

/-- The protected-write polynomial at `r` is `P(x_{0:6}, r)`. -/
theorem eval_protectedCyclePoly (x : Fin 17 → F128) (bits : BitTable admitted)
    (r : Fin admitted.logT → F128) :
    eval r (protectedCyclePoly x bits) = twoPartValue (slice x 0 6) r (protectedResidual bits) := by
  rw [protectedCyclePoly, eval_MLE]
  simp only [Equiv.apply_symm_apply]
  exact mleAt_mleAt_twoPartValue r _ _

/-- The protected-write polynomial is zero exactly when `ProtectedAtSlot` holds at `x`. -/
theorem protectedCyclePoly_eq_zero_iff (x : Fin 17 → F128) (bits : BitTable admitted) :
    protectedCyclePoly x bits = 0 ↔ ProtectedAtSlot admitted x bits := by
  rw [protectedCyclePoly, MLE_eq_zero_iff]
  refine ⟨fun h j => ?_, fun h j => h _⟩
  simpa only [Equiv.apply_symm_apply] using h (finFunctionFinEquiv.symm j)

/-- **The position mirror polynomial in the cycle variables**: the extension of
`j ↦ M_{δ,j}(x_{6+3δ : 9+3δ})`, the mirror residual of the digit vector of `Pos_δ` at cycle `j`
read at the digit point of `x`. -/
def posMirrorCyclePoly (x : Fin 17 → F128) (bits : BitTable admitted) (δ : Fin 2) :
    MvPolynomial (Fin admitted.logT) F128 :=
  MLE fun j => eval (slice x (6 + 3 * δ.val) _)
    (OneHotMirror.mirrorResidual
      (mirrorFamily admitted.widths (fieldTable bits) (positionChunk admitted.widths δ) j))

/-- The position mirror polynomials vanish at `r` exactly when `PosMirrorAtCycle` holds at
`(x, r)`. -/
theorem posMirrorAtCycle_iff_eval (x : Fin 17 → F128) (bits : BitTable admitted)
    (r : Fin admitted.logT → F128) :
    PosMirrorAtCycle admitted x r bits ↔ ∀ δ, eval r (posMirrorCyclePoly x bits δ) = 0 :=
  forall_congr' fun δ => by rw [eval_batchedResidual_eq_eval_MLE, posMirrorCyclePoly]

/-- The position mirror polynomials are zero exactly when `PosMirrorAtSlot` holds at `x`. -/
theorem posMirrorCyclePoly_eq_zero_iff (x : Fin 17 → F128) (bits : BitTable admitted) :
    (∀ δ, posMirrorCyclePoly x bits δ = 0) ↔ PosMirrorAtSlot admitted x bits := by
  simp only [posMirrorCyclePoly, MLE_eq_zero_iff]
  refine ⟨fun h δ j => h δ _, fun h δ j => ?_⟩
  simpa only [posDigits, Equiv.symm_apply_apply] using h δ (finFunctionFinEquiv j)

end Polys

/-! ## The side families -/

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The address mirror side family**: the mirror side polynomials `h_{c,s}` of
`routerMirrorSide` at the tested RAM and bytecode chunks. On the batch's output it says that the
batched mirror residual of each such chunk vanishes at `r₃`. -/
def addressMirrorSide :
    (routerCyclesBatch admitted bitsOf).Side (AddressMirrorMonomial admitted) where
  poly _ d i := cycleMirrorCoeff (bitsOf d) i.1
  degree_le _ d i k :=
    (degreeOf_cycleMirrorCoeff_le (bitsOf d) i.1 k).trans (by show 1 ≤ 5; omega)
  post y d := RamMirrorRestricted admitted y.r₃ (bitsOf d) ∧
    BytecodeMirrorRestricted admitted y.r₃ (bitsOf d)
  post_iff _ d r _ _ _ := addressMirror_post_iff (bitsOf d) r

/-- **The protected-write side family**: the protected-write polynomial in the cycle variables
(`protectedCyclePoly`). On the batch's output it says `P(x_{0:6}, r₃) = 0`, the claim
`protectedWrites` of `memory.read`. -/
def protectedCycleSide : (routerCyclesBatch admitted bitsOf).Side Unit where
  poly c d _ := protectedCyclePoly c.x (bitsOf d)
  degree_le _ _ _ k := (MLE_degreeOf _ k).trans (by show 1 ≤ 5; omega)
  post y d := twoPartValue (slice y.x 0 6) y.r₃ (protectedResidual (bitsOf d)) = 0
  post_iff c d r _ _ _ := ⟨fun h _ => (eval_protectedCyclePoly c.x (bitsOf d) r).trans h,
    fun h => (eval_protectedCyclePoly c.x (bitsOf d) r).symm.trans (h ())⟩

/-- **The position mirror side family**: for each chunk `Pos_δ`, the position mirror polynomial
in the cycle variables (`posMirrorCyclePoly`). On the batch's output it says `PosMirrorAtCycle`
at `(x, r₃)`. -/
def posMirrorCycleSide : (routerCyclesBatch admitted bitsOf).Side (Fin 2) where
  poly c d δ := posMirrorCyclePoly c.x (bitsOf d) δ
  degree_le _ _ _ k := (MLE_degreeOf _ k).trans (by show 1 ≤ 5; omega)
  post y d := PosMirrorAtCycle admitted y.x y.r₃ (bitsOf d)
  post_iff c d r _ _ _ := posMirrorAtCycle_iff_eval c.x (bitsOf d) r

/-- **The three side families as one**, in the order address chunks, protected writes, position
chunks. -/
def cyclesDeferredSide :
    (routerCyclesBatch admitted bitsOf).Side (AddressMirrorMonomial admitted ⊕ Unit ⊕ Fin 2) :=
  (addressMirrorSide admitted bitsOf).prod
    ((protectedCycleSide admitted bitsOf).prod (posMirrorCycleSide admitted bitsOf))

variable {admitted bitsOf}

/-- The address side polynomials are zero exactly when the tested address chunks are one-hot. -/
theorem addressMirrorSide_zero_iff (c : RouterCyclesInput admitted) (d : O.Data) :
    (∀ i, (addressMirrorSide admitted bitsOf).poly c d i = 0) ↔
      AddressChunksOneHot admitted (bitsOf d) :=
  ⟨fun h c' hc => (cycleMirrorCoeff_chunk_zero_iff (bitsOf d) c').mp fun s => h ⟨⟨c', s⟩, hc⟩,
    fun h i => (cycleMirrorCoeff_chunk_zero_iff (bitsOf d) i.1.1).mpr (h _ i.2) i.1.2⟩

/-- The protected-write side polynomial is zero exactly when `P(x_{0:6}, j) = 0` at every cycle
`j` (`ProtectedAtSlot`). -/
theorem protectedCycleSide_zero_iff (c : RouterCyclesInput admitted) (d : O.Data) :
    (∀ i, (protectedCycleSide admitted bitsOf).poly c d i = 0) ↔
      ProtectedAtSlot admitted c.x (bitsOf d) :=
  ⟨fun h => (protectedCyclePoly_eq_zero_iff c.x (bitsOf d)).mp (h ()),
    fun h _ => (protectedCyclePoly_eq_zero_iff c.x (bitsOf d)).mpr h⟩

/-- The position side polynomials are zero exactly when every cycle residual of `Pos₀`, `Pos₁`
vanishes at `x_{6+3δ : 9+3δ}` (`PosMirrorAtSlot`). -/
theorem posMirrorCycleSide_zero_iff (c : RouterCyclesInput admitted) (d : O.Data) :
    (∀ i, (posMirrorCycleSide admitted bitsOf).poly c d i = 0) ↔
      PosMirrorAtSlot admitted c.x (bitsOf d) :=
  posMirrorCyclePoly_eq_zero_iff c.x (bitsOf d)

/-- **The side polynomials are zero exactly when the three claims hold** at the slot point. -/
theorem cyclesDeferredSide_zero_iff (c : RouterCyclesInput admitted) (d : O.Data) :
    (∀ i, (cyclesDeferredSide admitted bitsOf).poly c d i = 0) ↔
      AddressChunksOneHot admitted (bitsOf d) ∧ ProtectedAtSlot admitted c.x (bitsOf d) ∧
        PosMirrorAtSlot admitted c.x (bitsOf d) :=
  (Batch.Side.prod_zero_iff _ _ c d).trans (and_congr (addressMirrorSide_zero_iff c d)
    ((Batch.Side.prod_zero_iff _ _ c d).trans
      (and_congr (protectedCycleSide_zero_iff c d) (posMirrorCycleSide_zero_iff c d))))

variable (admitted bitsOf)

/-! ## The stage -/

/-- **The router batch passes the slot point on**: on every run, with or without side families,
the output's `x` is the input's `x` (`makeOutput` copies it). -/
theorem cyclesDeferredSide_keeps :
    ((routerCyclesBatch admitted bitsOf).stageWithSide (cyclesDeferredSide admitted bitsOf)).Keeps
      RouterCyclesInput.x RouterCyclesOutput.x :=
  Batch.stageWithSide_keeps _ _ fun _ _ _ _ _ => rfl

/-- **`router.cycles` under the claims that it binds at the cycle point `r₃`, beside the claims at
`x`**, from the fold claims, `AddressChunksOneHot`, `ProtectedAtSlot` and `PosMirrorAtSlot` to the
claims that the sent values are the factors at `(x, r₃)` (`routerOpenings`), that the batched
mirror residual of each tested address chunk vanishes at `r₃`, that `P(x_{0:6}, r₃) = 0` and that
`PosMirrorAtCycle` holds at `(x, r₃)`. The claims `EntryAt` and `OutputsAt` at `x` hold on both
sides.

1. The verifier draws `β_ρ` for each router.
2. The `t = log T` rounds of degree five reduce `∑_ρ β_ρ Fold_ρ` to `v'` at `r₃`.
3. The prover sends the 18 values `v`.
4. The verifier checks `v' = eq(r₁, r₃) · ∑_ρ β_ρ Source_ρ Select_ρ`.

These are the messages and checks of `routerCyclesStage`. The router batch carries the three side
families (`cyclesDeferredSide`) in place of `routerMirrorSide`, and `EntryAt`, `OutputsAt` pass
beside it because the batch passes `x` on (`cyclesDeferredSide_keeps`). -/
def routerCyclesDeferredStage :
    Stage O (RouterCyclesInput admitted) (RouterCyclesOutput admitted) :=
  ((routerCyclesBatch admitted bitsOf).stageWithSide
      (cyclesDeferredSide admitted bitsOf)).besideKept RouterCyclesInput.x RouterCyclesOutput.x
    fun x d => EntryAt admitted x (bitsOf d) ∧ OutputsAt admitted x (bitsOf d)

/-- **The side families change nothing the verifier does**: the stage runs the script of
`router.cycles`. -/
theorem routerCyclesDeferredStage_script :
    (routerCyclesDeferredStage admitted bitsOf).script =
      (routerCyclesStage admitted bitsOf).script :=
  rfl

/-- **The error is that of `router.cycles`**, `(5t + 1) / |F|` with `t = log T`: the side
families are multilinear, below the degree five of the rounds. -/
theorem routerCyclesDeferredStage_errBound :
    (routerCyclesDeferredStage admitted bitsOf).errBound =
      (5 * admitted.logT + 1 : ℝ≥0∞) / Fintype.card F128 :=
  routerCyclesStage_errBound bitsOf

/-- **The input claims**: the fold claims of `router.cycles`, the tested address chunks are
one-hot, and the claims `ProtectedAtSlot`, `PosMirrorAtSlot`, `EntryAt`, `OutputsAt` at the slot
point. -/
theorem routerCyclesDeferredStage_pre (c : RouterCyclesInput admitted) (d : O.Data) :
    (routerCyclesDeferredStage admitted bitsOf).Pre c d ↔
      RouterFoldsHold c (bitsOf d) ∧ AddressChunksOneHot admitted (bitsOf d) ∧
        ProtectedAtSlot admitted c.x (bitsOf d) ∧ PosMirrorAtSlot admitted c.x (bitsOf d) ∧
        EntryAt admitted c.x (bitsOf d) ∧ OutputsAt admitted c.x (bitsOf d) := by
  refine ⟨fun ⟨⟨h, z⟩, e, o⟩ => ?_, fun ⟨h, a, p, m, e, o⟩ =>
    ⟨⟨h, (cyclesDeferredSide_zero_iff c d).mpr ⟨a, p, m⟩⟩, e, o⟩⟩
  obtain ⟨a, p, m⟩ := (cyclesDeferredSide_zero_iff c d).mp z
  exact ⟨h, a, p, m, e, o⟩

/-- **The output claims**, at the slot point `x` and the cycle point `r₃`: the sent values are
the router factors at `(x, r₃)` (`routerOpenings`), the batched mirror residual of each tested
address chunk vanishes at `r₃`, `P(x_{0:6}, r₃) = 0`, the batched mirror residual of `Pos_δ`
vanishes at `(r₃, x_{6+3δ : 9+3δ})`, and `EntryAt`, `OutputsAt` hold at `x`. -/
theorem routerCyclesDeferredStage_post (y : RouterCyclesOutput admitted) (d : O.Data) :
    (routerCyclesDeferredStage admitted bitsOf).Post y d ↔
      (y.values = routerOpenings (bitsOf d) y.x y.r₃ ∧
        (RamMirrorRestricted admitted y.r₃ (bitsOf d) ∧
          BytecodeMirrorRestricted admitted y.r₃ (bitsOf d)) ∧
        twoPartValue (slice y.x 0 6) y.r₃ (protectedResidual (bitsOf d)) = 0 ∧
        PosMirrorAtCycle admitted y.x y.r₃ (bitsOf d)) ∧
      EntryAt admitted y.x (bitsOf d) ∧ OutputsAt admitted y.x (bitsOf d) :=
  Iff.rfl

/-- **`router.cycles` under the claims it binds is certified**, with the error `(5t + 1) / |F|`.
The batch is certified with its side families at its own errors (`Batch.stageWithSide_cert`), and
it passes `x` on (`Batch.stageWithSide_keeps`), so the claims at `x` pass beside it
(`Stage.Cert.besideKept`). -/
theorem routerCyclesDeferredStage_cert : (routerCyclesDeferredStage admitted bitsOf).Cert :=
  ((routerCyclesBatch admitted bitsOf).stageWithSide_cert
      (routerCyclesBatch_memberFacts bitsOf) _).besideKept
    (cyclesDeferredSide_keeps admitted bitsOf) _

/-! ## The seam from `router.slots` and the front chain -/

variable {admitted bitsOf} in
/-- **The seam from `router.slots` into `router.cycles`**: the input claims of
`routerCyclesDeferredStage` at the input that `RouterSlotsOutput.cyclesInput` builds from the
output `z` of `router.slots` are the output claims of `routerSlotsDeferredStage`
and the claim that the tested address chunks are one-hot. -/
theorem routerCyclesDeferredStage_pre_iff_slots_post (z : RouterSlotsOutput admitted)
    (d : O.Data) :
    (routerCyclesDeferredStage admitted bitsOf).Pre z.cyclesInput d ↔
      (routerSlotsDeferredStage admitted bitsOf).Post z d ∧
        AddressChunksOneHot admitted (bitsOf d) := by
  rw [routerCyclesDeferredStage_pre, routerSlotsDeferredStage_post,
    routerFoldsHold_iff_post (bitsOf d) z]
  exact ⟨fun ⟨h, a, p, m, e, o⟩ => ⟨⟨h, e, o, p, m⟩, a⟩,
    fun ⟨⟨h, e, o, p, m⟩, a⟩ => ⟨h, a, p, m, e, o⟩⟩

/-- **The front chain**: `spartan.outer`, then `router.slots` under the four claims it binds at
`x` (`outerThenSlotsDeferred`), then `router.cycles` under the claims it binds at `r₃`
(`routerCyclesDeferredStage`) on the input that `RouterSlotsOutput.cyclesInput` builds from the
output of `router.slots`, with the claim that the tested address chunks
are one-hot added to the input claims. -/
def frontChain : Stage O SpartanOuterInput (RouterCyclesOutput admitted) :=
  ((outerThenSlotsDeferred admitted bitsOf).seq (routerCyclesDeferredStage admitted bitsOf)
    RouterSlotsOutput.cyclesInput).assuming fun d => AddressChunksOneHot admitted (bitsOf d)

/-- **The input claims of the front chain** are those of `spartan.outer` and the witness claims
`EntryPc`, `OutputsAgree`, `ProtectedStoresKeep` and `ChunksOneHot`. -/
theorem frontChain_pre (x : SpartanOuterInput) (d : O.Data) :
    (frontChain admitted bitsOf).Pre x d ↔
      (spartanOuterStage admitted bitsOf).Pre x d ∧
        EntryPc admitted.widths (fieldTable (bitsOf d)) admitted.pub ∧
        Protocol.OutputsAgree admitted.widths (fieldTable (bitsOf d)) admitted.pub ∧
        ProtectedStoresKeep admitted.widths (fieldTable (bitsOf d)) admitted.pub
          admitted.protectedWords ∧
        ChunksOneHot admitted.widths (fieldTable (bitsOf d)) := by
  rw [chunksOneHot_iff_pos_and_address]
  exact ⟨fun ⟨⟨s, e, o, p, q⟩, a⟩ => ⟨s, e, o, p, q, a⟩,
    fun ⟨s, e, o, p, q, a⟩ => ⟨⟨s, e, o, p, q⟩, a⟩⟩

/-- **The front chain is certified**, with the sum of the errors of `outerThenSlotsDeferred_cert`
and `routerCyclesDeferredStage_cert`. The output claims of `router.slots` under its four claims,
with the address one-hot claim, are the input claims of `routerCyclesDeferredStage`
(`routerCyclesDeferredStage_pre_iff_slots_post`). -/
theorem frontChain_cert : (frontChain admitted bitsOf).Cert :=
  (outerThenSlotsDeferred_cert admitted bitsOf).seq_assuming
    (routerCyclesDeferredStage_cert admitted bitsOf)
    (fun z d post oneHot =>
      (routerCyclesDeferredStage_pre_iff_slots_post z d).mpr ⟨post, oneHot⟩)
    fun z d => (routerCyclesDeferredStage_pre_iff_slots_post z d).mp

end BinaryJoltQed.Piop.Stages
