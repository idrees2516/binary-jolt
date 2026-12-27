import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.ColFoldCert
import BinaryJoltQed.Piop.Stages.Keeps
import BinaryJoltQed.Piop.Stages.Memory.Image
import BinaryJoltQed.Verifier.Image

/-!
# `memory.image` is certified

The batch of `memory.image` has one member, the product of the multilinear extensions of
`shiftTable` and `imageWordTable` in the `m` offset variables. Its sum over the cube is the true
image value (`cubeSum_imageSummand`), and at the batch point `u` its value is the terminal term at
the honest columns: Rust's carry automaton computes the extension of `shiftTable`
(`shiftAutomaton_eq_mleAt`), and the word weights split the extension of `imageWordTable` over the
256 lanes of a row (`mleAt_imageWordTable`). The send passes `Carried` on at the true value, the
batch keeps it beside its claims, and the draw of `ρ_col` is the static face draw beside it.

For an honest key the true image value is the initial RAM image of the admitted program at
`(a_ram, r_bit)` (`trueImageEval_eq_imageRam`). The image words of the admitted program lie in
the window `[image_start, image_start + 2^m)` (`Admitted.image_mem_window`), so `imageRam` is zero
outside it (`Admitted.imageRam_eq_zero`), and the sum over the window is the sum over all RAM
words.

## Main statements

* `cubeSum_imageSummand`, `imageTerm_honest`: the member's sum over the cube and its value at the
  batch point.
* `mleAt_imageWordTable`: the extension of the image words splits over the 256 lanes of a row.
* `imageBatch_memberFacts`: the member facts of the batch.
* `imageSendStage_cert`, `imageBatchStage_cert`, `imageDrawStage_cert`, `memoryImageStage_cert`:
  the stages are certified; the error of `memory.image` is `(2m + 2) / |F|`
  (`memoryImageStage_errBound`).
* `memoryImageBase_cert`, `memoryImage_keeps`, `memoryImage_bindScope`,
  `memoryImage_bindComplete`, `memoryImageBase_errBound`: the script `memoryImage` in a block,
  beside a carried claim that the block picks, possibly from an earlier output.
* `Admitted.image_mem_window`, `Admitted.imageRam_eq_zero`: the image words lie in the window.
* `trueImageEval_eq_imageRam`: for an honest key, the true image value is the initial image read
  at `(a_ram, r_bit)`.

## References

* `crates/binary-jolt-verifier/src/claims/image_init.rs:93-116`: the input claim and the terminal
  term.
* `crates/binary-jolt-verifier/src/public/image_init.rs:9-41` (`shift_eq`) and lines 44-70
  (`word_weights`).
* `crates/binary-jolt-verifier/src/program.rs::image_bounds`: `image_start` and the image span.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open Tables (ofBool)
open scoped ENNReal

/-! ## The image window -/

/-- **The image words lie in the window** `[image_start, image_start + 2^m)`: the indices
increase from `image_start`, the first index, and their span `last - first` is below
`2^(bitWidth (last - first)) ≤ 2^m` (`logImageWordsOf`). -/
theorem _root_.BinaryJoltQed.Verifier.Admitted.image_mem_window (adm : Admitted)
    {e : UInt64 × UInt64} (he : e ∈ adm.program.image) :
    adm.program.imageStart ≤ e.1.toNat ∧
      e.1.toNat < adm.program.imageStart + 2 ^ adm.program.logImageWords := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
  have hp := List.pairwise_iff_getElem.mp adm.program.imageOk.1
  have hle : ∀ j k (hj : j < adm.program.image.size) (hk : k < adm.program.image.size), j ≤ k →
      adm.program.image[j].1.toNat ≤ adm.program.image[k].1.toNat := by
    intro j k hj hk hjk
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Nat.le_refl _
    · have := hp j k (by simpa using hj) (by simpa using hk) hlt
      simp only [Array.getElem_toList] at this
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp this)
  have h0 : 0 < adm.program.image.size := by omega
  have hfirst := hle 0 i h0 hi (Nat.zero_le _)
  have hlast := hle i (adm.program.image.size - 1) hi (by omega) (by omega)
  have hw := lt_two_pow_bitWidth (adm.program.image[adm.program.image.size - 1].1.toNat -
    adm.program.image[0].1.toNat)
  have hmax := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (Nat.le_max_left (bitWidth (adm.program.image[adm.program.image.size - 1].1.toNat -
      adm.program.image[0].1.toNat)) 2)
  simp only [TrustedProgram.imageStart, TrustedProgram.logImageWords, imageStartOf,
    logImageWordsOf, Array.getElem?_eq_getElem h0, Array.back?_eq_getElem?,
    Array.getElem?_eq_getElem (show adm.program.image.size - 1 < adm.program.image.size by omega)]
  simp only [Nat.add_sub_cancel]
  omega

/-- **`imageRam` is zero outside the window** `[image_start, image_start + 2^m)`: a RAM word
there is no image index (`Admitted.image_mem_window`), and `imageWord` is zero off the image. -/
theorem _root_.BinaryJoltQed.Verifier.Admitted.imageRam_eq_zero (adm : Admitted)
    (k : Fin (2 ^ adm.logKRam)) (hk : ¬ (adm.program.imageStart ≤ k.val ∧
      k.val < adm.program.imageStart + 2 ^ adm.program.logImageWords)) :
    adm.imageRam k = 0 := by
  unfold Admitted.imageRam Admitted.imageWord
  split
  · rename_i h
    have mem := adm.image_mem_window (Array.mem_of_find?_eq_some h)
    have eqk := Array.find?_some h
    simp only [decide_eq_true_eq] at eqk mem
    omega
  · rfl

/-! ## The member -/

variable (cm : CommittedMeta)

/-- **The member's polynomial sums over the cube** to the true image value. -/
theorem cubeSum_imageSummand (tbl : StaticTable cm.shape) (x : ImageInput cm) :
    Hosted.cubeSum (imageSummand cm tbl x) = trueImageEval cm tbl x := by
  rw [imageSummand, cubeSum_onePartProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- The member's polynomial at a point is the product of the two extensions there. -/
private theorem eval_imageSummand (tbl : StaticTable cm.shape) (x : ImageInput cm)
    (u : Fin (2 + cm.shape.rowBits .image) → F128) :
    MvPolynomial.eval u (imageSummand cm tbl x) =
      mleAt u (shiftTable x.aRam cm.imageStart) * mleAt u (imageWordTable tbl.image x.rBit) := by
  rw [imageSummand, eval_onePartProd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- The lanes of a row, indexed by their word and their bit. -/
private def imageLaneEquiv : Fin (2 ^ 2) × Fin (2 ^ 6) ≃ Fin 256 where
  toFun p := imageLane p.1 p.2
  invFun ℓ := (⟨ℓ.val / 64, by have := ℓ.isLt; show _ < 4; omega⟩,
    ⟨ℓ.val % 64, by show _ < 64; omega⟩)
  left_inv p := by
    have h₁ : p.1.val < 4 := p.1.isLt
    have h₂ : p.2.val < 64 := p.2.isLt
    ext <;> simp only [imageLane] <;> omega
  right_inv ℓ := by
    ext
    simp only [imageLane]
    omega

/-- A sum over the 256 lanes is a sum over the four words and their 64 bits. -/
private theorem sum_imageLane (F : Fin 256 → F128) :
    ∑ ℓ, F ℓ = ∑ w : Fin (2 ^ 2), ∑ i : Fin (2 ^ 6), F (imageLane w i) :=
  (Fintype.sum_equiv imageLaneEquiv (fun p => F (imageLane p.1 p.2)) F fun _ => rfl).symm.trans
    (Fintype.sum_prod_type' fun w i => F (imageLane w i))

/-- The word weight of lane `64 w + i` is `eq(u_word, w) eq(r_bit, i)`. -/
private theorem imageWordWeight_lane (uWord : Fin 2 → F128) (rBit : Fin 6 → F128)
    (w : Fin (2 ^ 2)) (i : Fin (2 ^ 6)) :
    imageWordWeight uWord rBit (imageLane w i) = eq uWord (bits w) * eq rBit (bits i) := by
  have h₁ : w.val < 4 := w.isLt
  have h₂ : i.val < 64 := i.isLt
  simp only [imageWordWeight]
  congr 3 <;> apply Fin.ext <;> simp only [imageLane] <;> omega

/-- **The extension of the image words splits over the lanes**: at a batch point `u`, the image
word table reads as `∑_ℓ WordWeight(u_0 u_1, r_bit, ℓ) · T(u_row, ℓ)`, with `T(u_row, ℓ)` the
extension of column `ℓ` at the row point. -/
theorem mleAt_imageWordTable {k : ℕ} (rows : Fin (2 ^ k) → Fin 256 → Bool) (rBit : Fin 6 → F128)
    (u : Fin (2 + k) → F128) :
    mleAt u (imageWordTable rows rBit) = ∑ ℓ, imageWordWeight (imageWordPoint u) rBit ℓ *
      mleAt (imageRowPoint u) fun r => ofBool (rows r ℓ) := by
  have h := mleAt_append_slice (imageWordPoint u) (imageRowPoint u)
    fun a b => mleAt rBit fun i => ofBool (rows b (imageLane a i))
  rw [show Fin.append (imageWordPoint u) (imageRowPoint u) = u from Fin.append_castAdd_natAdd]
    at h
  erw [h]
  rw [sum_imageLane]
  simp only [imageWordWeight_lane, mleAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring)

/-- **The terminal term at the honest columns is the member's value** at the batch point: the
automaton is the extension of `shiftTable` (`m ≤ log K_ram` and `image_start < 2^(log K_ram)`
from `CommittedMeta.imageInRam`), and the word weights give the extension of the image words. -/
theorem imageTerm_honest (tbl : StaticTable cm.shape) (x : ImageInput cm)
    (u : Fin (2 + cm.shape.rowBits .image) → F128) :
    imageTerm cm x u (staticFaceColumns tbl .image (imageRowPoint u)) =
      MvPolynomial.eval u (imageSummand cm tbl x) := by
  have hin := cm.imageInRam
  have hm : 2 + cm.shape.rowBits .image ≤ Tables.logKRam cm.widths := by
    rw [show 2 + cm.shape.rowBits .image = cm.logImageWords from Nat.add_sub_cancel' cm.imageGeTwo]
    exact (Nat.pow_le_pow_iff_right (by decide)).mp (le_trans (Nat.le_add_left _ _) hin)
  have hstart : cm.imageStart < 2 ^ Tables.logKRam cm.widths := by
    have := Nat.two_pow_pos cm.logImageWords
    omega
  rw [eval_imageSummand, imageTerm, shiftAutomaton_eq_mleAt _ _ _ hm hstart]
  exact congrArg _ (mleAt_imageWordTable (k := cm.shape.rowBits .image) tbl.image x.rBit u).symm

variable {O : OracleBundle} (staticOf : O.Data → StaticTable cm.shape)

/-- **The member of `memory.image` satisfies the member facts**: its polynomial has degree two in
each variable, its claim is true exactly when the sent value is its sum over the cube, the honest
columns make the terminal term its value at the batch point (`imageTerm_honest`), and the output
claims hold exactly when the sent columns are the honest ones. -/
theorem imageBatch_memberFacts : (imageBatch cm staticOf).MemberFacts :=
  Batch.MemberFacts.ofHonest _ rfl (fun _ _ => ⟨fun h _ => h, fun h => h ()⟩)
    (fun _ _ _ _ _ _ => funext_iff) (fun _ _ _ k => degreeOf_onePartProd_le _ k)
    fun x d r _ => imageTerm_honest cm (staticOf d) x.claims r

/-! ## The stages -/

variable (Carried : ImageInput cm → F128 → O.Data → Prop)

/-- **The send of `RamInitialImage` is certified**: the honest value is the member's sum over the
cube, and a sent value that is that sum is the true value, at which `Carried` held. -/
theorem imageSendStage_cert : (imageSendStage cm staticOf Carried).Cert :=
  sendStage_cert (fun x d h => ⟨(cubeSum_imageSummand cm (staticOf d) x).symm, h⟩)
    fun x d v ⟨e, h⟩ => by
      have e' : v = trueImageEval cm (staticOf d) x :=
        (show v = Hosted.cubeSum (imageSummand cm (staticOf d) x) from e).trans
          (cubeSum_imageSummand cm (staticOf d) x)
      subst e'
      exact h

/-- **The batch of `memory.image` beside `Carried` is certified**, with the error of the batch:
the batch passes the point and the sent value on. -/
theorem imageBatchStage_cert : (imageBatchStage cm staticOf Carried).Cert :=
  ((imageBatch cm staticOf).stage_cert (imageBatch_memberFacts cm staticOf)).besideKept
    ((imageBatch cm staticOf).stage_keeps fun _ _ _ _ _ => rfl) _

/-- The face claim of `ρ_col` holds exactly when the halving at `ρ_7` of the claimed columns is
that of the true columns. -/
private theorem holds_imageFaceClaim (z : StaticColumnsClaim cm.shape .image) (d : O.Data)
    (ρ : Fin 8 → F128) :
    (staticFaceClaimOf z ρ).Holds staticOf d ↔ ∀ i, halve (n := 7) (ρ 7) z.columns i =
      halve (n := 7) (ρ 7) (staticFaceColumns (staticOf d) .image z.rowPoint) i := by
  simp only [StaticFaceClaim.Holds, staticFaceClaimOf, columnPartials_eq_halve]
  rfl

/-- **The draw of the column point beside `Carried` is certified**, with error `1 / |F|`. True
columns give a true face claim at every `ρ_col`. From false columns the face claim is true with
probability at most `1 / |F|`, the halving at the uniform `ρ_7`; without `Carried` the output
claims never hold. -/
theorem imageDrawStage_cert : (imageDrawStage cm staticOf Carried).Cert := by
  refine drawMapStage_cert (fun z d ρ pre => ⟨pre.2, (holds_imageFaceClaim cm staticOf z.columns
    d ρ).mpr fun i => ?_⟩) fun z d bad => prob_le_of_not_imp bad (fun _ h => h.1) fun cols => ?_
  · rw [show z.columns.columns = _ from funext pre.1]
  · have ne : z.columns.columns ≠ staticFaceColumns (staticOf d) .image z.columns.rowPoint :=
      fun e => cols (congrFun e)
    exact (prEvent_mono _ _ _ fun ρ h => (holds_imageFaceClaim cm staticOf z.columns d ρ).mp
      h.2).trans (prob_halve_eq_le (V := Fin 8 → F128) (n := 7) (fun v => v 7)
        (fun a b t => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
        (fun v => ⟨fun _ => v, rfl⟩) ne)

/-- **`memory.image` is certified**, from `Carried` at the true image value to `Carried` at the
sent value and the true face claim of the image face, with error `(2m + 2) / |F|`
(`memoryImageStage_errBound`). -/
theorem memoryImageStage_cert : (memoryImageStage cm staticOf Carried).Cert :=
  (imageSendStage_cert cm staticOf Carried).seq ((imageBatchStage_cert cm staticOf Carried).seq
    (imageDrawStage_cert cm staticOf Carried) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-- **The stages of `memory.image` beside no carried claim are certified**, with the messages,
checks and errors of `memoryImageStage` at every carried claim. -/
theorem memoryImageBase_cert : (memoryImageBase cm staticOf).Cert :=
  (imageSendStage_cert cm staticOf _).seq ((imageBatchStage_cert cm staticOf _).seq
    (imageDrawStage_cert cm staticOf _) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-- **`memory.image` keeps the committed data** on every transcript. -/
theorem memoryImage_keeps (x : ImageInput cm) (d : O.Data)
    (tr : OracleTranscript (memoryImageBase cm staticOf).spec) :
    ((memoryImage cm staticOf x).eval d tr).2.2 = d :=
  (memoryImageBase_cert cm staticOf).keeps x d tr

/-- **Soundness of the `run` line of `memory.image`** beside the carried claim `Carried`, followed
by the rest `k` of a block (`Stage.Cert.bindScope` for `memoryImageStage`). A block whose carried
claim depends on an earlier output runs the one script `memoryImage` and picks `Carried` here.
The arguments are named so that the script is matched without unfolding the stages. -/
theorem memoryImage_bindScope {B : Type} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    {x : ImageInput cm} {d : O.Data} {pre frame : Prop}
    {k : ImageOutput cm → Choreo .oracle (.base O) O Unit Unit B q} {post : B → O.Data → Prop}
    {cost : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hPre : Carried x (trueImageEval cm (staticOf d) x) d ∧ frame → pre)
    (hk : ∀ y, SoundAt (k y) d
      ((Carried y.input y.claim d ∧ y.opening.Holds staticOf d) ∧ frame) post cost) :
    SoundAt ((memoryImage cm staticOf x).bind k) d pre post
      ((memoryImageBase cm staticOf).errThen cost) :=
  (memoryImageStage_cert cm staticOf Carried).bindScope (x := x) (k := k) (cost := cost) hPre hk

/-- **Completeness of the `run` line of `memory.image`** beside the carried claim `Carried`,
followed by the rest `k` of a block (`Stage.Cert.bindComplete` for `memoryImageStage`). -/
theorem memoryImage_bindComplete {B : Type} {q : OracleProtocolSpec} {x : ImageInput cm}
    {d : O.Data} {k : ImageOutput cm → Choreo .oracle (.base O) O Unit Unit B q}
    {post : B → O.Data → Prop} (pre : Carried x (trueImageEval cm (staticOf d) x) d)
    (hk : ∀ y, Carried y.input y.claim d ∧ y.opening.Holds staticOf d →
      CompleteAt (k y) d post) :
    CompleteAt ((memoryImage cm staticOf x).bind k) d post :=
  (memoryImageStage_cert cm staticOf Carried).bindComplete (x := x) (k := k) pre hk

/-- **The error of `memory.image` beside no carried claim** is `(2m + 2) / |F|`
(`memoryImageStage_errBound`). -/
theorem memoryImageBase_errBound :
    (memoryImageBase cm staticOf).errBound =
      (2 * cm.logImageWords + 2 : ℝ≥0∞) / Fintype.card F128 :=
  memoryImageStage_errBound cm staticOf fun _ _ _ => True

/-! ## The honest key -/

/-- Offset `j < 2^m` of the image is a RAM word: `image_start + j < 2^(log K_ram)`. -/
private theorem imageOffset_lt (j : Fin (2 ^ (2 + cm.shape.rowBits .image))) :
    cm.imageStart + j.val < 2 ^ Tables.logKRam cm.widths := by
  have hj : j.val < 2 ^ cm.logImageWords :=
    lt_of_lt_of_eq j.isLt (congrArg (2 ^ ·) (Nat.add_sub_cancel' cm.imageGeTwo))
  have := cm.imageInRam
  omega

/-- **For an honest key, the true image value is the initial image read at `(a_ram, r_bit)`**:
`∑_j eq(a_ram, start + j) lift(M_j, r_bit) = ∑_k eq(a_ram, k) lift(imageRam_k, r_bit)`. The image
face holds word `j` of the window at row `j / 4`, word `j % 4` (`StaticEncodes.image`), and
`imageRam` is zero outside the window (`Admitted.imageRam_eq_zero`). -/
theorem trueImageEval_eq_imageRam {admitted : Admitted}
    {staticOf : O.Data → StaticTable admitted.committedMeta.shape}
    (encodes : StaticEncodes admitted staticOf) (x : ImageInput admitted.committedMeta)
    (d : O.Data) :
    trueImageEval admitted.committedMeta (staticOf d) x =
      twoPartValue x.aRam x.rBit fun k i => Tables.wordBit (admitted.imageRam k) i := by
  have hs : admitted.committedMeta.imageStart = admitted.program.imageStart := rfl
  have hm : 2 + admitted.committedMeta.shape.rowBits .image = admitted.program.logImageWords :=
    Nat.add_sub_cancel' admitted.committedMeta.imageGeTwo
  rw [trueImageEval, ← mleAt_mleAt, mleAt]
  refine Fintype.sum_of_injective (fun j => ⟨_, imageOffset_lt _ j⟩) (fun a b h => Fin.ext ?_) _ _
    (fun k hk => ?_) fun j => ?_
  · have := congrArg Fin.val h
    simp only at this
    omega
  · rw [admitted.imageRam_eq_zero k fun ⟨h₁, h₂⟩ =>
      hk ⟨⟨k.val - admitted.program.imageStart, by rw [hm]; omega⟩, Fin.ext (by simp only; omega)⟩]
    simp [mleAt, Tables.wordBit, ofBool]
  · rw [shiftTable, dite_eq_left_of_eq_true (eq_true (imageOffset_lt _ j))]
    simp only [imageWordTable, Tables.wordBit]
    congr 2
    funext i
    congr 1
    have hj : j.val / 4 < 2 ^ (admitted.committedMeta.shape.logImageWords - 2) :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by
        have := lt_of_lt_of_eq j.isLt (pow_add 2 2 (admitted.committedMeta.shape.rowBits .image))
        rw [show (2 : ℕ) ^ 2 = 4 from rfl] at this
        exact lt_of_lt_of_eq this (mul_comm _ _))
    refine (encodes.image d (Tables.slice j 2 _) (Tables.slice j 0 2) i).trans
      (congrArg (fun k => (admitted.imageRam k).getLsbD i.val) (Fin.ext ?_))
    simp only [imageRowWord, Tables.slice, Nat.reducePow, Nat.div_one, Nat.mod_eq_of_lt hj]
    omega

end BinaryJoltQed.Piop.Stages
