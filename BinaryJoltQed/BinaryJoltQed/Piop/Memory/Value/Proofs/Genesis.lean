import BinaryJoltQed.Exec.Bridge
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube
import BinaryJoltQed.Piop.Integer.Bridge.Statements
import BinaryJoltQed.Piop.Memory.Advice.Proofs.Ram
import BinaryJoltQed.Piop.Memory.Image.Defs.Protocol
import BinaryJoltQed.Piop.Memory.Value.Defs.Genesis

/-!
# The genesis term is the evaluation of the starting RAM

The genesis term adds three scalars at the RAM point $(a_{\rm ram}, p)$: the public input
evaluation, the advice evaluation and the image evaluation. The advice and the image come from
committed bit tables. This module relates each table evaluation to the evaluation of the RAM
words it encodes, at the same point, and adds the three.

## Main definitions

* `ImageEncodes`: the committed image table encodes an image RAM.

## Main results

* `imageClaimValue_eq_mleAt`: the true image claim is the evaluation of the encoded image RAM.
* `genesisTerm_eq_mleAt`: with true advice and image evaluations, the genesis term is the
  evaluation of the bitwise sum of the input, advice and image RAMs.
* `genesisAt_publicImage_eq_mleAt`, `genesisAt_checkedClaim_eq_mleAt`: the same for each image
  source.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Value

open Interactive MvPolynomial
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open EvalContext (mleAt eqAt)
open Image (ImageShape ImageView ImagePoint imageClaimValue imageSummand shiftTable
  shiftPolynomial imageColumnPolynomial wordIndex bitIndex)
open Integer.Bridge (bitVertex cubeSum_eq_sum)

/-! ## The image table -/

/-- **The committed image table encodes the image RAM** `image`. Word $M[k]$ of the image RAM is
`image k`. The image starts at word `start` and has $2^m$ words, four to a row.
* `cell`: lane $\ell$ of row $r$ is bit $\ell \bmod 64$ of the RAM word
  $\mathrm{start} + 4r + \lfloor \ell/64 \rfloor$.
* `support`: every set bit of the RAM lies in a word of the image.

`crates/binary-jolt-verifier/src/claims/image_init.rs::output_expression` -/
structure ImageEncodes {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (data : O.Data) (image : ℕ → BitVec 64) : Prop where
  /-- Each lane is the matching bit of the image RAM. -/
  cell : ∀ row lane, view.cells data row lane =
    if (image (shape.start + 4 * row.val + (wordIndex lane).val)).getLsbD (bitIndex lane).val
    then 1 else 0
  /-- Every set bit of the image RAM lies in the image. -/
  support : ∀ k, image k ≠ 0 → shape.start ≤ k ∧ k < shape.start + 2 ^ (2 + shape.rowBits)

/-! ## Evaluations at Boolean points -/

/-- `eq` is symmetric. -/
private theorem eq_swap {n : ℕ} (x y : Fin n → F128) : Protocol.eq x y = Protocol.eq y x :=
  Finset.prod_congr rfl fun _ _ => by ring

/-- The bits of an index are the Boolean vertex of the index, cast into the field. -/
private theorem bits_eq_vertex {n : ℕ} (j : Fin (2 ^ n)) :
    (bits j : Fin n → F128) = (finFunctionFinEquiv.symm j : Fin n → F128) := by
  obtain ⟨v, rfl⟩ := finFunctionFinEquiv.surjective j
  rw [Equiv.symm_apply_apply]
  exact funext (Exec.bits_finFunctionFinEquiv v)

/-- ArkLib's extension `MLE'` evaluates as the catalogue's `mleAt`. -/
private theorem eval_MLE' {n : ℕ} (t : Fin (2 ^ n) → F128) (x : Fin n → F128) :
    eval x (MLE' t) = mleAt x t := by
  rw [MLE'_eval, mleAt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq_eq_eqTilde, bits_eq_vertex, eqTilde, eqTilde, eqPolynomial_symm]

/-- An extension at the bits of an index is the table entry there. -/
private theorem mleAt_bits {n : ℕ} (t : Fin (2 ^ n) → F128) (k : Fin (2 ^ n)) :
    mleAt (bits k) t = t k := by
  simp [mleAt, Protocol.eq_bits]

/-- The equality polynomial of an index, at the bits of an index, tests equality. -/
private theorem eval_eqPolynomial_bits {n : ℕ} (w j : Fin (2 ^ n)) :
    eval (bits j : Fin n → F128) (eqPolynomial (bits w)) = if w = j then 1 else 0 := by
  show eqTilde (bits w) (bits j) = _
  rw [← eq_eq_eqTilde, Protocol.eq_bits]

/-- The first two bits of an offset are the bits of the offset modulo 4: the word in the row. -/
private theorem bits_castAdd {r : ℕ} (k : Fin (2 ^ (2 + r))) :
    (bits k : Fin (2 + r) → F128) ∘ Fin.castAdd r =
      bits (⟨k.val % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin (2 ^ 2)) := by
  funext i
  have h4 : ∀ x : ℕ, (x % 4).testBit i.val = x.testBit i.val := fun x => by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.testBit_mod_two_pow]
    simp [i.isLt]
  simp only [Function.comp_apply, bits, Fin.val_castAdd, h4]

/-- The last bits of an offset are the bits of the offset divided by 4: the row. -/
private theorem bits_natAdd {r : ℕ} (k : Fin (2 ^ (2 + r))) :
    (bits k : Fin (2 + r) → F128) ∘ Fin.natAdd 2 =
      bits (⟨k.val / 4, (Nat.div_lt_iff_lt_mul (by norm_num)).2
        (k.isLt.trans_eq (by ring))⟩ : Fin (2 ^ r)) := by
  funext i
  have h4 : ∀ x : ℕ, (x / 4).testBit i.val = x.testBit (2 + i.val) := fun x => by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
  simp only [Function.comp_apply, bits, Fin.val_natAdd, h4]

/-- The lanes of a row as pairs of a word and a bit: lane $b + 64 a$ is bit $b$ of word $a$. -/
private def laneEquiv : Fin (2 ^ 2) × Fin (2 ^ 6) ≃ Fin 256 :=
  finProdFinEquiv.trans (finCongr (by norm_num))

/-- Lane `b + 64 a` of a row is bit `b` of word `a`. -/
private theorem index_lane (a : Fin (2 ^ 2)) (b : Fin (2 ^ 6)) :
    wordIndex (laneEquiv (a, b)) = a ∧ bitIndex (laneEquiv (a, b)) = b := by
  have ha := a.isLt
  have hb := b.isLt
  have hv : (laneEquiv (a, b)).val = (@finProdFinEquiv (2 ^ 2) (2 ^ 6) (a, b)).val := rfl
  simp only [Nat.reducePow] at ha hb
  constructor <;> ext <;>
    simp only [wordIndex, bitIndex, hv, finProdFinEquiv_apply_val, Nat.reducePow] <;> omega

/-- **The lanes of word `w`.** A sum over the 256 lanes of a row that keeps only the lanes of
word `w` is a sum over the 64 bits of that word. -/
private theorem lane_sum (w : Fin (2 ^ 2)) (E : Fin (2 ^ 6) → F128)
    (H : Fin (2 ^ 2) → Fin (2 ^ 6) → F128) :
    ∑ lane : Fin 256, (if wordIndex lane = w then 1 else 0) * E (bitIndex lane) *
        H (wordIndex lane) (bitIndex lane) = ∑ b : Fin (2 ^ 6), E b * H w b := by
  rw [← laneEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single w]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [(index_lane w b).1, (index_lane w b).2, ite_eq_left rfl, one_mul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(index_lane a b).1, ite_eq_right ha, zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_univ w) h

/-- The shift table at an offset is the equality weight of the address point at that word. -/
private theorem shiftTable_eq (shape : ImageShape) (aRam : Fin shape.logKRam → F128)
    (k : Fin (2 ^ (2 + shape.rowBits))) :
    shiftTable shape aRam k = eqAt aRam (shape.start + k.val) := by
  have hk : shape.start + k.val < 2 ^ shape.logKRam :=
    lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) shape.fits
  rw [shiftTable, ← eq_eq_eqTilde, eq_swap]
  simp only [eqAt, Nat.mod_eq_of_lt hk]

/-- The image summand at the bits of offset `k` is the term of word $\mathrm{start} + k$. -/
private theorem summand_bits {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (data : O.Data) (image : ℕ → BitVec 64) (hEncodes : ImageEncodes view data image)
    (point : ImagePoint shape) (k : Fin (2 ^ (2 + shape.rowBits))) :
    eval (bits k) (imageSummand view point data) =
      eqAt point.addressPoint (shape.start + k.val) *
        lift (image (shape.start + k.val)) point.bitPoint := by
  simp only [imageSummand, shiftPolynomial, imageColumnPolynomial, map_mul, map_sum, eval_C,
    eval_rename, bits_castAdd, bits_natAdd, eval_eqPolynomial_bits, eval_MLE', mleAt_bits,
    hEncodes.cell]
  rw [shiftTable_eq, lane_sum _ (fun b => eqTilde (bits b) point.bitPoint)
    (fun w b => if (image (shape.start + 4 * (k.val / 4) + w.val)).getLsbD b.val then 1 else 0)]
  dsimp only
  rw [show shape.start + 4 * (k.val / 4) + k.val % 4 = shape.start + k.val by omega, lift]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [← eq_eq_eqTilde, eq_swap]

/-! ## The image claim -/

/-- **The true image claim is the evaluation of the image RAM.** If the table encodes the image
RAM $M$, the claim `imageClaimValue` at $(a, r)$ is $\tilde M(a, r)$. This is the value that the
image batch checks and the value batch reads. -/
theorem imageClaimValue_eq_mleAt {O : OracleBundle} {shape : ImageShape}
    (view : ImageView O shape) (data : O.Data) (image : ℕ → BitVec 64)
    (hEncodes : ImageEncodes view data image) (point : ImagePoint shape) :
    imageClaimValue view point data =
      mleAt point.addressPoint fun k => lift (image k.val) point.bitPoint := by
  have hVertex : ∀ i : Fin (2 ^ (2 + shape.rowBits)),
      bitVertex i = (bits i : Fin (2 + shape.rowBits) → F128) := fun i => (bits_eq_vertex i).symm
  rw [imageClaimValue, cubeSum_eq_sum]
  simp only [hVertex, summand_bits view data image hEncodes point]
  exact Advice.regionSum_eq_mleAt point.addressPoint point.bitPoint image shape.start _ le_rfl
    shape.fits hEncodes.support

/-! ## The genesis term -/

/-- **The genesis term is the evaluation of the starting RAM.** If the advice scalar is the
evaluation of an advice RAM $A$ (zero without advice) and the image scalar the evaluation of an
image RAM $I$, the genesis term is the evaluation of $X \oplus A \oplus I$, with $X$ the input
RAM. Admission keeps the three on disjoint words, so this is the RAM that holds all three. -/
theorem genesisTerm_eq_mleAt {n : ℕ} (inputWords adviceWords imageWords : Fin (2 ^ n) → BitVec 64)
    (advice : Option F128) (image : F128) (aRam : Fin n → F128) (p : Fin 6 → F128)
    (hAdvice : advice.getD 0 = mleAt aRam fun k => lift (adviceWords k) p)
    (hImage : image = mleAt aRam fun k => lift (imageWords k) p) :
    genesisTerm (mleAt aRam fun k => lift (inputWords k) p) advice image =
      mleAt aRam fun k => lift (inputWords k ^^^ adviceWords k ^^^ imageWords k) p := by
  subst hImage
  simp only [genesisTerm, hAdvice, mleAt_lift_xor]

/-- **The genesis term of a public program** is the evaluation of the starting RAM: the input
words, the advice RAM that the advice table encodes, and the public image words. Without advice,
take the zero advice RAM. -/
theorem genesisAt_publicImage_eq_mleAt {n : ℕ}
    (inputWords adviceWords imageWords : Fin (2 ^ n) → BitVec 64) (advice : Option F128)
    (aRam : Fin n → F128) (p : Fin 6 → F128)
    (hAdvice : advice.getD 0 = mleAt aRam fun k => lift (adviceWords k) p) :
    genesisAt inputWords advice (.publicImage imageWords) aRam p =
      mleAt aRam fun k => lift (inputWords k ^^^ adviceWords k ^^^ imageWords k) p :=
  genesisTerm_eq_mleAt inputWords adviceWords imageWords advice _ aRam p hAdvice rfl

/-- **The genesis term of a committed program** is the evaluation of the starting RAM, when the
image batch's claim is the true claim of a table that encodes the image RAM. The image batch
supplies the claim at the point of the value batch: Rust checks that the two points agree. -/
theorem genesisAt_checkedClaim_eq_mleAt {O : OracleBundle} {shape : ImageShape}
    (view : ImageView O shape) (data : O.Data) (image : ℕ → BitVec 64)
    (hEncodes : ImageEncodes view data image) (point : ImagePoint shape)
    (inputWords adviceWords : Fin (2 ^ shape.logKRam) → BitVec 64) (advice : Option F128)
    (hAdvice : advice.getD 0 =
      mleAt point.addressPoint fun k => lift (adviceWords k) point.bitPoint) :
    genesisAt inputWords advice (.checkedClaim (imageClaimValue view point data))
        point.addressPoint point.bitPoint =
      mleAt point.addressPoint fun k =>
        lift (inputWords k ^^^ adviceWords k ^^^ image k.val) point.bitPoint :=
  genesisTerm_eq_mleAt inputWords adviceWords (fun k => image k.val) advice _
    point.addressPoint point.bitPoint hAdvice
    (imageClaimValue_eq_mleAt view data image hEncodes point)

end BinaryJoltQed.Piop.Memory.Value
