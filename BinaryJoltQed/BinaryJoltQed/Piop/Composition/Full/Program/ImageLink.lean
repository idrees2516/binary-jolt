import BinaryJoltQed.Piop.Composition.Full.Program.CommittedImage
import BinaryJoltQed.Piop.Memory.Image.Proofs.Batch
import BinaryJoltQed.Piop.Memory.Value.Proofs.Genesis

/-!
# From the image batch to the source words

With a committed program, the batch `memory.image` checks the image claim against the image face.
The prover reports the claim, a scalar. The image reduction takes the point and that scalar as
its input. Its soundness bounds the chance of accepting from a false scalar. This module states
that soundness on the committed image face. It also shows what a true scalar is: if the face
encodes the source words (`ReadsCommittedImage`), the true claim is the evaluation of the source
words at the point. This is the value that `memory.value` adds as its image term.

Three pieces make the link.

* The image face as the batch's table: `committedImageShape` and `committedImageView`.
* The encoding facts in the batch's form: `ReadsCommittedImage.imageEncodes` gives
  `Memory.Value.ImageEncodes`, so `Memory.Value.imageClaimValue_eq_mleAt` applies.
* Soundness from the reported claim. The image reduction takes the point and the scalar that
  the prover reports. A false scalar is a false input, which its soundness bounds.

The column values that the batch hands to the static opening are the column values of the face
(`imageColumnValues_eq_columnValue`). So the column query of `Program.Oracle` checks them.

## Main definitions

* `committedImageShape`, `committedImageView`: the image face of a committed table as the
  image batch's table.

## Main statements

* `ReadsCommittedImage.imageEncodes`, `ReadsCommittedImage.imageClaimValue_eq`: the true claim is
  the evaluation of the image words.
* `imageColumnValues_eq_columnValue`: the batch's column values are those of the image face.
* `committedImageReduction_round_by_round_sound`: the image reduction is sound from the reported
  claim to the partial claims of the static opening.
* `EncodesSource.mem_imageClaimLanguage_iff`: a true input holds the source's image evaluation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open scoped ENNReal
open Interactive MvPolynomial
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource)
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (ofBool)
open BinaryJoltQed.Piop.Memory.Image (ImageShape ImageView ImagePoint imageReduction
  imageRoundError imageClaimValue imageClaimLanguage imagePartialOutput imageColumnValues
  imageColumnPolynomial imageReduction_round_by_round_sound)
open BinaryJoltQed.Piop.Memory.Value (ImageEncodes imageClaimValue_eq_mleAt)

open private eval_MLE' from BinaryJoltQed.Piop.Memory.Value.Proofs.Genesis

variable {cfg : Configuration}

/-! ### The image face as the batch's table -/

/-- **The image shape of a committed key.** The image starts at the key's image start. It has
$2^{m-2}$ rows of four words, the rows of the image face. The RAM has $2^{\mathtt{logKRam}}$ words.

Why `fits` is there: the image batch needs the image inside the RAM. Rust's statement check
rejects a key whose image leaves the RAM.
`crates/binary-jolt-verifier/src/statement.rs:114-116` (`ImageOutsideRam` check) -/
def committedImageShape (key : ValidMetadata cfg) (logKRam : ℕ)
    (fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam) : ImageShape where
  logKRam := logKRam
  rowBits := (StaticShape.ofKey key).rowBits .image
  start := key.imageStart.toNat
  fits := by
    have two : 2 ≤ key.logImageWords := key.imageRange.1
    change key.imageStart.toNat + 2 ^ (2 + (key.logImageWords - 2)) ≤ 2 ^ logKRam
    rwa [show 2 + (key.logImageWords - 2) = key.logImageWords by omega]

/-- **The image face of a committed table, read by the image batch.** Cell $(r, \ell)$ is bit
$\ell$ of row $r$ of the image face, as the field element 0 or 1. The oracle data is the
committed table itself.
`crates/binary-jolt-verifier/src/claims/image_init.rs::ImageInitEvalSymbolic::output_expression` -/
def committedImageView (key : ValidMetadata cfg) (logKRam : ℕ)
    (fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam) :
    ImageView (programSlot (StaticShape.ofKey key)).bundle (committedImageShape key logKRam fits)
    where
  cells table row lane := ofBool (table .image row lane)

variable {key : ValidMetadata cfg} {logKRam : ℕ}
  {fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam}
  {table : CommittedTable (StaticShape.ofKey key)} {imageWord : ℕ → BitVec 64}

/-! ### The true claim is the evaluation of the image words -/

/-- **The image facts give the batch's encoding facts.** Let a view of the image batch read the
image face of `table`. If `imageWord` has the image facts of `table`, the view encodes
`imageWord` in the sense of `Memory.Value.ImageEncodes`.

Read `face` as: cell $(r, \ell)$ of the view is bit $\ell$ of row $r$ of the image face.
`committedImageView` satisfies it by definition.
`crates/binary-jolt-verifier/src/public/image_init.rs::word_weights` -/
theorem ReadsCommittedImage.imageEncodes {O : OracleBundle}
    {view : ImageView O (committedImageShape key logKRam fits)} {data : O.Data}
    (reads : ReadsCommittedImage key table imageWord)
    (face : ∀ row lane, view.cells data row lane = ofBool (table .image row lane)) :
    ImageEncodes view data imageWord where
  cell row lane := by
    rw [face, ofBool, ← reads.inside row lane]
    simp only [committedImageShape, Memory.Image.wordIndex, Memory.Image.bitIndex, Nat.add_assoc]
  support k nonzero := by
    have two : 2 ≤ key.logImageWords := key.imageRange.1
    have words : 2 + (committedImageShape key logKRam fits).rowBits = key.logImageWords := by
      change 2 + (key.logImageWords - 2) = key.logImageWords
      omega
    have start : (committedImageShape key logKRam fits).start = key.imageStart.toNat := rfl
    rw [words, start]
    by_contra out
    exact nonzero (reads.outside k (by omega))

/-- **The true image claim is the evaluation of the image words.** Let a view read the image face
of `table`, and let `imageWord` have the image facts of `table`. Then the true claim at
$(a, r)$ is $\tilde M(a, r)$, for $M$ the RAM that holds `imageWord`.

The right side is the image term that `memory.value` needs: the extension of the image words.
`crates/binary-jolt-verifier/src/claims/image_init.rs::ImageInitEvalSymbolic::output_expression` -/
theorem ReadsCommittedImage.imageClaimValue_eq {O : OracleBundle}
    {view : ImageView O (committedImageShape key logKRam fits)} {data : O.Data}
    (reads : ReadsCommittedImage key table imageWord)
    (face : ∀ row lane, view.cells data row lane = ofBool (table .image row lane))
    (point : ImagePoint (committedImageShape key logKRam fits)) :
    imageClaimValue view point data =
      mleAt point.addressPoint fun k => lift (imageWord k.val) point.bitPoint :=
  imageClaimValue_eq_mleAt view data imageWord (reads.imageEncodes face) point

/-- **The batch's column values are those of the image face.** Let a view read the image face
of `table`. At every row point, the true column values of the batch are the column values of the
image face. So the column query of the committed table checks the batch's column claims.
`crates/binary-jolt-verifier/src/whir/bridge.rs::slice_claims` -/
theorem imageColumnValues_eq_columnValue {O : OracleBundle}
    {view : ImageView O (committedImageShape key logKRam fits)} {data : O.Data}
    (face : ∀ row lane, view.cells data row lane = ofBool (table .image row lane))
    (rowPoint : Fin (committedImageShape key logKRam fits).rowBits → F128) :
    imageColumnValues view data rowPoint = columnValue table .image rowPoint := by
  funext lane
  rw [imageColumnValues, imageColumnPolynomial, eval_MLE']
  exact congrArg (mleAt rowPoint) (funext fun row => face row lane)

/-! ### Soundness with the reported claim in the input -/

/-- **The image reduction on a committed table is sound from the reported claim.** The input is
the point $(a, r)$ and the scalar $v$ that the prover reports, Rust `ram_initial_image`. The input
is false when $v$ is not the true image claim at $(a, r)$. From a false input, the verifier with
uniform challenges accepts with true partial claims only after a bad challenge. The errors are
those of `imageRoundError`.

Why the scalar is in the input: a false image claim is then a false input, and the bound covers
it. The static opening checks the partial claims (`imagePartialOutput`).

This is `Memory.Image.imageReduction_round_by_round_sound` at the committed image face.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem committedImageReduction_round_by_round_sound :
    (Choreo.oracleVerifier (imageReduction (committedImageView key logKRam fits))).rbrSoundness
      (imageClaimLanguage (committedImageView key logKRam fits))
      (imagePartialOutput (committedImageView key logKRam fits))
      (imageRoundError (committedImageShape key logKRam fits)) :=
  imageReduction_round_by_round_sound _

/-- **A true input of the image reduction holds the source's image evaluation.** Let `table`
encode `source` under `key`. The input $((a, r), v)$ on `table` is true exactly when
$v = \tilde M(a, r)$, for $M$ the RAM that holds the source's image words.

So a false input of `committedImageReduction_round_by_round_sound` is a scalar that differs from
the source's image evaluation.
`crates/binary-jolt-verifier/src/claims/image_init.rs::ImageInitEvalSymbolic::output_expression` -/
theorem EncodesSource.mem_imageClaimLanguage_iff {I : InstructionSet} {source : CommittedSource I}
    (enc : EncodesSource key table source)
    (input : ImagePoint (committedImageShape key logKRam fits) × F128) :
    (input, table) ∈ imageClaimLanguage (committedImageView key logKRam fits) ↔
      input.2 = mleAt input.1.addressPoint fun k => lift (source.imageWord k.val)
        input.1.bitPoint := by
  change input.2 = imageClaimValue (committedImageView key logKRam fits) input.1 table ↔ _
  rw [enc.readsImage.imageClaimValue_eq (fun _ _ => rfl) input.1]

end BinaryJoltQed.Piop.Composition.Full.Program
