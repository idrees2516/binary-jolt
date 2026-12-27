import BinaryJoltQed.Piop.Composition.Full.Program.CommittedOracle

/-!
# What a committed image gives the memory checks

The memory checks start from the initial RAM. Its image part is one word per RAM word index. The
batch `memory.value` reads it as the table `ramInitialImage`: bit `c` of image word `k`. With a
public program the verifier computes that table from the image. With a committed program it
opens the image face of the committed table instead.

This module states what the image face gives (`ReadsCommittedImage`). Inside the committed range
each image bit is a bit of the face. Outside it every image word is zero. It then shows that
these facts fix every image word (`ReadsCommittedImage.word_eq`). So the face fixes the table
`ramInitialImage` that `memory.value` reads.

The image batch has a Lean model. `Memory.Image.imageBatch` reduces the image claim to the 256
column claims that the static opening checks. `Memory.Image.imageBatch_secure` proves that an
accepted claim is the true claim `imageClaimValue` of the face, up to the batch's error. What is
missing here is the step from that claim to the source words. It is
`Memory.Value.imageClaimValue_eq_mleAt` applied to a face that encodes the words
(`Memory.Value.ImageEncodes`). `Program.ImageLink` takes that step.

## Main definitions

* `ReadsCommittedImage`: the image facts on given image words.

## Main statements

* `EncodesSource.readsImage`: an encoded source's image words satisfy the image facts.
* `ReadsCommittedImage.word_eq`: two families of image words with the facts of one table agree.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource)

variable {cfg : Configuration}

/-- **The image facts of a committed table.** The image words `imageWord`, indexed by RAM word,
are those that the image face of `table` gives under `key`. Read it as two facts.

* `inside`: let $s$ be the image start. Bit $c \bmod 64$ of RAM word $s + 4j + \lfloor c/64
  \rfloor$ is column $c$ of image row $j$. So each image row holds four words, least
  significant bit first.
* `outside`: every image word before $s$ or from $s + 2^m$ on is zero.

The run's initial RAM is the image words XOR the input and advice words. So these facts fix the
image part of the initial RAM, which `memory.value` reads as `ramInitialImage`.
`crates/binary-jolt-verifier/src/public/image_init.rs::word_weights`,
`stages/memory/image/verify.rs::Output::checked_ram_initial_image` -/
structure ReadsCommittedImage (key : ValidMetadata cfg)
    (table : CommittedTable (StaticShape.ofKey key)) (imageWord : ℕ → BitVec 64) : Prop where
  /-- Inside the committed range each image bit is a bit of the image face. -/
  inside : ∀ j y, (imageWord (key.imageStart.toNat + (4 * j.val + y.val / 64))).getLsbD
    (y.val % 64) = table .image j y
  /-- Outside the committed range every image word is zero. -/
  outside : ∀ k, k < key.imageStart.toNat ∨ key.imageStart.toNat + 2 ^ key.logImageWords ≤ k →
    imageWord k = 0

/-- **An encoded source gives the image facts.** Let `table` encode `source` under `key`. Then
the source's image words satisfy `ReadsCommittedImage`.

The face layout comes from `Encodes.image`. The zero words outside the range come from
`EncodesSource.outside`. Why the premise is there: the verifier never checks that the table
encodes a program.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
theorem EncodesSource.readsImage {I : InstructionSet} {key : ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {source : CommittedSource I}
    (enc : EncodesSource key table source) : ReadsCommittedImage key table source.imageWord :=
  ⟨fun j y => (enc.encodes.image j y).symm, enc.outside⟩

/-- The image face has $2^{m-2}$ rows, so word $t < 2^m$ lies in row $\lfloor t/4 \rfloor$. -/
private theorem div_four_lt_rows (key : ValidMetadata cfg) {t : ℕ}
    (lt : t < 2 ^ key.logImageWords) :
    t / 4 < 2 ^ (StaticShape.ofKey key).rowBits .image := by
  have two : 2 ≤ key.logImageWords := key.imageRange.1
  have pow : 2 ^ key.logImageWords = 4 * 2 ^ (key.logImageWords - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    congr 1
    omega
  change t / 4 < 2 ^ (key.logImageWords - 2)
  omega

/-- **The image face fixes every image word.** Two families of image words with the image facts
of the same table are equal.

Inside the committed range, bit $c$ of word $s + t$ is column $64(t \bmod 4) + c$ of row
$\lfloor t/4 \rfloor$, for both families. Outside it, both families are zero. So the table
`ramInitialImage` of `memory.value` is a function of the committed face.
`crates/binary-jolt-verifier/src/public/image_init.rs::word_weights` -/
theorem ReadsCommittedImage.word_eq {key : ValidMetadata cfg}
    {table : CommittedTable (StaticShape.ofKey key)} {imageWord imageWord' : ℕ → BitVec 64}
    (reads : ReadsCommittedImage key table imageWord)
    (reads' : ReadsCommittedImage key table imageWord') : imageWord = imageWord' := by
  funext k
  by_cases range : key.imageStart.toNat ≤ k ∧ k < key.imageStart.toNat + 2 ^ key.logImageWords
  · obtain ⟨lo, hi⟩ := range
    apply BitVec.eq_of_getLsbD_eq
    intro c hc
    have rows := div_four_lt_rows key (t := k - key.imageStart.toNat) (by omega)
    have word := reads.inside ⟨_, rows⟩ ⟨64 * ((k - key.imageStart.toNat) % 4) + c, by omega⟩
    have word' := reads'.inside ⟨_, rows⟩ ⟨64 * ((k - key.imageStart.toNat) % 4) + c, by omega⟩
    have index : key.imageStart.toNat + (4 * ((k - key.imageStart.toNat) / 4) +
        (64 * ((k - key.imageStart.toNat) % 4) + c) / 64) = k := by omega
    have bit : (64 * ((k - key.imageStart.toNat) % 4) + c) % 64 = c := by omega
    simp only [index, bit] at word word'
    exact word.trans word'.symm
  · rw [reads.outside k (by omega), reads'.outside k (by omega)]

end BinaryJoltQed.Piop.Composition.Full.Program
