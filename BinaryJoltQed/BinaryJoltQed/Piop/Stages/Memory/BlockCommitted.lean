import BinaryJoltQed.Piop.Stages.Memory.Block
import BinaryJoltQed.Piop.Stages.Memory.ImageCert

/-!
# The block `memory.read`, `memory.image`, `memory.value` of a committed program

For a committed program the verifier does not hold the image, so `memory.value` cannot compute
the initial memory `ι = M̃₀(a_ram, p)` itself. In characteristic two `ι` is the sum
`RamInitialInput + RamInitialImage` of the input words and the image words read at `(a_ram, p)`
(`initialMemoryAt_eq_input_add_image`), because the two supports are disjoint. The verifier
computes `RamInitialInput` from the statement (`inputMemoryAtMeta`), and `memory.image` between
the two stages has the prover send `RamInitialImage` and reduces it to an opening of the image
face of the static table. `memory.value` then runs at `ι = RamInitialInput + v` for the sent
value `v` (`memoryValueStageAt`). In transcript order, with the formulas in the docstrings of
`memoryReadStage`, `memoryImageStage` and `memoryValueStageAt`:

```
memory.read
  The verifier draws τ, γ, γ_p and (β_R, β_M, β_O); a + t rounds of degree three give (a_ram, r₄).
  The prover sends the read values; the verifier checks the terminal equation.
memory.image, at (a_ram, p)
  The prover sends v = RamInitialImage; the verifier draws β; m rounds of degree two give u.
  The prover sends the 256 image columns at u_row; the verifier checks the terminal equation
  and draws the column point ρ_col.
memory.value, on the value claims of memory.read at ι = RamInitialInput(a_ram, p) + v
  The verifier draws (γ_v, γ_f) and (β_reg, β_ram); t rounds of degree four give r₅.
  The prover sends rdWa, store, inc and ramRa; the verifier checks the terminal equation.
```

The block `memoryReadImageValue` is this script:

```
protocol
  input x
  run y ← fun _ => (memoryReadStage admitted bitsOf).script x
  run v ← fun _ => memoryImage admitted.committedMeta staticOf (imageInputOfRead y.openings)
  run z, oracles o ← fun _ =>
    (memoryValueStageAt admitted bitsOf id).script (valueViewOfImage y.openings v)
  output ⟨y, v, z⟩, oracles o
```

* The first `run` is `memory.read` on the input claims `x`; `y` is its output.
* The second `run` is `memory.image` at the address point and the bit point of `y`
  (`imageInputOfRead`); `v` is its output, whose field `v.claim` is the sent value
  `RamInitialImage`.
* The third `run` is `memory.value` on the value claims of `y` at
  `ι = RamInitialInput(a_ram, p) + v.claim` (`valueViewOfImage`); `z` is its output, and
  `oracles o` is the committed data, which the block passes on unchanged.
* The output line keeps the three outputs (`MemoryReadImageValueOutput`).

The input claims of the block are those of `memory.read` (`ReadValueInputHolds`), as in
`Memory/Block.lean`. Its output claims (`MemoryReadImageValueOutput.Holds`) are the claims of
`memory.read` that the later stages do not read (`UntouchedReadClaims`), the openings of
`memory.value` at `(a_ram, p, r₅)`, and the face claim of the image face, which the static
opening checks later. For an honest key (`StaticEncodes`) the block is certified with error
`(4a + 3t + 1) / |F| + (2m + 2) / |F| + (4t + 2) / |F| = (4a + 2m + 7t + 5) / |F|`, the sum of
the errors of the three stages.

## Main definitions

* `CommittedMeta.inputWord`, `inputMemoryAtMeta`: the input words of the statement and
  `RamInitialInput(a_ram, p)`, from the committed metadata.
* `imageInputOfRead`, `valueViewOfImage`, `readImageCarried`: the inputs of `memory.image` and
  `memory.value`, and the claim that `memory.image` carries.
* `MemoryReadImageValueOutput`, `MemoryReadImageValueOutput.Holds`: the output and its claims.
* `memoryReadImageValue`, `memoryReadImageValueTranscript`, `memoryReadImageValueStage`: the
  block, its transcript and the block as a stage.

## Main statements

* `initialMemoryAt_eq_input_add_image`: `M̃₀ = RamInitialInput + RamInitialImage`.
* `readImageCarried_iff`, `readImageCarried_true_iff`: the carried claim at a sent value, and at
  the true image value the identities of `memory.read`'s value claims.
* `memoryReadImageValue_eq_bind`: the block is the three `run` lines and the output line, by
  `rfl`.
* `eval_memoryReadImageValue`: the checks of the three stages in order, with `memory.value` at
  `ι = RamInitialInput + v.claim`.
* `soundAt_memoryReadImageValue`, `completeAt_memoryReadImageValue`, `memoryReadImageValue_cert`,
  `memoryReadImageValueStage_errBound`: for an honest key the block is sound, complete and
  certified with error `(4a + 2m + 7t + 5) / |F|`.

## Implementation notes

The image line runs the one script `memoryImage`, whose messages and checks do not depend on the
claim it carries. Soundness and completeness pick that claim from the output `y` of
`memory.read` (`memoryImage_bindScope`, `memoryImage_bindComplete`): it is `readImageCarried`,
the input claims of `memory.value` at the sent value. At the true image value these are the
identities of the value claims of `memory.read` at `M̃₀(a_ram, p)`, for an honest key
(`readImageCarried_true_iff`). `readImageCarried` is irreducible, so that matching the block
against the certificate of `memory.image` does not unfold it. As in `Memory/Block.lean`, the
block is its own `Stage` and not `Stage.seq`, because it keeps the outputs of all three stages.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (lines 28-268): `memory.read`
  (lines 42-54), `memory.image` (55-60), `memory.value` with the image value and the input
  evaluation (81-104).
* `crates/binary-jolt-verifier/src/stages/memory/value/verify.rs:187-211`: `memory.value` reads
  the image value of `memory.image` for a committed program.
* `crates/binary-jolt-verifier/src/claims/val_evaluation.rs:251-284`
  (`RamValEvaluationSymbolic::input_expression`): `RamInitialInput + RamInitialImage` is added to
  both RAM claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier (Admitted wordCount wordLE)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

/-! ## The initial memory -/

/-- **The input word at RAM word `k`**, zero outside the input segment, from the committed
metadata: the input word at every RAM word (Rust's `input_words` lists only the nonzero
ones), the word that `Admitted.inputWord` reads from the statement.
`crates/binary-jolt-verifier/src/statement.rs::input_words` -/
def CommittedMeta.inputWord (cm : CommittedMeta) (k : ℕ) : UInt64 :=
  if cm.io.inputIndex ≤ k ∧ k < cm.io.inputIndex + wordCount cm.inputs then
    wordLE cm.inputs (k - cm.io.inputIndex)
  else 0

/-- The committed metadata reads the statement's input words. -/
theorem committedMeta_inputWord (adm : Admitted) (k : ℕ) :
    adm.committedMeta.inputWord k = adm.inputWord k :=
  rfl

/-- **`RamInitialInput(a_ram, p)`**: the input words read at the address point and the bit
point. The verifier computes it from the statement, without the image.
`crates/binary-jolt-verifier/src/public/ram_init.rs::evaluate` -/
def inputMemoryAtMeta (cm : CommittedMeta) (aRam : Fin (Tables.logKRam cm.widths) → F128)
    (p : Fin 6 → F128) : F128 :=
  twoPartValue aRam p fun k i => Tables.wordBit (cm.inputWord k.val).toBitVec i

/-- A bit of an exclusive or is the sum of the bits, in characteristic two. -/
private theorem wordBit_xor_eq_add (a b : BitVec 64) (i : Fin 64) :
    Tables.wordBit (R := F128) (a ^^^ b) i = Tables.wordBit a i + Tables.wordBit b i := by
  simp only [Tables.wordBit, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;>
    simp [Tables.ofBool, CharTwo.add_self_eq_zero]

/-- **The initial memory is the input words plus the image words**:
`M̃₀(a_ram, p) = RamInitialInput(a_ram, p) + RamInitialImage(a_ram, p)`, since each initial word is
the exclusive or of its image and input words (`Admitted.initialRam_xor_inputRam`). -/
theorem initialMemoryAt_eq_input_add_image (admitted : Admitted)
    (aRam : Fin admitted.logKRam → F128) (p : Fin 6 → F128) :
    initialMemoryAt (admitted := admitted) aRam p =
      inputMemoryAtMeta admitted.committedMeta aRam p +
        twoPartValue aRam p fun k i => Tables.wordBit (admitted.imageRam k) i := by
  have word (k : Fin (2 ^ admitted.logKRam)) :
      admitted.pub.initialRam k = admitted.imageRam k ^^^ admitted.inputRam k := by
    rw [← admitted.initialRam_xor_inputRam k, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]
  simp only [initialMemoryAt, inputMemoryAtMeta, twoPartValue, Tables.initialRam, word,
    wordBit_xor_eq_add, mul_add, Finset.sum_add_distrib]
  exact add_comm _ _

/-! ## The records and the claims -/

variable {admitted : Admitted}

/-- **The point of `memory.image`**: the address point `a_ram` and the bit point `p` of the
output of `memory.read`. `crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:76-90` -/
def imageInputOfRead (y : ReadOutput admitted) : ImageInput admitted.committedMeta :=
  ⟨y.aRam, y.p⟩

/-- **The input of `memory.value`**: the value claims of `memory.read` (`valueInputOfRead`)
beside `ι = RamInitialInput(a_ram, p) + v.claim`, with `v.claim` the image value
`RamInitialImage` that the prover sent in `memory.image`. -/
def valueViewOfImage (y : ReadOutput admitted) (v : ImageOutput admitted.committedMeta) :
    ValueInput admitted × F128 :=
  (valueInputOfRead y, inputMemoryAtMeta admitted.committedMeta y.aRam y.p + v.claim)

/-- **The claim that `memory.image` carries**: the input claims of `memory.value` at the image
value `v`, the identities of the value claims of `memory.read` at
`ι = RamInitialInput(a_ram, p) + v`. It is irreducible, so that matching the block against the
certificate of `memory.image` does not unfold it; `readImageCarried_iff` states it. -/
@[irreducible] def readImageCarried {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)
    (y : ReadOutput admitted) : ImageInput admitted.committedMeta → F128 → O.Data → Prop :=
  fun _ v d => ((valueInputOfRead y, inputMemoryAtMeta admitted.committedMeta y.aRam y.p + v),
    bitsOf d) ∈ valueInputLanguageAt admitted

variable (admitted) in
/-- **The output of the block**: the outputs of `memory.read`, `memory.image` and
`memory.value`. -/
structure MemoryReadImageValueOutput where
  /-- The point `(a_ram, r₄)`, `p`, `γ_p`, the sent values and `r₃` of `memory.read`. -/
  read : ReadStageOutput admitted
  /-- The image value and the face claim of the image face. -/
  image : ImageOutput admitted.committedMeta
  /-- The points `(a_ram, p, r₅)` and the openings of `memory.value`. -/
  value : ValueOutput admitted

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)
  (staticOf : O.Data → StaticTable admitted.committedMeta.shape)

/-- **The claims after the block**: the claims of `memory.read` that the later stages do not
read, the openings of `memory.value` at `(a_ram, p, r₅)` and the face claim of the image face. -/
def MemoryReadImageValueOutput.Holds (z : MemoryReadImageValueOutput admitted) (d : O.Data) :
    Prop :=
  UntouchedReadClaims z.read (bitsOf d) ∧ (z.value, bitsOf d) ∈ valueOutputLanguage admitted ∧
    z.image.opening.Holds staticOf d

/-- **The carried claim at the value `v`** is the input claims of `memory.value` at
`ι = RamInitialInput(a_ram, p) + v`. -/
theorem readImageCarried_iff (y : ReadOutput admitted) (x : ImageInput admitted.committedMeta)
    (v : F128) (d : O.Data) :
    readImageCarried bitsOf y x v d ↔
      ((valueInputOfRead y, inputMemoryAtMeta admitted.committedMeta y.aRam y.p + v), bitsOf d) ∈
        valueInputLanguageAt admitted := by
  rw [readImageCarried]

/-- **At the true image value the carried claim is the identities of `memory.read`'s value
claims**, for an honest key: the true value is `RamInitialImage` (`trueImageEval_eq_imageRam`),
and `RamInitialInput + RamInitialImage = M̃₀` (`initialMemoryAt_eq_input_add_image`). -/
theorem readImageCarried_true_iff {staticOf : O.Data → StaticTable admitted.committedMeta.shape}
    (encodes : StaticEncodes admitted staticOf) (y : ReadOutput admitted) (d : O.Data) :
    readImageCarried bitsOf y (imageInputOfRead y)
        (trueImageEval _ (staticOf d) (imageInputOfRead y)) d ↔
      (valueInputOfRead y, bitsOf d) ∈ valueInputLanguage admitted := by
  rw [readImageCarried, trueImageEval_eq_imageRam encodes]
  erw [← initialMemoryAt_eq_input_add_image]
  exact Iff.rfl

/-! ## The block -/

variable (admitted)

/-- **The messages and challenges of the block**: those of `memory.read`, of `memory.image`
(`memoryImageBase`, the same at every carried claim) and of `memory.value`. -/
abbrev memoryReadImageValueSpec : OracleProtocolSpec :=
  (memoryReadStage admitted bitsOf).spec.append fun _ =>
    (memoryImageBase admitted.committedMeta staticOf).spec.append fun _ =>
      (memoryValueStageAt admitted bitsOf id).specThenOutput

/-- **The block**: `memory.read`, then `memory.image` at its point, then `memory.value` on its
value claims at `ι = RamInitialInput + v`; the output is the three outputs. -/
def memoryReadImageValue : Choreo.OracleScript (ReadInput admitted) O
    (MemoryReadImageValueOutput admitted) O (memoryReadImageValueSpec admitted bitsOf staticOf)
    Unit Unit :=
  protocol
    input x
    run y ← fun _ => (memoryReadStage admitted bitsOf).script x
    run v ← fun _ => memoryImage admitted.committedMeta staticOf (imageInputOfRead y.openings)
    run z, oracles o ← fun _ =>
      (memoryValueStageAt admitted bitsOf id).script (valueViewOfImage y.openings v)
    output ⟨y, v, z⟩, oracles o

/-- **The block is the three `run` lines and the output line**, by definition. -/
theorem memoryReadImageValue_eq_bind (x : ReadInput admitted) :
    memoryReadImageValue admitted bitsOf staticOf x =
      ((memoryReadStage admitted bitsOf).script x).bind fun y =>
        (memoryImage admitted.committedMeta staticOf (imageInputOfRead y.openings)).bind fun v =>
          ((memoryValueStageAt admitted bitsOf id).script
            (valueViewOfImage y.openings v)).bind fun z => outputLine ⟨y, v, z⟩ :=
  rfl

/-- **The transcript of the block**: the transcripts of `memory.read`, `memory.image` and
`memory.value`, in order. -/
def memoryReadImageValueTranscript
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trImage : OracleTranscript (memoryImageBase admitted.committedMeta staticOf).spec)
    (trValue : OracleTranscript (memoryValueStageAt admitted bitsOf id).spec) :
    OracleTranscript (memoryReadImageValueSpec admitted bitsOf staticOf) :=
  Generic.Transcript.append _ (fun _ => _) trRead
    (Generic.Transcript.append _ (fun _ => _) trImage
      (Generic.Transcript.append _ (fun _ => _) trValue ⟨⟩))

/-- **The checks of three `run` lines and an `output` line**, the later lines reading the
outputs of the earlier ones: on the transcripts `tr₁`, `tr₂` and `tr₃` of the three runs, the
checks of each run in order and the output `out` of the three outputs. The data is kept. -/
private theorem eval_threeRuns {A B C E : Type} {S₁ S₂ S₃ : OracleProtocolSpec}
    (r₁ : Choreo .oracle (.base O) O Unit Unit A S₁)
    (r₂ : A → Choreo .oracle (.base O) O Unit Unit B S₂)
    (r₃ : A → B → Choreo .oracle (.base O) O Unit Unit C S₃) (out : A → B → C → E)
    (d : O.Data) (k₁ : ∀ tr, (r₁.eval d tr).2.2 = d) (k₂ : ∀ y tr, ((r₂ y).eval d tr).2.2 = d)
    (k₃ : ∀ y v tr, ((r₃ y v).eval d tr).2.2 = d) (tr₁ : OracleTranscript S₁)
    (tr₂ : OracleTranscript S₂) (tr₃ : OracleTranscript S₃) :
    ((r₁.bind fun y => (r₂ y).bind fun v => (r₃ y v).bind fun z => outputLine (out y v z)).eval d
        (Generic.Transcript.append _ (fun _ => _) tr₁ (Generic.Transcript.append _ (fun _ => _)
          tr₂ (Generic.Transcript.append _ (fun _ => _) tr₃ ⟨⟩)))) =
      let first := r₁.eval d tr₁
      let second := (r₂ first.2.1).eval d tr₂
      let third := (r₃ first.2.1 second.2.1).eval d tr₃
      (first.1 ++ second.1 ++ third.1, out first.2.1 second.2.1 third.2.1, d) := by
  erw [Choreo.eval_bind]
  dsimp only
  rw [k₁ tr₁]
  erw [Choreo.eval_bind]
  dsimp only
  rw [k₂ _ tr₂]
  erw [Choreo.eval_bind]
  dsimp only
  rw [k₃ _ _ tr₃]
  refine Prod.ext ?_ rfl
  rw [List.append_assoc]
  exact congrArg (_ ++ ·) (congrArg (_ ++ ·) (List.append_nil _))

/-- **The verifier's checks**, in transcript order: those of `memory.read` on `trRead`
(`eval_memoryRead`), of `memory.image` on `trImage` at the point of `memory.read`
(`eval_memoryImage`), and of `memory.value` on `trValue` (`eval_memoryValueAt`) at the value
claims of `memory.read` and `ι = RamInitialInput(a_ram, p) + v`, with `v` the image value of
`memory.image`. The output is the three outputs, and the data is kept. -/
theorem eval_memoryReadImageValue (x : ReadInput admitted) (d : O.Data)
    (trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec)
    (trImage : OracleTranscript (memoryImageBase admitted.committedMeta staticOf).spec)
    (trValue : OracleTranscript (memoryValueStageAt admitted bitsOf id).spec) :
    (memoryReadImageValue admitted bitsOf staticOf x).eval d
        (memoryReadImageValueTranscript admitted bitsOf staticOf trRead trImage trValue) =
      let read := (memoryRead admitted bitsOf x).eval d trRead
      let image := (memoryImage admitted.committedMeta staticOf
        (imageInputOfRead read.2.1.openings)).eval d trImage
      let value := ((memoryValueStageAt admitted bitsOf id).script
        (valueViewOfImage read.2.1.openings image.2.1)).eval d trValue
      (read.1 ++ image.1 ++ value.1, ⟨read.2.1, image.2.1, value.2.1⟩, d) := by
  rw [memoryReadImageValue_eq_bind, memoryRead_eq_script]
  exact eval_threeRuns ((memoryReadStage admitted bitsOf).script x)
    (fun y => memoryImage admitted.committedMeta staticOf (imageInputOfRead y.openings))
    (fun y v => (memoryValueStageAt admitted bitsOf id).script (valueViewOfImage y.openings v))
    MemoryReadImageValueOutput.mk d ((memoryReadStage_cert admitted bitsOf).keeps x d)
    (fun y => memoryImage_keeps admitted.committedMeta staticOf (imageInputOfRead y.openings) d)
    (fun y v => (memoryValueStageAt_cert admitted bitsOf id).keeps (valueViewOfImage y.openings v)
      d) trRead trImage trValue

/-- **The block as a stage**, from the claims of `memory.read` to the claims after the block.
Each challenge is charged by the stage that draws it. -/
def memoryReadImageValueStage :
    Stage O (ReadInput admitted) (MemoryReadImageValueOutput admitted) where
  spec := memoryReadImageValueSpec admitted bitsOf staticOf
  script := memoryReadImageValue admitted bitsOf staticOf
  Pre x d := ReadValueInputHolds x (bitsOf d)
  Post z d := z.Holds bitsOf staticOf d
  err := (memoryReadStage admitted bitsOf).errThen <|
    (memoryImageBase admitted.committedMeta staticOf).errThen
      (memoryValueStageAt admitted bitsOf id).errThenOutput
  errBound := (memoryReadStage admitted bitsOf).errBound +
    ((memoryImageBase admitted.committedMeta staticOf).errBound +
      (memoryValueStageAt admitted bitsOf id).errBound)

/-! ## Soundness and completeness -/

variable {staticOf}

/-- **The block is sound** for an honest key: from false claims before the block, an accepting run
ends with true claims after it only through a bad challenge of one of the three stages. If a value
claim of `memory.read` is false, the carried claim at the true image value is false
(`readImageCarried_true_iff`); `memory.image` then ends with a false carried claim or catches a
false image value, and from a false carried claim `memory.value` catches the false claim. -/
theorem soundAt_memoryReadImageValue (encodes : StaticEncodes admitted staticOf)
    (x : ReadInput admitted) (d : O.Data) :
    SoundAt (memoryReadImageValue admitted bitsOf staticOf x) d (ReadValueInputHolds x (bitsOf d))
      (fun z d => z.Holds bitsOf staticOf d)
      (memoryReadImageValueStage admitted bitsOf staticOf).err := by
  refine (memoryReadStage_cert admitted bitsOf).bindScope (frame := True) (fun h => h.1)
    fun y => ?_
  refine memoryImage_bindScope _ staticOf (readImageCarried bitsOf y.openings)
    (x := imageInputOfRead y.openings) (frame := UntouchedReadClaims y (bitsOf d))
    (fun ⟨h, u⟩ => ⟨(memoryReadStage_post_iff bitsOf y d).mpr
      ⟨(readImageCarried_true_iff bitsOf encodes y.openings d).mp h, u⟩, trivial⟩) fun v => ?_
  refine (memoryValueStageAt_cert admitted bitsOf id).bindScope
    (frame := v.opening.Holds staticOf d ∧ UntouchedReadClaims y (bitsOf d))
    (fun ⟨c, o, u⟩ => ⟨⟨(readImageCarried_iff bitsOf _ _ _ d).mpr c, o⟩, u⟩) fun z => ?_
  exact soundAt_output fun ⟨u, value, o⟩ => ⟨value, o, u⟩

/-- **The block is complete** for an honest key: from true claims before the block, every honest
run accepts, keeps the data and ends with true claims after it. -/
theorem completeAt_memoryReadImageValue (encodes : StaticEncodes admitted staticOf)
    {x : ReadInput admitted} {d : O.Data} (pre : ReadValueInputHolds x (bitsOf d)) :
    CompleteAt (memoryReadImageValue admitted bitsOf staticOf x) d
      fun z e => e = d ∧ z.Holds bitsOf staticOf d := by
  refine (memoryReadStage_cert admitted bitsOf).bindComplete pre fun y post => ?_
  have bridge := (memoryReadStage_post_iff bitsOf y d).mp post
  refine memoryImage_bindComplete _ staticOf (readImageCarried bitsOf y.openings)
    (x := imageInputOfRead y.openings)
    ((readImageCarried_true_iff bitsOf encodes y.openings d).mpr bridge.1) fun v image => ?_
  refine (memoryValueStageAt_cert admitted bitsOf id).bindComplete
    ((readImageCarried_iff bitsOf _ _ _ d).mp image.1) fun z value => ?_
  exact completeAt_output ⟨rfl, bridge.2, value, image.2⟩

/-- **The block keeps the committed data**: each stage keeps it, and so does the output line. -/
private theorem memoryReadImageValue_keeps (x : ReadInput admitted) (d : O.Data)
    (tr : OracleTranscript (memoryReadImageValueSpec admitted bitsOf staticOf)) :
    ((memoryReadImageValue admitted bitsOf staticOf x).eval d tr).2.2 = d := by
  rw [memoryReadImageValue_eq_bind]
  exact eval_bind_keeps ((memoryReadStage_cert admitted bitsOf).keeps x d)
    (fun y => eval_bind_keeps (memoryImage_keeps _ staticOf (imageInputOfRead y.openings) d)
      fun _ => eval_bind_keeps ((memoryValueStageAt_cert admitted bitsOf id).keeps _ d)
        fun _ _ => rfl) tr

/-- **The block is certified** for an honest key, with the sum of the errors of the three
stages. -/
theorem memoryReadImageValue_cert (encodes : StaticEncodes admitted staticOf) :
    (memoryReadImageValueStage admitted bitsOf staticOf).Cert :=
  Stage.Cert.of_inputs (memoryReadImageValue_keeps admitted bitsOf)
    (fun _ _ pre => completeAt_memoryReadImageValue admitted bitsOf encodes pre)
    (soundAt_memoryReadImageValue admitted bitsOf encodes)
    ((memoryReadStage_cert admitted bitsOf).sum_errThen_le
      ((memoryImageBase_cert _ staticOf).sum_errThen_le
        (memoryValueStageAt_cert admitted bitsOf id).sum_errThenOutput_le))

variable (staticOf)

/-- **The error of the block** is `(4a + 2m + 7t + 5) / |F|`: `(4a + 3t + 1) / |F|` for
`memory.read` (`memoryReadStage_errBound`), `(2m + 2) / |F|` for `memory.image`
(`memoryImageBase_errBound`) and `(4t + 2) / |F|` for `memory.value`
(`memoryValueStageAt_errBound`). -/
theorem memoryReadImageValueStage_errBound :
    (memoryReadImageValueStage admitted bitsOf staticOf).errBound =
      (4 * admitted.logKRam + 2 * admitted.program.logImageWords + 7 * admitted.logT + 5 :
        ℝ≥0∞) / Fintype.card F128 := by
  rw [show (memoryReadImageValueStage admitted bitsOf staticOf).errBound = _ + (_ + _) from rfl,
    memoryReadStage_errBound, memoryImageBase_errBound, memoryValueStageAt_errBound,
    ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  congr 1
  rw [show admitted.committedMeta.logImageWords = admitted.program.logImageWords from rfl]
  ring

end BinaryJoltQed.Piop.Stages
