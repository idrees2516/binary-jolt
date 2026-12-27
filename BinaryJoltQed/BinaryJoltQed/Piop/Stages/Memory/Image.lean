import BinaryJoltQed.Piop.Stages.Batch
import BinaryJoltQed.Piop.Stages.Beside
import BinaryJoltQed.Piop.Stages.Memory.ImageShift
import BinaryJoltQed.Piop.Stages.Static.Openings

/-!
# The image reduction `memory.image` of a committed program

In committed mode the verifier does not hold the program image, so it cannot evaluate the initial
RAM image `RamInitialImage(a_ram, r_bit)` that `memory.value` adds to its RAM claims. The prover
sends that value, and `memory.image` reduces it to the 256 columns of the image face of the static
table at a row point, which the static opening then checks. The stage runs between `memory.read`
and `memory.value` (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:55-60`), at the
final point `(a_ram, r_bit)` of `memory.read`.

With `m = log_image_words`, `start = image_start` and the image words `M_j` at RAM words
`start + j` for `j < 2^m`, the sent value is true when

`RamInitialImage = ∑_j ShiftEq(a_ram, start, j) · lift(M_j, r_bit)`,

where `ShiftEq(a_ram, start, j) = eq(a_ram, start + j)` (`shiftTable`) and
`lift(M, r_bit) = ∑_i eq(r_bit, i) M[i]` is the word read at the bit point. On the image face, word
`w` of row `r` is `M_{4 r + w}`, so `j = w + 4 r` and the sum is a Sum-check over the `m` offset
variables `u = (u_0, u_1, u_row)`.

The block `memoryImage` is two stages in sequence, the second itself the batch and then the draw
of the column point. No check reads the carried claim, so the block runs the stages beside the
trivial claim `True`, and `memoryImageStage` has the messages, the script and the errors of these
stages (`memoryImageBase`) at every carried claim:

```
protocol
  input x
  run v ← fun _ => (imageSendStage cm staticOf fun _ _ _ => True).script x
  run e, oracles o ← fun _ =>
    ((imageBatchStage cm staticOf fun _ _ _ => True).seq
      (imageDrawStage cm staticOf fun _ _ _ => True) id).script v
  output e, oracles o
```

* `imageSendStage`: the prover sends `RamInitialImage`; `v` holds it beside the point `x`.
* `imageBatchStage`: the batch of one member, over the `m` offset rounds of degree two; the
  prover sends the 256 columns `c_ℓ` of the image face at the row point `u_row`.
* `imageDrawStage`: the verifier draws the column point `ρ_col` and outputs the face claim.

`memoryImageStage` lists the verifier's steps and the error `(2m + 2) / |F|`.

## Main definitions

* `ImageInput`, `ImageColumns`, `ImageOutput`: the point of the stage, the claims after the batch
  and the claims after the stage.
* `imageWordWeight`, `imageTerm`: the word weights and the terminal term of Rust.
* `imageWordTable`, `trueImageEval`, `imageSummand`: the image words of the table at the bit
  point, the true image value and the member's polynomial.
* `imageBatch`, `imageSendStage`, `imageBatchStage`, `imageDrawStage`, `memoryImageBase`,
  `memoryImageStage`: the batch and the stages.
* `memoryImage`, `memoryImageTranscript`: the block and its transcript.

## Main statements

* `memoryImage_eq_script`: the block is the script of the stage, by `rfl`.
* `eval_memoryImage`: the verifier's checks on a full transcript, in transcript order.
* `memoryImageStage_errBound`: the error of the stage is `(2m + 2) / |F|`.

`Memory/ImageCert.lean` certifies the stage (`memoryImageStage_cert`).

## Implementation notes

The sent value is a claim about the static table, which the verifier reads only through the openings
at the end. If the input claims of the stage were `True`, they could never be false, and its
soundness would say nothing. So the stage carries a claim `Carried x v d` about the sent value `v`
for a later stage to check: its input claims are `Carried x (trueImageEval x) d`, and its output
claims are `Carried x v d` and the true face claim. In the committed block, `Carried` is the input
claims of `memory.value` at `v`. If they are false at the true image value, an accepting run ends
with true output claims only through a bad challenge: a false sent value fails the batch, and the
true one leaves the claims of `memory.value` false.

The batch point has `2 + (m - 2)` coordinates, the two word coordinates first and then the row
coordinates of the image face (`StaticShape.rowBits`), so the row point is a suffix of the batch
point without a cast; `m ≥ 2` (`CommittedMeta.imageGeTwo`) makes the count `m`. Rust computes
`ShiftEq` at `u` with a carry automaton (`shiftAutomaton`); `ImageShift.lean` proves it is the
multilinear extension of `shiftTable`.

## References

* `crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:71-108` (`from_upstream`): the
  point `(a_ram, r_bit)`, `start` and `m`; lines 129-167 (`parts`, `inputs` and `outputs` of
  `impl Batch for Inputs`): one sent value before the coefficient and 256 after the rounds;
  lines 245-274 (`finish`): the draw of `ρ_col` and the face claim at `u[2..]`.
* `crates/binary-jolt-verifier/src/stages/engine.rs:706-728` (`verify`): the sent inputs, then
  one coefficient per member.
* `crates/binary-jolt-verifier/src/stages/memory/image/mod.rs:203-223` (`geometry_for_image`): one
  member on `m` rounds of degree two (`ImageInitEvalSymbolic::degree`,
  `crates/binary-jolt-verifier/src/claims/image_init.rs:90-92`).
* `crates/binary-jolt-verifier/src/claims/image_init.rs:93-116`: the input claim `RamInitialImage`
  and the terminal `ShiftEq · ∑_ℓ WordWeight(ℓ) · ImageColumn(ℓ)`, with `ShiftEq` and the word
  weights of `crates/binary-jolt-verifier/src/stages/memory/image/mod.rs:147-176` (`leaves`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open Tables (ofBool)
open scoped ENNReal Interactive.Choreo.ProtocolNotation

variable (cm : CommittedMeta)

/-! ## The claims -/

/-- **The point of `memory.image`**: the RAM address point `a_ram` and the bit point `r_bit` of
the final point of `memory.read`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:76-90` -/
structure ImageInput where
  /-- The RAM address point `a_ram`. -/
  aRam : Fin (Tables.logKRam cm.widths) → F128
  /-- The bit point `r_bit`, which `memory.read` and `memory.value` call `p`. -/
  rBit : Fin 6 → F128

/-- **The claims after the batch of `memory.image`**: the point, the sent value
`RamInitialImage` and the 256 claimed columns of the image face at the row point `u_row`. -/
structure ImageColumns where
  /-- The point `(a_ram, r_bit)`. -/
  input : ImageInput cm
  /-- The sent value `RamInitialImage`. -/
  claim : F128
  /-- The row point `u_row` and the claimed columns `c_ℓ`. -/
  columns : StaticColumnsClaim cm.shape .image

/-- **The output of `memory.image`**: the point, the sent value `RamInitialImage`, which
`memory.value` reads, and the face claim of the image face.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:35-41` (`Output`), which
`finish` (lines 245-274) builds -/
structure ImageOutput where
  /-- The point `(a_ram, r_bit)`. -/
  input : ImageInput cm
  /-- The sent value `RamInitialImage`. -/
  claim : F128
  /-- The face claim `(u_row, ρ_col, s)` of the image face. -/
  opening : StaticFaceClaim cm.shape .image

/-! ## The weights and the terminal term -/

/-- The word coordinates `(u_0, u_1)` of a batch point. -/
def imageWordPoint {k : ℕ} (u : Fin (2 + k) → F128) : Fin 2 → F128 :=
  fun i => u (Fin.castAdd k i)

/-- The row coordinates `u_row = u[2..]` of a batch point, the row point of the image face.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:257-265` -/
def imageRowPoint {k : ℕ} (u : Fin (2 + k) → F128) : Fin k → F128 :=
  fun i => u (Fin.natAdd 2 i)

/-- **Lane `64 w + i`** of an image row: bit `i` of its word `w`.
`crates/binary-jolt-arith/src/codec.rs:288` -/
def imageLane (w : Fin (2 ^ 2)) (i : Fin (2 ^ 6)) : Fin 256 :=
  ⟨64 * w.val + i.val, by
    have hw : w.val < 4 := w.isLt
    have hi : i.val < 64 := i.isLt
    omega⟩

/-- **The word weight of lane `ℓ`**: `eq(u_word, ℓ / 64) eq(r_bit, ℓ % 64)`, the weight of bit
`ℓ % 64` of word `ℓ / 64` of a row.
`crates/binary-jolt-verifier/src/public/image_init.rs:44-70` (`word_weights`) -/
def imageWordWeight (uWord : Fin 2 → F128) (rBit : Fin 6 → F128) (ℓ : Fin 256) : F128 :=
  eq uWord (bits (⟨ℓ.val / 64, by have := ℓ.isLt; show _ < 4; omega⟩ : Fin (2 ^ 2))) *
    eq rBit (bits (⟨ℓ.val % 64, by show _ < 64; omega⟩ : Fin (2 ^ 6)))

/-- **The terminal term** of `memory.image` at the batch point `u` and the sent columns `c`:
`ShiftEq(a_ram, start, u) · ∑_ℓ WordWeight(u_0 u_1, r_bit, ℓ) · c_ℓ`.
`crates/binary-jolt-verifier/src/claims/image_init.rs:99-116` (`output_expression`) -/
def imageTerm (x : ImageInput cm) (u : Fin (2 + cm.shape.rowBits .image) → F128)
    (cols : Fin 256 → F128) : F128 :=
  shiftAutomaton x.aRam cm.imageStart u * ∑ ℓ, imageWordWeight (imageWordPoint u) x.rBit ℓ * cols ℓ

/-! ## The true value and the member -/

/-- **The image word of offset `j` at the bit point**: `lift(M_j, r_bit)`, word `j % 4` of row
`j / 4` of the image face read at `r_bit`. -/
def imageWordTable {k : ℕ} (rows : Fin (2 ^ k) → Fin 256 → Bool) (rBit : Fin 6 → F128)
    (j : Fin (2 ^ (2 + k))) : F128 :=
  mleAt rBit fun i => ofBool (rows (Tables.slice j 2 k) (imageLane (Tables.slice j 0 2) i))

/-- **The true value of `RamInitialImage`** for the static table `tbl`:
`∑_j eq(a_ram, start + j) lift(M_j, r_bit)` over the `2^m` image words `M_j` of its image face.
For an honest key it is the initial image of the program read at `(a_ram, r_bit)`
(`trueImageEval_eq_imageRam`). -/
def trueImageEval (tbl : StaticTable cm.shape) (x : ImageInput cm) : F128 :=
  ∑ j : Fin (2 ^ (2 + cm.shape.rowBits .image)),
    shiftTable x.aRam cm.imageStart j * imageWordTable tbl.image x.rBit j

/-- **The polynomial of the member** in the `m` offset variables: the product of the multilinear
extensions of `shiftTable` and `imageWordTable`, of degree at most two in each variable. Its sum
over the cube is `trueImageEval`. -/
def imageSummand (tbl : StaticTable cm.shape) (x : ImageInput cm) :
    MvPolynomial (Fin (2 + cm.shape.rowBits .image)) F128 :=
  onePartProd [shiftTable x.aRam cm.imageStart, imageWordTable tbl.image x.rBit]

/-! ## The stages -/

variable {O : OracleBundle} (staticOf : O.Data → StaticTable cm.shape)

/-- **The batch of `memory.image`**: one member on the `m` offset rounds of degree two, from the
sent value `RamInitialImage` about the polynomial `imageSummand`, at the batch point `u`. The
honest prover sends the 256 columns of the image face at `u_row`; the term is `imageTerm`, and
the output claims are that the sent columns are the columns of the face.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:116-194` (`impl Batch for Inputs`)
-/
def imageBatch :
    Batch O (WithValue (ImageInput cm) F128) (ImageColumns cm) where
  Member := Unit
  rounds := 2 + cm.shape.rowBits .image
  window _ := MemberWindow.full
  degree _ := 2
  degree_pos _ := by decide
  deferred := none
  Points := Fin (2 + cm.shape.rowBits .image) → F128
  SentOut := Fin 256 → F128
  points _ u := u
  claim x _ := x.value
  term x u cols _ := imageTerm cm x.claims u cols
  makeOutput x u _ cols _ := ⟨x.claims, x.value, ⟨imageRowPoint u, cols⟩⟩
  summand x d _ := imageSummand cm (staticOf d) x.claims
  honestSent x u d := staticFaceColumns (staticOf d) .image (imageRowPoint u)
  Pre x d := x.value = Hosted.cubeSum (imageSummand cm (staticOf d) x.claims)
  Post z d := z.columns.Holds staticOf d

variable (Carried : ImageInput cm → F128 → O.Data → Prop)

/-- **The send of `RamInitialImage`**: the prover sends the value `v`, which the honest prover
computes as `trueImageEval`. Input claims: `Carried` at the true value. Output claims: `v` is
the sum of the member's polynomial, and `Carried` at `v`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:137-144` (`inputs`) -/
def imageSendStage : Stage O (ImageInput cm) (WithValue (ImageInput cm) F128) :=
  sendStage F128 (fun x d => trueImageEval cm (staticOf d) x)
    (fun x d => Carried x (trueImageEval cm (staticOf d) x) d)
    fun y d => (imageBatch cm staticOf).Pre y d ∧ Carried y.claims y.value d

/-- **The batch of `memory.image` beside the carried claim**: the messages, checks and error of
`imageBatch`. Input claims: the sent value is the sum of `imageSummand`, and `Carried` at the
point and the sent value. Output claims: the sent columns are the columns of the image face at
`u_row`, and `Carried`, which the batch passes on unchanged. -/
def imageBatchStage : Stage O (WithValue (ImageInput cm) F128) (ImageColumns cm) :=
  (imageBatch cm staticOf).stage.besideKept (fun y => (y.claims, y.value))
    (fun z => (z.input, z.claim)) fun k d => Carried k.1 k.2 d

/-- The claims after the draw of `ρ_col`: the point and the sent value pass on, and the face
claim is `staticFaceClaimOf` of the claimed columns. -/
def imageOutputOf (z : ImageColumns cm) (ρ : Fin 8 → F128) : ImageOutput cm :=
  ⟨z.input, z.claim, staticFaceClaimOf z.columns ρ⟩

/-- **The draw of the column point** `ρ_col` of the image face, beside the carried claim. Input
claims: the claimed columns are the columns of the image face at `u_row`, and `Carried`. Output
claims: `Carried`, and the face claim `(u_row, ρ_col, c_i + ρ_7 (c_i + c_{128+i}))` of the image
face (`imageOutputOf`). It charges `1 / |F|`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs:266`
(`static_columns(transcript, Face::Image)`) -/
def imageDrawStage : Stage O (ImageColumns cm) (ImageOutput cm) :=
  drawMapStage (Fin 8 → F128) (imageOutputOf cm)
    (fun z d => z.columns.Holds staticOf d ∧ Carried z.input z.claim d)
    (fun y d => Carried y.input y.claim d ∧ y.opening.Holds staticOf d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The stages of `memory.image` beside no carried claim**: its messages, checks and errors,
which `memoryImageStage` keeps at every carried claim. -/
def memoryImageBase : Stage O (ImageInput cm) (ImageOutput cm) :=
  (imageSendStage cm staticOf fun _ _ _ => True).seq
    ((imageBatchStage cm staticOf fun _ _ _ => True).seq
      (imageDrawStage cm staticOf fun _ _ _ => True) id) id

/-- **`memory.image`**, from `Carried` at the true image value to `Carried` at the sent value and
the true face claim of the image face. With `start = image_start`, `m = log_image_words` and the
point `(a_ram, r_bit)` of `memory.read`:

1. The prover sends `v = RamInitialImage` (`imageSendStage`).
2. The verifier draws the batching coefficient `β`.
3. The `m` rounds of degree two run from `target₀ = β v`. In round `i` the prover sends `gᵢ`
   without its coefficient of `X`, which the verifier recovers from `gᵢ(0) + gᵢ(1) = targetᵢ`;
   it draws `uᵢ` and sets `targetᵢ₊₁ = gᵢ(uᵢ)`. The challenges are the point `u` and the last
   target is the final value `v'`.
4. The prover sends the 256 columns `c_ℓ`.
5. The verifier checks `v' = β ShiftEq(a_ram, start, u) ∑_ℓ WordWeight(u_0 u_1, r_bit, ℓ) c_ℓ`.
6. It draws the column point `ρ_col` and outputs `v` and the face claim
   `(u_row, ρ_col, c_i + ρ_7 (c_i + c_{128+i}))` (`imageDrawStage`).

The error is `1 / |F|` at `β`, `2 / |F|` at each of the `m` rounds and `1 / |F|` at `ρ_col`
(`memoryImageStage_errBound`). -/
def memoryImageStage : Stage O (ImageInput cm) (ImageOutput cm) :=
  { memoryImageBase cm staticOf with
    Pre x d := Carried x (trueImageEval cm (staticOf d) x) d
    Post y d := Carried y.input y.claim d ∧ y.opening.Holds staticOf d }

/-- **The block of `memory.image`**: the send of `RamInitialImage`, then the batch and the draw
of the column point (the script in the module docstring). The stages run beside the trivial
carried claim `True`, which no check reads. -/
def memoryImage : Choreo.OracleScript (ImageInput cm) O (ImageOutput cm) O
    (memoryImageBase cm staticOf).spec Unit Unit :=
  protocol
    input x
    run v ← fun _ => (imageSendStage cm staticOf fun _ _ _ => True).script x
    run e, oracles o ← fun _ =>
      ((imageBatchStage cm staticOf fun _ _ _ => True).seq
        (imageDrawStage cm staticOf fun _ _ _ => True) id).script v
    output e, oracles o

/-- **The block is the script of the stage** `memoryImageStage`, by definition. -/
theorem memoryImage_eq_script :
    memoryImage cm staticOf = (memoryImageStage cm staticOf Carried).script :=
  rfl

/-- **The transcript of `memory.image`**, in transcript order: the sent value `v`, the batching
coefficient `β`, the rounds, the sent columns and the column point `ρ_col`. -/
def memoryImageTranscript (v : F128) (β : Unit → F128)
    (rounds : OracleTranscript (imageBatch cm staticOf).roundsSpec) (cols : Fin 256 → F128)
    (ρ : Fin 8 → F128) : OracleTranscript (memoryImageBase cm staticOf).spec :=
  (imageSendStage cm staticOf fun _ _ _ => True).seqTranscript _ ⟨v, ⟨⟩⟩
    ((imageBatchStage cm staticOf fun _ _ _ => True).seqTranscript
      (imageDrawStage cm staticOf fun _ _ _ => True)
      ((imageBatch cm staticOf).transcript β rounds cols) ⟨ρ, ⟨⟩⟩)

/-- The expected final value of the batch is `β imageTerm`: one member, with a full window. -/
private theorem imageBatch_expected (x : WithValue (ImageInput cm) F128)
    (u : Fin (2 + cm.shape.rowBits .image) → F128) (β : Unit → F128) (cols : Fin 256 → F128) :
    (imageBatch cm staticOf).expected x u β cols = β () * imageTerm cm x.claims u cols :=
  ((imageBatch cm staticOf).expected_of_full (fun _ => rfl) rfl x u β cols).trans
    (Fintype.sum_unique (ι := Unit) _)

/-- On `ρ_col` the draw checks nothing and outputs `imageOutputOf`. -/
private theorem eval_imageDraw (z : ImageColumns cm) (d : O.Data) (ρ : Fin 8 → F128) :
    ((imageDrawStage cm staticOf Carried).script z).eval d ⟨ρ, ⟨⟩⟩ =
      ([], imageOutputOf cm z ρ, d) :=
  rfl

/-- **The verifier's checks**, in transcript order (steps 1-6 of `memoryImageStage`). On the
sent value `v`, the coefficient `β`, the rounds, the columns `c` and `ρ_col`, the verifier makes
the round checks of the rounds from `β v` (each coefficient of `X` recovered from its target,
`decode`), which give the point `u` and the final value `v'`, then the terminal check. It outputs
`v` and the face claim at `u_row` and `ρ_col`. The round checks pass on every transcript
(`roundChecks_decodeRounds`), so the terminal check is the test. -/
theorem eval_memoryImage (x : ImageInput cm) (d : O.Data) (v : F128) (β : Unit → F128)
    (rounds : OracleTranscript (imageBatch cm staticOf).roundsSpec) (cols : Fin 256 → F128)
    (ρ : Fin 8 → F128) :
    (memoryImage cm staticOf x).eval d (memoryImageTranscript cm staticOf v β rounds cols ρ) =
      let B := imageBatch cm staticOf
      let claim := β () * v
      let tr := B.decode claim rounds
      let u := B.point tr
      let v' := B.finalValue claim tr
      (B.roundChecks claim tr ++ [⟨"terminal", decide (v' = β () * imageTerm cm x u cols)⟩],
        ⟨x, v, ⟨imageRowPoint u, ρ, columnPartials cols (ρ 7)⟩⟩, d) := by
  rw [show memoryImage cm staticOf = (memoryImageBase cm staticOf).script from rfl]
  erw [Stage.eval_seq]
  erw [show ((imageSendStage cm staticOf fun _ _ _ => True).script x).eval d ⟨v, ⟨⟩⟩ =
    ([], ⟨x, v⟩, d) from rfl]
  dsimp only
  erw [Stage.eval_seq]
  erw [Batch.eval_stage]
  dsimp only
  have one (f : (imageBatch cm staticOf).Member → F128) : ∑ m, f m = f () :=
    Fintype.sum_unique (ι := Unit) f
  erw [← BatchSpec.expected, imageBatch_expected]
  simp only [show (imageBatch cm staticOf).deferred = none from rfl, ne_eq, not_true_eq_false,
    false_or, Option.map_none, BatchSpec.combinedClaim, one, id]
  erw [eval_imageDraw]
  simp only [List.nil_append, List.append_nil]
  rfl

/-- **The error of `memory.image`** is `(2m + 2) / |F|`: `1 / |F|` at `β`, `2 / |F|` at each of
the `m` rounds of degree two and `1 / |F|` at `ρ_col`. -/
theorem memoryImageStage_errBound :
    (memoryImageStage cm staticOf Carried).errBound =
      (2 * cm.logImageWords + 2 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (imageBatch cm staticOf).degree j = 2 := rfl
  have rounds : (imageBatch cm staticOf).rounds = cm.logImageWords :=
    Nat.add_sub_cancel' cm.imageGeTwo
  simp only [memoryImageStage, memoryImageBase, Stage.seq, imageSendStage, sendStage,
    imageBatchStage, Stage.besideKept, imageDrawStage, drawMapStage, Batch.stage,
    BatchSpec.errBound, degree,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds, nsmul_eq_mul, Nat.cast_ofNat,
    ENNReal.coe_div q, zero_add]
  push_cast [div_eq_mul_inv]
  ring

end BinaryJoltQed.Piop.Stages
