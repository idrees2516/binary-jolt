import BinaryJoltQed.Piop.Hosted.Defs.Protocol
import BinaryJoltQed.Piop.Memory.Fold.Defs
import BinaryJoltQed.Protocol.Tables.Succinct

/-!
# The image batch as a protocol

The image batch `memory.image` checks one claim about the initial RAM image. The claim is the
value $v$ of the image's multilinear extension at the RAM address point $a$ and the word-bit
point $r$ of `memory.read`. The program image is a committed table: $2^{m-2}$ rows of four
64-bit words, stored as $256$ bit columns, one per lane. The batch reduces the claim to claims
about the $256$ columns at one row point.

The image occupies the $2^m$ RAM words from address `start` on. Sum-check runs over the word
offset $u \in \{0,1\}^m$ in $m$ rounds of degree $2$, on the summand
$$\mathrm{ShiftEq}(a, \mathrm{start}, u) \cdot \sum_{\ell} \mathrm{WordWeight}_\ell(u_{0..2}, r)
  \cdot \mathrm{Column}_\ell(u_{2..}).$$
`ShiftEq` selects the address `start + u`. `WordWeight` selects word $\ell / 64$ of the row and
bit $\ell \bmod 64$ of the word. The last line of the batch draws the column point of the static
opening.

The committed columns are oracle data (`ImageView`). The verifier never queries them here: the
column claims go to the static opening.

## Main definitions

* `ImageShape`, `ImageView`, `ImagePoint`, `ImageOutput`: the public data, the committed table,
  the input point and the output statement.
* `shiftPolynomial`, `imageColumnPolynomial`, `imageSummand`, `imageTerm`: the summand and the
  terminal value.
* `imageNativeShape`, `imageNative`: the batch as the native part of a host batch.
* `imageReduction`: the host batch on the claim, then the column draw.
* `imageBatch`: the prover first sends the claim, then `imageReduction` runs.
* `imageClaimLanguage`, `imageHonestOutput`, `imagePartialOutput`: the languages.
* `imageRoundError`: the soundness error of each challenge.

## Main statements

The degree bound of the summand, `imageSummand_degreeOf_le`. The security statements are in
`Piop/Memory/Image/Proofs/Security.lean`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Image

open scoped Interactive.Choreo.ProtocolNotation ENNReal
open Interactive Interaction PFunctor MvPolynomial Hosted
open BinaryJoltQed.Verifier.Transcript

/-! ### Public data and the committed table -/

/-- **The public data of the image batch.**
The image is $2^m$ words with $m$ = `2 + rowBits`: $2^{\mathtt{rowBits}}$ rows of four words.
It starts at word address `start` of a RAM of $2^{\mathtt{logKRam}}$ words.

How to read the Lean: `fits` says that the image lies inside the RAM.
Why the premise: Rust's statement check 6 bounds the image region, so `start + j` never wraps.
Each row holds four words, so $m \ge 2$. The fit bounds $m$ by `logKRam`
(`ImageShape.image_le_ram`). Admission also caps $m$ at $26$; `ImageShape.Admitted` states it.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish`
(`ImageOutsideRam` check),
`crates/binary-jolt-verifier/src/stages/memory/image/mod.rs::ImageInitEval::new` -/
structure ImageShape where
  /-- The number of RAM address bits, Rust `log_K_ram`. -/
  logKRam : ℕ
  /-- The number of row bits of the image table, $m - 2$. -/
  rowBits : ℕ
  /-- The word address where the image starts, Rust `image_start`. -/
  start : ℕ
  /-- The image lies inside the RAM. -/
  fits : start + 2 ^ (2 + rowBits) ≤ 2 ^ logKRam

/-- **The committed image table**, read from the oracle data of the batch.
Cell `cells data row lane` is bit `lane % 64` of word `lane / 64` of row `row`.

How to read the Lean: `O` is the bundle of oracles attached to the batch. The view says how the
image table sits in its data. A later stage instantiates it with the program bundle.
`crates/binary-jolt-verifier/src/claims/image_init.rs::output_expression` -/
structure ImageView (O : OracleBundle) (shape : ImageShape) where
  /-- The image table: one field element per row and lane. -/
  cells : O.Data → Fin (2 ^ shape.rowBits) → Fin 256 → F128

/-- **The input point of the image batch**: the RAM address point $a$ and the word-bit point $r$.
Both come from the final point of `memory.read`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::from_upstream` -/
structure ImagePoint (shape : ImageShape) where
  /-- The RAM address point $a$, Rust `a_ram`. -/
  addressPoint : Fin shape.logKRam → F128
  /-- The word-bit point $r$, Rust `r_bit`. -/
  bitPoint : Fin 6 → F128

/-- **The output statement of the image batch**: the input point and claim, the row point, the
claimed column values there, and the column point of the static opening.

How to read the Lean: the fields mirror the Rust `Output` of the batch.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::Output` -/
structure ImageOutput (shape : ImageShape) where
  /-- The RAM address point $a$. -/
  addressPoint : Fin shape.logKRam → F128
  /-- The word-bit point $r$. -/
  bitPoint : Fin 6 → F128
  /-- The claimed image value $v$, Rust `ram_initial_image`. -/
  claim : F128
  /-- The row point $u_{2..}$ of the image table. -/
  rowPoint : Fin shape.rowBits → F128
  /-- The claimed values of the 256 columns at the row point. -/
  columns : Fin 256 → F128
  /-- The column point of the static opening. -/
  columnPoint : Fin 8 → F128

/-! ### The summand -/

/-- The word of a row that lane `lane` belongs to: `lane / 64`, as an index of two bits. -/
def wordIndex (lane : Fin 256) : Fin (2 ^ 2) :=
  ⟨lane.val / 64, by have := lane.isLt; norm_num; omega⟩

/-- The bit of a word that lane `lane` holds: `lane % 64`, as an index of six bits. -/
def bitIndex (lane : Fin 256) : Fin (2 ^ 6) :=
  ⟨lane.val % 64, by norm_num; omega⟩

/-- **The word point** $u_{0..2}$: the first two coordinates of a point of the batch. They select
the word inside a row.
`crates/binary-jolt-verifier/src/stages/memory/image/mod.rs::expected_output` -/
def wordPoint {rowBits : ℕ} (point : Fin (2 + rowBits) → F128) : Fin 2 → F128 :=
  fun coordinate => point (Fin.castAdd rowBits coordinate)

/-- **The row point** $u_{2..}$: the last `rowBits` coordinates of a point of the batch.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish` -/
def rowPoint {rowBits : ℕ} (point : Fin (2 + rowBits) → F128) : Fin rowBits → F128 :=
  fun coordinate => point (Fin.natAdd 2 coordinate)

/-- **The shift table**: at word offset $j$, the equality weight $\mathrm{eq}(a, \mathrm{start}+j)$
of the address point $a$ with the bits of the address `start + j`, low bit first.

Why `fits`: it keeps `start + j` below $2^{\mathtt{logKRam}}$, so the address has
`logKRam` bits. Rust's carry automaton computes the same sum then. -/
def shiftTable (shape : ImageShape) (addressPoint : Fin shape.logKRam → F128)
    (offset : Fin (2 ^ (2 + shape.rowBits))) : F128 :=
  eqTilde (Protocol.bits (⟨shape.start + offset.val,
    lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _) shape.fits⟩ : Fin (2 ^ shape.logKRam)))
    addressPoint

/-- **The shift polynomial** $\mathrm{ShiftEq}(a, \mathrm{start}, u)$: the multilinear extension
of `shiftTable` in the $m$ offset variables, low bit first.
`crates/binary-jolt-verifier/src/public/image_init.rs::shift_eq` -/
def shiftPolynomial (shape : ImageShape) (addressPoint : Fin shape.logKRam → F128) :
    MvPolynomial (Fin (2 + shape.rowBits)) F128 :=
  MLE' (shiftTable shape addressPoint)

/-- **The word weight** of lane `lane`: $\mathrm{eq}(u_{0..2}, \ell / 64) \cdot
\mathrm{eq}(r, \ell \bmod 64)$. ArkLib's `eqTilde` is the Rust `points::eq` in characteristic two
(`Protocol.eq_eq_eqTilde`).
`crates/binary-jolt-verifier/src/public/image_init.rs::word_weights` -/
def wordWeight (bitPoint : Fin 6 → F128) (word : Fin 2 → F128) (lane : Fin 256) : F128 :=
  eqTilde (Protocol.bits (wordIndex lane)) word * eqTilde (Protocol.bits (bitIndex lane)) bitPoint

/-- **Column `lane` of the image table**, as the multilinear extension in the row variables. -/
def imageColumnPolynomial {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (lane : Fin 256) (data : O.Data) : MvPolynomial (Fin shape.rowBits) F128 :=
  MLE' fun row => view.cells data row lane

/-- **The true column values** at the row point `point`: the value of every column's extension. -/
def imageColumnValues {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (data : O.Data) (point : Fin shape.rowBits → F128) : Fin 256 → F128 :=
  fun lane => eval point (imageColumnPolynomial view lane data)

/-- **The image summand** in the $m$ offset variables:
$$\mathrm{ShiftEq}(a, \mathrm{start}, u) \cdot \sum_{\ell} \mathrm{eq}(u_{0..2}, \ell / 64) \cdot
  \mathrm{eq}(r, \ell \bmod 64) \cdot \mathrm{Column}_\ell(u_{2..}).$$

How to read the Lean: `rename (Fin.castAdd _)` puts a polynomial in the two word variables,
`rename (Fin.natAdd 2)` one in the row variables. Every variable has degree at most two
(`imageSummand_degreeOf_le`).
`crates/binary-jolt-verifier/src/claims/image_init.rs::output_expression` -/
def imageSummand {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (point : ImagePoint shape) (data : O.Data) : MvPolynomial (Fin (2 + shape.rowBits)) F128 :=
  shiftPolynomial shape point.addressPoint *
    ∑ lane : Fin 256,
      rename (Fin.castAdd shape.rowBits) (eqPolynomial (Protocol.bits (wordIndex lane))) *
        C (eqTilde (Protocol.bits (bitIndex lane)) point.bitPoint) *
        rename (Fin.natAdd 2) (imageColumnPolynomial view lane data)

/-- **The terminal value** that the verifier computes at the final point `point` from the
reported column values `columns`: $\mathrm{ShiftEq}(a, \mathrm{start}, u) \cdot \sum_\ell
\mathrm{WordWeight}_\ell \cdot C_\ell$.
`crates/binary-jolt-verifier/src/stages/memory/image/mod.rs::expected_output` -/
def imageTerm (shape : ImageShape) (input : ImagePoint shape)
    (point : Fin (2 + shape.rowBits) → F128) (columns : Fin 256 → F128) : F128 :=
  eval point (shiftPolynomial shape input.addressPoint) *
    ∑ lane : Fin 256, wordWeight input.bitPoint (wordPoint point) lane * columns lane

/-- A renamed polynomial has degree zero in every variable outside the image of the renaming. -/
theorem degreeOf_rename_of_forall_ne {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (p : MvPolynomial (Fin m) F128) {i : Fin n} (hi : ∀ j, f j ≠ i) :
    (rename f p).degreeOf i = 0 := by
  classical
  rw [degreeOf_def, degrees_rename_of_injective hf, Multiset.count_eq_zero, Multiset.mem_map]
  rintro ⟨j, -, hj⟩
  exact hi j hj

/-- One lane of the summand has degree at most one in every variable: a word variable occurs
only in the word factor, and a row variable only in the column. -/
theorem lane_degreeOf_le {rowBits : ℕ} (word : MvPolynomial (Fin 2) F128) (weight : F128)
    (column : MvPolynomial (Fin rowBits) F128) (hWord : ∀ j, word.degreeOf j ≤ 1)
    (hColumn : ∀ j, column.degreeOf j ≤ 1) (i : Fin (2 + rowBits)) :
    (rename (Fin.castAdd rowBits) word * C weight * rename (Fin.natAdd 2) column).degreeOf i ≤ 1 := by
  refine (degreeOf_mul_le _ _ _).trans ?_
  have hWeight := degreeOf_mul_C_le (rename (Fin.castAdd rowBits) word) i weight
  induction i using Fin.addCases with
  | left j =>
    have hw := degreeOf_rename_of_injective (Fin.castAdd_injective 2 rowBits) (p := word) j
    have hc : (rename (Fin.natAdd 2) column).degreeOf (Fin.castAdd rowBits j) = 0 :=
      degreeOf_rename_of_forall_ne (Fin.natAdd_injective rowBits 2) column fun k h => by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have := hWord j
    omega
  | right k =>
    have hw : (rename (Fin.castAdd rowBits) word).degreeOf (Fin.natAdd 2 k) = 0 :=
      degreeOf_rename_of_forall_ne (Fin.castAdd_injective 2 rowBits) word fun j h => by
        have := congrArg Fin.val h
        have := j.isLt
        simp only [Fin.val_natAdd, Fin.val_castAdd] at *
        omega
    have hc := degreeOf_rename_of_injective (Fin.natAdd_injective rowBits 2) (p := column) k
    have := hColumn k
    omega

/-- **The image summand has degree at most two in every variable**: the shift polynomial and each
lane are multilinear. The premise of the host batch that its native summand meets the degree of
each round (`NativePart.degreeOf_summand_le`). -/
theorem imageSummand_degreeOf_le {O : OracleBundle} {shape : ImageShape}
    (view : ImageView O shape) (point : ImagePoint shape) (data : O.Data)
    (i : Fin (2 + shape.rowBits)) : (imageSummand view point data).degreeOf i ≤ 2 := by
  have hShift : (shiftPolynomial shape point.addressPoint).degreeOf i ≤ 1 := MLE_degreeOf _ i
  have hLanes := (degreeOf_sum_le i Finset.univ fun lane : Fin 256 =>
      rename (Fin.castAdd shape.rowBits) (eqPolynomial (Protocol.bits (wordIndex lane))) *
        C (eqTilde (Protocol.bits (bitIndex lane)) point.bitPoint) *
        rename (Fin.natAdd 2) (imageColumnPolynomial view lane data)).trans
    (Finset.sup_le fun lane _ => lane_degreeOf_le _ _ _ (eqPolynomial_degreeOf _)
      (fun j => MLE_degreeOf _ j) i)
  have := degreeOf_mul_le i (shiftPolynomial shape point.addressPoint) (∑ lane : Fin 256,
      rename (Fin.castAdd shape.rowBits) (eqPolynomial (Protocol.bits (wordIndex lane))) *
        C (eqTilde (Protocol.bits (bitIndex lane)) point.bitPoint) *
        rename (Fin.natAdd 2) (imageColumnPolynomial view lane data))
  unfold imageSummand
  omega

/-! ### The batch as a host batch -/

/-- **The native shape of the image batch**: one claim, $m$ rounds of degree $2$, and $256$
reported values, the column values.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def imageNativeShape (shape : ImageShape) : NativeShape where
  claimCount := 1
  rounds := 2 + shape.rowBits
  rounds_pos := by omega
  degrees _ := 2
  degrees_pos _ := by omega
  valueCount := 256

/-- **The native part of the image batch** at the input point `point`. The summand is
`imageSummand`. The honest values are the column values at the row point. The term is
`imageTerm`. -/
def imageNative {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (point : ImagePoint shape) : NativePart O (imageNativeShape shape) where
  summand _ data := imageSummand view point data
  degreeOf_summand_le _ data round := imageSummand_degreeOf_le view point data round
  values data finalPoint := imageColumnValues view data (rowPoint finalPoint)
  term finalPoint columns _ := imageTerm shape point finalPoint columns

/-! ### The protocol -/

/-- The draw of the column point of the static opening: one challenge of eight coordinates. -/
abbrev columnProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin 8 → F128) OracleProtocolSpec.done

/-- **The messages and challenges of the image reduction**, in order:
1. the host batch of one native claim (`Hosted.hostProtocolSpec`): one batching coefficient,
   $m$ rounds of degree $2$, the $256$ column values, and no member outputs;
2. the column point of the static opening.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
abbrev imageProtocolSpec (shape : ImageShape) : OracleProtocolSpec :=
  FreeM.append (hostProtocolSpec (imageNativeShape shape) []) fun _ => columnProtocolSpec

/-- **The messages and challenges of the image batch**: the prover's claim $v$, then those of
the image reduction. -/
abbrev imageBatchProtocolSpec (shape : ImageShape) : OracleProtocolSpec :=
  OracleProtocolSpec.message F128 fun _ => imageProtocolSpec shape

/-- **The column draw**, the last step of the image reduction, after the host batch.
1. The verifier draws the column point $\rho$ of the static opening.
2. The verifier checks that the host left no residual. A host without members never leaves one,
   so this check never fails. It only lets the output forget the residual.
The output carries the input `input`, the row point and the reported column values.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish` -/
def columnStep {O : OracleBundle} (shape : ImageShape) (input : ImagePoint shape × F128) :
    Choreo.OracleScript (HostOutput (imageNativeShape shape) []) O (ImageOutput shape) O
      columnProtocolSpec Unit Unit :=
  protocol
    input host, oracles data
    verifier sends challenge columnPoint : Fin 8 → F128
    verifier checks "no residual" : host.2.2.2.2.isNone = true
    output (⟨input.1.addressPoint, input.1.bitPoint, input.2,
        rowPoint (tailPoint (2 + shape.rowBits) host.1), host.2.2.1, columnPoint⟩ :
        ImageOutput shape), oracles data

/-- **The image reduction** for the image table `view`. The input is the point $(a, r)$ and the
claim $v$; the table is attached as an oracle.
1. The host batch runs on the native part `imageNative` with the claim $v$
   (`Hosted.hostProtocol`). It draws one batching coefficient.
2. Sum-check runs $m$ rounds of degree $2$ and ends at the point $u$ with the claim $s$.
3. The prover reports the $256$ column values $C$ at the row part of $u$.
4. The verifier checks
   $s = \beta \cdot \mathrm{ShiftEq} \cdot \sum_\ell \mathrm{WordWeight}_\ell \cdot C_\ell$.
5. The column draw runs (`columnStep`).

Rust draws no batch challenge before the claim. The batching coefficient follows the claim.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def imageReduction {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    Choreo.OracleScript (ImagePoint shape × F128) O (ImageOutput shape) O
      (imageProtocolSpec shape) Unit Unit :=
  fun input =>
    (hostProtocol (imageNative view input.1) noMembers (fun _ => input.2)).bind
      (columnStep shape input)

/-- **The true image claim**: the sum of the summand over the Boolean cube of word offsets. -/
def imageClaimValue {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape)
    (point : ImagePoint shape) (data : O.Data) : F128 :=
  cubeSum (imageSummand view point data)

/-- **The image batch** for the image table `view`, in Rust's order. The input is the point
$(a, r)$.
1. The prover sends the claim $v$, Rust `ram_initial_image`. The honest claim is
   `imageClaimValue`.
2. The image reduction runs on $(a, r, v)$ (`imageReduction`).

Its soundness is that of `imageReduction`: the claim is the prover's, so a later stage relies on
the output field `claim`.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def imageBatch {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    Choreo.OracleScript (ImagePoint shape) O (ImageOutput shape) O
      (imageBatchProtocolSpec shape) Unit Unit :=
  fun point =>
    Choreo.send (P' := fun _ => Unit) F128 (fun w data => pure ⟨imageClaimValue view point data, w⟩)
      fun claim => imageReduction view (point, claim)

/-! ### Languages and errors -/

/-- **The true input claims**: the claim $v$ is the sum of the image summand over the Boolean
cube. Up to the image region, this is the initial-image extension at $(a, r)$. -/
def imageClaimLanguage {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    Set ((ImagePoint shape × F128) × O.Data) :=
  {input | input.1.2 = imageClaimValue view input.1.1 input.2}

/-- **The honest output claims**: every reported column value is the true value at the row
point. -/
def imageHonestOutput {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    Set (ImageOutput shape × O.Data) :=
  {output | output.1.columns = imageColumnValues view output.2 output.1.rowPoint}

/-- **The checked output claims**: the 128 partial claims of the reported column values equal
those of the true column values. The fold uses the last coordinate $\rho_7$ of the column point
(`Fold.columnPartials`). The static opening proves exactly these partials.
`crates/binary-jolt-verifier/src/whir/bridge.rs::slice_claims` -/
def imagePartialOutput {O : OracleBundle} {shape : ImageShape} (view : ImageView O shape) :
    Set (ImageOutput shape × O.Data) :=
  {output | Fold.columnPartials output.1.columns (output.1.columnPoint 7) =
    Fold.columnPartials (imageColumnValues view output.2 output.1.rowPoint)
      (output.1.columnPoint 7)}

/-- **The round-by-round soundness error of each challenge**, for $q = |\mathbb{F}_{2^{128}}|$:
* the error of the host batch (`Hosted.hostRbrError`): $1/q$ for the batching coefficient and
  $2/q$ for each of the $m$ rounds;
* $1/q$ for the column point. A false column value changes a partial claim affinely in $\rho_7$.

These are the errors of the `memory.image` events of the epoch-1 ledger
(`Ledger.imageEvents`). -/
def imageRoundError (shape : ImageShape) :
    ChallengeNode oracleRoles (imageProtocolSpec shape) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (hostProtocolSpec (imageNativeShape shape) [])
    (fun _ => columnProtocolSpec) (hostRbrError (imageNativeShape shape) [])
    fun _ _ => (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- Uniform sampling of every verifier challenge of the image reduction. -/
@[reducible] instance imageUniformChallenges (shape : ImageShape) :
    Choreo.HasUniformChallenges (imageProtocolSpec shape) :=
  inferInstance

end BinaryJoltQed.Piop.Memory.Image
