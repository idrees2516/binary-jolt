import ArkLib.ProofSystem.Spartan.SecondSumcheck
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.ProtocolSpec
import BinaryJoltQed.Piop.Memory.Fold.Defs
import BinaryJoltQed.Protocol.Catalogue.Semantics

/-!
# The advice reduction as a protocol

A proof with untrusted advice starts its execution from a RAM that holds the advice bytes. The
prover commits to the advice as a table of $2^w$ words, four words per row and 64 bit columns per
word, so 256 columns. The memory value batch needs one number from this table: the evaluation of
the advice RAM at the RAM point $(a_{\rm ram}, p)$ of `memory.read`. The advice reduction lets the
prover state that number and reduces it to an opening of the advice table.

1. The prover sends the advice evaluation $e$.
2. Sum-check runs for $w$ rounds of degree two on $\sum_u g(u) = e$, where $g$ is the masked
   product of the region weight and the word lift (`adviceSummand`). It ends at the point $u$
   with the claim $c$.
3. The prover sends the 256 column values of the advice table at the row part of $u$.
4. The verifier checks $c$ against these values (`terminalValue`).
5. The verifier draws an eight-coordinate column point and folds the 256 values into 128
   partials with its last coordinate. The advice opening later checks the partials.

The batch reads only points from earlier batches. Its input carries an arbitrary record of type
`R`, which it passes on unchanged. The languages say how the record reads the evaluation: later
batches use the prover's $e$ in place of the true evaluation, and the reduction makes that
substitution sound.

## Main definitions

* `Region`, `AdviceConfig`: the advice region and the configuration of the batch.
* `fullMask`, `tailMask`, `wordLift`, `adviceEvalAt`: the tables of the summand and the true
  advice evaluation.
* `adviceSummand`: the summand $g$ as an ArkLib Sum-check summand of degree two.
* `laneSum`, `terminalValue`, `columnAt`: the verifier's terminal value and the true column
  values. The fold into partials is `Fold.columnPartials`, shared with the image batch.
* `adviceProtocolSpec`, `adviceRoundError`: the messages and challenges, and the error of each
  challenge. `adviceProtocolSpecParts` is the same specification in the form that splits, and
  `adviceUniformChallenges` draws every challenge uniformly.
* `InputStatement`, `OutputStatement`, `protocol`: the protocol.
* `inputLanguage`, `outputLanguage`: the claims before and after the batch.

## Implementation notes

Rust runs one Sum-check instance with no batching coefficient. The batch therefore does not use
the host batch of `Piop/Hosted`, which draws one coefficient per claim. It follows
`Piop/Memory/Bytecode` instead, a single quadratic Sum-check followed by prover values and a
terminal check. The proof-of-work nonces of the rounds belong to the transcript layer and are not
modeled.

## References

* `crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream`.
* `crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion`, `AdviceRegion`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Advice

open scoped Interactive.Choreo.ProtocolNotation ENNReal
open CPoly Interactive Interaction PFunctor FreeM Sumcheck
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open EvalContext (mleAt eqAt)
open Memory.Bytecode (quadraticCodec)

/-! ## The region and the configuration -/

/-- **The advice region**: where the advice sits in RAM, its length, and the size of its table.
* `startWord` is the RAM word index of the first advice byte.
* `byteLength` is the advice length $L$ in bytes.
* `logRows` is the number of row variables of the advice table. The table has
  $2^w$ words with $w = 2 + \mathrm{logRows}$, four words per row.

Admission fixes these values and checks them: $0 < L$, $L$ at most the region capacity, the
capacity a power of two of at least 8 bytes, the start aligned to the capacity, and
$w = \max(5, \lceil \log_2 \lceil L/8 \rceil \rceil)$ at most 22. This structure alone does not
tie $w$ to $L$. The public security theorems take a `CheckedConfig`, whose region comes from an
admitted shape, so $w$ is Rust's round count.
The capacity enters only these checks, so the structure does not store it.
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` -/
structure Region where
  /-- The RAM word index of the first advice byte. Rust field `start_word`. -/
  startWord : ℕ
  /-- The advice length $L$ in bytes. Rust field `byte_length`. -/
  byteLength : ℕ
  /-- The number of row variables of the advice table, $w - 2$. Rust `geometry().log_rows`. -/
  logRows : ℕ

/-- The number $w$ of word variables of the advice table: two slot variables, then the row
variables. Rust field `log_words`.
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::log_words` -/
abbrev Region.logWords (region : Region) : ℕ := 2 + region.logRows

/-- The number $q = \lfloor L/8 \rfloor$ of advice words that the advice fills completely. Rust
`prefix` in `full_weight`.
`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight` -/
def Region.fullWords (region : Region) : ℕ := region.byteLength / 8

/-- The number of advice bits in the last, partial word: $8 (L \bmod 8)$, zero when $L$ is a
multiple of eight. Rust `partial_bits` in `finish`.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def Region.tailBits (region : Region) : ℕ := region.byteLength % 8 * 8

/-- **The configuration of the advice reduction**: the advice region, the number of RAM address
variables, and the committed advice table.
* `Oracle` is the committed data. The verifier never queries it in this batch. The advice
  opening checks the output claims against it later.
* `table` reads the advice table from the committed data: the value of column `c` at row `k`.
  The honest table holds bits. Word $j$ sits in slot $j \bmod 4$ of row $\lfloor j/4 \rfloor$,
  and bit $b$ of the word in slot $s$ is column $64 s + b$.

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
structure AdviceConfig where
  /-- The advice region. -/
  region : Region
  /-- The number $a$ of RAM address variables. -/
  logKRam : ℕ
  /-- The committed data that holds the advice table. -/
  Oracle : OracleBundle
  /-- The advice table: the value of column `c` at row `k`. -/
  table : Oracle.Data → Fin (2 ^ region.logRows) → Fin 256 → F128

/-! ## Words, rows and columns -/

/-- The slot of word `j` in its row, its two low bits. -/
def wordSlot {rows : ℕ} (j : Fin (2 ^ (2 + rows))) : Fin (2 ^ 2) :=
  BooleanTable.index (BooleanTable.low (finFunctionFinEquiv.symm j))

/-- The row of word `j`, its bits above the two slot bits. -/
def wordRow {rows : ℕ} (j : Fin (2 ^ (2 + rows))) : Fin (2 ^ rows) :=
  BooleanTable.index (BooleanTable.high (finFunctionFinEquiv.symm j))

/-- The column of bit `b` of the word in slot `slot`: $64 \cdot \mathrm{slot} + b$.
`crates/binary-jolt-verifier/src/public/image_init.rs::word_weights` -/
def column (slot : Fin (2 ^ 2)) (b : Fin (2 ^ 6)) : Fin 256 :=
  ⟨slot.val * 64 + b.val, by
    have := slot.isLt; have := b.isLt; simp only [Nat.reducePow] at *; omega⟩

/-- The slot part $u_{0:2}$ of a point on the $w$ word variables. -/
def slotPart {rows : ℕ} (u : Fin (2 + rows) → F128) : Fin 2 → F128 :=
  fun i => u (Fin.castAdd rows i)

/-- The row part $u_{2:w}$ of a point on the $w$ word variables. -/
def rowPart {rows : ℕ} (u : Fin (2 + rows) → F128) : Fin rows → F128 :=
  fun i => u (Fin.natAdd 2 i)

/-! ## The tables of the summand and the true evaluation -/

variable (config : AdviceConfig)

/-- **The weight of the full words** at the RAM address point $a$: for word $j < q$ it is
$\mathrm{eq}(a, s + j)$, with $s$ the start word, and zero otherwise. Its extension at a point $u$
is Rust's `full_weight`, $\sum_{j<q} \mathrm{eq}(u, j)\,\mathrm{eq}(a, s + j)$.
`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight` -/
def fullMask (aRam : Fin config.logKRam → F128) : Fin (2 ^ config.region.logWords) → F128 :=
  fun j => if j.val < config.region.fullWords then eqAt aRam (config.region.startWord + j.val)
    else 0

/-- **The weight of the partial word** at the RAM address point $a$: for word $j = q$, when the
last word is partial, it is $\mathrm{eq}(a, s + q)$, and zero otherwise.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def tailMask (aRam : Fin config.logKRam → F128) : Fin (2 ^ config.region.logWords) → F128 :=
  fun j => if config.region.tailBits ≠ 0 ∧ j.val = config.region.fullWords then
    eqAt aRam (config.region.startWord + j.val) else 0

/-- **The lift of an advice word** at the bit point $p$, over its first `bitCount` bits:
$\sum_{b < \mathrm{bitCount}} \mathrm{eq}(p, b) \cdot T[\mathrm{row}(j), 64\,\mathrm{slot}(j) + b]$.
With all 64 bits and a table of bits, it is the word lift $\mathrm{lift}(U_j, p)$. -/
def wordLift (data : config.Oracle.Data) (p : Fin 6 → F128) (bitCount : ℕ) :
    Fin (2 ^ config.region.logWords) → F128 :=
  fun j => ∑ b : Fin (2 ^ 6), if b.val < bitCount then
    Protocol.eq p (bits b) * config.table data (wordRow j) (column (wordSlot j) b) else 0

/-- The two products of the summand: the full-word weight with the full lift, and the
partial-word weight with the lift of the advice bits of the partial word. -/
def summandFactors (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128)
    (data : config.Oracle.Data) :
    Fin 2 → (Fin (2 ^ config.region.logWords) → F128) × (Fin (2 ^ config.region.logWords) → F128) :=
  ![(fullMask config aRam, wordLift config data p 64),
    (tailMask config aRam, wordLift config data p config.region.tailBits)]

/-- **The true advice evaluation** at the RAM point $(a, p)$:
$$\sum_j \big(M(j)\,\mathrm{lift}_{64}(j) + P(j)\,\mathrm{lift}_{8r}(j)\big),$$
with $M$ = `fullMask`, $P$ = `tailMask` and $r = L \bmod 8$. It is the multilinear extension at
$(a, p)$ of the advice RAM: the RAM that holds the $L$ advice bytes from word $s$ on and zero
elsewhere, read from the committed table. Padding bits of the table past the $L$ bytes do not
count. The reading as a RAM extension needs the region inside RAM, which admission ensures. -/
def adviceEvalAt (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128)
    (data : config.Oracle.Data) : F128 :=
  ∑ j, ∑ t, (summandFactors config aRam p data t).1 j * (summandFactors config aRam p data t).2 j

/-! ## The summand -/

/-- The equality test on field elements derived from decidable equality: ArkLib's Sum-check
laws use it. -/
@[reducible] local instance fieldComparison : BEq F128 := instBEqOfDecidableEq

/-- The equality test `fieldComparison` returns true exactly on equal field elements. -/
local instance lawfulFieldComparison : LawfulBEq F128 where
  rfl := by intro value; exact decide_eq_true rfl
  eq_of_beq := by intro left right hEqual; exact of_decide_eq_true hEqual

/-- The Sum-check challenges drawn so far, in draw order, when `remaining` of the $w$ word
variables are still free. -/
abbrev FixedWords (remaining : ℕ) :=
  {challenges : List F128 // challenges.length + remaining = config.region.logWords}

/-- The polynomial $\sum_t \tilde A_t \tilde B_t$ for the pairs of tables `factors`, with its
first coordinates fixed to the challenges in `fixed`. -/
def productPolynomial
    (factors : Fin 2 → (Fin (2 ^ config.region.logWords) → F128) ×
      (Fin (2 ^ config.region.logWords) → F128))
    {remaining : ℕ} (fixed : FixedWords config remaining) : CMvPolynomial remaining F128 :=
  ∑ t, Spartan.restrictTable (factors t).1 fixed.val remaining fixed.property *
    Spartan.restrictTable (factors t).2 fixed.val remaining fixed.property

/-- Each free variable of `productPolynomial` has degree at most two, one from each factor. -/
private theorem productPolynomial_degreeOf_le
    (factors : Fin 2 → (Fin (2 ^ config.region.logWords) → F128) ×
      (Fin (2 ^ config.region.logWords) → F128))
    {remaining : ℕ} (fixed : FixedWords config remaining) (index : Fin remaining) :
    (productPolynomial config factors fixed).degreeOf index ≤ 2 := by
  refine Finset.sum_induction _ (fun p : CMvPolynomial remaining F128 => p.degreeOf index ≤ 2)
    (fun _ _ hp hq => (degreeOf_add_le index _ _).trans (max_le hp hq)) (by simp) ?_
  intro t _
  exact (degreeOf_mul_le index _ _).trans
    (Nat.add_le_add (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property index)
      (Spartan.degreeOf_restrictTable_le _ _ _ fixed.property index))

/-- Substituting the next challenge into the first free variable appends it to the fixed
coordinates. -/
private theorem partialEvalFirst_productPolynomial
    (factors : Fin 2 → (Fin (2 ^ config.region.logWords) → F128) ×
      (Fin (2 ^ config.region.logWords) → F128))
    {remaining : ℕ} (fixed : FixedWords config (remaining + 1)) (challenge : F128) :
    CMvPolynomial.partialEvalFirst challenge (productPolynomial config factors fixed) =
      productPolynomial config factors (remaining := remaining)
        ⟨fixed.val ++ [challenge], Spartan.length_append_singleton_add _ _ fixed.property⟩ := by
  dsimp only [productPolynomial]
  rw [← CMvPolynomial.partialEvalFirstHom_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [CMvPolynomial.partialEvalFirstHom_apply, CMvPolynomial.partialEvalFirst_mul,
    Spartan.partialEvalFirst_restrictTable, Spartan.partialEvalFirst_restrictTable]

/-- **The summand $g$ of the advice reduction** as an ArkLib Sum-check summand of degree two over
the $w$ word variables, low variable first:
$$g(u) = \tilde M(u)\,\widetilde{\mathrm{lift}}_{64}(u)
  + \tilde P(u)\,\widetilde{\mathrm{lift}}_{8r}(u).$$
Its sum over the cube is `adviceEvalAt`. Its statement with $k$ variables left is the list of
challenges fixed so far, and its oracle is the committed data, unchanged.
`crates/binary-jolt-verifier/src/advice/reduction.rs::instance` -/
def adviceSummand (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128) : Summand F128 2 where
  Stmt := FixedWords config
  Oracle _ := config.Oracle
  poly fixed data := ⟨productPolynomial config (summandFactors config aRam p data) fixed,
    productPolynomial_degreeOf_le config (summandFactors config aRam p data) fixed⟩
  fixStmt challenge fixed := ⟨fixed.val ++ [challenge],
    Spartan.length_append_singleton_add _ _ fixed.property⟩
  fixOracle _ := OracleMap.id _
  poly_fix challenge fixed data :=
    (partialEvalFirst_productPolynomial config (summandFactors config aRam p data) fixed
      challenge).symm

/-- The statement of `adviceSummand` before the first round: no coordinate is fixed. -/
def initialWords : FixedWords config config.region.logWords :=
  ⟨[], Nat.zero_add _⟩

/-- The point of a statement with every word variable fixed: the challenges in draw order. -/
def wordPoint {config : AdviceConfig} (fixed : FixedWords config 0) :
    Fin config.region.logWords → F128 :=
  fun i => fixed.val.get (Fin.cast (by simpa using fixed.property.symm) i)

/-! ## The terminal check and the column claim -/

/-- **The weighted lane sum** of 256 column values, over the first `bitCount` bits of each word:
$$\sum_{s < 4} \sum_{b < \mathrm{bitCount}} \mathrm{eq}(u_{0:2}, s)\,\mathrm{eq}(p, b)\,
v_{64 s + b}.$$
Rust computes the 256 weights with `word_weights` and sums over the lanes whose bit index is below
the count.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def laneSum (slot : Fin 2 → F128) (p : Fin 6 → F128) (bitCount : ℕ) (values : Fin 256 → F128) :
    F128 :=
  ∑ s : Fin (2 ^ 2), ∑ b : Fin (2 ^ 6), if b.val < bitCount then
    Protocol.eq slot (bits s) * Protocol.eq p (bits b) * values (column s b) else 0

/-- **The terminal value** that the last round claim must take, given column values $v$ at the
row part of the point $u$:
$$\tilde M(u) \cdot \mathrm{laneSum}_{64}(v) + \tilde P(u) \cdot \mathrm{laneSum}_{8r}(v).$$
On an admitted region, $\tilde M(u)$ is Rust's `full_weight` and $\tilde P(u)$ is
$\mathrm{eq}(u, q)\,\mathrm{eq}(a, s + q)$ when the last word is partial, zero otherwise.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def terminalValue (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128)
    (u : Fin config.region.logWords → F128) (values : Fin 256 → F128) : F128 :=
  mleAt u (fullMask config aRam) * laneSum (slotPart u) p 64 values +
    mleAt u (tailMask config aRam) * laneSum (slotPart u) p config.region.tailBits values

/-- **The true value of column `c` at the row point**, the multilinear extension of the column
over the rows of the committed table. The honest prover sends these 256 values. -/
def columnAt (data : config.Oracle.Data) (row : Fin config.region.logRows → F128) (c : Fin 256) :
    F128 :=
  mleAt row fun k => config.table data k c

/-! ## Messages, challenges and errors -/

/-- The prover's first message, the advice evaluation $e$: one field element. -/
abbrev evaluationProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message F128 fun _ => OracleProtocolSpec.done

/-- The prover's 256 column values, then the verifier's draw of the eight-coordinate column
point. Rust draws the coordinates one after another with no message between them. -/
abbrev columnsProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message (Fin 256 → F128) fun _ =>
    OracleProtocolSpec.challenge (Fin 8 → F128) OracleProtocolSpec.done

/-- **The messages and challenges of the advice reduction** for $w$ = `logWords`, in order:
1. the prover sends the evaluation $e$ (`evaluationProtocolSpec`);
2. $w$ Sum-check rounds, each a compressed quadratic round polynomial (`quadraticCodec`)
   followed by a verifier challenge;
3. the prover sends the 256 column values, and the verifier draws the column point
   (`columnsProtocolSpec`).

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
abbrev adviceProtocolSpec (logWords : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message F128 fun _ =>
    FreeM.append (quadraticCodec.sumcheckProtocolSpec logWords) fun _ => columnsProtocolSpec

/-- `adviceProtocolSpec` with the first message written as `evaluationProtocolSpec`, the form
that `combineDraw` splits. -/
abbrev adviceProtocolSpecParts (logWords : ℕ) : OracleProtocolSpec :=
  FreeM.append evaluationProtocolSpec fun _ =>
    FreeM.append (quadraticCodec.sumcheckProtocolSpec logWords) fun _ => columnsProtocolSpec

/-- The two forms of the specification give the same message and challenge sequence. -/
theorem adviceProtocolSpec_eq_parts (logWords : ℕ) :
    adviceProtocolSpec logWords = adviceProtocolSpecParts logWords :=
  rfl

/-- Uniform sampling of every verifier challenge of the advice reduction: each Sum-check round
challenge independently and uniformly from $\mathbb{F}_{2^{128}}$, then the column point uniformly
from $\mathbb{F}_{2^{128}}^8$ as one draw. -/
@[reducible] instance adviceUniformChallenges (logWords : ℕ) :
    Choreo.HasUniformChallenges (adviceProtocolSpec logWords) :=
  show Choreo.HasUniformChallenges (adviceProtocolSpecParts logWords) from
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- The error of the column-point draw, $1/q$ with $q = |\mathbb{F}_{2^{128}}|$. Wrong column
values change some partial by a nonzero polynomial of degree at most one in the last coordinate.
That polynomial vanishes for at most one value. -/
def columnDrawError : ChallengeNode oracleRoles columnsProtocolSpec → ℝ≥0∞ :=
  fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **The round-by-round error of each challenge of the advice reduction**, for $w$ = `logWords`:
* $2/q$ for each Sum-check round challenge, since each round polynomial has degree at most two;
* $1/q$ for the column point (`columnDrawError`).

The evaluation and the column values are prover messages, so they add no error. -/
def adviceRoundError (logWords : ℕ) :
    ChallengeNode oracleRoles (adviceProtocolSpec logWords) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles evaluationProtocolSpec
    (fun _ => FreeM.append (quadraticCodec.sumcheckProtocolSpec logWords) fun _ =>
      columnsProtocolSpec)
    (fun _ => 0) fun _ =>
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (quadraticCodec.sumcheckProtocolSpec logWords)
    (fun _ => columnsProtocolSpec) (quadraticCodec.sumcheckRbrError logWords) fun _ =>
  columnDrawError

/-! ## The protocol -/

/-- **The input of the advice reduction**: the record carried from the earlier batches, of any
type `R`, and the RAM point at which the batch evaluates the advice.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
structure InputStatement (R : Type) where
  /-- The record of the earlier batches, passed on unchanged. -/
  record : R
  /-- The RAM address point $a_{\rm ram}$ of `memory.read`. -/
  aRam : Fin config.logKRam → F128
  /-- The bit point $p$, the first six coordinates of the router point. -/
  p : Fin 6 → F128

/-- **The output of the advice reduction**: the input, the prover's evaluation, and the column
claim for the advice opening. The claim is the column point, the row point and the 128 partials.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/columns.rs::ColumnsClaim` -/
structure OutputStatement (R : Type) where
  /-- The input, carried unchanged. -/
  input : InputStatement config R
  /-- The advice evaluation $e$ that the prover sent. `memory.value` adds it to the initial RAM. -/
  evaluation : F128
  /-- The column point, eight coordinates in draw order. -/
  columnPoint : Fin 8 → F128
  /-- The row point, the row part of the Sum-check point. -/
  rowPoint : Fin config.region.logRows → F128
  /-- The 128 partials of the column values at the last column coordinate. -/
  partials : Fin 128 → F128

/-- **The advice reduction** for the configuration `config`, carrying a record of type `R`.

1. The prover sends the advice evaluation $e$ (`adviceEvalAt`).
2. Sum-check runs for $w$ rounds over $g$ (`adviceSummand`) from the claim $e$. Each round
   polynomial has degree at most two. The prover sends $p_0, p_2$ and omits $p_1$
   (`quadraticCodec`). The rounds end at the point $u$ with the claim $c$.
3. The prover sends the 256 column values $v$ at the row part of $u$ (`columnAt`).
4. The verifier checks $c$ = `terminalValue` at $u$ and $v$.
5. The verifier draws the column point and folds $v$ into 128 partials with its last coordinate
   (`Fold.columnPartials`).

The output is the input, $e$, the column point, the row point and the partials, with the
committed data unchanged.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream`;
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def «protocol» (R : Type) :
    Choreo.OracleScript (InputStatement config R) config.Oracle (OutputStatement config R)
      config.Oracle (adviceProtocolSpec config.region.logWords) Unit Unit :=
  protocol
    input statement, oracles data
    prover sends evaluation : F128 := adviceEvalAt config statement.aRam statement.p data
    run (c, u), oracles table ← fun _ =>
      (adviceSummand config statement.aRam statement.p).sumcheckWith ![0, 1] quadraticCodec
        config.region.logWords Unit (evaluation, initialWords config)
    prover sends values : Fin 256 → F128 := columnAt config table (rowPart (wordPoint u))
    verifier checks "advice terminal" :
      c = terminalValue config statement.aRam statement.p (wordPoint u) values
    verifier sends challenge columnPoint : Fin 8 → F128
    output ⟨statement, evaluation, columnPoint, rowPart (wordPoint u),
      Fold.columnPartials values (columnPoint 7)⟩, oracles table

/-! ## The languages -/

/-- **The claims before the batch.** The parameter `carried` says how the record reads a value
of the advice evaluation: `carried record v data` is the claim of the record when the advice
evaluation is `v`. Before the batch, the record is read with the true evaluation (`adviceEvalAt`).
For example, the memory value claim holds with the true advice in the initial RAM. -/
def inputLanguage {R : Type} (carried : R → F128 → config.Oracle.Data → Prop) :
    Set (InputStatement config R × config.Oracle.Data) :=
  {input | carried input.1.record (adviceEvalAt config input.1.aRam input.1.p input.2) input.2}

/-- **The true partials** of the committed table at the row point and the last column
coordinate $h$: `Fold.columnPartials` of the true column values (`columnAt`). -/
def truePartials (data : config.Oracle.Data) (row : Fin config.region.logRows → F128) (h : F128) :
    Fin 128 → F128 :=
  Fold.columnPartials (columnAt config data row) h

/-- **The claims after the batch.** The record holds when read with the prover's evaluation
$e$, and the partials are the true partials of the committed table at the row point and the
last column coordinate. Later batches use $e$, and the advice opening checks the partials. -/
def outputLanguage {R : Type} (carried : R → F128 → config.Oracle.Data → Prop) :
    Set (OutputStatement config R × config.Oracle.Data) :=
  {output | carried output.1.input.record output.1.evaluation output.2 ∧
    output.1.partials = truePartials config output.2 output.1.rowPoint (output.1.columnPoint 7)}

end BinaryJoltQed.Piop.Memory.Advice
