import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle
import BinaryJoltQed.Piop.Composition.Full.Embedding.Relation
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.SheetExtraction
import BinaryJoltQed.Piop.Memory.Advice.Proofs.Ram

/-!
# Extracting the witness of the full relation from the witness message

The prover's first message holds the trace sheets and, with an advice region, the advice table.
Suppose that the rest of the verifier is round-by-round sound for some identities on that
message. Suppose also that the identities make a decoded witness a halting run. Then the whole
verifier is round-by-round knowledge sound for the relation. Its extractor returns the decoded
step count and the advice bytes of the advice table.

The message costs no soundness error, since the verifier draws no challenge in it. Each later
challenge keeps the error of the rest of the verifier.

The advice table encodes the advice words of the extracted bytes. So the advice reduction, run
on the message, speaks about the same advice as the extracted witness.

At today's shapes the message is today's sheets with no advice, and today's replay discharges
the identities. The extractor then returns today's step count, and the relation is today's.

## Main results

* `adviceBytesOf_adviceTableOf`: the extractor reads back the bytes of an honest advice table.
* `val_wordSlot`, `val_wordRow`: word `j` of the advice table sits in slot `j mod 4` of row `j / 4`.
* `adviceWord_getLsbD`: bit `b` of an advice word is bit `b mod 8` of byte `b / 8` of the word.
* `adviceConfig_encodes`: the advice table encodes the advice words of the bytes it holds.
* `extract_witness`: knowledge extraction from the message, for any statement type, input
  oracle and relation.
* `extract_haltingRun`: the same for full instances and the merged relation.
* `extract_haltingSailRun_shapeOf`, `extract_haltingRun_shapeOf`: at today's shapes with a base
  configuration, extraction with today's identities, step count and relation.
* `programBundle_shapeOf`, `sheetAnswer_shapeOf`, `extractWith_shapeOf`,
  `fullRelation_shapeOf_iff`: at today's shapes the message, its queries, the extractor and the
  relation are today's.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor.FreeM
open BinaryJoltQed.Full (fullSet BaseConfiguration)
open BinaryJoltQed.Protocol (BooleanTable)
open BinaryJoltQed.Protocol.Tables (ofBool)
open Spec.Full.Epoch1 (AdviceShape AdviceBytes adviceByte adviceWord HaltingRun RecordTyping
  shapeOf BaseTyped)
open Epoch1.SheetExtraction (sheetInterface)
open Memory.Advice (Region wordSlot wordRow)
open Constraints.Run.Epoch1 (stepsOfSheets)

/-! ### The advice bytes of an honest table -/

/-- Byte `i` of the advice sits in a row of the advice table. The admitted region has room for
all `⌈L/8⌉` words that hold advice. -/
theorem adviceRow_lt (advice : AdviceShape) {i : ℕ} (hi : i < advice.byteLength.toNat) :
    i / 8 / 4 < 2 ^ advice.toRegion.logRows := by
  have used := advice.toRegion_admitted.usedWords_le_tableWords
  have words : 2 ^ (2 + advice.toRegion.logRows) = 4 * 2 ^ advice.toRegion.logRows := by
    rw [pow_add]
    norm_num
  rw [show advice.toRegion.logWords = 2 + advice.toRegion.logRows from rfl, words] at used
  have length : advice.toRegion.byteLength = advice.byteLength.toNat := rfl
  rw [length] at used
  omega

/-- Bit `t` of an extracted advice byte is the table bit that `adviceBytesOf` names. -/
theorem adviceBytesOf_getLsbD (advice : AdviceShape) (table : AdviceBits advice) {i : ℕ}
    (hi : i < advice.byteLength.toNat) {t : ℕ} (ht : t < 8) :
    (adviceBytesOf (some advice) table ⟨i, hi⟩).getLsbD t =
      adviceBit advice table (i / 8 / 4) (64 * (i / 8 % 4) + 8 * (i % 8) + t) := by
  simp only [adviceBytesOf, BitVec.getLsbD_ofFnLE, ht, dite_true]

/-- Inside the table, `adviceBit` reads the table. -/
theorem adviceBit_of_lt (advice : AdviceShape) (table : AdviceBits advice) {row column : ℕ}
    (hrow : row < 2 ^ advice.toRegion.logRows) (hcolumn : column < 256) :
    adviceBit advice table row column = table ⟨row, hrow⟩ ⟨column, hcolumn⟩ := by
  simp only [adviceBit, hrow, hcolumn, and_self, dite_true]

/-- **The extractor reads back the honest bytes.** The advice table of some advice bytes, read by
`adviceBytesOf`, gives those bytes. So on an honest message the extracted witness carries the
advice that the prover used. -/
theorem adviceBytesOf_adviceTableOf (advice : Option AdviceShape) (bytes : AdviceBytes advice) :
    adviceBytesOf advice (adviceTableOf advice bytes) = bytes := by
  cases advice with
  | none => rfl
  | some advice =>
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    have row := adviceRow_lt advice i.isLt
    have column : 64 * (i.val / 8 % 4) + 8 * (i.val % 8) + t < 256 := by omega
    have index : 8 * (4 * (i.val / 8 / 4) + (64 * (i.val / 8 % 4) + 8 * (i.val % 8) + t) / 64) +
        (64 * (i.val / 8 % 4) + 8 * (i.val % 8) + t) % 64 / 8 = i.val := by omega
    have bit : (64 * (i.val / 8 % 4) + 8 * (i.val % 8) + t) % 8 = t := by omega
    rw [adviceBytesOf_getLsbD advice _ i.isLt ht, adviceBit_of_lt advice _ row column]
    simp only [adviceTableOf, index, bit, adviceByte, i.isLt, dite_true]

/-! ### Words of the advice table -/

/-- The index of a Boolean point is its low index plus `2^m` times its high index. -/
private theorem val_index_low_high {m n : ℕ} (v : Fin (m + n) → Fin 2) :
    (BooleanTable.index v).val = (BooleanTable.index (BooleanTable.low v)).val +
      2 ^ m * (BooleanTable.index (BooleanTable.high v)).val := by
  simp only [BooleanTable.index, finFunctionFinEquiv_apply, BooleanTable.low, BooleanTable.high]
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, pow_add, mul_left_comm _ (2 ^ m), ← Finset.mul_sum]

/-- Word `j` splits into its slot and its row: `j = slot + 4 row`. -/
private theorem val_word_eq {rows : ℕ} (j : Fin (2 ^ (2 + rows))) :
    j.val = (wordSlot j).val + 4 * (wordRow j).val := by
  have split := val_index_low_high (m := 2) (n := rows) (finFunctionFinEquiv.symm j)
  have index : BooleanTable.index (finFunctionFinEquiv.symm j) = j :=
    finFunctionFinEquiv.apply_symm_apply j
  rw [index] at split
  exact split

/-- **The slot of word `j` is `j mod 4`.** -/
theorem val_wordSlot {rows : ℕ} (j : Fin (2 ^ (2 + rows))) : (wordSlot j).val = j.val % 4 := by
  have split := val_word_eq j
  have slot := (wordSlot j).isLt
  norm_num at slot
  omega

/-- **The row of word `j` is `j / 4`.** -/
theorem val_wordRow {rows : ℕ} (j : Fin (2 ^ (2 + rows))) : (wordRow j).val = j.val / 4 := by
  have split := val_word_eq j
  have slot := (wordSlot j).isLt
  norm_num at slot
  omega

/-- Bit `i` of a little-endian sum of `n` bytes is bit `i mod 8` of byte `i / 8`. -/
private theorem testBit_byteSum (n : ℕ) (x : ℕ → ℕ) (hx : ∀ b, x b < 2 ^ 8) (i : ℕ)
    (hi : i < 8 * n) :
    (∑ b ∈ Finset.range n, x b * 256 ^ b).testBit i = (x (i / 8)).testBit (i % 8) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    have split : ∑ b ∈ Finset.range (n + 1), x b * 256 ^ b =
        2 ^ 8 * ∑ b ∈ Finset.range n, x (b + 1) * 256 ^ b + x 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun b _ => by ring
      · ring
    rw [split, Nat.testBit_two_pow_mul_add _ (hx 0)]
    split_ifs with low
    · rw [Nat.div_eq_of_lt low, Nat.mod_eq_of_lt low]
    · rw [ih (fun b => x (b + 1)) (fun b => hx _) (i - 8) (by omega)]
      rw [show (i - 8) / 8 + 1 = i / 8 by omega, show (i - 8) % 8 = i % 8 by omega]

/-- **Bit `b` of an advice word is bit `b mod 8` of its byte `b / 8`.** Word `s + j` of RAM, with
`s` the start word, holds bytes `8j` through `8j + 7`. -/
theorem adviceWord_getLsbD (advice : AdviceShape) (bytes : AdviceBytes (some advice)) {k b : ℕ}
    (hk : advice.startWord.toNat ≤ k) (hb : b < 64) :
    (adviceWord advice bytes k).getLsbD b =
      (adviceByte advice bytes (8 * (k - advice.startWord.toNat) + b / 8)).getLsbD (b % 8) := by
  simp only [adviceWord, hk, ite_true, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  rw [Fin.sum_univ_eq_sum_range
    (fun t => (adviceByte advice bytes (8 * (k - advice.startWord.toNat) + t)).toNat * 256 ^ t) 8,
    testBit_byteSum 8 _ (fun t => (adviceByte advice bytes _).isLt) b (by omega)]
  rfl

/-- A counted bit of word `j` lies in a byte of the advice: bit `b` of word `j` is counted exactly
when byte `8j + b/8` is one of the `L` advice bytes. -/
private theorem bitCount_iff (advice : AdviceShape) {j b : ℕ} (hb : b < 64) :
    b < advice.toRegion.bitCount j ↔ 8 * j + b / 8 < advice.byteLength.toNat := by
  have length : advice.toRegion.byteLength = advice.byteLength.toNat := rfl
  unfold Region.bitCount Region.fullWords Region.tailBits
  rw [length]
  split_ifs <;> omega

/-- Each counted bit of word `j` of the advice table is the matching bit of the advice word at RAM
word `s + j`, with `s` the start word. -/
private theorem adviceTable_cell (advice : AdviceShape) (table : AdviceBits advice)
    (j : Fin (2 ^ (2 + advice.toRegion.logRows))) (b : Fin (2 ^ 6))
    (counted : b.val < advice.toRegion.bitCount j.val) :
    ofBool (table (wordRow j) (Memory.Advice.column (wordSlot j) b)) =
      if (adviceWord advice (adviceBytesOf (some advice) table)
          (advice.startWord.toNat + j.val)).getLsbD b.val then (1 : Verifier.Transcript.F128)
      else 0 := by
  have hb : b.val < 64 := by have := b.isLt; norm_num at this; omega
  have hj : j.val < 4 * 2 ^ advice.toRegion.logRows := by
    have := j.isLt
    have words : 2 ^ (2 + advice.toRegion.logRows) = 4 * 2 ^ advice.toRegion.logRows := by
      rw [pow_add]
      norm_num
    omega
  have inside := (bitCount_iff advice hb).mp counted
  have row : (8 * j.val + b.val / 8) / 8 / 4 = j.val / 4 := by omega
  have column : 64 * ((8 * j.val + b.val / 8) / 8 % 4) + 8 * ((8 * j.val + b.val / 8) % 8) +
      b.val % 8 = 64 * (j.val % 4) + b.val := by omega
  have byte : adviceByte advice (adviceBytesOf (some advice) table) (8 * j.val + b.val / 8) =
      adviceBytesOf (some advice) table ⟨_, inside⟩ := by
    simp only [adviceByte, inside, dite_true]
  have slot : Memory.Advice.column (wordSlot j) b = ⟨64 * (j.val % 4) + b.val, by omega⟩ := by
    apply Fin.ext
    simp only [Memory.Advice.column, val_wordSlot]
    ring
  have rowEq : wordRow j = ⟨j.val / 4, by omega⟩ := Fin.ext (val_wordRow j)
  rw [adviceWord_getLsbD advice _ (Nat.le_add_right _ _) hb, Nat.add_sub_cancel_left, byte,
    adviceBytesOf_getLsbD advice table inside (Nat.mod_lt _ (by norm_num)), row, column,
    adviceBit_of_lt advice table (by omega) (by omega), slot, rowEq]
  rfl

/-- Every set bit of an advice word lies in a counted bit of some word of the region. -/
private theorem adviceWord_support (advice : AdviceShape) (bytes : AdviceBytes (some advice))
    (k b : ℕ) (set : (adviceWord advice bytes k).getLsbD b = true) :
    ∃ j, k = advice.startWord.toNat + j ∧ b < advice.toRegion.bitCount j := by
  by_cases hk : advice.startWord.toNat ≤ k
  · have hb := BitVec.lt_of_getLsbD set
    refine ⟨k - advice.startWord.toNat, by omega, ?_⟩
    rw [adviceWord_getLsbD advice _ hk hb] at set
    apply (bitCount_iff advice hb).mpr
    by_contra outside
    simp [adviceByte, outside] at set
  · simp [adviceWord, hk] at set

/-- **The advice table encodes the advice words of its bytes.** Read the advice bytes from any
advice table with `adviceBytesOf`. Then the table encodes, in the sense of the advice reduction,
the RAM words `adviceWord` of those bytes. So the advice reduction on the message and the
extracted witness speak about the same advice. The bits past the advice length are free in both.
`crates/binary-jolt-verifier/src/advice/mod.rs::PACKED_LE64` -/
theorem adviceConfig_encodes (advice : AdviceShape) (logKRam : ℕ) (table : AdviceBits advice) :
    (adviceConfig advice logKRam).Encodes table
      (adviceWord advice (adviceBytesOf (some advice) table)) where
  cell j b counted := adviceTable_cell advice table j b counted
  support k b set := adviceWord_support advice _ k b set

/-! ### Extraction from the message -/

section Extraction

variable {Stmt : Type} {In : OracleBundle} {s : Spec.Full.Epoch1.Shape} {rest : OracleProtocolSpec}
  [Choreo.HasUniformChallenges rest] (remaining : AfterMessage Stmt In s rest)
  (price : ChallengeNode oracleRoles rest → ENNReal)
  {Identities : Stmt × In.Data → WitnessMessage s → Prop}
  (sound : (Choreo.oracleVerifier remaining).rbrSoundness
    {input | Identities (input.1, input.2.1) input.2.2} Set.univ price)

include sound in
/-- The whole message is an extractable witness for the identities. -/
private theorem extractMessage :
    ∃ state : (Choreo.oracleVerifier (withMessage remaining)).KnowledgeStateFunction
        Identities (fun _ _ _ (_ : Unit) => True),
      state.LocallyBounded ⟨Choreo.uniformDraw (withMessageSpec s rest)⟩
        (withMessageError s price) ∧
      ∀ input tr, state.extractAlong input tr () = some tr.1 := by
  let first :=
    OracleProtocolSpec.oracle (WitnessMessage s) (messageInterface s) OracleProtocolSpec.done
  let tail := fun _ : Path first => rest
  have draw : Choreo.uniformDraw (withMessageSpec s rest) =
      combineDraw oracleRoles first tail (Choreo.uniformDraw first)
        (fun _ => Choreo.uniformDraw rest) :=
    Choreo.uniformDraw_append first tail
  rw [draw]
  exact Choreo.attachWitness_bind_extractAlong (In := In) (I := messageInterface s)
    remaining (fun _ _ _ identities => identities) _ sound

include sound in
/-- **Knowledge extraction from the witness message.**

Read the premises as follows. `sound` says that the verifier after the message is round-by-round
sound for `Identities`, with error `price` at each challenge. `replay` says that the identities
make `extractWith steps` a witness of `Relation`. Then the whole verifier has a knowledge state
function for `Relation` with the same errors and none in the message. Its extractor returns the
decoded step count and the advice bytes of the message's advice table.

The extractor computes a witness on every transcript, also on a rejected one. Only the
identities make it a witness of the relation.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
theorem extract_witness (Relation : Stmt × In.Data → Spec.Full.Epoch1.Witness s → Prop)
    (steps : Stmt × In.Data → TraceSheets s → ℕ)
    (replay : ∀ x message, Identities x message → Relation x (extractWith steps x message)) :
    ∃ state : (Choreo.oracleVerifier (withMessage remaining)).KnowledgeStateFunction
        Relation (fun _ _ _ (_ : Unit) => True),
      state.LocallyBounded ⟨Choreo.uniformDraw (withMessageSpec s rest)⟩
        (withMessageError s price) ∧
      ∀ input tr, state.extractAlong input tr () = some (extractWith steps input tr.1) := by
  obtain ⟨state, bounded, extracted⟩ := extractMessage remaining price sound
  let decode := extractWith (In := In) steps
  have halts : ∀ input w,
      (∃ message, Identities input message ∧ decode input message = w) → Relation input w := by
    rintro input _ ⟨message, identities, rfl⟩
    exact replay input message identities
  let accepts := fun input tr (_ : Unit) =>
    (Choreo.oracleVerifier (withMessage remaining)).validAcceptance input tr {_out | True}
  let mapped := state.comap id (WitIn' := fun _ => Spec.Full.Epoch1.Witness s) decode
    (fun _ _ w => w) (W' := fun _ _ => Unit) (validOutput' := accepts)
    (fun _ _ _ accepted => accepted)
  refine ⟨mapped.weakenInput halts,
    fun input => (bounded input).comap.weakenInput, fun input tr => ?_⟩
  refine (mapped.extractAlong_weakenInput halts input tr ()).trans ?_
  refine (state.extractAlong_comap (f := id) (WitIn' := fun _ => Spec.Full.Epoch1.Witness s)
    (inputMap := decode) (W' := fun _ _ => Unit) (outputMap := fun _ _ w => w)
    (validOutput' := accepts) (fun _ _ _ accepted => accepted) input tr ()).trans ?_
  exact congrArg (Option.map (decode input)) (extracted input tr)

end Extraction

/-! ### Full instances -/

/-- **Knowledge extraction for the merged relation.** The verifier reads the public statement,
the program's input oracle and the witness message. A committed table lives only in the input
oracle, and `FullRelation` reads the instance that the statement and the oracle make. If the
verifier is round-by-round sound after the message for the identities of `replay`, then it is
round-by-round knowledge sound for `FullRelation`.
The extractor returns the step count of `replay` and the advice bytes.

`replay.replays` carries every step of the replay that this module does not prove: the run of
add-on instructions, the typing of their records, a committed program and the advice in RAM.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem extract_haltingRun (typing : ∀ configuration, RecordTyping (fullSet configuration))
    {s : Spec.Full.Epoch1.Shape} {rest : OracleProtocolSpec} [Choreo.HasUniformChallenges rest]
    (replay : Replay typing s)
    (remaining : AfterMessage (PublicStatement s) (programBundle s) s rest)
    (price : ChallengeNode oracleRoles rest → ENNReal)
    (sound : (Choreo.oracleVerifier remaining).rbrSoundness
      {input | replay.Identities (input.1, input.2.1) input.2.2} Set.univ price) :
    ∃ state : (Choreo.oracleVerifier (withMessage remaining)).KnowledgeStateFunction
        (FullRelation typing s) (fun _ _ _ (_ : Unit) => True),
      state.LocallyBounded ⟨Choreo.uniformDraw (withMessageSpec s rest)⟩
        (withMessageError s price) ∧
      ∀ input tr, state.extractAlong input tr () = some (extractWith replay.steps input tr.1) :=
  extract_witness remaining price sound (FullRelation typing s) replay.steps
    replay.replays

/-! ### Today's shapes

Today's shape `core` becomes the full shape `shapeOf core placement plan`. Its projection back
to today's shapes keeps `core` except for the placement, which it reads from `placement`. The
statements here use that projection, so they need no premise that the placements agree.
`shapeOf_core` gives the projection is `core` when they do. -/

section Parity

variable {core : Spec.Epoch1.Shape} {placement : BinaryJoltQed.Full.Placement}
  {plan : Option BinaryJoltQed.Full.JointPlan}

/-- At today's shapes the program is public, so there is no input oracle. -/
theorem programBundle_shapeOf : programBundle (shapeOf core placement plan) = .empty :=
  rfl

/-- At today's shapes a sheet query to the message is today's sheet query. The advice part of the
message is `()`, and it takes no query. -/
theorem sheetAnswer_shapeOf (sheets : TraceSheets (shapeOf core placement plan))
    (query : (sheetInterface (shapeOf core placement plan).core).Query) :
    (messageInterface (shapeOf core placement plan)).answer (sheets, ()) (.inl query) =
      (sheetInterface (shapeOf core placement plan).core).answer sheets query :=
  rfl

/-- At today's shapes the extractor returns the decoded step count and no advice. -/
theorem extractWith_shapeOf {Stmt : Type} {In : OracleBundle}
    (steps : Stmt × In.Data → TraceSheets (shapeOf core placement plan) → ℕ)
    (x : Stmt × In.Data) (sheets : TraceSheets (shapeOf core placement plan)) :
    extractWith steps x ((sheets, ()) : WitnessMessage (shapeOf core placement plan)) =
      (steps x sheets, ()) :=
  rfl

/-- The step count of today's extractor: the first halt of the run that the sheets encode. -/
abbrev todaySteps (x : Spec.Epoch1.Instance (shapeOf core placement plan).core ×
      OracleBundle.empty.Data)
    (sheets : TraceSheets (shapeOf core placement plan)) : ℕ :=
  stepsOfSheets x.1.frame x.1.source (Epoch1.SheetExtraction.selectedRows x.1) sheets

/-- Today's replay identities, read on the sheets of the message. -/
abbrev todayIdentities (x : Spec.Epoch1.Instance (shapeOf core placement plan).core ×
      OracleBundle.empty.Data)
    (message : WitnessMessage (shapeOf core placement plan)) : Prop :=
  Epoch1.SheetExtraction.identitiesRelation x.1 message.1

/-- The embedding `Spec.Full.Epoch1.haltingRun_shapeOf_iff`, read at the projection of
`shapeOf core placement plan` and the supplement of the committed bit tables. -/
private theorem haltingRun_shapeOf_iff
    (typing : ∀ configuration, RecordTyping (fullSet configuration))
    (baseCfg : BaseConfiguration core.configuration)
    (typed : BaseTyped (typing core.configuration))
    (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (admitted : (shapeOf core placement plan).Admitted) (n : ℕ) :
    Program.CommittedHaltingRun typing (s := shapeOf core placement plan)
        (Spec.Full.Epoch1.Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
          (placement := placement) (plan := plan)
          (Program.committedOracle (fullSet core.configuration)) i admitted)
        ((n, ()) : ℕ × Unit) ↔
      Spec.Epoch1.HaltingSailRun i n :=
  Spec.Full.Epoch1.haltingRun_shapeOf_iff (core := (shapeOf core placement plan).core)
    (placement := placement) (plan := plan) (Program.committedSupplement typing) baseCfg typed i
    admitted n

variable {rest : OracleProtocolSpec} [Choreo.HasUniformChallenges rest]
  (remaining : AfterMessage (Spec.Epoch1.Instance (shapeOf core placement plan).core) .empty
    (shapeOf core placement plan) rest)
  (price : ChallengeNode oracleRoles rest → ENNReal)
  (sound : (Choreo.oracleVerifier remaining).rbrSoundness
    {input | todayIdentities (input.1, input.2.1) input.2.2} Set.univ price)

include sound in
/-- **At today's shapes, extraction is today's.** Take today's statements and today's replay
identities on the sheets. Then the full message gives a knowledge state function for today's
`HaltingSailRun`. Its extractor returns today's step count `stepsOfSheets` and no advice.
Today's `replay_of_identities` is the whole replay. -/
theorem extract_haltingSailRun_shapeOf :
    ∃ state : (Choreo.oracleVerifier (withMessage remaining)).KnowledgeStateFunction
        (fun x w => Spec.Epoch1.HaltingSailRun x.1 w.1) (fun _ _ _ (_ : Unit) => True),
      state.LocallyBounded
          ⟨Choreo.uniformDraw (withMessageSpec (shapeOf core placement plan) rest)⟩
        (withMessageError (shapeOf core placement plan) price) ∧
      ∀ input tr, state.extractAlong input tr () = some (todaySteps input tr.1.1, ()) :=
  extract_witness remaining price sound _ todaySteps
    fun x message identities =>
      Epoch1.SheetExtraction.replay_of_identities x.1 message.1 identities

include sound in
/-- **At today's shapes, extraction proves the merged relation.** Under a base configuration
(`baseCfg`) and a typing that types base instructions as today (`typed`), the extracted witness
is a halting run of the full instance `Instance.ofEpoch1`. The embedding
`haltingRun_shapeOf_iff` turns today's replay into the merged relation. -/
theorem extract_haltingRun_shapeOf (typing : ∀ configuration, RecordTyping (fullSet configuration))
    (baseCfg : BaseConfiguration core.configuration)
    (typed : BaseTyped (typing core.configuration))
    (admitted : (shapeOf core placement plan).Admitted) :
    ∃ state : (Choreo.oracleVerifier (withMessage remaining)).KnowledgeStateFunction
        (fun x w => Program.CommittedHaltingRun typing (s := shapeOf core placement plan)
          (Spec.Full.Epoch1.Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
            (placement := placement) (plan := plan)
            (Program.committedOracle (fullSet core.configuration)) x.1 admitted) w)
        (fun _ _ _ (_ : Unit) => True),
      state.LocallyBounded
          ⟨Choreo.uniformDraw (withMessageSpec (shapeOf core placement plan) rest)⟩
        (withMessageError (shapeOf core placement plan) price) ∧
      ∀ input tr, state.extractAlong input tr () = some (todaySteps input tr.1.1, ()) :=
  extract_witness remaining price sound _ todaySteps fun x message identities =>
    (haltingRun_shapeOf_iff typing baseCfg typed x.1 admitted _).mpr
      (Epoch1.SheetExtraction.replay_of_identities x.1 message.1 identities)

/-- **At today's shapes the merged relation is today's.** Take the public statement of the full
instance from today's instance. Then `FullRelation` holds of `(n, ())` exactly when
`HaltingSailRun` holds of `n`. The input oracle is empty, so its data is the instance's. -/
theorem fullRelation_shapeOf_iff (typing : ∀ configuration, RecordTyping (fullSet configuration))
    (baseCfg : BaseConfiguration core.configuration)
    (typed : BaseTyped (typing core.configuration))
    (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (admitted : (shapeOf core placement plan).Admitted)
    (data : (programBundle (shapeOf core placement plan)).Data) (n : ℕ) :
    FullRelation typing (shapeOf core placement plan)
        (publicStatementOf (Spec.Full.Epoch1.Instance.ofEpoch1
          (core := (shapeOf core placement plan).core) (placement := placement) (plan := plan)
          (Program.committedOracle (fullSet core.configuration)) i admitted), data)
        ((n, ()) : ℕ × Unit) ↔
      Spec.Epoch1.HaltingSailRun i n :=
  (Iff.of_eq (congrArg (fun j : BitTableInstance (shapeOf core placement plan) =>
      Program.CommittedHaltingRun typing j ((n, ()) : ℕ × Unit))
    (semanticInstance_publicStatementOf (s := shapeOf core placement plan)
      (Spec.Full.Epoch1.Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
        (placement := placement) (plan := plan)
        (Program.committedOracle (fullSet core.configuration)) i admitted)))).trans
    (haltingRun_shapeOf_iff typing baseCfg typed i admitted n)

end Parity

end BinaryJoltQed.Piop.Composition.Full
