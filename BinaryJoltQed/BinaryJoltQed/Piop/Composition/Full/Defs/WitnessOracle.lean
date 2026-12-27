import BinaryJoltQed.Piop.Composition.Defs.Epoch1.SheetOracle
import BinaryJoltQed.Piop.Composition.Full.Defs.DecodedRun
import BinaryJoltQed.Piop.Composition.Full.Defs.PublicStatement
import BinaryJoltQed.Piop.Composition.Full.Interface.Host
import BinaryJoltQed.Piop.Composition.Full.Program.Relation
import BinaryJoltQed.Piop.Memory.Advice.Defs.Admitted
import BinaryJoltQed.Spec.Full.Epoch1.Relation

/-!
# The witness message of the full verifier

Before the first challenge the prover sends one message. It holds the committed trace sheets
and, when the shape has an advice region, the committed advice table. Rust binds the advice
commitment and then reads the trace commitment, with no challenge in between. One oracle
message with the sum of both queries is therefore the same protocol.

A committed program's static table is not part of this message. It is the input oracle of
`Defs.PublicStatement`, and the statement holds no copy of it.

The extractor reads the witness of the relation from the message. The step count comes from
the sheets. The advice bytes come from the advice table. Returning the advice bytes as part of
the extracted witness is a recorded design decision: the relation is about the run from this
particular advice, not about some advice.

## Main definitions

* `adviceBundle`, `AdviceTable`, `adviceConfig`: the committed advice table, its queries, and the
  advice reduction that reads it.
* `messageBundle`, `WitnessMessage`, `messageInterface`: the sheets and the advice table as one
  oracle message.
* `committedBundle`: every committed oracle the verifier reads after the message.
* `adviceTableOf`, `adviceBytesOf`, `honestMessage`: the honest advice table and the bytes the
  extractor reads back.
* `extractWith`: the witness that the extractor returns.
* `withMessage`: send the message, then run the rest of the verifier.
* `Replay`: what the identities of a shape must give for extraction.
* `FullRelation`: the halting relation at the semantic instance of a statement and an oracle.
* `honestCommitted`, `DecodeRunAgrees`: what the full verifier supplies to the
  host: the honest committed data and the agreement of the decoded run with the extractor.
* `hostDecodeRun`: the host's decoder of a public statement, from a decoder of semantic
  instances.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor.FreeM
open BinaryJoltQed.Protocol (EvalContext)
open BinaryJoltQed.Protocol.Tables (ofBool)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (fullSet)
open Spec.Full.Epoch1 (Shape AdviceShape AdviceBytes adviceByte HaltingRun Supplement
  RecordTyping ProgramData ProgramIndex)

/-! ### The advice table -/

/-- A query to the advice table: a row point, the last column coordinate and a partial index.
The advice reduction ends with these 128 partials, and the advice opening proves them. -/
structure AdviceQuery (advice : AdviceShape) where
  /-- The row point, one coordinate per row bit of the table. -/
  rowPoint : Fin advice.toRegion.logRows → F128
  /-- The last coordinate of the column point. -/
  last : F128
  /-- The partial index. -/
  index : Fin 128

/-- The bits of an advice table of `advice`: `2^w` words of 64 bits, four words per row. -/
abbrev AdviceBits (advice : AdviceShape) : Type :=
  Fin (2 ^ advice.toRegion.logRows) → Fin 256 → Bool

/-- The answer to an advice query: partial `index` of the 256 column values at the row point.
This is `Advice.truePartials` read on a table of bits.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def adviceAnswer (advice : AdviceShape) (table : AdviceBits advice) (query : AdviceQuery advice) :
    F128 :=
  Memory.Fold.columnPartials
    (fun column => EvalContext.mleAt query.rowPoint fun row => ofBool (table row column))
    query.last query.index

/-- **The committed advice table as an oracle.** Without an advice region there is no table and no
query. With a region of `2^w` words the prover commits `2^(w-2)` rows of 256 bits. Word `j` sits
in slot `j mod 4` of row `j / 4`, and bit `b` of slot `t` is column `64 t + b`.

A query returns the true partial at its row point. This is the ideal model of the advice opening.
The bits past the advice length are free: the prover may set them, as in Rust.
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceIdentity::bind`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` (advice opening) -/
@[reducible]
def adviceBundle : Option AdviceShape → OracleBundle
  | none => .empty
  | some advice => OracleBundle.of (AdviceBits advice)
      { Query := AdviceQuery advice
        spec := AdviceQuery advice →ₒ F128
        answer := adviceAnswer advice }

/-- The committed advice table of an optional region: `Unit` without a region. -/
abbrev AdviceTable (advice : Option AdviceShape) : Type :=
  (adviceBundle advice).Data

/-- **The advice reduction on the advice table of the message.** The region is the shape's
region. The table reads each committed bit as the field element 0 or 1. `logKRam` is the
number of RAM address variables.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
def adviceConfig (advice : AdviceShape) (logKRam : ℕ) : Memory.Advice.AdviceConfig where
  region := advice.toRegion
  logKRam := logKRam
  Oracle := adviceBundle (some advice)
  table data row column := ofBool (data row column)

/-! ### The message -/

/-- The committed trace sheets of a full shape. These are today's sheets of the shape's core. -/
abbrev TraceSheets (s : Shape) : Type :=
  s.core.Sheets

/-- **The witness message as an oracle bundle.** The prover sends the trace sheets and the advice
table together. A query goes either to the sheets, answered as today, or to the advice table.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
@[reducible]
def messageBundle (s : Shape) : OracleBundle :=
  (OracleBundle.of (TraceSheets s) (Epoch1.SheetExtraction.sheetInterface s.core)).sum
    (adviceBundle s.adviceRegion)

/-- The witness message of a full shape: the trace sheets and the advice table. -/
abbrev WitnessMessage (s : Shape) : Type :=
  (messageBundle s).Data

/-- The queries of the witness message: the sum of the sheet queries and the advice queries. -/
@[reducible]
def messageInterface (s : Shape) : OracleInterface (WitnessMessage s) :=
  (messageBundle s).toInterface

/-- **Every committed oracle that the verifier reads after the message.** The input oracle of the
program comes first, then the witness message. These are the committed oracles of the host. -/
@[reducible]
def committedBundle (s : Shape) : OracleBundle :=
  (programBundle s).sum (OracleBundle.of (WitnessMessage s) (messageInterface s))

/-! ### Advice bytes and tables -/

/-- Bit `column` of row `row` of an advice table, and `false` off the table. -/
def adviceBit (advice : AdviceShape) (table : AdviceBits advice) (row column : ℕ) : Bool :=
  if h : row < 2 ^ advice.toRegion.logRows ∧ column < 256 then table ⟨row, h.1⟩ ⟨column, h.2⟩
  else false

/-- **The advice bytes that the extractor reads from the advice table.** Byte `i` is bits
`8 (i mod 8)` through `8 (i mod 8) + 7` of word `i / 8`, least significant first. Word `j` is
slot `j mod 4` of row `j / 4`. Bits past the advice length are not read.
`crates/binary-jolt-tracer/src/source_trace/ram.rs::SourceMemory::load_io_doubleword` -/
def adviceBytesOf : (advice : Option AdviceShape) → AdviceTable advice → AdviceBytes advice
  | none, _ => ()
  | some advice, table => fun i =>
    BitVec.ofFnLE fun bit : Fin 8 =>
      adviceBit advice table (i.val / 8 / 4) (64 * (i.val / 8 % 4) + 8 * (i.val % 8) + bit.val)

/-- **The honest advice table of some advice bytes.** Bit `c` of row `r` is bit `c mod 8` of
byte `8 (4 r + c / 64) + (c mod 64) / 8`. Bytes past the advice length are zero.
`crates/binary-jolt-verifier/src/advice/mod.rs::PACKED_LE64` -/
def adviceTableOf : (advice : Option AdviceShape) → AdviceBytes advice → AdviceTable advice
  | none, _ => ()
  | some advice, bytes => fun row column =>
    (adviceByte advice bytes (8 * (4 * row.val + column.val / 64) + column.val % 64 / 8)).getLsbD
      (column.val % 8)

/-- The honest witness message: the honest sheets and the honest advice table of the bytes. -/
def honestMessage (s : Shape) (sheets : TraceSheets s) (bytes : AdviceBytes s.adviceRegion) :
    WitnessMessage s :=
  (sheets, adviceTableOf s.adviceRegion bytes)

/-! ### The extractor -/

/-- **The witness that the extractor returns.** The step count is `steps` of the statement and
the sheets. The advice bytes are those of the advice table in the message.

Read `steps` as the decoder of the run from the trace. It may read the statement and the input
oracle. Each family of shapes supplies its own decoder. -/
def extractWith {Stmt : Type} {In : OracleBundle} {s : Shape}
    (steps : Stmt × In.Data → TraceSheets s → ℕ) (x : Stmt × In.Data) (message : WitnessMessage s) :
    Spec.Full.Epoch1.Witness s :=
  (steps x message.1, adviceBytesOf s.adviceRegion message.2)

/-! ### The message in the protocol -/

/-- A verifier that starts after the witness message. It reads the input oracle and the message,
and ends with no new oracle and no output. -/
abbrev AfterMessage (Stmt : Type) (In : OracleBundle) (s : Shape) (rest : OracleProtocolSpec) :=
  Choreo.OracleScript Stmt (.sum In (OracleBundle.of (WitnessMessage s) (messageInterface s)))
    Unit .empty rest Unit Unit

/-- The messages and challenges of the verifier: the witness message, then `rest`. -/
def withMessageSpec (s : Shape) (rest : OracleProtocolSpec) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (WitnessMessage s) (messageInterface s) rest

instance withMessageUniform (s : Shape) (rest : OracleProtocolSpec)
    [u : Choreo.HasUniformChallenges rest] :
    Choreo.HasUniformChallenges (withMessageSpec s rest) :=
  ⟨.oracle _ _ u.uniform⟩

/-- **Send the witness message, then run the rest of the verifier.** The input oracle, such as a
committed program table, passes through unchanged.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def withMessage {Stmt : Type} {In : OracleBundle} {s : Shape} {rest : OracleProtocolSpec}
    (remaining : AfterMessage Stmt In s rest) :
    Choreo.OracleScript Stmt In Unit .empty (withMessageSpec s rest) (WitnessMessage s) Unit :=
  fun x => (Choreo.attachWitness (In := In) (messageInterface s) x).bind remaining

/-- The error at each challenge: none in the message, and `price` after it. -/
def withMessageError (s : Shape) {rest : OracleProtocolSpec}
    (price : ChallengeNode oracleRoles rest → ENNReal) :
    ChallengeNode oracleRoles (withMessageSpec s rest) → ENNReal :=
  combineDraw (m := fun _ => ENNReal) oracleRoles
    (OracleProtocolSpec.oracle (WitnessMessage s) (messageInterface s) OracleProtocolSpec.done)
    (fun _ => rest) 0 (fun _ => price)

/-! ### The extraction statement for full instances -/

/-- **The relation that extraction proves.** The statement `x.1` holds the public data, and the
input oracle's data `x.2` holds a committed key's table. The witness is a halting run of the
instance that the two make, `semanticInstance x.1 x.2`, at the committed bit tables, with record
typing `typing`. That is `Program.CommittedHaltingRun`.

The table has one copy, in the input oracle. So no statement pairs one table with an oracle that
holds another.

For a committed key the relation is conditional. If the table encodes no program, every witness
satisfies it, with no execution behind it. Soundness proves this relation. Completeness instead
starts from `HonestRun`, which names an encoded program and its halting run.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def FullRelation (typing : ∀ configuration, RecordTyping (fullSet configuration)) (s : Shape)
    (x : PublicStatement s × (programBundle s).Data) (w : Spec.Full.Epoch1.Witness s) : Prop :=
  Program.CommittedHaltingRun typing (semanticInstance x.1 x.2) w

/-- **What a shape's identities must give for extraction.** A replay names the identities that
the verifier certifies on the message, a decoder for the step count, and the proof that the
identities make the decoded witness a halting run.

* `Identities`: the claims that the verifier after the message makes sound.
* `steps`: the step count read from the sheets.
* `replays`: the identities make `extractWith steps` a witness of `FullRelation`. This is where
  the replay of each step, the typing of each record (`typing`), the committed program and the
  advice enter. -/
structure Replay (typing : ∀ configuration, RecordTyping (fullSet configuration))
    (s : Shape) where
  /-- The identities on the input oracle and the message. -/
  Identities : PublicStatement s × (programBundle s).Data → WitnessMessage s → Prop
  /-- The step count read from the sheets. -/
  steps : PublicStatement s × (programBundle s).Data → TraceSheets s → ℕ
  /-- The identities give a halting run with the decoded step count and the advice bytes. -/
  replays : ∀ x message, Identities x message →
    FullRelation typing s x (extractWith steps x message)

/-! ### What the full verifier supplies to the host -/

/-- **The honest committed data of the full verifier.** The input oracle holds the instance's
table, `programDataOf`. With the statement `publicStatementOf x` it makes `x` again
(`semanticInstance_publicStatementOf`). The message holds the honest sheets and the advice table
of the bytes. This is the value of `HostObjects.commit` once the full prover fixes the sheets of
a witness. -/
def honestCommitted (s : Shape) (x : BitTableInstance s) (sheets : TraceSheets s)
    (bytes : AdviceBytes s.adviceRegion) : (committedBundle s).Data :=
  (programDataOf s.index x.program, honestMessage s sheets bytes)

/-- **What `HostObjects.decodeRun` must supply for extraction.** Take a statement, input oracle
data, and a message that satisfies the identities of `replay`. The host reads the semantic
instance `semanticInstance x.1 x.2`. Then the run that `decodeRun` reads from the committed data
is a run of the relation, with the extracted witness:

* its length is the step count that the extractor returns;
* it follows every source of the semantic instance's program (`SourcesFollowed`), from the
  advice bytes that the extractor returns. Its states witness each source's run in the
  instance's window, and at each state the decoded program lists the source's instruction.

Here `decodeRun` reads a semantic instance. The host's field `HostObjects.decodeRun` reads the
public statement instead. The full verifier sets that field to `hostDecodeRun decodeRun`, with
`committedBundle s` as the host's committed oracles. `hostDecodeRun_committed` shows that both
read the same run on the committed data. Add-ons read the decoded run. This premise makes it the
run of the extracted witness. So their claims about it are claims about the relation's run. A
length alone would not do: other states or other fetched words keep the length. -/
def DecodeRunAgrees {typing : ∀ configuration, RecordTyping (fullSet configuration)} {s : Shape}
    (replay : Replay typing s)
    (decodeRun : BitTableInstance s → (committedBundle s).Data → RunView s) : Prop :=
  ∀ x message, replay.Identities x message →
    let run := decodeRun (semanticInstance x.1 x.2) (x.2, message)
    run.length = replay.steps x message.1 ∧
      SourcesFollowed (typing s.configuration) (BinaryJoltQed.Full.fullHaltSelector s.configuration)
        x.1.frame.panic (s.headerAt x.1.frame.finalPc) x.1.frame
        (adviceBytesOf s.adviceRegion message.2) run s.index (semanticInstance x.1 x.2).program


/-- **The host's decoder, built from a decoder of semantic instances.** The host's field
`HostObjects.decodeRun` takes the public statement `i` and the committed data `d`. The first
component of `d` is the input oracle's data. With `i` it gives the semantic instance
`semanticInstance i d.1`. The host's decoder reads the semantic decoder there.

So the full verifier sets `Bundle := committedBundle`, `inputData s d := d.1` and
`decodeRun := hostDecodeRun decodeRun`. Then `HostObjects.semantic` is the instance that
`decodeRun` reads.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def hostDecodeRun {s : Shape}
    (decodeRun : BitTableInstance s → (committedBundle s).Data → RunView s) :
    PublicStatement s → (committedBundle s).Data → RunView s :=
  fun i d => decodeRun (semanticInstance i d.1) d

/-- **Both decoders read the same run on the committed data.** Take a statement with input
oracle data, `x`, and a message. On the committed data `(x.2, message)`, the host's decoder at
`x.1` is the semantic decoder at `semanticInstance x.1 x.2`. This is the run that
`DecodeRunAgrees` speaks about. -/
theorem hostDecodeRun_committed {s : Shape}
    (decodeRun : BitTableInstance s → (committedBundle s).Data → RunView s)
    (x : PublicStatement s × (programBundle s).Data) (message : WitnessMessage s) :
    hostDecodeRun decodeRun x.1 (x.2, message) =
      decodeRun (semanticInstance x.1 x.2) (x.2, message) :=
  rfl

end BinaryJoltQed.Piop.Composition.Full
