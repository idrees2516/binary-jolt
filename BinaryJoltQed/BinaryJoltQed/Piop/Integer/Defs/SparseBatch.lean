import BinaryJoltQed.Piop.Hosted.Defs.Protocol
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Records
import BinaryJoltQed.Piop.Integer.Defs.Stage
import BinaryJoltQed.Piop.Integer.Records.Defs.Protocol

/-!
# The routing of the front's claims into the sparse checks

The decoder reads each packed word of the configured witness. Each auxiliary weight
is zero outside its table in the single commitment. The outer host receives one member
per comparison or decoder, then the auxiliary member if there is one.

## Main definitions

* `SparseRouting` identifies the weights and values passed to the prologue.
* `SparseBatch.Represents` identifies the polynomials and terminals used by the host.
* `sparseBlocks` lists the blocks with a comparison or a decoder member.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer

open Interactive Hosted Records Bridge Verifier.Transcript

variable {logBits : ℕ} (levels : ExponentSchedule logBits)

/-- Read the full commitment, including the unconstrained tail after the last level.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxHost` -/
def packedAuxiliary (payload : levels.Payload) (position : ℕ) : F128 :=
  bitValue (levels.payloadBit payload position)

/-- Translate a weight by the offset of its table and extend it by zero. -/
def packedWeight (level : Fin levels.nonterminalCount) (claim : AuxiliaryClaim levels level)
    (position : ℕ) : F128 :=
  let offset := tableOffset levels level
  if h : offset ≤ position ∧ position - offset < 2 ^ levels.logBits (level.val + 1) then
    claim.weight ⟨position - offset, h.2⟩
  else 0

/-- The prologue reads the witness and the partial tables returned by the front. -/
def IntegerStage.sourcesForSparse (stage : IntegerStage) (shape : SparseShape)
    (data : stage.extended.Data) : SparseSources shape :=
  stage.plan.sparseSources (stage.witness data.1) shape (packedAuxiliary stage.levels data.2)

/-- **The same decoder and auxiliary claims enter the sparse phase.** Equality on every
record assignment identifies the decoder's linear functional independently of the prover.
The auxiliary table must fit, and its claims must use the public offsets in level order.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxHost` -/
structure SparseRouting (stage : IntegerStage) (claims : LogicalClaims stage.levels)
    (shape : SparseShape) (input : PrologueInput shape) : Prop where
  /-- Every decoder names a block and the auxiliary table admits 128 partials. -/
  valid : shape.WellFormed
  /-- The front fixes the order and capacity of the blocks. -/
  blocks : shape.blocks = stage.plan.layout.classBlocks
  /-- No decoder claim is dropped or duplicated. -/
  decoder : List.Forall₂ (fun (claim : LogicalClaim stage.plan.system.logBits)
    (index : Fin shape.decoderPieces.length) =>
    let piece := input.piece index
    (∃ source : Fin stage.sources.pieceCount, claim.piece = source.val ∧
      (stage.catalogue.entry source).1 = piece.opcode) ∧
    claim.value = input.decoderValues index ∧
    claim.kind = (match piece.part with | .quotient => .quotient | .gap => .gap) ∧
    ∃ block ∈ shape.blocks, block.opcode = piece.opcode ∧
      ∀ records, (∑ bit, claim.weight bit * bitValue (stage.plan.bitsOf records bit)) =
        decoderProjection block.opcode block.logCapacity
          (recordAt stage.plan.layout.counts records block.opcode) piece)
    claims.decoder (List.finRange shape.decoderPieces.length)
  /-- A single level needs no auxiliary member. -/
  absent : shape.auxiliary = none ↔ stage.levels.nonterminalCount = 0
  /-- Each table ends before the padding of the payload. -/
  capacity : ∀ aux ∈ shape.auxiliary, aux.variableCount = stage.levels.payloadVariables ∧
    tableOffset stage.levels stage.levels.nonterminalCount ≤ 2 ^ aux.variableCount
  /-- The values and weights have the same order and multiplicity. -/
  values : List.ofFn input.auxiliaryValues =
    List.ofFn fun level => (claims.normalized.auxiliary level).value
  /-- A weight is nonzero only in its own table. -/
  weights : List.ofFn input.auxiliaryWeight =
    List.ofFn fun level => packedWeight stage.levels level (claims.normalized.auxiliary level)

/-- Only signed comparisons report a divisor sign as their eighth entry.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::EndpointValues` -/
def omittedSigns (shape : SparseShape) : List Bool :=
  (shape.blocks.flatMap fun block =>
    (if SparseShape.hasComparison block.opcode then
      [(comparisonOf block.opcode).target != .signedDivisor] else []) ++
    (if SparseShape.hasDecoder block.opcode then [false] else [])) ++
  shape.auxiliary.toList.map fun _ => false

-- CHECK: crates/binary-jolt-verifier/src/bitz/sparse.rs::EndpointValues already
-- distinguishes seven unsigned comparison values from eight signed values.
/-- The member already uses the endpoint count selected by its comparison target. -/
def wireMember (_omitSign : Bool) (member : HostedMemberData) : HostedMemberData :=
  member

-- CHECK: crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::register
-- registers the pending claims from the same point and outputs as the terminal.
/-- The outer batch's integer members, in the order in which the verifier reads them.
Each member closes at its own point and needs only its own outputs. -/
structure SparseBatch (bundle : OracleBundle) where
  /-- Tail windows, degrees and message sizes. -/
  shapes : List MemberShape
  /-- The host's polynomials and output maps. -/
  members : HostedMembers bundle shapes
  /-- The input claim of each member. -/
  claims : Fin shapes.length → F128
  /-- The claims registered from the reported endpoints. -/
  register : (index : Fin shapes.length) → (Fin (shapes.get index).windowLength → F128) →
    (Fin (shapes.get index).outputCount → F128) → List SparsePending
  /-- The value computed at the terminal from the member's own outputs. -/
  terminal : (index : Fin shapes.length) → (Fin (shapes.get index).windowLength → F128) →
    (Fin (shapes.get index).outputCount → F128) → F128

/-- The polynomials, degrees, claims, endpoint values and terminal computations
are exactly those of the prologue. This equality ranges over all oracle data.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
def SparseBatch.Represents {bundle : OracleBundle} (batch : SparseBatch bundle)
    (shape : SparseShape) (input : PrologueInput shape)
    (sources : bundle.Data → SparseSources shape)
    (draws : Fin shape.drawCount → F128) : Prop :=
  (∀ index, (batch.shapes.get index).defers = false ∧
    ∀ view, (batch.members index).expectedFinalClaim view =
      batch.terminal index view.windowPoint view.ownOutputs) ∧
  ∀ data,
    let members := shape.sparseMembers input (sources data) draws
    (omittedSigns shape).length = members.length ∧
    List.zipWith wireMember (omittedSigns shape) members =
      List.ofFn fun index =>
        (⟨(batch.shapes.get index).windowLength, (batch.shapes.get index).degrees,
          batch.claims index,
          fun point => MvPolynomial.eval point ((batch.members index).summand data),
          (batch.shapes.get index).outputCount, (batch.members index).outputs data,
          batch.register index, batch.terminal index⟩ : HostedMemberData)

/-- The sparse members of the M catalogue. A signed remainder uses the decoder,
and the other divisions use a comparison. -/
def sparseBlocks (shape : SparseShape) : List Block :=
  shape.blocks.filter fun block =>
    SparseShape.hasComparison block.opcode || SparseShape.hasDecoder block.opcode

end BinaryJoltQed.Piop.Integer
