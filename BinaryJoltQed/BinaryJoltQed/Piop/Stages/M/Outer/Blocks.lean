import BinaryJoltQed.Piop.Stages.M.Bridge.Slots
import BinaryJoltQed.Piop.Stages.M.Outer.Draws

/-!
# The sparse blocks of the RV64IM front and the hosted `spartan.outer`

The sparse checks of `spartan.outer` read the same records as the integer front: for each block of
the M layout, the live records that the front decodes and virtualizes from the committed witness,
and the public dummy record of the opcode past the live count
(`crates/binary-jolt-verifier/src/bitz/sparse/endpoints.rs::word`). `blockRecords` is this
family on the data after the front (the trace beside the auxiliary payload); it is the records
of the sparse sources of the integer development (`blockRecords_eq_sparse`).

The steps of the prologue visit the class blocks of the layout, one per reserved opcode, and,
within a block, the comparison, the decoder and the sign extension that the opcode's class has
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-825`), then the auxiliary coefficients
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:437-449`).

## Main definitions

* `Rv64imContext.blockRecords`: the records of a block, from the front's witness.
* `Rv64imContext.blockDecoderSteps`: the decoder steps of a block.
* `Rv64imContext.blockSteps`, `Rv64imContext.outerSteps`: the steps of the prologue.
* `Rv64imContext.blockDecoderDraws`, `Rv64imContext.blockSparseDraws`,
  `Rv64imContext.sparseSteps`: the draws of the sparse prologue
  as a list, without `γ`; `Rv64imContext.sparsePrologue` and `Rv64imContext.auxDraw` run them
  and then `γ`.
* `Rv64imContext.outerStage`: the hosted `spartan.outer` on the data after the front, at the
  configured public rows and the RV64IM lane routes.

## Main statements

* `signBit_lt_of_signExtension`: the sign bit of a class lies in the 64-bit word.
* `Rv64imContext.blockRecords_eq_sparse`: the records are those of the sparse sources.
* `Rv64imContext.outerStage_cert`: the stage is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Integer.Records (MOpcode MRecord Block SparseShape SparseSources
  dummyRecord)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **The sign bit of a class lies in the 64-bit word**: a class of width `w < 64` sign-extends
from bit `w − 1`, and a class of width 64 does not sign-extend. -/
theorem signBit_lt_of_signExtension (op : MOpcode) {s : ℕ}
    (h : op.integerClass.signExtension = some s) : s < 64 := by
  have e : op.integerClass.signExtension =
      if op.width < 64 then some (op.width - 1) else none := by
    unfold MOpcode.integerClass
    cases op.shape <;> rfl
  rw [e] at h
  split at h
  · cases h
    omega
  · cases h

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The records of a block** on the data after the front: the live record `i` that the front
decodes from the committed witness for `i` below the live count, and the opcode's dummy record
past it. `crates/binary-jolt-verifier/src/bitz/sparse/endpoints.rs::word` -/
def blockRecords (block : Block) (d : ctx.front.extended.Data) (index : ℕ) : MRecord :=
  if index < block.records then
    ctx.front.plan.recordsOf (ctx.front.witness d.1) block.opcode index
  else dummyRecord block.opcode

/-- **The records of a block are those of the sparse sources** of the integer development, for
the block at position `k` of a sparse shape. -/
theorem blockRecords_eq_sparse {shape : SparseShape} {k : ℕ} {block : Block}
    (h : shape.blocks[k]? = some block) (auxiliary : ℕ → Records.SparseField)
    (d : ctx.front.extended.Data) (index : ℕ) :
    ctx.blockRecords block d index =
      (ctx.front.plan.sparseSources (ctx.front.witness d.1) shape auxiliary).records k index := by
  unfold SparseSources.records
  rw [h]
  rfl

variable (inputOf : Block → ctx.front.Split → DecoderInput)

/-- **The decoder steps of one block**: the decoder draw for `REM` and `REMW`, with the pieces
`inputOf block` of the leaf split, and none for another class. The `DecoderBlock` carries the
block's live count `block.records`, at which its member registers the advice bits.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:772-802` -/
def blockDecoderSteps (block : Block) : List (DrawStep ctx.front.extended ctx.FrontOutput) :=
  if h : block.opcode.shape = .rem then
    [decoderStep
      (⟨block.opcode, h, block.logCapacity, block.records, ctx.blockRecords block⟩ : DecoderBlock _)
      fun x => inputOf block x.2]
  else []

/-- **The steps of one block**, in Rust's order: the comparison draw when the opcode's class has
a comparison, the decoder steps (`blockDecoderSteps`), and the sign-extension draw when the class
sign-extends.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-825` -/
def blockSteps (block : Block) : List (DrawStep ctx.front.extended ctx.FrontOutput) :=
  (match h : block.opcode.integerClass.comparison with
    | some c => [comparisonStep (⟨block.opcode, c, h, block.logCapacity, block.records,
        ctx.blockRecords block⟩ : M.ComparisonBlock _)]
    | none => []) ++
  ctx.blockDecoderSteps inputOf block ++
  (match h : block.opcode.integerClass.signExtension with
    | some s => [signExtStep (⟨block.opcode, s, h, signBit_lt_of_signExtension _ h,
        block.logCapacity, ctx.blockRecords block⟩ : M.SignExtBlock _)]
    | none => [])

/-- **The steps of the prologue**: those of every class block of the M layout, one per reserved
opcode in opcode order, then the draw of the auxiliary coefficients on the front's auxiliary
claims and the committed payload. Rust visits one block per reserved class, not the spans of a
per-class layout (`IntegerLayout::m_blocks`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:611-615`, used at
`crates/binary-jolt-verifier/src/bitz/sparse.rs:738-817`, the class-block loop). -/
def outerSteps : List (DrawStep ctx.front.extended ctx.FrontOutput) :=
  ctx.front.plan.layout.classBlocks.flatMap (ctx.blockSteps inputOf) ++
    [auxStep ctx.front.levels ctx.frontAuxClaims Prod.snd]

/-- **The decoder draws of one block** as draws of the sparse prologue: the coefficients
`c_Q, c_G` for `REM` and `REMW`, with the pieces `inputOf block` of the leaf split, and none for
another class. `crates/binary-jolt-verifier/src/bitz/sparse.rs:772-802` -/
def blockDecoderDraws (block : Block) : List (SparseDraw ctx.front.extended ctx.FrontOutput) :=
  if h : block.opcode.shape = .rem then
    [decoderDraw
      (⟨block.opcode, h, block.logCapacity, block.records, ctx.blockRecords block⟩ : DecoderBlock _)
      fun x => inputOf block x.2]
  else []

/-- **The draws of one block** of the sparse prologue, in Rust's order: the comparison draw when
the opcode's class has a comparison, the decoder draws (`blockDecoderDraws`), and the
sign-extension draw when the class sign-extends.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:738-817` -/
def blockSparseDraws (block : Block) : List (SparseDraw ctx.front.extended ctx.FrontOutput) :=
  (match h : block.opcode.integerClass.comparison with
    | some c => [comparisonDraw (⟨block.opcode, c, h, block.logCapacity, block.records,
        ctx.blockRecords block⟩ : M.ComparisonBlock _)]
    | none => []) ++
  ctx.blockDecoderDraws inputOf block ++
  (match h : block.opcode.integerClass.signExtension with
    | some s => [signExtDraw (⟨block.opcode, s, h, signBit_lt_of_signExtension _ h,
        block.logCapacity, ctx.blockRecords block⟩ : M.SignExtBlock _)]
    | none => [])

/-- **The draws of the sparse prologue of RV64IM**: those of every class block of the M layout,
one per reserved opcode in opcode order (`IntegerLayout::m_blocks`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:611-615`). The draw of the auxiliary
coefficients `γ` is not among them: it is its own stage (`auxDrawStage`), run after these. -/
def sparseSteps : List (SparseDraw ctx.front.extended ctx.FrontOutput) :=
  ctx.front.plan.layout.classBlocks.flatMap (ctx.blockSparseDraws inputOf)

/-- **The sparse prologue of RV64IM**: the verifier draws the challenges of `sparseSteps` in
order (`eval_sparsePrologue`). `crates/binary-jolt-verifier/src/bitz/sparse.rs:703-825` -/
abbrev sparsePrologue :
    Stage ctx.front.extended ctx.FrontOutput
      (WithValue ctx.FrontOutput (SparseDraws (ctx.sparseSteps inputOf))) :=
  sparsePrologueStage (ctx.sparseSteps inputOf)

/-- **The draw of `γ` of RV64IM**, after the sparse prologue: the coefficients of the front's
auxiliary claims over the committed payload, beside the claims `Carry`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:423-445` -/
abbrev auxDraw (Carry : WithValue ctx.FrontOutput (SparseDraws (ctx.sparseSteps inputOf)) →
      ctx.front.extended.Data → Prop) :
    Stage ctx.front.extended (WithValue ctx.FrontOutput (SparseDraws (ctx.sparseSteps inputOf)))
      (WithValue (WithValue ctx.FrontOutput (SparseDraws (ctx.sparseSteps inputOf)))
        (Fin ctx.front.levels.nonterminalCount → F128)) :=
  auxDrawStage ctx.front.levels (fun y => ctx.frontAuxClaims y.claims) Prod.snd Carry

variable {admitted : Admitted} (bitsOf : ctx.front.extended.Data → BitTable admitted)
  (bytecode : Memory.Bytecode.NativeConfiguration admitted) (routes : Protocol.Routes.Context)
  (Rest : ctx.FrontOutput → ctx.front.extended.Data → Prop)

/-- **The hosted `spartan.outer` of RV64IM** on the data after the front, with the steps of
`outerSteps`. Its lane witness is routed from the bit table and the configured public rows
`bytecode.pub` by the RV64IM lane route tensor at the layout context `routes`
(`rv64imRouteTensors`), as Rust routes it for the RV64IM configuration
(`crates/binary-jolt-verifier/src/preprocessing.rs::route_tensors`, lines 371-378). -/
abbrev outerStage :=
  hostedOuterStage bitsOf bytecode.pub (rv64imRouteTensors routes) (ctx.outerSteps inputOf).get
    Rest

/-- **The hosted `spartan.outer` of RV64IM is certified**, from the claims before the prologue's
draws and the vanishing lane residual to the native output claims at `(ρ₁, r₁)`, the endpoint
claims of the hosted groups and the zero claims of the sign extensions, with the carried claims
`Rest` on both sides (`hostedOuterStage_cert`). -/
theorem outerStage_cert : (ctx.outerStage inputOf bitsOf bytecode routes Rest).Cert :=
  hostedOuterStage_cert bitsOf _ _ _ Rest

end Rv64imContext

end BinaryJoltQed.Piop.Stages
