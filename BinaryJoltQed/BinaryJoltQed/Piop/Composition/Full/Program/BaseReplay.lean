import BinaryJoltQed.Piop.Composition.Full.Program.SelectedRows
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.SheetExtraction
import BinaryJoltQed.Spec.Proofs.Straddle.Epoch1

/-!
# The base replay of a committed program from the sheet identities

The epoch-1 replay `Constraints.Run.Epoch1.replayOfRows` takes rows, a RAM window, a start state
and the identities that the verifier checks on the sheets. For a public program the identities
are `SheetExtraction.identitiesRelation`, at the rows of the checked base. A committed key has
no checked base. This module states the same identities at any rows and window
(`CommittedIdentities`), and replays a committed program from them.

The committed replay applies to a source whose every instruction is a base instruction
(`BaseInstructionsOnly`). The rows are the committed rows with the frame's RAM columns
(`selectedFrameRows`), and the start state is the frame's. The premise restricts only this
lemma. It restricts no top-level definition: the extension rows belong to the add-on families.

## Main definitions

* `committedRowAt`: the link cycle and crossing bit of one trace row.
* `CommittedIdentities`: the identities the verifier checks on the sheets, at given rows.
* `ReplayedRun`: the conclusion of the replay, a halting Sail run within the capacities.

## Main statements

* `identitiesRelation_eq_committedIdentities`: at a public instance's rows and window, the
  public identities are these identities, by definition.
* `replayOfCommittedIdentities`: the identities and the program premises give the replay.
* `replayOfBaseSource`: the replay for a base-only committed source, at the frame's rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open Interactive
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (fullSet baseProgram)
open BinaryJoltQed.Constraints.Run (laneRow FinalRowHalts)
open BinaryJoltQed.Constraints.Run.Epoch1 (stepsOfSheets laneBase scanPairs OutputsAgree
  ProtectionHolds LaneRowsHold)
open BinaryJoltQed.Piop.Integer (IntegerEquationsHold)
open BinaryJoltQed.Piop.Integer.Bridge (ArithmeticWitness BridgeView MembershipHolds
  ParityCoverage)
open BinaryJoltQed.Piop.Integer.Records (MOpcode PrologueInput mLayout_residualBounded)
open BinaryJoltQed.Piop.Straddle (LinkCycle linkCycleOf TableKeyLinkAt ValueReads ValueHolds
  CoverageHolds)
open BinaryJoltQed.Protocol (ProtectedWord laneParts)
open BinaryJoltQed.Protocol.Layout (ChunkWidths balancedWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKBytecode logKRam ofBool)
open BinaryJoltQed.Rv64i (CodeWord Program Represents Window)
open BinaryJoltQed.Spec (pointerIndicators sailPc selectedPlan)
open BinaryJoltQed.Spec.Epoch1 (FitsCapacity PlacedHeader)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame ValidMetadata)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ### The sheet identities at given rows -/

/-- **The link cycle and crossing bit of trace row `j`.** Both read the native row at `j` and
the live load and store records, the same ones the replay reads.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage` -/
def committedRowAt (f : PlacedHeader)
    (P : PublicRows (logKRam f.widths) (logKBytecode f.widths)) (sheets : f.Sheets)
    (j : Fin (2 ^ f.logT)) : LinkCycle × Bool :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  let tables := f.decodeTable sheets
  let rows := (tables .load).live ++ (tables .store).live
  let row := laneRow f.registration.configuration B f.widths P j
  let parts := laneParts B f.widths j
  (linkCycleOf f.registration.configuration row (laneBase rows B f.widths P j) parts,
    row.crossesWord f.registration.configuration (parts.pos.toNat % 8))

/-- **The identities the verifier checks on the sheets, at rows `P` and window `W`.** These are
the identities of `SheetExtraction.identitiesRelation`, with the public base's rows, window,
halt flag and protected words replaced by `P`, `W`, `panic` and `protectedWords`.

Read the conjuncts in order: one-hot chunks, the entry PC, the halting final row, the outputs,
code protection, the lane rows, the record bounds, the key links, the value reads, the crossing
coverage, and the integer bridge (or a zero advice fetch without an M reservation).

Why parameters: a committed key supplies the rows and window from its encoding and the frame,
not from a checked base. The identities do not depend on where the rows come from.
`identitiesRelation_eq_committedIdentities` checks by `rfl` that the public route states the
same identities, so the two routes cannot drift apart.

Where Rust checks the halt row of a committed program: the address sumcheck of the bytecode read
authenticates the halt at the final PC (`with_halt_check`). The public route compares the opened
row instead (`check_public_halt`). That function returns at once when there are no public rows,
so it checks nothing for a committed key.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`,
`stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::with_halt_check`,
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::prepare` -/
def CommittedIdentities (f : PlacedHeader)
    (P : PublicRows (logKRam f.widths) (logKBytecode f.widths)) (W : Window (2 ^ logKRam f.widths))
    (panic : Bool) (protectedWords : List (ℕ × ℕ)) (sheets : f.Sheets) : Prop :=
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  let bits := fun j c => (ofBool (B j c) : F128)
  let tables := f.decodeTable sheets
  let rows := (tables .load).live ++ (tables .store).live
  let cycles := fun n => (committedRowAt f P sheets (Fin.ofNat _ n)).1
  let selector := fun n => (committedRowAt f P sheets (Fin.ofNat _ n)).2
  Protocol.ChunksOneHot f.widths bits ∧
  Protocol.EntryPc f.widths bits P ∧
  (∀ k, P.finalRow = some k → P.valid k = true ∧
    Protocol.Configured.SelectsVariant f.registration.configuration f.widths P k
      (Protocol.haltVariant panic) ∧
    (P.imm k).setWidth 32 = 0#32 ∧
    Protocol.registerXor (P.rs1Ra k) = Protocol.registerXor (P.rs2Ra k)) ∧
  OutputsAgree f.widths bits rows P ∧
  ProtectionHolds f.widths bits rows P protectedWords ∧
  LaneRowsHold f.registration.configuration f.widths bits rows P W.lowestAddress ∧
  (∀ family, ∀ g < (tables family).census.live,
    ((tables family).row g).baseWord + 1 < 2 ^ logKRam f.widths) ∧
  (∀ family α x u, TableKeyLinkAt f.logT (tables family) (fun n => (cycles n).key) α x u) ∧
  (∀ family, ∃ view v,
    ValueReads (tables family) view cycles (scanPairs B f.widths P rows (tables family)) v ∧
    ValueHolds (tables family) view v) ∧
  CoverageHolds F128 f.logT selector [(tables .load).records, (tables .store).records] ∧
  (match f.placement.integer with
  | some m =>
    ∃ (O : OracleBundle) (v : BridgeView O) (d : O.Data)
        (witness : ArithmeticWitness v) (input : PrologueInput witness.sparse),
      v.logT = f.logT ∧ v.admitted.widths = f.widths ∧
      v.bytecode.configuration = f.registration.configuration ∧ HEq v.bytecode.pub P ∧
      v.pointer.committedSheetsLog = f.placement.logSheets ∧
      (∀ j c, v.pointer.cell d j c =
        BinaryJoltQed.Piop.Composition.Epoch1.Original.cell f sheets j.val c.val) ∧
      v.registration.placement.counts = (fun op => f.header.integerCount (MOpcode.index op)) ∧
      (∀ op, witness.layout.capacities op = f.placement.integerCapacity (MOpcode.index op)) ∧
      IntegerEquationsHold (witness.layout.toIntegerSystem
        (mLayout_residualBounded _ witness.admitted))
        (witness.layout.logicalVector (witness.live d)) ∧
      witness.sparse.SparseRelationsHold input (witness.sources d) ∧
      v.registration.placement.ranks = m.ranks ∧
      List.ofFn v.pointer.width = balancedWidths f.logT m.pointerChunks ∧
      v.pointer.OneHot v.live d ∧ ParityCoverage v d ∧ MembershipHolds v d ∧
      let ws := balancedWidths f.logT m.pointerChunks
      let spans := Piop.Integer.Records.recordSpans m.ranks (pointerIndicators ws).flatten.length
      let rects := f.placement.rects.drop (f.placement.rects.length - spans.length)
      v.pointer.spans = (spans.zip rects).map (fun (s, r) =>
        ⟨s.first, s.logRecords, s.offset, s.logWidth, r.row, r.column, r.logColumns⟩)
  | none =>
    f.registration.configuration.m = true →
    ∃ (a : Verifier.Admitted) (native : Piop.Memory.Bytecode.NativeConfiguration a)
        (dim : a.logT = f.logT),
      a.widths = f.widths ∧ native.configuration = f.registration.configuration ∧
      HEq native.pub P ∧
      let trace : Piop.BitTable a := fun j => B (Fin.cast (congrArg (2 ^ ·) dim) j)
      ∀ j, Protocol.Tables.fetch a.widths (Piop.fieldTable trace)
        (Piop.Memory.Bytecode.adviceRowTable native) j = 0)

/-- **The public identities are the committed identities at the public rows.** For an epoch-1
public instance `i`, `SheetExtraction.identitiesRelation i` is `CommittedIdentities` at the
instance's header, its selected rows, its RAM window, its panic flag and its protected words.

Why it matters: the two replay routes state one relation. A change to either definition breaks
this `rfl`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem identitiesRelation_eq_committedIdentities {s : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance s) (sheets : s.Sheets) :
    Composition.Epoch1.SheetExtraction.identitiesRelation i sheets =
      CommittedIdentities i.frame (Composition.Epoch1.SheetExtraction.selectedRows i)
        (cast (congrArg (fun a => Window (2 ^ a)) i.selectedLayout.2.2.1.symm)
          (Spec.ramWindow s.configuration i.base))
        i.statement.panic i.base.protectedWords sheets :=
  rfl

/-- **The replay's conclusion.** The step count that the sheets give is at most `2^logT`. Some
Sail states start at `init`, form an admissible run of `src` of that length, fit the header's
capacities, are reached by the Sail run, and end at the header's final PC.
`crates/binary-jolt-trace/src/adapt.rs::adapt` -/
def ReplayedRun (f : PlacedHeader) (src : Program) (image : ℕ → Option (BitVec 8))
    (init : SailState) (W : Window (2 ^ logKRam f.widths))
    (P : PublicRows (logKRam f.widths) (logKBytecode f.widths)) (panic : Bool)
    (protectedWords : List (ℕ × ℕ)) (sheets : f.Sheets) : Prop :=
  let n := stepsOfSheets f src P sheets
  n ≤ 2 ^ f.logT ∧
    ∃ states : Fin (n + 1) → SailState,
      states 0 = init ∧
      Machine.Run.AdmissibleSailRun src image W P panic (ProtectedWord protectedWords) n states ∧
      FitsCapacity f.header (selectedPlan f.header.integerCapacity) src states ∧
      (∀ j : Fin (n + 1), WholeRun.sailRun j.val init = .ok () (states j)) ∧
      sailPc (states (Fin.last n)) = some f.header.finalPc.toBitVec

/-! ### The replay from the identities -/

/-- **The frame's rows have a final row.** The admitted final PC is aligned, at or above the PC
base, and inside the program table (`FinalPcChecked`). The selected rows have the frame's final
PC and the key's PC base, which is the frame's.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem selectedFrameRows_finalRow {cfg : Configuration} {frame : Frame} {w : ChunkWidths}
    {key : ValidMetadata cfg} (names : key.toProgramMetadata = frame.metadata)
    (ram : frame.logKRam = logKRam w) (bytecode : frame.logKBytecode = logKBytecode w)
    {pub : PublicRows 0 key.logKBytecode} (memory : ℕ → BitVec 64)
    (base : pub.pcBase = key.pcBase.toBitVec) :
    ((selectedFrameRows frame names ram bytecode pub memory).finalRow).isSome = true := by
  have hp : key.pcBase = frame.metadata.pcBase := congrArg Spec.ProgramMetadata.pcBase names
  have h : (selectedFrameRows frame names ram bytecode pub memory).final.toNat % 4 = 0 ∧
      (selectedFrameRows frame names ram bytecode pub memory).pcBase.toNat ≤
        (selectedFrameRows frame names ram bytecode pub memory).final.toNat ∧
      ((selectedFrameRows frame names ram bytecode pub memory).final.toNat -
        (selectedFrameRows frame names ram bytecode pub memory).pcBase.toNat) / 4 <
        2 ^ logKBytecode w := by
    rw [selectedFrameRows_final, selectedFrameRows_pcBase, base, hp, ← bytecode]
    exact frame.finalChecked
  unfold PublicRows.finalRow
  split
  · rfl
  · contradiction

/-- **The identities and the program premises give the replay.** This is `replayOfRows` with
its sheet premises bundled as `CommittedIdentities`. The link cycles and crossing bits are the
ones `committedRowAt` reads, and the record tables are valid by the header's admission.

Why `finalRow`: the halt identity is stated at the final row. The rows must have one, which the
admitted final PC gives (`FinalPcChecked`).
`stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::with_halt_check` -/
theorem replayOfCommittedIdentities (f : PlacedHeader) (src : Program)
    (image : ℕ → Option (BitVec 8)) (init : SailState) (W : Window (2 ^ logKRam f.widths))
    (P : PublicRows (logKRam f.widths) (logKBytecode f.widths)) (panic : Bool)
    (protectedWords : List (ℕ × ℕ)) (flag : W.zicclsm = f.registration.configuration.zicclsm)
    (pc : P.final = f.header.finalPc.toBitVec)
    (admitted : Constraints.Run.ValidInstance f.registration.configuration f.logT f.widths P
      W.lowestAddress src)
    (represented : Represents src image W (Run.initialState P) init)
    (codeKept : ∀ k, CodeWord src W k → ProtectedWord protectedWords k)
    (scope : f.registration.configuration.InScope = true)
    (finalRow : (P.finalRow).isSome = true) (sheets : f.Sheets)
    (holds : CommittedIdentities f P W panic protectedWords sheets) :
    ReplayedRun f src image init W P panic protectedWords sheets := by
  obtain ⟨chunks, entry, halt, outputs, protect, laneRows, inside, key, values, coverage,
    integer⟩ := holds
  obtain ⟨k, row⟩ := Option.isSome_iff_exists.mp finalRow
  have final : FinalRowHalts f.registration.configuration f.widths P panic :=
    ⟨admitted.pcRange, k, row, halt k row⟩
  have index (j : Fin (2 ^ f.logT)) : Fin.ofNat (2 ^ f.logT) j.val = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact Constraints.Run.Epoch1.replayOfRows f src image init W P panic protectedWords flag pc
    admitted represented codeKept scope sheets F128
    (fun n => (committedRowAt f P sheets (Fin.ofNat _ n)).1)
    (fun n => (committedRowAt f P sheets (Fin.ofNat _ n)).2) chunks entry final outputs protect
    laneRows (fun j => congrArg Prod.fst (congrArg (committedRowAt f P sheets) (index j)))
    (fun family => ⟨f.census_live_le_ranks family, f.ranks_le_pow family⟩) inside key values
    (fun j => congrArg Prod.snd (congrArg (committedRowAt f P sheets) (index j))) coverage
    integer

/-- **The committed replay for a source with only base instructions.** Take a committed source
whose every instruction is a base instruction. Let `pub` be rows the bytecode batch reads for
it, and the lowered rows of its code with the bytes of the frame's RAM image at `memory`. Let
the frame name the key. If the sheet identities hold at the frame's rows and window, the sheets
replay the base part of the source from the frame's initial state.

Why each premise is there:
* `names`, `extent`: the frame's metadata and extent are the key's (`Instance.keyMatches`).
* `ram`, `bytecode`: the frame's exponents are the sums of the selected widths.
* `finalPc`: the frame's final PC is the header's.
* `reads`, `rows`, `only`: the rows list the base part of the source, at the key's PC base.
* `dims`, `checked`, `admissible`: the selected widths are admitted.
* `scope`: the configuration is one the epoch-1 replay covers.

`BaseInstructionsOnly` restricts this lemma only. `FullRelation` and `Instance` do not carry it.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`,
`crates/binary-jolt-trace/src/adapt.rs::adapt` -/
theorem replayOfBaseSource (f : PlacedHeader) (frame : Frame)
    {key : ValidMetadata f.registration.configuration}
    {table : CommittedTable (StaticShape.ofKey key)}
    {code : (fullSet f.registration.configuration).Program}
    {pub : PublicRows 0 key.logKBytecode} (memory : ℕ → BitVec 64)
    (names : key.toProgramMetadata = frame.metadata) (extent : key.extent.toNat = frame.extent)
    (ram : frame.logKRam = logKRam f.widths)
    (bytecode : frame.logKBytecode = logKBytecode f.widths)
    (finalPc : frame.finalPc = f.header.finalPc)
    (reads : ReadsCommittedRows key table code pub)
    (rows : ReadRowsLower (fullSet f.registration.configuration) f.registration.configuration
      key.lowestAddress pub (frame.ramImage memory) code)
    (only : BaseInstructionsOnly code) (dims : Protocol.ExponentRange f.logT f.widths)
    (checked : Exec.WidthsChecked f.widths) (admissible : Protocol.Layout.Admissible f.widths)
    (scope : f.registration.configuration.InScope = true) (sheets : f.Sheets)
    (holds : CommittedIdentities f (selectedFrameRows frame names ram bytecode pub memory)
      (selectedFrameWindow frame f.registration.configuration ram) frame.panic
      frame.protectedWords sheets) :
    ReplayedRun f (baseProgram code) (frame.ramImage memory) (frame.initial memory)
      (selectedFrameWindow frame f.registration.configuration ram)
      (selectedFrameRows frame names ram bytecode pub memory) frame.panic frame.protectedWords
      sheets := by
  obtain ⟨represented, kept⟩ := selectedFrameRows_start (names := names) (ram := ram)
    (bytecode := bytecode) (memory := memory) extent reads rows only
  have valid := selectedFrameRows_validInstance (names := names) (ram := ram)
    (bytecode := bytecode) (memory := memory) rows only dims checked admissible
  rw [← selectedFrameWindow_lowestAddress (cfg := f.registration.configuration) ram] at valid
  refine replayOfCommittedIdentities f _ _ _ _ _ _ _ (selectedFrameWindow_zicclsm ram)
    (by rw [selectedFrameRows_final, finalPc]) valid represented kept scope ?_ sheets holds
  exact selectedFrameRows_finalRow names ram bytecode memory reads.base

end BinaryJoltQed.Piop.Composition.Full.Program
