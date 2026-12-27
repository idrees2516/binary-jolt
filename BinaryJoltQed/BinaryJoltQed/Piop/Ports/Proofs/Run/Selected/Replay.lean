import BinaryJoltQed.Piop.Ports.Proofs.Run.MachineInteger
import BinaryJoltQed.Piop.Ports.Proofs.Run.Selected.CrossingCensus
import BinaryJoltQed.Piop.Ports.Proofs.Run.Selected.IntegerCensus
import BinaryJoltQed.Piop.Ports.Proofs.Run.Selected.SheetSearch
import BinaryJoltQed.Piop.Ports.Proofs.Run.SelectedPrefix

/-!
# Sail replay and capacity at the selected epoch-1 widths

One reserved M table supplies both arithmetic and live-rank coverage, even when
its live prefix is empty. Without a reservation, only enabled M needs a zero
ADVICE fetch. Both censuses count the same retired prefix before the first halt.
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::with_integer_capacities`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage`
-/

namespace BinaryJoltQed.Constraints.Run.Epoch1

open Interactive
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Piop.Composition.Epoch1
open BinaryJoltQed.Piop.Integer (IntegerEquationsHold)
open BinaryJoltQed.Piop.Integer.Bridge (ArithmeticWitness BridgeView MembershipHolds ParityCoverage)
open BinaryJoltQed.Piop.Integer.Records (MOpcode PrologueInput mLayout_residualBounded)
open BinaryJoltQed.Piop.Straddle
open BinaryJoltQed.Protocol (ProtectedWord laneParts)
open BinaryJoltQed.Protocol.Layout (balancedWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam ofBool)
open BinaryJoltQed.Rv64i (Program Window)
open BinaryJoltQed.Spec (BaseAdmitted SourceProgram pointerIndicators ramImage ramWindow sailPc
  selectedPlan)
open BinaryJoltQed.Spec.Epoch1 (FitsCapacity PlacedHeader)
open BinaryJoltQed.Verifier (LayoutFacts)
open BinaryJoltQed.Verifier.Transcript (F128)
open private baseSailInit from BinaryJoltQed.Piop.Ports.Proofs.Run.MachineStart

variable {cfg : Configuration}

/-- **The replay, for any rows that list the program.** This is `replayAtSelected` with the
checked base replaced by what its proof reads of it. Those facts are the following.

* Rows `P` and a window `W` at the selected widths, with `ValidInstance` and the final PC.
  `ValidInstance` says that the valid rows are the lowered rows of `src`.
* An initial state `init` that the first extracted state represents, over the byte image `image`.
  Representation reads the code bytes, so it fixes the instruction behind each fetched row.
* Protected words `protectedWords` that cover every code word, and the halt flag `panic`.

Why no base: a checked base holds a public program. A committed program supplies these facts
from its encoding instead. `replayAtSelected` is this theorem at the base's facts.
`crates/binary-jolt-trace/src/adapt.rs::adapt`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem replayOfRows (f : PlacedHeader) (src : Program) (image : ℕ → Option (BitVec 8))
    (init : SailState) (W : Window (2 ^ logKRam f.widths))
    (P : PublicRows (logKRam f.widths) (Protocol.Tables.logKBytecode f.widths)) (panic : Bool)
    (protectedWords : List (ℕ × ℕ)) (flag : W.zicclsm = f.registration.configuration.zicclsm)
    (pc : P.final = f.header.finalPc.toBitVec)
    (admitted : ValidInstance f.registration.configuration f.logT f.widths P W.lowestAddress src)
    (represented : Rv64i.Represents src image W (Run.initialState P) init)
    (codeKept : ∀ k, Rv64i.CodeWord src W k → ProtectedWord protectedWords k)
    (scope : f.registration.configuration.InScope = true)
    (sheets : f.Sheets) (F : Type) [Field F] [CharP F 2] [DecidableEq F]
    (cycles : ℕ → LinkCycle) (selector : ℕ → Bool) :
    let B := sheets ⟨0, Nat.two_pow_pos _⟩
    let bits := fun j c => (ofBool (B j c) : F)
    let tables := f.decodeTable sheets
    let rows := (tables .load).live ++ (tables .store).live
    Protocol.ChunksOneHot f.widths bits →
    Protocol.EntryPc f.widths bits P →
    FinalRowHalts f.registration.configuration f.widths P panic →
    OutputsAgree f.widths bits rows P →
    ProtectionHolds f.widths bits rows P protectedWords →
    LaneRowsHold f.registration.configuration f.widths bits rows P W.lowestAddress →
    (∀ j : Fin (2 ^ f.logT), cycles j.val =
      linkCycleOf f.registration.configuration (laneRow f.registration.configuration B f.widths P j)
        (laneBase rows B f.widths P j) (laneParts B f.widths j)) →
    (∀ family, (tables family).Valid) →
    (∀ family, ∀ g < (tables family).census.live,
      ((tables family).row g).baseWord + 1 < 2 ^ logKRam f.widths) →
    (∀ family α x u, TableKeyLinkAt f.logT (tables family) (fun n => (cycles n).key) α x u) →
    (∀ family, ∃ view v,
      ValueReads (tables family) view cycles (scanPairs B f.widths P rows (tables family)) v ∧
      ValueHolds (tables family) view v) →
    (∀ j : Fin (2 ^ f.logT), selector j.val =
      (laneRow f.registration.configuration B f.widths P j).crossesWord
        f.registration.configuration ((laneParts B f.widths j).pos.toNat % 8)) →
    CoverageHolds F128 f.logT selector [(tables .load).records, (tables .store).records] →
    (match f.placement.integer with
    | some m =>
      ∃ (O : OracleBundle) (v : BridgeView O) (d : O.Data)
          (witness : ArithmeticWitness v) (input : PrologueInput witness.sparse),
        v.logT = f.logT ∧ v.admitted.widths = f.widths ∧
        v.bytecode.configuration = f.registration.configuration ∧ HEq v.bytecode.pub P ∧
        v.pointer.committedSheetsLog = f.placement.logSheets ∧
        (∀ j c, v.pointer.cell d j c = Original.cell f sheets j.val c.val) ∧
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
          (Piop.Memory.Bytecode.adviceRowTable native) j = 0) →
    let n := stepsOfSheets f src P sheets
    n ≤ 2 ^ f.logT ∧
      ∃ states : Fin (n + 1) → SailState,
        states 0 = init ∧
        Machine.Run.AdmissibleSailRun src (image) W P panic
          (ProtectedWord protectedWords) n states ∧
        FitsCapacity f.header (selectedPlan f.header.integerCapacity) src states ∧
        (∀ j : Fin (n + 1), WholeRun.sailRun j.val (init) = .ok () (states j)) ∧
        sailPc (states (Fin.last n)) = some f.header.finalPc.toBitVec := by
  intro B bits tables rows chunks entry final outputs protect laneRows decoded valid
    inside key values control coverage integer steps
  have checkRows := integerRowsAtSelected f sheets (pub := P) (low := W.lowestAddress)
    (prog := src) scope admitted bits cycles (fun _ _ => rfl) chunks decoded valid inside key values
  have joint : IntegerRecordsHold f.registration.configuration f.widths bits rows P ∧
    (match f.placement.integer with
    | some m =>
      ∃ (O : OracleBundle) (v : BridgeView O) (d : O.Data),
        v.logT = f.logT ∧ v.admitted.widths = f.widths ∧
        v.bytecode.configuration = f.registration.configuration ∧ HEq v.bytecode.pub P ∧
        v.pointer.committedSheetsLog = f.placement.logSheets ∧
        (∀ j c, v.pointer.cell d j c = Original.cell f sheets j.val c.val) ∧
        v.registration.placement.counts = (fun op => f.header.integerCount (MOpcode.index op)) ∧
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
          (Piop.Memory.Bytecode.adviceRowTable native) j = 0) := by
    cases placed : f.placement.integer with
    | some m =>
      rw [placed] at integer
      obtain ⟨O, v, d, witness, input, dim, widths, configEq, pub, depth, cells, counts,
        capacities, equations, sparse, ranks, digits, pointers, parity, member, spans⟩ := integer
      rw [ite_eq_left (show f.placement.integer.isSome = true by simp [placed])] at checkRows
      exact ⟨checkRows ⟨O, v, d, witness, input, dim, widths, configEq, pub, depth, cells,
        counts, capacities, equations, sparse, pointers, parity, member⟩,
        ⟨O, v, d, dim, widths, configEq, pub, depth, cells, counts, ranks, digits,
          pointers, parity, member, spans⟩⟩
    | none =>
      rw [placed] at integer
      rw [ite_eq_right (show ¬ f.placement.integer.isSome = true by simp [placed])] at checkRows
      exact ⟨checkRows integer, integer⟩
  obtain ⟨integerRows, rankCheck⟩ := joint
  obtain ⟨n, hn, states, start, run, prefixes, pc, reps, halted, before, _⟩ :=
    sailPrefixOfRows f src image init W P panic protectedWords flag pc admitted represented codeKept
      scope sheets F
      cycles selector chunks entry final outputs protect laneRows integerRows decoded valid
      inside key values control coverage
  obtain ⟨loads, stores⟩ := crossingCensusAtSelected f sheets src W P scope flag admitted F
    cycles selector hn run reps chunks entry laneRows decoded valid inside key values control coverage
  obtain ⟨_, integers, _, slots⟩ := integerCensusOfRows f src image W P admitted scope sheets F hn
    states chunks entry laneRows integerRows reps rankCheck
  have fits : FitsCapacity f.header (selectedPlan f.header.integerCapacity) src states := by
    refine ⟨?_, slots⟩
    intro ty
    cases ty with
    | m i => exact integers i
    | straddleLoad i => exact loads i
    | straddleStore i => exact stores i
    | gfMultiply _ | keccak _ | carrylessMultiply _ | bigint _ => exact Nat.zero_le _
  have count : steps = n := stepsOfSheets_eq f src P sheets F hn halted before
  subst n
  exact ⟨hn, states, start, run, fits, prefixes, pc⟩

/-- The length extracted from the selected sheets gives a successful Sail run
from the checked base to the claimed final PC. Its retired instructions fit the
header's live class counts and the slots selected from the reserved capacities.
`crates/binary-jolt-trace/src/adapt.rs::adapt`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem replayAtSelected (f : PlacedHeader) (b : BaseAdmitted cfg) (src : Program)
    (listed : SourceProgram cfg b src)
    (memory : Spec.checkMemoryBounds b.statement b.logKRam = .ok ())
    (config : f.registration.configuration = cfg)
    (time : b.traceExponent = f.logT) (layout : LayoutFacts b.logKBytecode b.logKRam f.widths)
    (finish : b.finalPc = f.header.finalPc) (scope : f.registration.configuration.InScope = true)
    (sheets : f.Sheets) (F : Type) [Field F] [CharP F 2] [DecidableEq F]
    (cycles : ℕ → LinkCycle) (selector : ℕ → Bool) :
    let P := cast (congrArg₂ PublicRows layout.2.2.1.symm layout.2.2.2.symm) b.pub
    let W := cast (congrArg (fun a => Window (2 ^ a)) layout.2.2.1.symm) (ramWindow cfg b)
    let B := sheets ⟨0, Nat.two_pow_pos _⟩
    let bits := fun j c => (ofBool (B j c) : F)
    let tables := f.decodeTable sheets
    let rows := (tables .load).live ++ (tables .store).live
    Protocol.ChunksOneHot f.widths bits →
    Protocol.EntryPc f.widths bits P →
    FinalRowHalts f.registration.configuration f.widths P b.statement.panic →
    OutputsAgree f.widths bits rows P →
    ProtectionHolds f.widths bits rows P b.protectedWords →
    LaneRowsHold f.registration.configuration f.widths bits rows P W.lowestAddress →
    (∀ j : Fin (2 ^ f.logT), cycles j.val =
      linkCycleOf f.registration.configuration (laneRow f.registration.configuration B f.widths P j)
        (laneBase rows B f.widths P j) (laneParts B f.widths j)) →
    (∀ family, (tables family).Valid) →
    (∀ family, ∀ g < (tables family).census.live,
      ((tables family).row g).baseWord + 1 < 2 ^ logKRam f.widths) →
    (∀ family α x u, TableKeyLinkAt f.logT (tables family) (fun n => (cycles n).key) α x u) →
    (∀ family, ∃ view v,
      ValueReads (tables family) view cycles (scanPairs B f.widths P rows (tables family)) v ∧
      ValueHolds (tables family) view v) →
    (∀ j : Fin (2 ^ f.logT), selector j.val =
      (laneRow f.registration.configuration B f.widths P j).crossesWord
        f.registration.configuration ((laneParts B f.widths j).pos.toNat % 8)) →
    CoverageHolds F128 f.logT selector [(tables .load).records, (tables .store).records] →
    (match f.placement.integer with
    | some m =>
      ∃ (O : OracleBundle) (v : BridgeView O) (d : O.Data)
          (witness : ArithmeticWitness v) (input : PrologueInput witness.sparse),
        v.logT = f.logT ∧ v.admitted.widths = f.widths ∧
        v.bytecode.configuration = f.registration.configuration ∧ HEq v.bytecode.pub P ∧
        v.pointer.committedSheetsLog = f.placement.logSheets ∧
        (∀ j c, v.pointer.cell d j c = Original.cell f sheets j.val c.val) ∧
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
          (Piop.Memory.Bytecode.adviceRowTable native) j = 0) →
    let n := stepsOfSheets f src P sheets
    n ≤ 2 ^ f.logT ∧
      ∃ states : Fin (n + 1) → SailState,
        states 0 = baseSailInit b ∧
        Machine.Run.AdmissibleSailRun src (ramImage b) W P b.statement.panic
          (ProtectedWord b.protectedWords) n states ∧
        FitsCapacity f.header (selectedPlan f.header.integerCapacity) src states ∧
        (∀ j : Fin (n + 1), WholeRun.sailRun j.val (baseSailInit b) = .ok () (states j)) ∧
        sailPc (states (Fin.last n)) = some f.header.finalPc.toBitVec := by
  intro P W B bits tables rows
  obtain ⟨_, _, flag, pc, admitted⟩ := selectedRowsOfFrame f b src listed config time layout finish
  obtain ⟨represented, codeKept⟩ := startAtSelected b src listed memory f.widths layout
  exact replayOfRows f src (ramImage b) (baseSailInit b) W P b.statement.panic b.protectedWords
    flag pc admitted represented codeKept scope sheets F cycles selector

end BinaryJoltQed.Constraints.Run.Epoch1
