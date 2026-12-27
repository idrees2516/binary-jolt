import BinaryJoltQed.Piop.Ports.Proofs.Run.MachineStart
import BinaryJoltQed.Piop.Ports.Proofs.Run.SailReplay
import BinaryJoltQed.Piop.Ports.Proofs.Run.SelectedRows

/-!
# Sail execution through the first halt at the selected widths

The base fixes the initial Sail state, while sheet zero and the decoded live rows
determine the machine trace. Only instructions before the first halt retire in Sail.
The halt may be at entry or immediately after the last cycle.
`crates/binary-jolt-trace/src/adapt.rs::adapt`,
`crates/binary-jolt-arith/src/cycle.rs::CycleFacts::stall`
-/

namespace BinaryJoltQed.Constraints.Run.Epoch1

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Piop.Straddle
open BinaryJoltQed.Protocol (ProtectedWord laneParts)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam ofBool)
open BinaryJoltQed.Rv64i (CodeWord Halted Program Represents RunKeeps Window)
open BinaryJoltQed.Spec (BaseAdmitted SourceProgram ramImage ramWindow sailPc)
open BinaryJoltQed.Spec.Epoch1 (PlacedHeader)
open BinaryJoltQed.Verifier (LayoutFacts)
open BinaryJoltQed.Verifier.Transcript (F128)
open private baseSailInit from BinaryJoltQed.Piop.Ports.Proofs.Run.MachineStart
open private protectedExtract from BinaryJoltQed.Piop.Ports.Proofs.Run.SailReplay

variable {cfg : Configuration}

/-- **The successful Sail loop, for any rows that list the program.** This is
`sailPrefixAtSelected` with the checked base replaced by what its proof reads of it.

* Rows `P` and a window `W` at the selected widths, with `ValidInstance` and the final PC.
* An initial state `init` that the first extracted state represents, over the byte image `image`.
* Protected words `protectedWords` that cover every code word, and the halt flag `panic`.

Why no base: the replay reads the program only through these facts. A committed program can
supply them without a public table.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::protect` -/
theorem sailPrefixOfRows (f : PlacedHeader) (src : Program) (image : ℕ → Option (BitVec 8))
    (init : SailState) (W : Window (2 ^ logKRam f.widths))
    (P : PublicRows (logKRam f.widths) (Protocol.Tables.logKBytecode f.widths)) (panic : Bool)
    (protectedWords : List (ℕ × ℕ)) (flag : W.zicclsm = f.registration.configuration.zicclsm)
    (pc : P.final = f.header.finalPc.toBitVec)
    (admitted : ValidInstance f.registration.configuration f.logT f.widths P W.lowestAddress src)
    (represented : Represents src image W (Run.initialState P) init)
    (codeKept : ∀ k, CodeWord src W k → ProtectedWord protectedWords k)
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
    IntegerRecordsHold f.registration.configuration f.widths bits rows P →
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
    let σ := extract (logT := f.logT) f.registration.configuration f.widths bits rows P
    ∃ (n : ℕ) (hn : n ≤ 2 ^ f.logT) (states : Fin (n + 1) → SailState),
      states 0 = init ∧
      Machine.Run.AdmissibleSailRun src (image) W P panic
        (ProtectedWord protectedWords) n states ∧
      (∀ j : Fin (n + 1), WholeRun.sailRun j.val (init) = .ok () (states j)) ∧
      sailPc (states (Fin.last n)) = some f.header.finalPc.toBitVec ∧
      (∀ j, Represents src (image) W
        (σ (Fin.castLE (Nat.succ_le_succ hn) j)) (states j)) ∧
      Halted src (σ ⟨n, Nat.lt_succ_of_le hn⟩) ∧
      (∀ j : Fin (n + 1), j.val < n →
        ¬ Halted src (σ (Fin.castLE (Nat.succ_le_succ hn) j))) ∧
      σ ⟨n, Nat.lt_succ_of_le hn⟩ = σ (Fin.last _) := by
  intro B bits tables rows chunks entry final outputs protect laneRows integerRows
    decoded valid inside key values control coverage σ
  have ordinary : f.registration.configuration.ap = false :=
    Piop.Router.Slots.Routing.no_expansion _ scope
  have embed : ∀ j c, bits j c = ofBool (B j c) := fun _ _ => rfl
  obtain ⟨trace, last, first, firstHalted, minimal, same, _⟩ :=
    traceRuns_of_liveTables (w := W) (B := B) admitted ordinary flag bits embed chunks
      entry panic final outputs laneRows integerRows cycles decoded tables rfl
      valid inside key values selector control coverage
  have kept : RunKeeps src W (2 ^ f.logT)
      (Run.initialState P) (ProtectedWord protectedWords) := by
    intro m hm u v before hs
    let j : Fin (2 ^ f.logT) := ⟨m, hm⟩
    have reached := Run.Sail.run_prefix trace j.castSucc
    rw [trace.initial] at reached
    obtain rfl := Option.some.inj (reached.symm.trans before)
    obtain rfl := Option.some.inj ((trace.steps j).symm.trans hs)
    exact protectedExtract admitted embed chunks protect j
  have rep := represented
  rw [← trace.initial] at rep
  obtain ⟨n, hn, states, start, sail, reps, before⟩ :=
    Machine.Run.lift_trace trace (Nat.two_pow_pos _) last codeKept kept rep
  have halted : Halted src (σ ⟨n, Nat.lt_succ_of_le hn⟩) := by
    have eq := Option.some.inj ((reps (Fin.last n)).pc.symm.trans sail.halts.1)
    change (σ ⟨n, Nat.lt_succ_of_le hn⟩).pc = P.final at eq
    rw [Halted, eq]
    exact ⟨sail.halts.2.1, _, sail.halts.2.2, by cases panic <;> rfl⟩
  have index : (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (2 ^ f.logT + 1)) = first := by
    apply Fin.ext
    change n = first.val
    apply le_antisymm
    · exact le_of_not_gt fun lt => before ⟨first.val, Nat.lt_succ_of_lt lt⟩ lt firstHalted
    · exact le_of_not_gt fun lt => minimal ⟨n, Nat.lt_succ_of_le hn⟩ lt halted
  refine ⟨n, hn, states, start, sail, ?_, ?_, reps, halted, before, ?_⟩
  · intro j
    induction j using Fin.induction with
    | zero => rw [start]; rfl
    | succ j ih => exact Run.Sail.sailRun_snoc _ _ _ _ _ ih (sail.steps j).1
  · have finalPc : sailPc (states (Fin.last n)) = some P.final := sail.halts.1
    exact finalPc.trans (congrArg some pc)
  · rw [index]
    exact same

/-- **The base's start, at the selected widths.** The first state of the base's rows represents
the base's initial state. The base's protected words cover every code word. The rows and the
window are recast to the selected widths.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc` -/
theorem startAtSelected (b : BaseAdmitted cfg) (src : Program) (listed : SourceProgram cfg b src)
    (memory : Spec.checkMemoryBounds b.statement b.logKRam = .ok ())
    (w : Protocol.Layout.ChunkWidths) (layout : LayoutFacts b.logKBytecode b.logKRam w) :
    let P := cast (congrArg₂ PublicRows layout.2.2.1.symm layout.2.2.2.symm) b.pub
    let W := cast (congrArg (fun a => Window (2 ^ a)) layout.2.2.1.symm) (ramWindow cfg b)
    Represents src (ramImage b) W (Run.initialState P) (baseSailInit b) ∧
      ∀ k, CodeWord src W k → ProtectedWord b.protectedWords k :=
  (atSelectedDimensions b w layout (fun window pub =>
    Represents src (ramImage b) window (Run.initialState pub) (baseSailInit b) ∧
      ∀ k, CodeWord src window k → ProtectedWord b.protectedWords k)).mpr
        (startAndCodeOfBase b src listed memory)

/-- The successful Sail loop reaches the frame's claimed PC with the selected halt
and public outputs. Its represented endpoint is the entire padded final machine state.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::protect` -/
theorem sailPrefixAtSelected (f : PlacedHeader) (b : BaseAdmitted cfg) (src : Program)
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
    IntegerRecordsHold f.registration.configuration f.widths bits rows P →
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
    let σ := extract (logT := f.logT) f.registration.configuration f.widths bits rows P
    ∃ (n : ℕ) (hn : n ≤ 2 ^ f.logT) (states : Fin (n + 1) → SailState),
      states 0 = baseSailInit b ∧
      Machine.Run.AdmissibleSailRun src (ramImage b) W P b.statement.panic
        (ProtectedWord b.protectedWords) n states ∧
      (∀ j : Fin (n + 1), WholeRun.sailRun j.val (baseSailInit b) = .ok () (states j)) ∧
      sailPc (states (Fin.last n)) = some f.header.finalPc.toBitVec ∧
      (∀ j, Represents src (ramImage b) W
        (σ (Fin.castLE (Nat.succ_le_succ hn) j)) (states j)) ∧
      Halted src (σ ⟨n, Nat.lt_succ_of_le hn⟩) ∧
      (∀ j : Fin (n + 1), j.val < n →
        ¬ Halted src (σ (Fin.castLE (Nat.succ_le_succ hn) j))) ∧
      σ ⟨n, Nat.lt_succ_of_le hn⟩ = σ (Fin.last _) := by
  intro P W B bits tables rows
  obtain ⟨_, _, flag, pc, admitted⟩ :=
    selectedRowsOfFrame f b src listed config time layout finish
  obtain ⟨represented, codeKept⟩ := startAtSelected b src listed memory f.widths layout
  exact sailPrefixOfRows f src (ramImage b) (baseSailInit b) W P b.statement.panic b.protectedWords
    flag pc admitted represented codeKept scope sheets F cycles selector

end BinaryJoltQed.Constraints.Run.Epoch1
