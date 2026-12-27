import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule

/-!
# The stage table against the full ledger

The full ledger (`Ledger.Full.FullShape.schedule`) lists every draw, check, absorb and Sum-check
window of the verifier. It does so in thirteen sections. This file names those sections and puts
each stage of the table into one of them. It then checks three things.

* The ledger schedule is its thirteen sections in order (`schedule_eq_sections`).
* Read in Rust's order, the stages meet the sections in ledger order, each section in one run
  (`stages_follow_sections`). This is a section-level result. Two stages inside one section could
  trade places and it would still hold. Comparing each running stage's events with the ledger,
  stage by stage, is still to do.
* At a plain shape, the stages of Keccak, Xbigint, the image and the advice do not run
  (`Stage.runs_of_plain`). The ledger sections of Keccak, Xbigint and the advice are empty there
  (`addonSections_of_plain`). The other sections are those of the epoch-1 ledger, by
  `FullShape.schedule_eq_of_plain`.

The ledger shape is a separate record of dimensions. No map from a shape to its ledger shape
exists yet. The two plain cases are therefore stated side by side, not through such a map.

## Main definitions

* `LedgerSection`, `LedgerSection.events`, `LedgerSection.all`: the sections of the ledger.
* `Stage.ledgerSection`: the section that holds a stage's events.
* `PlainShape`: masks 0 to 3 with a public program and no advice.

## Main results

* `schedule_eq_sections`, `stages_follow_sections`: the table and the ledger agree on the order
  of the sections.
* `Stage.runs_of_plain`, `addonSections_of_plain`: the plain case.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Spec.Full.Epoch1 (Shape)
open Ledger.Full (FullShape Event lift)

/-- **A section of the full ledger**, in ledger order.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
inductive LedgerSection
  /-- The integer front, of M or of Xbigint. -/
  | front
  /-- Xbigint's registration. -/
  | registration
  /-- The Keccak GKR chain and its RAM gathers. -/
  | keccak
  /-- Spartan's outer Sum-check. -/
  | outer
  /-- The gather registrations and `router.slots`. -/
  | slots
  /-- `router.cycles` and the cycle stage after it. -/
  | cycles
  /-- `memory.read`. -/
  | read
  /-- The image of a committed program. -/
  | image
  /-- The advice reduction. -/
  | advice
  /-- `memory.value`. -/
  | value
  /-- The record phases and `memory.bytecode`. -/
  | bytecode
  /-- `reduce.cycles`. -/
  | reduction
  /-- The openings. -/
  | opening
  deriving DecidableEq, Repr

namespace LedgerSection

/-- **The ledger events of a section** at the ledger shape `full`. -/
def events (full : FullShape) : LedgerSection → List Event
  | front => full.frontEvents
  | registration => full.registrationEvents
  | keccak => full.keccakEvents
  | outer => full.outerEvents
  | slots => full.slotEvents
  | cycles => full.cycleEvents
  | read => full.readEvents
  | image => lift full.base.imageEvents
  | advice => full.adviceEvents
  | value => lift full.base.valueEvents
  | bytecode => full.bytecodeEvents
  | reduction => full.reductionEvents
  | opening => full.openingEvents

/-- **Every section, in ledger order.** -/
def all : List LedgerSection :=
  [front, registration, keccak, outer, slots, cycles, read, image, advice, value, bytecode,
    reduction, opening]

end LedgerSection

/-- **The ledger is its sections in order.** The full schedule lists the events of the thirteen
sections one after the other. -/
theorem schedule_eq_sections (full : FullShape) :
    full.schedule = LedgerSection.all.flatMap (LedgerSection.events full) := by
  simp [FullShape.schedule, LedgerSection.all, LedgerSection.events, List.append_assoc]

/-- **The ledger section that holds the stage's events.** The commitments and the final checks
draw nothing after the sheet message, so they have no section. -/
def Stage.ledgerSection : Stage → Option LedgerSection
  | .commit | .finish => none
  | .mFront | .bigintFront => some .front
  | .bigintRegistration => some .registration
  | .keccakNative | .keccakRam => some .keccak
  | .spartanOuter => some .outer
  | .mRegistration | .productRegistration | .crossingValues | .routerSlots => some .slots
  | .routerCycles | .crossingWeights | .bigintRecords | .productReads | .coverage
  | .pointerCertificate => some .cycles
  | .memoryRead => some .read
  | .memoryImage => some .image
  | .adviceReduction => some .advice
  | .memoryValue => some .value
  | .bytecodeChallenges | .keccakRecords | .productPreparation | .portParameters
  | .memoryBytecode | .keccakFinish => some .bytecode
  | .reduceCycles => some .reduction
  | .columnOpening | .sheetFold | .traceOpening | .auxiliaryOpening | .adviceOpening =>
    some .opening

/-- The stages of the table in one ledger section, in Rust's order. -/
def LedgerSection.stages (sec : LedgerSection) : List Stage :=
  Stage.all.filter fun st => st.ledgerSection = some sec

/-- **The table meets the ledger sections in ledger order.** Walk the stages in Rust's order and
skip the two without a section. The stages of the first section come first, then those of the
second, and so on. So every section is one run of consecutive stages, and the runs follow the
ledger. The order of the stages inside one section is not compared. -/
theorem stages_follow_sections :
    LedgerSection.all.flatMap LedgerSection.stages =
      Stage.all.filter fun st => st.ledgerSection.isSome := by
  decide

/-! ### The plain case -/

/-- **A plain shape: masks 0 to 3, a public program and no advice.** Today's epoch-1 verifier
covers these shapes. The header's records must belong to enabled families, as the header reader
requires.
`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::read_header` -/
structure PlainShape (s : Shape) : Prop where
  /-- Zbc is off. -/
  zbc : s.configuration.zbc = false
  /-- Xgf128 is off. -/
  xgf128 : s.configuration.xgf128 = false
  /-- Xkeccak is off. -/
  xkeccak : s.configuration.xkeccak = false
  /-- Xbigint is off. -/
  xbigint : s.configuration.xbigint = false
  /-- Every record entry belongs to an enabled family. -/
  enabled : s.core.records.enabled s.configuration = true
  /-- The program is public. -/
  publicProgram : s.program.mode = .publicProgram
  /-- No advice is bound. -/
  noAdvice : s.advice = none

/-- **A disabled family is not occupied**, when every entry belongs to an enabled family. -/
theorem occupied_eq_false {s : Shape} {k : Full.FamilyKind}
    (enabled : s.core.records.enabled s.configuration = true)
    (off : k.enabled s.configuration = false) : familyOccupied s k = false := by
  simp only [Full.Epoch1.RecordEntries.enabled, List.all_eq_true] at enabled
  rw [familyOccupied, List.any_eq_false]
  intro entry mem same
  have h := enabled entry mem
  simp only [decide_eq_true_eq] at same
  rw [same, off] at h
  exact Bool.false_ne_true h

/-- **At a plain shape the add-on stages do not run.** The stages of Keccak, Xbigint, the
binary products, the image and the advice are skipped, whatever the derived facts. -/
theorem Stage.runs_of_plain {s : Shape} (plain : PlainShape s) (facts : DerivedFacts) :
    ∀ st ∈ [Stage.bigintFront, .bigintRegistration, .keccakNative, .keccakRam,
      .productRegistration, .bigintRecords, .productReads, .memoryImage, .adviceReduction,
      .keccakRecords, .productPreparation, .keccakFinish, .adviceOpening],
      st.runs facts s = false := by
  have keccak := occupied_eq_false (k := .keccak) plain.enabled plain.xkeccak
  have bigint := occupied_eq_false (k := .bigint) plain.enabled plain.xbigint
  have gf := occupied_eq_false (k := .gfMultiply) plain.enabled plain.xgf128
  have cl := occupied_eq_false (k := .carrylessMultiply) plain.enabled plain.zbc
  simp [Stage.runs, Stage.condition, Condition.holds, anyProduct, Addon.enabled, keccak, bigint,
    gf, cl, plain.xbigint, plain.publicProgram, plain.noAdvice]

/-- **At a plain ledger shape the add-on sections are empty.** Xbigint's registration, the Keccak
section and the advice reduction list no event. -/
theorem addonSections_of_plain {full : FullShape} (plain : full.Plain) :
    LedgerSection.registration.events full = [] ∧ LedgerSection.keccak.events full = [] ∧
      LedgerSection.advice.events full = [] := by
  simp [LedgerSection.events, FullShape.registrationEvents, FullShape.keccakEvents,
    FullShape.adviceEvents, plain.bigint, plain.keccak, plain.advice]

end BinaryJoltQed.Piop.Composition.Full.Schedule
