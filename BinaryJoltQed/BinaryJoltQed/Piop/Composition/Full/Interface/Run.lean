import BinaryJoltQed.Spec.Full.Epoch1.Relation
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order

/-!
# Which add-on answers for which step

The full relation runs one program of `fullSet` and bounds its census by the header. This file
splits that work among the core and the six add-ons. The split is fixed: no add-on chooses it.

* A step of a Zbc, Xgf128, Xkeccak or Xbigint instruction belongs to that add-on.
* A step of a base instruction belongs to the add-on of its record type: M for an M record,
  Zicclsm for a crossing access. A base step without a record belongs to the core.
* A record type belongs to the add-on of its family.

An add-on's step obligation, `AddonStepValid`, covers every step and record type that it owns.
It cannot shrink them, so a run with an invalid step of the add-on breaks the obligation.

## Main definitions

* `RunView`: a program of `fullSet` and a run of it, as the committed data encodes them.
* `Member.addon?`, `RecordType.addon`: the add-on of a member set and of a record type.
* `stepOwner`: the add-on that answers for a step, or `none` for the core.
* `AddonStepValid`: every step of an add-on retires and stays in the window, and every record
  type of the add-on fits the header's usable records.

## Main results

* `stepOwner_of_member`: a step of an extension member belongs to that member's add-on.
* `AddonStepValid.retires`: an owned step retires under `fullSet`.
* `AddonStepValid.census_of_censusFits`: the relation's census bound gives every add-on's.
* `oneKeccakPerPartition_bound`: one Keccak call per partition of capacity one fits, though the
  partition declares no live count.
-/

noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape Supplement censusCount recordBound CensusFits oneKeccakPerPartition)
open BinaryJoltQed.Full (Member fullSet)
open Schedule (Addon)
open Protocol (ProtectedWord)
open Machine.Run (SailKeepsWords)

/-- The public input of a full shape under the supplement `sup`: the instance of `fullSet` with
the supplement's committed tables. -/
abbrev FullInstance (sup : Supplement) (s : Shape) : Type :=
  Spec.Full.Epoch1.Instance (fullSet s.configuration) (sup.oracle s.configuration) s

/-- **A program of `fullSet` and a run of it**, as the committed data of a shape encodes them.
The core reads it off the committed trace. Its states are Sail states, as in the full relation.
`crates/binary-jolt-trace/src/adapt.rs::Execution` -/
structure RunView (s : Shape) where
  /-- The instruction at each listed PC. -/
  code : (fullSet s.configuration).Program
  /-- The number of steps. -/
  length : ℕ
  /-- The state before each step, and the last state. -/
  states : Fin (length + 1) → SailState

/-- The instruction listed at the PC of a state, if any. -/
def stepInstr {s : Shape} (code : (fullSet s.configuration).Program) (state : SailState) :
    Option (fullSet s.configuration).Instr :=
  (Spec.sailPc state).bind code

/-- The add-on of an extension member set. The base set has none: its steps belong to M,
Zicclsm or the core by record type.
`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
def Member.addon? : Member → Option Addon
  | .base => none
  | .zbc => some .zbc
  | .gf128 => some .xgf128
  | .keccak => some .xkeccak
  | .bigint => some .xbigint

/-- The add-on of a record type: the add-on whose family holds the record.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordType` -/
def RecordType.addon : Full.Epoch1.RecordType → Addon
  | .gfMultiply _ => .xgf128
  | .keccak _ => .xkeccak
  | .carrylessMultiply _ => .zbc
  | .straddleLoad _ => .zicclsm
  | .straddleStore _ => .zicclsm
  | .m _ => .m
  | .bigint _ => .xbigint

/-- **The add-on that answers for a step**, or `none` when the core does. An extension
instruction belongs to its member's add-on. A base instruction belongs to the add-on of the
record type that `typing` gives it.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def stepOwner {s : Shape} (typing : Spec.Full.Epoch1.RecordTyping (fullSet s.configuration))
    (i : (fullSet s.configuration).Instr) (state : SailState) : Option Addon :=
  match Member.addon? i.1.1 with
  | some a => some a
  | none => (typing.recordType i state).map RecordType.addon

/-- **Every step and record type of the add-on `a` is valid on the run.**

* Each step whose listed instruction the add-on owns retires under `fullSet`. Its data accesses
  stay inside the RAM window, and it keeps every protected word.
* Each record type of the add-on has at least as many usable records as the run has steps of
  it. The usable records are those of `recordBound`, the bound of the full relation. A type with
  a count may use its live count. A Keccak partition has no count and may use its capacity.

The ownership comes from `stepOwner` and `RecordType.addon`, which the add-on does not choose.
`crates/binary-jolt-arith/src/family/dyadic_tiles.rs::DyadicTiledTable::from_counts`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::partition` -/
def AddonStepValid (sup : Supplement) (a : Addon) {s : Shape} (i : FullInstance sup s)
    (run : RunView s) : Prop :=
  (∀ (m : Fin run.length) instr, stepInstr run.code (run.states m.castSucc) = some instr →
      stepOwner (sup.typing s.configuration) instr (run.states m.castSucc) = some a →
      BinaryJoltQed.Full.InstructionSet.Retires (fullSet s.configuration) (run.states m.castSucc)
          (run.states m.succ) ∧
        (fullSet s.configuration).AccessesInWindow (i.frame.ramWindow s.configuration)
          (run.states m.castSucc) instr ∧
        SailKeepsWords (i.frame.ramWindow s.configuration)
          (ProtectedWord i.frame.protectedWords) (run.states m.castSucc) (run.states m.succ)) ∧
  ∀ type, RecordType.addon type = a →
    censusCount (sup.typing s.configuration) run.code run.states type ≤
      recordBound (s.headerAt i.frame.finalPc).records type

/-- **A step of an extension member belongs to that member's add-on**, whatever the typing. -/
theorem stepOwner_of_member {s : Shape}
    (typing : Spec.Full.Epoch1.RecordTyping (fullSet s.configuration))
    (i : (fullSet s.configuration).Instr) (state : SailState) {a : Addon}
    (h : Member.addon? i.1.1 = some a) : stepOwner typing i state = some a := by
  simp only [stepOwner, h]

/-- **An owned step retires under `fullSet`.** -/
theorem AddonStepValid.retires {sup : Supplement} {a : Addon} {s : Shape}
    {i : FullInstance sup s} {run : RunView s} (h : AddonStepValid sup a i run)
    (m : Fin run.length) {instr : (fullSet s.configuration).Instr}
    (listed : stepInstr run.code (run.states m.castSucc) = some instr)
    (owned : stepOwner (sup.typing s.configuration) instr (run.states m.castSucc) = some a) :
    BinaryJoltQed.Full.InstructionSet.Retires (fullSet s.configuration) (run.states m.castSucc)
      (run.states m.succ) :=
  (h.1 m instr listed owned).1

/-- **The relation's census bound gives the add-on's.** A run that fits the header's record
tables, as the full relation asks, meets the census clause of every add-on. The two use the same
bound, `recordBound`. -/
theorem AddonStepValid.census_of_censusFits {sup : Supplement} {s : Shape}
    {i : FullInstance sup s} {run : RunView s}
    (fits : CensusFits (s.headerAt i.frame.finalPc) (sup.typing s.configuration) run.code
      run.states) (a : Addon) (type : Full.Epoch1.RecordType) (_ : RecordType.addon type = a) :
    censusCount (sup.typing s.configuration) run.code run.states type ≤
      recordBound (s.headerAt i.frame.finalPc).records type :=
  fits.census type

/-- **One Keccak call per partition of capacity one fits.** The partition declares no live
count, so a bound by the live count would allow no call. The record bound is the capacity, one.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::partition` -/
theorem oneKeccakPerPartition_bound (sponge : Bool) :
    recordBound oneKeccakPerPartition (.keccak sponge) = 1 ∧
      oneKeccakPerPartition.liveCount (.keccak sponge) = 0 := by
  cases sponge <;> decide

end BinaryJoltQed.Piop.Composition.Full
