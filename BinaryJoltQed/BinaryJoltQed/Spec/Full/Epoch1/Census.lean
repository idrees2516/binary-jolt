import BinaryJoltQed.InstructionSet.Sets.Rv64im
import BinaryJoltQed.Spec.Proofs.Counts.Epoch1
import BinaryJoltQed.Spec.Proofs.SlotBound
import BinaryJoltQed.Spec.Full.Defs.Placement.Epoch1

/-!
# The record census of a run over any instruction set

A run of the full machine may retire add-on instructions: carryless and `GF(2^128)` multiplies,
Keccak permutations, M instructions and big-integer steps. Each such step needs one record of
its record type, one of the 68 types of `Full.Epoch1.RecordType`. The census counts the steps of
each type. The run fits when every count is at most the records the header lets it use: the
live count, or the capacity of a Keccak partition, which carries no count.

The instruction set says which record type a step needs. `InstructionSet` has no such field, and
this package may not edit it, so the map is the separate structure `RecordTyping`. An
instruction set used by the full relation must supply one. The type can depend on the state
before the step: a crossing load or store has a class given by its address.

## Main definitions

* `RecordTyping`: the record type, if any, of each instruction in each state.
* `stepType`, `censusCount`: the record type of a step and the steps of each type in a run.
* `recordBound`: the usable records of a type: its live count, or a Keccak capacity.
* `CensusFits`: each type fits its usable records.
* `rv64imTyping`: the typing of the base set: M classes and crossing accesses.

## Main results

* `censusFits_congr`: programs with the same step types have the same census.
* `CensusFits.mSlots`, `CensusFits.jointSteps_le`: the M-only and the joint BitZ slot bounds.
* `censusCount_rv64im`: at the base set the census is today's `Spec.Epoch1.classCount`.
* `censusFits_rv64im_iff`: at the base set the fit is today's `Spec.Epoch1.FitsCapacity`.
* `oneKeccakPerPartition_fits`: one Keccak call in each partition fits a capacity-one header.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier
open Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Full (InstructionSet)

/-- The record type that each retired instruction needs, as an instruction set supplies it.
`recordType i state` is the type of the record for instruction `i` retired from `state`, and
`none` when the step needs no record. One step needs at most one record.

`InstructionSet` has no field for this map, so the full relation takes it beside the set.
The state is an argument because a crossing access has the class of its address.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
structure RecordTyping (I : InstructionSet) where
  /-- The record type of instruction `i` retired from `state`, or `none`. -/
  recordType : I.Instr → SailState → Option Full.Epoch1.RecordType

variable {I : InstructionSet}

/-- The record type of the step from `state`: the type of the instruction listed at its PC.
A state with no PC or no listed instruction has no type.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def stepType (typing : RecordTyping I) (prog : I.Program) (state : SailState) :
    Option Full.Epoch1.RecordType :=
  ((sailPc state).bind prog).bind fun instruction => typing.recordType instruction state

/-- The number of steps of a run whose record type is `type`. Step `m` is read from the state
before it, `states m.castSucc`.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def censusCount {n : ℕ} (typing : RecordTyping I) (prog : I.Program)
    (states : Fin (n + 1) → SailState) (type : Full.Epoch1.RecordType) : ℕ :=
  (Finset.univ.filter fun step : Fin n =>
    stepType typing prog (states step.castSucc) = some type).card

/-- The most records of `type` that a run may use under the header's entries.

A type with a count may use its declared live count. A Keccak partition has no count. Each of
its records carries a committed operation bit, so a run may use every reserved record. An
absent type allows no record.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordType::has_count`,
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntry::new` -/
def recordBound (entries : Full.Epoch1.RecordEntries) (type : Full.Epoch1.RecordType) : ℕ :=
  if type.hasCount then entries.liveCount type else entries.capacityOf type

/-- A Keccak partition may use its whole capacity. -/
theorem recordBound_keccak (entries : Full.Epoch1.RecordEntries) (sponge : Bool) :
    recordBound entries (.keccak sponge) = entries.capacityOf (.keccak sponge) :=
  rfl

/-- A type with a count may use its live count. -/
theorem recordBound_of_hasCount (entries : Full.Epoch1.RecordEntries)
    {type : Full.Epoch1.RecordType} (counted : type.hasCount = true) :
    recordBound entries type = entries.liveCount type := by
  simp [recordBound, counted]

/-- The run fits the record tables that the verifier accepts for this header.
Each record type has at least as many usable records as the run has steps of that type.

Read `CensusFits header typing prog states` as the full form of `FitsCapacity`. The verifier
checks coverage by parity, so a run may use fewer records than declared, never more. The usable
records are those of `recordBound`: the live count, or the capacity of a Keccak partition.

There is no separate slot clause. Over valid entries the per-type bounds give the slot bounds.
`CensusFits.mSlots` gives them for the M-only plan. `CensusFits.jointSteps_le` gives them for the
joint plan of M and Xbigint.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage` -/
structure CensusFits {n : ℕ} {configuration : Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header configuration logT)
    (typing : RecordTyping I) (prog : I.Program) (states : Fin (n + 1) → SailState) : Prop where
  /-- Each record type has at least one usable record per step of that type.
  `crates/binary-jolt-arith/src/family/dyadic_tiles.rs::DyadicTiledTable::from_counts` -/
  census : ∀ type, censusCount typing prog states type ≤ recordBound header.records type

/-- Two programs whose steps have the same record type at every state have the same census, so
one fits the header exactly when the other does. -/
theorem censusFits_congr {J : InstructionSet} {n : ℕ} {configuration : Configuration}
    {logT : ℕ} {header : Spec.Epoch1.Header configuration logT}
    {typing : RecordTyping I} {prog : I.Program} {typing' : RecordTyping J} {prog' : J.Program}
    {states : Fin (n + 1) → SailState}
    (same : ∀ state, stepType typing prog state = stepType typing' prog' state) :
    CensusFits header typing prog states ↔ CensusFits header typing' prog' states := by
  have e : censusCount typing prog states = censusCount typing' prog' states :=
    funext fun _ => congrArg Finset.card (Finset.filter_congr fun step _ => by rw [same])
  exact ⟨fun h => ⟨fun type => e ▸ h.census type⟩, fun h => ⟨fun type => e ▸ h.census type⟩⟩

/-! ### The slot bounds -/

section Slots

variable {n : ℕ} {configuration : Configuration} {logT : ℕ}
  {header : Spec.Epoch1.Header configuration logT} {typing : RecordTyping I} {prog : I.Program}
  {states : Fin (n + 1) → SailState}

/-- Over valid entries, a fitting run has at most as many steps of each type as its capacity.

`valid` is the entry check of the header. It bounds each live count by its capacity.
`crates/binary-jolt-arith/src/family/capacity.rs::check_capacity` -/
theorem CensusFits.le_capacityOf (fits : CensusFits header typing prog states)
    (valid : header.records.valid = true) (type : Full.Epoch1.RecordType) :
    censusCount typing prog states type ≤ header.records.capacityOf type := by
  refine (fits.census type).trans ?_
  unfold recordBound
  split
  · exact Full.Epoch1.RecordEntries.liveCount_le_capacityOf valid type
  · exact le_rfl

/-- The M steps of a fitting run fit the slots of the M-only BitZ plan. This is the slot clause
of today's `FitsCapacity`.

`valid` bounds each live count by its capacity. `selected` says the plan is the one selected
for the M capacities. That plan covers the summed capacities (`selectedSlots`).
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_shared` -/
theorem CensusFits.mSlots (fits : CensusFits header typing prog states)
    (valid : header.records.valid = true) {plan : BitzPlan}
    (selected : selectedPlan header.integerCapacity = some plan) :
    ∑ mClass, censusCount typing prog states (.m mClass) ≤ 2 ^ plan.logSlots :=
  (Finset.sum_le_sum fun mClass _ => fits.le_capacityOf valid (.m mClass)).trans
    (selectedSlots selected)

/-- The M and Xbigint steps of a fitting run together fit the records of the joint BitZ plan.

Rust's joint planner sums the M and Xbigint capacities and rounds the sum up to a power of
two. That power is the number of records of the plan, `2^log_records`. Read the bound as: the
run's M and Xbigint steps are at most `2^⌈log₂ R⌉`, where `R` is the summed capacities.
`valid` bounds each live count by its capacity.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_bigint_with_frontier` -/
theorem CensusFits.jointSteps_le (fits : CensusFits header typing prog states)
    (valid : header.records.valid = true) :
    ∑ mClass, censusCount typing prog states (.m mClass) +
        ∑ flavour, censusCount typing prog states (.bigint flavour) ≤
      2 ^ Full.clog2 (Full.Epoch1.integerReserved header.records +
        Full.Epoch1.bigintReserved header.records) := by
  refine le_trans ?_ (Full.le_two_pow_clog2 _)
  unfold Full.Epoch1.integerReserved Full.Epoch1.bigintReserved
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
  exact add_le_add (Finset.sum_le_sum fun _ _ => fits.le_capacityOf valid _)
    (Finset.sum_le_sum fun _ _ => fits.le_capacityOf valid _)

end Slots

/-! ### The base set -/

open Rv64i (Instr)

/-- The crossing pair of a load or store retired from `state`: its access kind and the byte
offset of its address, when the access crosses a word. It is the part of `straddlePairOf`
after the fetch.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::straddle_class` -/
def crossingPair (state : SailState) (instruction : Instr) : Option StraddlePair := do
  let access ← accessOf state instruction
  let kind ← instruction.accessKind
  if 8 < access.address.toNat % 8 + access.width then
    some ⟨kind, access.address.toNat % 8⟩
  else none

/-- The record typing of the base set. An M instruction with a nonzero destination needs a
record of its M class. A crossing load or store needs a record of its crossing class. Every
other instruction needs none.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations`,
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::straddle_class` -/
def rv64imTyping : RecordTyping Full.rv64im where
  recordType instruction state :=
    match Spec.Instr.mClass instruction with
    | some mClass => some (.m mClass)
    | none => (crossingPair state instruction).bind Spec.Epoch1.straddleType

/-- An M instruction makes no RAM access, so it has no crossing pair. -/
private theorem crossingPair_of_mClass {state : SailState} {instruction : Instr}
    {mClass : Fin mClassCount} (h : Spec.Instr.mClass instruction = some mClass) :
    crossingPair state instruction = none := by
  have access : accessOf state instruction = none := by
    cases instruction <;> first | rfl | simp [Spec.Instr.mClass] at h
  simp [crossingPair, access]

/-- Today's crossing pair is the fetch followed by `crossingPair`. -/
private theorem straddlePairOf_eq (source : Rv64i.Program) (state : SailState) :
    Spec.Epoch1.straddlePairOf source state =
      (fetchedInstruction source state).bind (crossingPair state) :=
  rfl

/-- A crossing class has a crossing pair in the catalogue; no other type does. -/
private theorem straddlePair_of_bind {pair : Option StraddlePair}
    {type : Full.Epoch1.RecordType} (h : pair.bind Spec.Epoch1.straddleType = some type) :
    ∃ p, type.straddlePair? = some p := by
  cases pair with
  | none => cases h
  | some p => exact ⟨p, (Spec.Epoch1.straddleType_eq_some_iff p type).mp h⟩

/-- A step has M class `mClass` in the base typing exactly when today's M census counts it. -/
private theorem stepType_m (source : Rv64i.Program) (state : SailState)
    (mClass : Fin mClassCount) :
    stepType rv64imTyping source state = some (.m mClass) ↔
      (fetchedInstruction source state).bind Spec.Instr.mClass = some mClass := by
  change ((fetchedInstruction source state).bind _ = _) ↔ _
  cases fetchedInstruction source state with
  | none => simp [Option.bind]
  | some instruction =>
    simp only [Option.bind, rv64imTyping]
    cases hm : Spec.Instr.mClass instruction with
    | some other =>
      simp only [Option.some.injEq]
      exact ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
    | none =>
      simp only [reduceCtorEq, iff_false]
      intro h
      obtain ⟨_, hp⟩ := straddlePair_of_bind h
      cases hp

/-- A step has a type other than an M class exactly when today's crossing class is that type. -/
private theorem stepType_other (source : Rv64i.Program) (state : SailState)
    {type : Full.Epoch1.RecordType} (notM : ∀ mClass, type ≠ .m mClass) :
    stepType rv64imTyping source state = some type ↔
      Spec.Epoch1.straddleClassOf source state = some type := by
  change ((fetchedInstruction source state).bind _ = _) ↔
    ((Spec.Epoch1.straddlePairOf source state).bind _ = _)
  rw [straddlePairOf_eq]
  cases fetchedInstruction source state with
  | none => simp [Option.bind]
  | some instruction =>
    simp only [Option.bind, rv64imTyping]
    cases hm : Spec.Instr.mClass instruction with
    | some other =>
      simp only [crossingPair_of_mClass hm, reduceCtorEq, iff_false]
      intro h
      cases h
      exact notM other rfl
    | none => exact Iff.rfl

/-- No step of the base set has a type outside the M and crossing classes. -/
private theorem stepType_ne (source : Rv64i.Program) (state : SailState)
    {type : Full.Epoch1.RecordType} (notM : ∀ mClass, type ≠ .m mClass)
    (noPair : type.straddlePair? = none) : stepType rv64imTyping source state ≠ some type := by
  intro h
  obtain ⟨_, hp⟩ := straddlePair_of_bind ((stepType_other source state notM).mp h)
  rw [noPair] at hp
  cases hp

/-- The base set has no step of a type outside the M and crossing classes. -/
private theorem censusCount_rv64im_eq_zero {n : ℕ} (source : Rv64i.Program)
    (states : Fin (n + 1) → SailState) {type : Full.Epoch1.RecordType}
    (notM : ∀ c, type ≠ .m c) (noPair : type.straddlePair? = none) :
    censusCount rv64imTyping source states type = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun step _ =>
    stepType_ne source (states step.castSucc) notM noPair)

/-- At the base set the census is today's class census: the same count for each of the 68
types. Read `classCount source states type` as today's count of steps of `type`. -/
theorem censusCount_rv64im {n : ℕ} (source : Rv64i.Program) (states : Fin (n + 1) → SailState)
    (type : Full.Epoch1.RecordType) :
    censusCount rv64imTyping source states type = Spec.Epoch1.classCount source states type := by
  have zero : ∀ t : Full.Epoch1.RecordType, (∀ c, t ≠ .m c) → t.straddlePair? = none →
      censusCount rv64imTyping source states t = 0 := fun _ notM noPair =>
    censusCount_rv64im_eq_zero source states notM noPair
  cases type with
  | m mClass => exact congrArg Finset.card (Finset.filter_congr fun step _ =>
      stepType_m source (states step.castSucc) mClass)
  | straddleLoad pair => exact congrArg Finset.card (Finset.filter_congr fun step _ =>
      stepType_other source (states step.castSucc) (by simp))
  | straddleStore pair => exact congrArg Finset.card (Finset.filter_congr fun step _ =>
      stepType_other source (states step.castSucc) (by simp))
  | gfMultiply _ => exact zero _ (by simp) rfl
  | keccak _ => exact zero _ (by simp) rfl
  | carrylessMultiply _ => exact zero _ (by simp) rfl
  | bigint _ => exact zero _ (by simp) rfl

/-- At the base set one type fits its usable records exactly when today's count fits its live
count. A Keccak partition has no base step, so both sides hold there. -/
private theorem census_rv64im_iff {n : ℕ} (entries : Full.Epoch1.RecordEntries)
    (source : Rv64i.Program) (states : Fin (n + 1) → SailState) (type : Full.Epoch1.RecordType) :
    censusCount rv64imTyping source states type ≤ recordBound entries type ↔
      Spec.Epoch1.classCount source states type ≤ entries.liveCount type := by
  rw [← censusCount_rv64im]
  cases type with
  | keccak sponge =>
    rw [censusCount_rv64im_eq_zero source states (by simp) rfl]
    exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | _ => rw [recordBound_of_hasCount entries rfl]

/-- At the base set the fit is today's `FitsCapacity` at the M-only plan of the capacities.

`valid` is the entry check of the header, which today's instance carries. It gives today's
slot clause from the per-type bounds (`CensusFits.mSlots`). -/
theorem censusFits_rv64im_iff {n : ℕ} {configuration : Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header configuration logT) (valid : header.records.valid = true)
    (source : Rv64i.Program) (states : Fin (n + 1) → SailState) :
    CensusFits header rv64imTyping source states ↔
      Spec.Epoch1.FitsCapacity header (selectedPlan header.integerCapacity) source states := by
  have e : censusCount rv64imTyping source states = Spec.Epoch1.classCount source states :=
    funext (censusCount_rv64im source states)
  constructor
  · intro h
    refine ⟨fun type => (census_rv64im_iff _ source states type).mp (h.census type),
      fun plan hp => ?_⟩
    have := h.mSlots valid hp
    rw [e] at this
    exact this
  · intro h
    exact ⟨fun type => (census_rv64im_iff _ source states type).mpr (h.census type)⟩

/-! ### One Keccak call in each partition -/

/-- A header block with one Keccak record in each partition and no other type. -/
def oneKeccakPerPartition : Full.Epoch1.RecordEntries :=
  [⟨.keccak false, 1, none⟩, ⟨.keccak true, 1, none⟩]

/-- The block passes the entry checks, and each partition has one usable record. So a run with
one Keccak call in each partition fits the census at both partitions. -/
theorem oneKeccakPerPartition_fits :
    oneKeccakPerPartition.valid = true ∧
      ∀ sponge, recordBound oneKeccakPerPartition (.keccak sponge) = 1 := by
  refine ⟨by decide, fun sponge => ?_⟩
  cases sponge <;> decide

end BinaryJoltQed.Spec.Full.Epoch1
