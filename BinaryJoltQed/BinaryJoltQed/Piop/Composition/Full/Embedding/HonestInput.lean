import BinaryJoltQed.Piop.Composition.Full.HonestSheets
import BinaryJoltQed.Spec.Proofs.Instance.Declaration

/-!
# Today's honest input gives the full honest input

Completeness of the epoch-1 protocol starts from `HonestProverInput`. Completeness of the full
protocol starts from `HonestRun`. This file shows that the first gives the second at the shape
`shapeOf core placement plan`, under a base configuration.

`HonestRun` is a halting run of the full relation whose census is exact: each declared live
count is the run's count of that type. Today's honest input supplies both parts.

* The run. Today's `HaltingSailRun` is the full relation's run (`haltingRun_shapeOf_iff`).
* The exact census. Today's honest input matches the ladder header with the admitted header.
  Then each admitted live count is today's class count of the run (`IndexedHonest.readback`).
  A lifted program has today's class count as its full census (`censusCount_liftProgram`).
  The full shape's header is today's header by definition (`Shape.headerAt`).

So no premise beyond the base configuration and the full admission is needed.

## Main results

* `censusCount_liftProgram`: a lifted base program has today's class census.
* `honestRunsTo_of_runsTo`: a full run of a lifted program whose live counts are today's class
  counts is an honest run.
* `honestRun_shapeOf`: the same at the full instance `Instance.ofEpoch1`.
* `honestRun_ofEpoch1`: today's halting run with the ladder header gives `HonestRun`.
* `honestRun_of_honestProverInput`: today's honest input gives `HonestRun` at its step count.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier Rv64i Run
open Protocol (ProtectedWord)
open BinaryJoltQed.Full (fullSet fullHaltSelector BaseConfiguration)
open Piop.Composition.Full (HonestRunsTo)

variable {configuration : Configuration} {typing : RecordTyping (fullSet configuration)}

/-- **A lifted base program has today's class census.** Take a typing that types base
instructions as today (`typed`). For every run and record type, the full census of the lifted
program is today's class count `classCount` of the source.

Why `typed`: the full census counts steps by the typing. Only a typing that agrees with
today's on base instructions gives today's counts. -/
theorem censusCount_liftProgram (typed : BaseTyped typing) (source : Rv64i.Program) {n : ℕ}
    (states : Fin (n + 1) → SailState) (type : Full.Epoch1.RecordType) :
    censusCount typing (liftProgram configuration source) states type =
      Spec.Epoch1.classCount source states type :=
  (congrArg Finset.card (Finset.filter_congr fun _ _ =>
      Iff.of_eq (congrArg (· = some type) (stepType_liftProgram typed source _)))).trans
    (censusCount_rv64im source states type)

/-- **A full run of a lifted program with today's counts is honest.** Take a run of the full
relation (`RunsTo`) of a lifted base program from today's admission. Suppose each live count of
the header is today's class count on every Sail run that the steps produce (`exact`). Then the
run is honest (`HonestRunsTo`): its census is exact.

Why `exact` ranges over Sail runs: the run's states are hidden in `RunsTo`. Its steps retire, so
Sail's step function produces them, and today's readback speaks about such states.
`aligned` and `covered` are the premises of `fullRun_iff`. -/
theorem honestRunsTo_of_runsTo {t : ℕ} (baseCfg : BaseConfiguration configuration)
    (typed : BaseTyped typing) {header : Spec.Epoch1.Header configuration t}
    {base : BaseAdmitted configuration} {checks : BaseChecks base} {source : Rv64i.Program}
    (aligned : source.Aligned)
    (covered : ∀ k, CodeWord source (ramWindow configuration base) k →
      ProtectedWord base.protectedWords k) {n : ℕ}
    (runs : RunsTo (fullSet configuration) typing (fullHaltSelector configuration)
      base.statement.panic header (Frame.ofBase base checks) base.statement.program.rows
      (baseMemory base) (liftProgram configuration source) n)
    (exact : ∀ st : Fin (n + 1) → SailState,
      (∀ j : Fin (n + 1), WholeRun.sailRun j.val (Spec.Epoch1.initial base) = .ok () (st j)) →
      ∀ type, Spec.Epoch1.classCount source st type = header.records.liveCount type) :
    HonestRunsTo (fullSet configuration) typing (fullHaltSelector configuration)
      base.statement.panic header (Frame.ofBase base checks) base.statement.program.rows
      (baseMemory base) (liftProgram configuration source) n := by
  obtain ⟨le, st, first, run, fits, last⟩ := runs
  have sail := (fullRun_iff baseCfg aligned covered).mp run
  refine ⟨le, st, first, run, ⟨fits, fun type _ => ?_⟩, last⟩
  rw [censusCount_liftProgram typed]
  exact exact st (sailRun_of_retires first sail.steps) type

/-- **Today's halting run with the ladder header gives the full honest input**, at the full
instance `Instance.ofEpoch1` of today's instance `i`. Suppose `n` gives a halting Sail run of `i`
and the ladder header of `n` is the admitted header. Then `HonestRun` holds of `(n, ())`.

Why `header`: `HonestRun` asks each declared live count to be the run's count. The ladder header
of `n` carries the run's counts (`IndexedHonest.readback`). Its match with the admitted header
puts them in the shape. `baseCfg` and `typed` are the premises of `haltingRun_shapeOf_iff`. -/
theorem honestRun_shapeOf (sup : Supplement) {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (baseCfg : BaseConfiguration core.configuration)
    (typed : BaseTyped (sup.typing core.configuration)) (i : Spec.Epoch1.Instance core)
    (admitted : (shapeOf core placement plan).Admitted) {n : ℕ}
    (run : Spec.Epoch1.HaltingSailRun i n)
    (header : Spec.Epoch1.IndexedHonest.header i n = some i.header) :
    Piop.Composition.Full.HonestRun sup (s := shapeOf core placement plan)
      (Instance.ofEpoch1 (sup.oracle core.configuration) i admitted) ((n, ()) : ℕ × Unit) := by
  obtain ⟨⟨-, finalPc, -, -, bounds⟩, -⟩ := Spec.admitBase_checks i.checked
  have pub : Spec.Epoch1.PublicRun (core.header i.base.finalPc) i.base i.source n := by
    unfold Spec.Epoch1.HaltingSailRun at run
    rw [finalPc]
    exact run
  exact honestRunsTo_of_runsTo baseCfg typed (sourceAligned_of i.sourceProgram)
    (codeCovered_of i.sourceProgram bounds)
    ((runsTo_iff_publicRun baseCfg typed (core.header i.base.finalPc) i.records i.base
      (baseChecks_of_admitBase i.checked) i.source (sourceAligned_of i.sourceProgram)
      (codeCovered_of i.sourceProgram bounds) n).mpr pub)
    fun st prefixes type =>
      ((Spec.Epoch1.IndexedHonest.readback i st prefixes header).2.2 type).2.1.symm

end BinaryJoltQed.Spec.Full.Epoch1

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (shapeOf)
open BinaryJoltQed.Full (BaseConfiguration)

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- **Today's halting run with the ladder header gives the full honest input.** Take a base
configuration, an admission of the full shape `shapeOf core placement plan`, and today's
instance `i`. Suppose `n` gives a halting Sail run of `i` and the ladder header of `n` is the
admitted header. Then `HonestRun` holds of `(n, ())` at the public statement of `i`, for every
input oracle data.

Why `header`: `HonestRun` asks each declared live count to be the run's count. The ladder header
of `n` carries the run's counts. Its match with the admitted header puts them in the shape.
Why `admitted`: the full instance needs the full shape's admission, which `i` does not supply.
`crates/binary-jolt-prover/src/prover/admission.rs::admit_typed_with_records` -/
theorem honestRun_ofEpoch1 (baseCfg : BaseConfiguration core.configuration)
    (admitted : (shapeOf core placement plan).Admitted)
    (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (data : (programBundle (shapeOf core placement plan)).Data) {n : ℕ}
    (run : Spec.Epoch1.HaltingSailRun i n)
    (header : Spec.Epoch1.IndexedHonest.header i n = some i.header) :
    HonestRun (Program.committedSupplement fullTyping)
      (semanticInstance (todayStatement admitted i) data) ((n, ()) : ℕ × Unit) :=
  (congrArg (fun j : BitTableInstance (shapeOf core placement plan) =>
      HonestRun (Program.committedSupplement fullTyping) j ((n, ()) : ℕ × Unit))
    (semanticInstance_publicStatementOf (s := shapeOf core placement plan)
      (Spec.Full.Epoch1.Instance.ofEpoch1 (core := (shapeOf core placement plan).core)
        (placement := placement) (plan := plan)
        (Program.committedOracle (BinaryJoltQed.Full.fullSet core.configuration)) i
        admitted))).mpr
    (Spec.Full.Epoch1.honestRun_shapeOf (Program.committedSupplement fullTyping)
      (core := (shapeOf core placement plan).core) (placement := placement) (plan := plan)
      baseCfg (fullTyping_baseTyped _) i admitted run header)

/-- **Today's honest input gives the full honest input.** An `HonestProverInput` of today's
instance `i`, for any sheets, gives `HonestRun` of its step count at the public statement of `i`.
It is `honestRun_ofEpoch1` at the input's run and header. -/
theorem honestRun_of_honestProverInput (baseCfg : BaseConfiguration core.configuration)
    (admitted : (shapeOf core placement plan).Admitted)
    (i : Spec.Epoch1.Instance (shapeOf core placement plan).core)
    (data : (programBundle (shapeOf core placement plan)).Data)
    {sheets : (shapeOf core placement plan).core.Sheets}
    (input : Epoch1.HonestProverInput i sheets) :
    HonestRun (Program.committedSupplement fullTyping)
      (semanticInstance (todayStatement admitted i) data) ((input.steps, ()) : ℕ × Unit) :=
  honestRun_ofEpoch1 baseCfg admitted i data input.run input.header

end BinaryJoltQed.Piop.Composition.Full
