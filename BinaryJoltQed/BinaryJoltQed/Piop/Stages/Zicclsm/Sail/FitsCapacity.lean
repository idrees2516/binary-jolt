import BinaryJoltQed.Piop.KeyLink.Agreement
import BinaryJoltQed.Piop.Stages.Sail.FitsCapacity
import BinaryJoltQed.Piop.Stages.Zicclsm.Admitted
import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.CensusCount
import BinaryJoltQed.Spec.Defs.Machine.Epoch1

/-!
# A mask-2 Sail run fits every record capacity

The epoch-1 relation asks that a run fit the record tables the header declares
(`Spec.Epoch1.FitsCapacity`): each record class has at least as many live records as the run has
steps of that class, and the M classes fit the BitZ slots. A mask-2 program lists no M
instruction, so the M bounds hold as for plain RV64I (`integerCount_eq_zero_of_admits`). The
content of this file is the crossing census: a crossing class of a declared family has at most
its live count of crossing steps, and an undeclared family has none.

The argument follows one crossing step of class $h$ of family $P$ at cycle $j$. The trace row of
cycle $j$ crosses a word with the same class (`ZicclsmAdmitted.SailCrossingsOnTrace`, a premise
here). The coverage identity then gives a live record of some declared family that points to
cycle $j$ (`KeyLink.covered_of_straddling`). The
key link fixes that record's class to the row's access kind and byte offset, which are those of
$h$, so the record is a rank of class $h$ in the table of $P$. In particular $P$ is declared.
The ranks of class $h$ therefore point to every crossing step of class $h$, and
`Constraints.Run.Epoch1.countCoveredClass` bounds those steps by the live count of $h$, which
admission reads from the header
(`ZicclsmAdmitted.CensusMatchesHeader`).

`zicclsm_fitsCapacity` takes, in order, `source.Admits false` (the program lists no M
instruction), the trace-length bound $n \le 2^{\log T}$, the key link and the coverage identity
of the trace, `CensusMatchesHeader` and `SailCrossingsOnTrace`.

`SailCrossingsOnTrace` is a hypothesis about arbitrary Sail states, and this file does not prove
it. For a Sail run whose states represent the configured extraction it is discharged:
`ZicclsmAdmitted.sailCrossingsOnTrace_of_replay` derives it from
`ZicclsmAdmitted.SailStepsReplayRows`, `ZicclsmAdmitted.sailStepsReplayRows` proves that on the
extracted states, and `ZicclsmAdmitted.statesExtracted_of_represents` gives the extracted states.
`ZicclsmAdmitted.fitsCapacity_of_represents` and `ZicclsmAdmitted.fitsCapacity_of_pre` assemble
these. `CensusMatchesHeader` is a statement about admission that no file proves; it remains an
open premise of every capacity theorem.

The value identity of the records (`Zicclsm.StraddleValueHolds`) is not needed: it fixes the
records' old words and increments, not their classes or cycles.

## Main definitions

* `ZicclsmAdmitted.rowCrossing`: the crossing class of a trace row.
* `ZicclsmAdmitted.SailCrossingsOnTrace`: every crossing Sail step is a crossing trace row of the
  same class.
* `ZicclsmAdmitted.CensusMatchesHeader`: the declared censuses are the header's live counts.

## Main statements

* `ZicclsmAdmitted.covered_of_rowCrossing`: a crossing row is the cycle of a rank of its class.
* `ZicclsmAdmitted.classCount_le_liveCount`: the census of one crossing class.
* `zicclsm_fitsCapacity`: a mask-2 Sail run fits every record capacity.

## References

* `crates/binary-jolt-prover/src/stages/link/ports/straddle.rs:169-187` (`straddle_class`): the
  class of a crossing step is its row's access kind and byte offset.
* `crates/binary-jolt-arith/src/family/capacity/entries.rs:318-339` (`class_tiles`): the public
  tiles of a family. Each class's ranks below its live count split into dyadic tiles, one per
  binary digit of the count, laid out in one shared rank domain.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol (laneParts)
open BinaryJoltQed.Rv64i (Program)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family)
open BinaryJoltQed.Spec.Epoch1 (classCount classType straddleClassOf straddlePairOf straddleType)
open BinaryJoltQed.Constraints.Run.Epoch1 (countCoveredClass)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## Classes of the catalogue -/

/-- A pair's record type carries that pair. -/
private theorem straddlePair_of_type {pair : StraddlePair} {type : Full.Epoch1.RecordType}
    (found : straddleType pair = some type) : type.straddlePair? = some pair := by
  unfold straddleType at found
  simpa using List.find?_some found

/-- The record type of a public class carries that class's pair. -/
private theorem classType_pair (family : Family) (h : Fin family.flagCount) :
    (classType family h).straddlePair? = some (family.pair h) := by
  have atIndex : family.pairs[h.val]? = some (family.pair h) :=
    List.getElem?_eq_getElem h.isLt
  cases family <;> exact atIndex

/-- A load family's pairs are loads and a store family's pairs are stores. -/
private theorem pair_isStore (family : Family) (h : Fin family.flagCount) :
    (family.pair h).kind.isStore = (family == .store) := by
  cases family <;> revert h <;> decide

/-- Two families that share a pair are the same family. -/
private theorem family_eq {family other : Family} {h : Fin family.flagCount}
    {h' : Fin other.flagCount} (same : other.pair h' = family.pair h) : other = family := by
  have stores := pair_isStore other h'
  rw [same, pair_isStore] at stores
  cases family <;> cases other <;> first | rfl | (revert stores; decide)

/-- Within one family, a pair names one class. -/
private theorem index_eq {family : Family} {h h' : Fin family.flagCount}
    (same : family.pair h' = family.pair h) : h' = h := by
  have distinct : family.pairs.Nodup := by cases family <;> decide
  exact distinct.get_inj_iff.mp same

/-- The census of a class is the number of steps whose access has that class. -/
private theorem classCount_classType (source : Program) {n : ℕ}
    (states : Fin (n + 1) → SailState) (family : Family) (h : Fin family.flagCount) :
    classCount source states (classType family h) =
      (Finset.univ.filter fun step : Fin n =>
        straddleClassOf source (states step.castSucc) = some (classType family h)).card := by
  cases family <;> rfl

/-! ## The crossing class of a trace row -/

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable)

/-- **The crossing class of trace row `j`**: when the configured crossing bit is set, the row's
access kind with the byte offset of the cycle's RAM address, else `none`. This is the pair that
the prover classifies the access by.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs:169-187` (`straddle_class`) -/
def rowCrossing (j : Fin (2 ^ adm.layout.logT)) : Option StraddlePair :=
  if Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j then
    ((Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).accessKind
      zicclsmConfiguration).map fun kind => ⟨kind, (laneParts bits adm.widths j).pos.toNat % 8⟩
  else none

/-- **Every crossing Sail step is a crossing row of the trace with the same class.** Step `i`
of the Sail run is cycle `i` of the trace. When its access crosses a word, the row that the cycle
fetches has the instruction's access kind (a load to `x0` keeps its discard kind), its RAM
address has the same byte offset because the RAM window starts on a word boundary, and its
crossing bit is set.

For arbitrary `states` this is a hypothesis, and this file does not prove it. For the states of
the configured extraction it follows from `ZicclsmAdmitted.sailCrossingsOnTrace_of_replay`,
`ZicclsmAdmitted.sailStepsReplayRows` and `ZicclsmAdmitted.statesExtracted_of_represents`.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs:169-187` (`straddle_class`) -/
def SailCrossingsOnTrace {n : ℕ} (hn : n ≤ 2 ^ adm.layout.logT) (source : Program)
    (states : Fin (n + 1) → SailState) : Prop :=
  ∀ step : Fin n, ∀ pair, straddlePairOf source (states step.castSucc) = some pair →
    adm.rowCrossing bits ⟨step.val, step.isLt.trans_le hn⟩ = some pair

/-- **The declared censuses are the header's live counts.** Admission builds the public tiles of
each declared crossing family from the class counts of the header's record entries, so the live
count of class `h` in the decoded table is the header's live count of its record type. No file
proves this; it is an open premise of the capacity theorems.
`crates/binary-jolt-arith/src/family/capacity/entries.rs:318-339` (`class_tiles`) -/
def CensusMatchesHeader {cfg : Bytecode.Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) : Prop :=
  ∀ family m, adm.occupancy.records family = some m → ∀ h,
    (adm.census family).count h = header.records.liveCount (classType family h)

variable {adm bits} {rows : StraddleRows}

/-- **A crossing row is the cycle of a rank of its class.** If trace row `j` crosses with the
pair of class `h` of `family`, coverage and the key link give a live rank of class `h` in the
table of `family` whose cycle pointer is `j`, and `family` is declared.
`crates/binary-jolt-verifier/src/public/routes/builder.rs:133-146` (`Builder::collect`),
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
theorem covered_of_rowCrossing (link : StraddleKeyLinkHolds adm bits rows)
    (cover : StraddleCoverageHolds adm bits rows) {j : Fin (2 ^ adm.layout.logT)}
    {family : Family} {h : Fin family.flagCount}
    (crossing : adm.rowCrossing bits j = some (family.pair h)) :
    (adm.occupancy.records family).isSome ∧
      ∃ g i, (adm.census family).unrank g = some (h, i) ∧ (rows family g).cycle = j.val := by
  unfold rowCrossing at crossing
  split at crossing
  case isFalse => cases crossing
  rename_i bit
  obtain ⟨kind, hk, hpair⟩ := Option.map_eq_some_iff.mp crossing
  have straddles : (fun j => if hj : j < 2 ^ adm.layout.logT then
      Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub ⟨j, hj⟩
    else false) j.val = true := by
    simpa only [j.isLt, ↓reduceDIte, Fin.eta] using bit
  obtain ⟨T, hT, g, hg, pointer⟩ :=
    KeyLink.covered_of_straddling (fun x : F128 => CharTwo.add_self_eq_zero x) cover j.isLt
      straddles
  obtain ⟨other, mem, rfl⟩ := List.mem_map.mp hT
  have pointer : (rows other g).cycle = j.val := pointer
  simp only [ZicclsmOccupancy.occupied, List.mem_filter] at mem
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp mem.2
  obtain ⟨⟨h', i⟩, tile⟩ :=
    Option.isSome_iff_exists.mp (((adm.census other).unrank_isSome_iff g).mpr hg)
  have pairAt : Zicclsm.tablePair (adm.table other (rows other)) g = some (other.pair h') := by
    change ((adm.census other).unrank g).map (fun p => other.pair p.1) = _
    rw [tile]
    rfl
  have cycle : (rows other g).cycle < 2 ^ adm.layout.logT := pointer ▸ j.isLt
  have key := link other m hm g _ pairAt cycle
  have atJ : (⟨(rows other g).cycle, cycle⟩ : Fin (2 ^ adm.layout.logT)) = j := Fin.ext pointer
  simp only [atJ] at key
  obtain ⟨kindEq, -, offsetEq⟩ := key
  have same : other.pair h' = family.pair h :=
    (congrArg₂ StraddlePair.mk (Option.some.inj (hk.symm.trans kindEq)).symm
      offsetEq.symm).trans hpair
  obtain rfl := family_eq same
  obtain rfl := index_eq same
  exact ⟨mem.2, g, i, tile, pointer⟩

variable {n : ℕ} {hn : n ≤ 2 ^ adm.layout.logT} {source : Program}
  {states : Fin (n + 1) → SailState}

/-- **The census of one crossing class.** On a Sail run whose crossing steps are crossing rows
of the trace, a crossing class of a declared family has at most its live count of steps, and a
class of an undeclared family has none. Every step of class `h` is the cycle of a rank of class
`h` (`covered_of_rowCrossing`), and those ranks number the live count of `h`
(`Constraints.Run.Epoch1.countCoveredClass`).
`crates/binary-jolt-verifier/src/public/routes/builder.rs:133-146` (`Builder::collect`) -/
theorem classCount_le_liveCount {cfg : Bytecode.Configuration} {logT : ℕ}
    {header : Spec.Epoch1.Header cfg logT} (link : StraddleKeyLinkHolds adm bits rows)
    (cover : StraddleCoverageHolds adm bits rows) (tiles : adm.CensusMatchesHeader header)
    (onTrace : adm.SailCrossingsOnTrace bits hn source states) (family : Family)
    (h : Fin family.flagCount) :
    classCount source states (classType family h) ≤
      header.records.liveCount (classType family h) := by
  have covered : ∀ step ∈ Finset.univ.filter (fun step : Fin n =>
      straddleClassOf source (states step.castSucc) = some (classType family h)),
      (adm.occupancy.records family).isSome ∧ ∃ g i,
        (adm.census family).unrank g = some (h, i) ∧ (rows family g).cycle = step.val := by
    intro step mem
    have hit := (Finset.mem_filter.mp mem).2
    unfold straddleClassOf at hit
    obtain ⟨pair, found, typed⟩ := Option.bind_eq_some_iff.mp hit
    have same : pair = family.pair h :=
      Option.some.inj ((straddlePair_of_type typed).symm.trans (classType_pair family h))
    subst same
    exact covered_of_rowCrossing link cover (onTrace step _ found)
  rw [classCount_classType]
  by_cases declared : (adm.occupancy.records family).isSome
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp declared
    rw [← tiles family m hm h]
    exact countCoveredClass (adm.table family (rows family)) h _
      fun step mem => (covered step mem).2
  · have empty : Finset.univ.filter (fun step : Fin n =>
        straddleClassOf source (states step.castSucc) = some (classType family h)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun step _ hit =>
        declared (covered step (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩)).1
    rw [empty, Finset.card_empty]
    exact Nat.zero_le _

end ZicclsmAdmitted

open ZicclsmAdmitted (CensusMatchesHeader SailCrossingsOnTrace)

/-- **A mask-2 Sail run fits every record capacity.** Let the program list no M instruction
(`admits`), let the run have at most $2^{\log T}$ steps (`hn`), let the trace satisfy the key
link (`link`) and the coverage identity (`cover`) of the declared crossing families, let the
admitted censuses be the header's live counts (`tiles`, `CensusMatchesHeader`) and let every
crossing step of the Sail run be a crossing trace row of the same class (`onTrace`,
`SailCrossingsOnTrace`). Then the run fits the record tables of `header` and the BitZ plan
`bitzPlan`. The proof uses `admits` to show that the run has no M step
(`integerCount_eq_zero_of_admits`), which settles the M classes and the BitZ slots. `link`,
`cover`, `tiles` and `onTrace` bound the crossing classes, and `hn` places each step at a trace
cycle. `CensusMatchesHeader` is an open premise. `SailCrossingsOnTrace` is a hypothesis here;
`ZicclsmAdmitted.fitsCapacity_of_represents` discharges it for a run on the configured
extraction.

Each bound mirrors one verifier check:
* a crossing class: the Variant router's crossing toggle (coverage,
  `crates/binary-jolt-verifier/src/public/routes/builder.rs:133-146`) and the key link of each
  live record to its cycle
  (`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs`),
  against the dyadic class tiles of
  `crates/binary-jolt-arith/src/family/capacity/entries.rs:318-339`;
* an M class and the BitZ slots: the program lists no M instruction, so the run has no M step.

Why it matters: this is the capacity conjunct of `Spec.Epoch1.PublicRun` for the mask-2 PIOP. -/
theorem zicclsm_fitsCapacity (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable)
    (rows : StraddleRows) {cfg : Bytecode.Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) (bitzPlan : Option Spec.BitzPlan) {source : Program}
    (admits : source.Admits false) {n : ℕ} (hn : n ≤ 2 ^ adm.layout.logT)
    {states : Fin (n + 1) → SailState} (link : StraddleKeyLinkHolds adm bits rows)
    (cover : StraddleCoverageHolds adm bits rows) (tiles : CensusMatchesHeader adm header)
    (onTrace : SailCrossingsOnTrace adm bits hn source states) :
    Spec.Epoch1.FitsCapacity header bitzPlan source states := by
  have bound := ZicclsmAdmitted.classCount_le_liveCount link cover tiles onTrace
  refine ⟨fun type => ?_, fun _ _ => ?_⟩
  · cases type
    case m mClass =>
      exact (integerCount_eq_zero_of_admits admits states mClass).trans_le (Nat.zero_le _)
    case straddleLoad p => exact bound .load (p.cast (by decide))
    case straddleStore p => exact bound .store (p.cast (by decide))
    all_goals exact Nat.zero_le _
  · simp only [integerCount_eq_zero_of_admits admits, Finset.sum_const_zero, Nat.zero_le]

end BinaryJoltQed.Piop.Stages
