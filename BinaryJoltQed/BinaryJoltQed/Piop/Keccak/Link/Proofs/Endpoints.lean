import BinaryJoltQed.Piop.Keccak.Link.Endpoints
import BinaryJoltQed.Piop.Keccak.Link.Proofs.ExtensionFactor
import BinaryJoltQed.Piop.Keccak.Link.Proofs.Sources
import BinaryJoltQed.Spec.Full.Proofs.Header

/-!
# The Keccak RAM endpoint lemmas over the checked endpoints

The endpoint lemmas of `Proofs/Ram.lean` and `Proofs/Sources.lean` take record tables with a
premise that each table's live records fit its record space. The checked endpoints build their
tables from the occupied partitions and the header's capacities, which meet that premise by
construction. This module restates the lemmas over the checked endpoints, so a caller never
passes raw tables. It also builds the corners of an admitted full shape.

## Main definitions

* `CornerRecords.ofAdmitted`: the corners over the record entries of an admitted full shape.

## Main statements

* `cornerCapacity_of_localLogsOf`: a corner's capacity is its record entry's capacity.
* `checkedInput_residual`, `checkedOutput_residual`: what a closed endpoint says.
* `checkedEndpoints_honest`: the gathers' residuals sum to zero over the checked endpoints.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {bundle : Interactive.OracleBundle}

/-! ### The corners of an admitted full shape -/

/-- **A corner's capacity is its record entry's capacity.** Take a Keccak shape whose local
exponents are read from the record entries `entries`. Then corner `c`'s partition has an entry.
The corner's admitted capacity is that entry's capacity, and its exponent is the entry's
exponent. -/
theorem cornerCapacity_of_localLogsOf {keccak : KeccakShape} {entries : RecordEntries}
    (hlogs : LocalLogsOf keccak entries) (c : Fin keccak.partitions.length) :
    ∃ entry, entries.get (cornerType keccak c) = some entry ∧
      cornerCapacity keccak entries c = entry.capacity ∧
      cornerLog keccak c = BinaryJoltQed.Full.clog2 entry.capacity := by
  obtain ⟨entry, hentry, hlog⟩ := hlogs _ (List.get_mem _ _)
  have hget : entries.get (cornerType keccak c) = some entry := hentry
  refine ⟨entry, hget, ?_, hlog⟩
  simp [cornerCapacity, BinaryJoltQed.Full.Epoch1.RecordEntries.capacityOf, hget]

/-- **The corners of an admitted full shape.** Take an admitted full shape `s` and a Keccak shape
whose local exponents are read from `s`'s record entries. Then any records make corners over
those entries: each capacity is positive and fixes its corner's exponent.

How to read it: `records c n` is corner `c`'s record at rank `n`. Only ranks below the
capacity are read.

Why each premise: `admitted` gives valid entries, whose capacities are positive. `hlogs` ties the
shape's exponents to the same entries.
`crates/binary-jolt-arith/src/family/capacity/entries.rs:202`, `RecordEntry::new` -/
def CornerRecords.ofAdmitted {s : Spec.Full.Epoch1.Shape} (admitted : s.IndexCompatible)
    {keccak : KeccakShape} (hlogs : LocalLogsOf keccak s.records)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord) :
    CornerRecords keccak s.records where
  capacity_pos c := by
    obtain ⟨entry, hget, hcap, -⟩ := cornerCapacity_of_localLogsOf hlogs c
    have valid := BinaryJoltQed.Full.Epoch1.RecordEntries.valid_of_get admitted.records.1 hget
    simp only [BinaryJoltQed.Full.Epoch1.RecordEntry.valid, Bool.and_eq_true,
      decide_eq_true_eq] at valid
    rw [hcap]
    exact valid.1.1.2
  cornerLog_eq c := by
    obtain ⟨entry, -, hcap, hlog⟩ := cornerCapacity_of_localLogsOf hlogs c
    rw [hcap, hlog]
  records := records

/-! ### The endpoint lemmas over the corner tables -/

/-- **What a closed input endpoint says, over the corner tables.** When the sources name the
records' port words, the input endpoint's residual is the records' input port words at the
opening point, minus the target and the constants. Each table spans its corner's capacity, which
fits the record space, so no premise on table lengths remains. -/
theorem checkedInput_residual (keccak : KeccakShape) {entries : RecordEntries}
    (corners : CornerRecords keccak entries) (ramAt : ℕ → Ports.Ram)
    (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak corners.tables corners.records ramAt sources data)
    (o : OpeningPoint keccak) (target : F128)
    (flags : Fin keccak.partitions.length → Fin 2 → F128) :
    (inputEndpoint keccak corners.tables o target flags).residual sources data =
      inputValue keccak corners.tables corners.records ramAt o -
        (target + ∑ c, inputConstants keccak o flags c) :=
  inputEndpoint_residual keccak corners.tables corners.records ramAt sources data named
    corners.tables_live_le o target flags

/-- **What a closed output endpoint says, over the corner tables.** When the sources name the
records' new words, the output endpoint's residual is the written words at the output point,
minus the endpoint's value. -/
theorem checkedOutput_residual (keccak : KeccakShape) {entries : RecordEntries}
    (corners : CornerRecords keccak entries) (ramAt : ℕ → Ports.Ram)
    (sources : RamSources bundle) (data : bundle.Data)
    (named : SourcesName keccak corners.tables corners.records ramAt sources data)
    (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak) (q : OutputPoint keccak)
    (c : Fin keccak.partitions.length) :
    (outputEndpoint keccak corners.tables low outputs q c).residual sources data =
      outputValue keccak corners.tables corners.records ramAt low q c -
        (outputEndpoint keccak corners.tables low outputs q c).value :=
  outputEndpoint_residual keccak corners.tables corners.records ramAt sources data named
    corners.tables_live_le low outputs q c

/-- **Completeness of the Keccak RAM gathers over the checked endpoints, summed.** Take the
honest sources of the corners' records and any RAM history. Let `r` be the RAM openings at the
tail's claims and the checked split. Assume three target premises. First, the middle target plus
its constants equals the records' input port words at the middle point. Second, the same holds
for the input target at the input point. Third, each output endpoint's value equals the written
words at its point. Then, for every choice of coefficients, the two gathers' residuals sum to
zero.

The tables' lengths need no premise: each is its corner's capacity, which fits the record space.
Every record below the capacity is read, padding included. -/
theorem checkedEndpoints_honest (logT : ℕ) (keccak : KeccakShape)
    {entries : RecordEntries} (corners : CornerRecords keccak entries)
    (ramAt : ℕ → Ports.Ram) (data : bundle.Data) {params : Piop.Keccak.Params F128}
    (run : NativeTail keccak params) (split : CheckedSplit keccak run.claims)
    (coefficients : Fin (checkedEndpoints keccak corners run split).length → F128)
    (r : RamOpenings keccak) (hr : r = checkedOpenings keccak run.claims split)
    (middleValue : inputValue keccak corners.tables corners.records ramAt r.middle =
      r.middleTarget + ∑ c, inputConstants keccak r.middle run.outputs.flags c)
    (inputsValue : inputValue keccak corners.tables corners.records ramAt r.inputs =
      r.inputTarget + ∑ c, inputConstants keccak r.inputs
        (fun c => if cornerPartition keccak c = .short then r.shortFlags else 0) c)
    (outputsValue : ∀ c,
      outputValue keccak corners.tables corners.records ramAt run.low r.output c =
        (outputEndpoint keccak corners.tables run.low run.outputs r.output c).value) :
    ((registerGathers (honestSources keccak corners.records ramAt)
        (checkedEndpoints keccak corners run split) coefficients).map
        fun g => g.residual logT data).sum = 0 := by
  subst hr
  exact registerGathers_honest logT keccak corners.tables corners.records ramAt data
    corners.tables_live_le run.low run.outputs _ coefficients middleValue inputsValue outputsValue

end BinaryJoltQed.Piop.Keccak.Link
