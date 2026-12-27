import BinaryJoltQed.Piop.Composition.Full.Interface.Host.GapPricing

/-!
# The Xbigint increment draw

After the cycle stage, the verifier prepares Xbigint's records and then draws the column
coefficient of the increment read
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:739-748`).
Rust always draws it when Xbigint has records: the cycle values decode the increment
unconditionally (`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:108`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:115`), `increment_claim` reads it through
the one `Inc` read of `RamPost` (`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:516-522`,
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs:171`), and `ReadPlan::column_claim` draws
one scalar per read (`bitz/bridge/reads.rs::ReadPlan::column_claim`).

The configured join draws it always (`Integer.Bridge.bigintSpec`), and so does the ledger
(`BigintRecords.recordEvents`). So the ledger's rows price the configured join's Xbigint protocol
exactly for every shape (`bigintSpec_exactlyPricedBy`).

## Main results

* `drawSpec_exactlyPricedBy`: a priced vector draw prices the configured join's vector draw.
* `exactlyPricedBy_scalarDraw`: a plain draw of one coefficient prices one scalar challenge.
* `bigintSpec_exactlyPricedBy`: the Xbigint record rows price the configured join's Xbigint
  protocol.
* `bigintStage_exactlyPricedBy`: the same for the stage's rows of a full shape.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup group)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (FullShape)

/-- **A priced vector draw of the ledger prices the configured join's vector draw.** The join
draws the coordinates of `groups` as one vector, and nothing when there is none
(`Integer.Bridge.drawSpec`). The ledger leaves the draw out in that case too. -/
theorem drawSpec_exactlyPricedBy (site : Ledger.Full.Site) {guard : Ledger.Epoch1.Guard}
    (groups : List ChallengeGroup) (priced : guard.priced = true) :
    ExactlyPricedBy (Ledger.Full.draw site guard groups)
      (Integer.Bridge.drawSpec (coordinates groups)) := by
  have width := ledgerNodes_draw_length site groups priced
  cases count : coordinates groups with
  | zero =>
    rw [count, ite_eq_left rfl] at width
    exact ExactlyPricedBy.of_length_eq (e := []) width.symm exactlyPricedBy_done
  | succ m =>
    have draw := exactlyPricedBy_vectorDraw site groups priced exactlyPricedBy_done
    rw [List.append_nil, count] at draw
    exact draw

/-- **A plain draw of one coefficient prices one scalar challenge**, as `column_claim` draws for
one read (`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`). -/
theorem exactlyPricedBy_scalarDraw (site : Ledger.Full.Site) :
    ExactlyPricedBy (Ledger.Full.plainLinear site 1)
      (OracleProtocolSpec.challenge F128 OracleProtocolSpec.done) := by
  have run := ExactlyPricedBy.challenge (C := F128) (e₁ := Ledger.Full.plainLinear site 1) ?_
    exactlyPricedBy_done
  · rw [List.append_nil] at run
    exact run
  rw [drawWidth_challenge, ite_eq_right (not_subsingleton F128), Ledger.Full.plainLinear,
    ledgerNodes_draw_length site _ rfl, coordinates_group]
  rfl

/-- **The Xbigint record rows price the configured join's protocol.** The rows are the record
phase and the plain draw of the increment's coefficient. The configured join draws the record
coefficients as one vector, then the increment's coefficient as one scalar
(`Integer.Bridge.bigintSpec`), as Rust does: the increment is always decoded
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:115`) and its coefficient drawn
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:746`, inside the
record phase at `:739`) -/
theorem bigintSpec_exactlyPricedBy (records : Ledger.Full.BigintRecords) :
    ExactlyPricedBy records.recordEvents
      (Integer.Bridge.bigintSpec (some (coordinates records.recordGroups))) :=
  ExactlyPricedBy.append (drawSpec_exactlyPricedBy .bigintRecord records.recordGroups rfl)
    fun _ => exactlyPricedBy_scalarDraw .bigintIncrement

/-- **The Xbigint stage's rows price the configured join's Xbigint protocol.** Without Xbigint
records, both are empty.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem bigintStage_exactlyPricedBy (full : FullShape) :
    ExactlyPricedBy (FullShape.stageRows full .bigintRecords)
      (Integer.Bridge.bigintSpec (full.bigint.map fun records =>
        coordinates records.recordGroups)) := by
  unfold FullShape.stageRows
  cases bigint : full.bigint with
  | none => exact exactlyPricedBy_done
  | some records => exact bigintSpec_exactlyPricedBy records

end BinaryJoltQed.Piop.Composition.Full
