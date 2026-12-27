import BinaryJoltQed.Verifier.Commitment.Whir.Defs.AuxiliaryTables
import BinaryJoltQed.Verifier.Commitment.Whir.Schedule

/-!
# The auxiliary parameter sets' public schedules are valid

`auxiliaryRows` holds the public schedules of parameter sets 7 to 10. This module proves that
each listed schedule is valid and has its row's exponent, and that set `6 + j` lists a schedule
exactly at row exponents 1 to `32 - j`. Then `publicSchedule` gets the analogues of
`publicTrace_exists` and `publicTrace_valid`.

The kernel checks the 128 entries by evaluation, eight rows at a time. Each check stays within
the default limit on work.

## Checking the table against Rust

CI's generated-table check does not cover `auxiliaryRows`. A reader can compare it by hand.
Rust's records for sets 7 to 10 are the byte rows of `JOHNSON_ROWS` in
`crates/binary-jolt-verifier/src/whir/trace_johnson.rs::JOHNSON_ROWS`: set 7 at lines 210 to 243,
set 8 at 244 to 277, set 9 at 278 to 311 and set 10 at 312 to 345. Row `t` there is
row exponent `t`. An empty row `&[]` is `none` here. Rust decodes a row with
`crates/binary-jolt-verifier/src/whir/johnson.rs::Schedule::decode`.

## Main results

* `auxiliaryRows_valid`: every listed schedule is valid and has its row's exponent.
* `publicSchedule_exists`: the lookup succeeds for every set and row exponent with a record.
* `publicSchedule_valid`: every schedule the lookup returns is valid and has the requested row
  exponent.
-/

namespace BinaryJoltQed.Verifier.Whir

/-- **The largest row exponent with a public schedule**, for parameter set `set`. It is 32 for
the trace sets 1 to 6. Set `6 + j` has no record for the `j` largest exponents, so its limit is
`32 - j`.

`crates/binary-jolt-verifier/src/whir/johnson.rs::public_trace_record` -/
def publicRowLimit (set : ℕ) : ℕ := if set ≤ 6 then 32 else 38 - set

/-- **The checks on one entry of `auxiliaryRows`.** Entry `[set][row]` belongs to parameter set
`set + 7` at row exponent `row + 1`. A listed schedule is valid, has that row exponent and lies
within `publicRowLimit`. An empty entry lies past it. -/
def auxiliaryEntryChecks (set : Fin 4) (row : Fin 32) : Bool :=
  match auxiliaryRows[set][row] with
  | none => decide (publicRowLimit (set.val + 7) < row.val + 1)
  | some schedule =>
    schedule.valid && schedule.logRows == row.val + 1 &&
      decide (row.val + 1 ≤ publicRowLimit (set.val + 7))

/-- The entries of one set over a range of rows pass their checks. -/
private abbrev EntriesPass (set : Fin 4) (lo hi : ℕ) : Prop :=
  ∀ row : Fin 32, lo ≤ row.val → row.val < hi → auxiliaryEntryChecks set row = true

private theorem set7_rows0 : EntriesPass 0 0 8 := by decide +kernel
private theorem set7_rows8 : EntriesPass 0 8 16 := by decide +kernel
private theorem set7_rows16 : EntriesPass 0 16 24 := by decide +kernel
private theorem set7_rows24 : EntriesPass 0 24 32 := by decide +kernel
private theorem set8_rows0 : EntriesPass 1 0 8 := by decide +kernel
private theorem set8_rows8 : EntriesPass 1 8 16 := by decide +kernel
private theorem set8_rows16 : EntriesPass 1 16 24 := by decide +kernel
private theorem set8_rows24 : EntriesPass 1 24 32 := by decide +kernel
private theorem set9_rows0 : EntriesPass 2 0 8 := by decide +kernel
private theorem set9_rows8 : EntriesPass 2 8 16 := by decide +kernel
private theorem set9_rows16 : EntriesPass 2 16 24 := by decide +kernel
private theorem set9_rows24 : EntriesPass 2 24 32 := by decide +kernel
private theorem set10_rows0 : EntriesPass 3 0 8 := by decide +kernel
private theorem set10_rows8 : EntriesPass 3 8 16 := by decide +kernel
private theorem set10_rows16 : EntriesPass 3 16 24 := by decide +kernel
private theorem set10_rows24 : EntriesPass 3 24 32 := by decide +kernel

/-- Four row ranges that cover the 32 rows give all rows. -/
private theorem entriesPass_all {set : Fin 4} (h0 : EntriesPass set 0 8) (h8 : EntriesPass set 8 16)
    (h16 : EntriesPass set 16 24) (h24 : EntriesPass set 24 32) (row : Fin 32) :
    auxiliaryEntryChecks set row = true := by
  by_cases a : row.val < 8
  · exact h0 row (Nat.zero_le _) a
  by_cases b : row.val < 16
  · exact h8 row (by omega) b
  by_cases c : row.val < 24
  · exact h16 row (by omega) c
  · exact h24 row (by omega) row.isLt

/-- **Every entry of `auxiliaryRows` passes its checks.** -/
theorem auxiliaryEntryChecks_all (set : Fin 4) (row : Fin 32) :
    auxiliaryEntryChecks set row = true := by
  obtain ⟨s, hs⟩ := set
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  · exact entriesPass_all set7_rows0 set7_rows8 set7_rows16 set7_rows24 row
  · exact entriesPass_all set8_rows0 set8_rows8 set8_rows16 set8_rows24 row
  · exact entriesPass_all set9_rows0 set9_rows8 set9_rows16 set9_rows24 row
  · exact entriesPass_all set10_rows0 set10_rows8 set10_rows16 set10_rows24 row

/-- **Every schedule listed for sets 7 to 10 is valid and has its row's exponent.** It is the
analogue of the trace sets' check in `publicTrace_valid`. -/
theorem auxiliaryRows_valid {set : Fin 4} {row : Fin 32} {schedule : Schedule}
    (h : auxiliaryRows[set][row] = some schedule) :
    schedule.valid ∧ schedule.logRows = row.val + 1 ∧
      row.val + 1 ≤ publicRowLimit (set.val + 7) := by
  have hChecks := auxiliaryEntryChecks_all set row
  simp only [auxiliaryEntryChecks, h, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChecks
  exact ⟨hChecks.1.1, hChecks.1.2, hChecks.2⟩

/-- **Sets 7 to 10 list a schedule at every row exponent within the limit.** -/
theorem auxiliaryRows_isSome {set : Fin 4} {row : Fin 32}
    (hRow : row.val + 1 ≤ publicRowLimit (set.val + 7)) :
    (auxiliaryRows[set][row]).isSome := by
  have hChecks := auxiliaryEntryChecks_all set row
  cases h : auxiliaryRows[set][row] with
  | none =>
    simp only [auxiliaryEntryChecks, h, decide_eq_true_eq] at hChecks
    omega
  | some _ => rfl

/-- **The lookup finds a schedule for every parameter set and row exponent with a record.** The
sets run from 1 through 10. The row exponents run from 1 through `publicRowLimit set`: 32 for
sets 1 to 6, and `38 - set` for sets 7 to 10.

`crates/binary-jolt-verifier/src/whir/johnson.rs::Schedule::public_trace` -/
theorem publicSchedule_exists {parameterSet : UInt8} {geometry : BitsGeometry}
    (hSet : 1 ≤ parameterSet.toNat ∧ parameterSet.toNat ≤ 10)
    (hRows : 1 ≤ geometry.logRows ∧ geometry.logRows ≤ publicRowLimit parameterSet.toNat) :
    ∃ schedule, publicSchedule parameterSet geometry = some schedule := by
  unfold publicSchedule
  by_cases hTrace : parameterSet.toNat ≤ 6
  · rw [ite_eq_left hTrace]
    exact publicTrace_exists ⟨hSet.1, hTrace⟩
      ⟨hRows.1, by simpa [publicRowLimit, hTrace] using hRows.2⟩
  · have hLimit : geometry.logRows ≤ 38 - parameterSet.toNat := by
      simpa [publicRowLimit, hTrace] using hRows.2
    rw [ite_eq_right hTrace, dite_eq_left ⟨hSet.2, hRows.1, by omega⟩]
    have hSome := auxiliaryRows_isSome (set := ⟨parameterSet.toNat - 7, by omega⟩)
      (row := ⟨geometry.logRows - 1, by omega⟩) (by
        show geometry.logRows - 1 + 1 ≤ publicRowLimit (parameterSet.toNat - 7 + 7)
        rw [publicRowLimit, ite_eq_right (by omega)]
        omega)
    exact Option.isSome_iff_exists.mp hSome

/-- **Every schedule the lookup returns is valid, has the geometry's row exponent and comes from
one of the ten parameter sets.**

`crates/binary-jolt-verifier/src/whir/johnson.rs::Schedule::public_trace`,
`crates/binary-jolt-verifier/src/whir/params.rs::PARAMETER_SETS` -/
theorem publicSchedule_valid {parameterSet : UInt8} {geometry : BitsGeometry} {schedule : Schedule}
    (hLookup : publicSchedule parameterSet geometry = some schedule) :
    schedule.valid ∧ schedule.logRows = geometry.logRows ∧ 1 ≤ parameterSet ∧
      parameterSet ≤ 10 := by
  unfold publicSchedule at hLookup
  split at hLookup
  · rename_i hTrace
    obtain ⟨hValid, hRows, hLow, -⟩ := publicTrace_valid hLookup
    exact ⟨hValid, hRows, hLow, show parameterSet.toNat ≤ 10 by omega⟩
  · split at hLookup
    · rename_i hTrace bounds
      obtain ⟨hValid, hRows, -⟩ :=
        auxiliaryRows_valid (set := ⟨parameterSet.toNat - 7, by omega⟩)
          (row := ⟨geometry.logRows - 1, by omega⟩) hLookup
      have hRows' : schedule.logRows = geometry.logRows - 1 + 1 := hRows
      exact ⟨hValid, by omega, show 1 ≤ parameterSet.toNat by omega,
        show parameterSet.toNat ≤ 10 from bounds.1⟩
    · contradiction

end BinaryJoltQed.Verifier.Whir
