import BinaryJoltQed.Spec.Full.Epoch1.Planner.Pricing

/-!
# The fixed counts of a schedule request

Every candidate of a schedule search pays the same request costs: the `F_q` verifier and the
late batch of sparse checks. Rust's `ScheduleRequest::fixed_costs` computes them from the
request. Rust's `plan_present_with` and `plan_shared` build the request from the present classes.
The defect bound is the largest defect of a present class. The `F_q` rows are their sum. The
joint draw carries guards when there are more `F_q` rows than present classes.

This module defines those values from the capacity header, through the class catalogue
`classDescriptor`. It also defines the late batch from the dimensions of its sparse checks, and
the fixed counts from the late batch and the `F_q` multiplications.

## Main definitions

* `requestClasses`: the present classes of a header.
* `requestDefectBits`, `requestFqRows`, `requestGuards`: the request's values from the header.
* `SparseDims`, `LatePlacement`, `latePlacementOf`: the late batch of sparse checks.
* `LatePlacement.rounds`, `LatePlacement.elements`: its rounds and sent elements.
* `requestCostsOf`: Rust's fixed counts of a request.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-! ### The request from the present classes -/

/-- **The epoch-1 record type of an arithmetic class.** The 13 M classes come first, then the
10 Xbigint flavours, as in `classType`. -/
def classRecordType (c : Fin 23) : Full.Epoch1.RecordType :=
  if h : c.val < 13 then .m ⟨c.val, h⟩ else .bigint ⟨c.val - 13, by omega⟩

/-- **The present classes of a header.** They are the classes of positive capacity, the 13 M
classes first.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::present_classes` -/
def requestClasses (entries : Full.Epoch1.RecordEntries) : List (Fin 23) :=
  (List.finRange 23).filter fun c => 0 < entries.capacityOf (classRecordType c)

/-- **The defect bound of a request.** It is the largest defect `D_c` over the present classes,
and zero when none is present.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def requestDefectBits (entries : Full.Epoch1.RecordEntries) : ℕ :=
  (requestClasses entries).foldl
    (fun acc c => max acc (_root_.BinaryJoltQed.Full.classDescriptor c).defectBits) 0

/-- **The `F_q` rows of a request.** It is the sum of the rows of the present classes.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def requestFqRows (entries : Full.Epoch1.RecordEntries) : ℕ :=
  ((requestClasses entries).map
    fun c => (_root_.BinaryJoltQed.Full.classDescriptor c).fqRows).sum

/-- **The joint draw carries guards.** It does when the `F_q` rows outnumber the present classes.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def requestGuards (entries : Full.Epoch1.RecordEntries) : Bool :=
  decide ((requestClasses entries).length < requestFqRows entries)

/-! ### The late batch -/

/-- **The dimensions of one kind of sparse check.** `logRecords` is the largest record exponent
of its classes, and `bitRounds` the bit rounds of its coordinates.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::SparseDims` -/
structure SparseDims where
  /-- The largest record exponent of the classes. -/
  logRecords : ℕ
  /-- The bit rounds of the coordinates. -/
  bitRounds : ℕ
  deriving DecidableEq, Repr

/-- **Where the sparse checks run.** The decoder runs joined by the comparisons when both are
present. Otherwise the comparisons run alone.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement` -/
inductive LatePlacement
  /-- The packed-REM decoder, with the comparisons if present. -/
  | jointLate (comparison : Option SparseDims) (decoder : SparseDims)
  /-- The comparisons alone. -/
  | comparisonOnly (comparison : SparseDims)
  deriving DecidableEq, Repr

/-- **The late batch of the comparison and decoder dimensions.** `none` has no sparse check.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement::new` -/
def latePlacementOf : Option SparseDims → Option SparseDims → Option LatePlacement
  | comparison, some decoder => some (.jointLate comparison decoder)
  | some comparison, none => some (.comparisonOnly comparison)
  | none, none => none

/-- **The sumcheck rounds of the late batch.** They are the larger bit rounds, six position
rounds, and the larger record exponent.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement::rounds` -/
def LatePlacement.rounds : LatePlacement → ℕ
  | .jointLate none decoder => decoder.bitRounds + 6 + decoder.logRecords
  | .jointLate (some c) decoder =>
    max c.bitRounds decoder.bitRounds + 6 + max c.logRecords decoder.logRecords
  | .comparisonOnly c => c.bitRounds + 6 + c.logRecords

/-- **The `H` elements the late batch sends.** A bit round sends three values with comparisons
and two without. A position round sends two. A comparison record round sends five, and a decoder
record round alone sends four.

`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement::elements` -/
def LatePlacement.elements : LatePlacement → ℕ
  | .jointLate none decoder => 2 * decoder.bitRounds + 12 + 4 * decoder.logRecords
  | .jointLate (some c) decoder =>
    3 * max c.bitRounds decoder.bitRounds + 12 + 5 * c.logRecords +
      4 * (decoder.logRecords - c.logRecords)
  | .comparisonOnly c => 3 * c.bitRounds + 12 + 5 * c.logRecords

/-! ### The fixed counts -/

/-- **Rust's fixed counts of a request.** The `F_q` verifier sends `3 rows + 2m + 2n + 1`
elements. It costs its multiplications and `m + n + 3` permutations. The late batch costs one
`H` product per sent element and one permutation per round. There is one derived input claim
for each nonzero exponent among `m` and `n`.

Read `requestCostsOf m n fqRows fqMultiplications late`. `m` is the record exponent and `n` the
bit exponent.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::fixed_costs` -/
def requestCostsOf (logRecords logN fqRows fqMultiplications : ℕ) (late : Option LatePlacement) :
    RequestCosts :=
  let lateElements := (late.map LatePlacement.elements).getD 0
  let lateWork := (late.map fun p => hWeight * p.elements + permWeight * p.rounds).getD 0
  { baseElements := fqRows * 3 + (2 * logRecords + 2 * logN + 1) + lateElements
    fqInputs := (if logRecords ≠ 0 then 1 else 0) + (if logN ≠ 0 then 1 else 0)
    fixedWork := lateWork +
      (fqWeight * fqMultiplications + permWeight * (logRecords + logN + 3)) }

end BinaryJoltQed.Spec.Full.Epoch1
