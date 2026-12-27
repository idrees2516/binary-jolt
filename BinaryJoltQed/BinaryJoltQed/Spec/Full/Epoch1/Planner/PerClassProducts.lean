import BinaryJoltQed.Spec.Full.Epoch1.Planner.SharedAgreement

/-!
# The `F_q` multiplications of a per-class plan

Rust counts the `F_q` multiplications of a per-class plan in `frontend::multiplications`. The
count reads the rectangles of the P1 layout and the weight plan of each rectangle. The integer
model computes both for the M classes: `Planner.primaryLayout` is the P1 layout of the
capacities, and `Planner.layoutProducts` is the count on it.

This module defines the per-class count of a header from that model when no Xbigint class is
present. With an Xbigint class present, the count stays a parameter. The library models the
Xbigint spans and pieces (`Bigint.classSpans`, `Bigint.classPieces`), but not the Xbigint limb
plans of Rust's `RectanglePlan::of_part`, nor their products and heights.

## Main definitions

* `headerHasBigint`: some Xbigint class has positive capacity.
* `mPerClassFqMultiplications`: the per-class count of an M-only header.
* `requestFqMultiplicationsWith`: the count of a request, given the Xbigint per-class count.
* `frontendFactsWith`: the frontend facts with only the Xbigint per-class count as a parameter.

## Main results

* `frontendFactsWith_eq`: these facts are `frontendFactsOf` at a per-class count that uses the
  M model on every M-only header.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open BinaryJoltQed.Piop.Integer (Planner.layoutProducts Planner.primaryLayout)

/-- **Some Xbigint class has positive capacity.** -/
def headerHasBigint (entries : Full.Epoch1.RecordEntries) : Bool :=
  (List.finRange 10).any fun flavour => 0 < entries.capacityOf (.bigint flavour)

/-- **No Xbigint class has positive capacity when the test is false.** -/
theorem capacity_bigint_of_not_hasBigint {entries : Full.Epoch1.RecordEntries}
    (h : headerHasBigint entries = false) (flavour : Fin 10) :
    entries.capacityOf (.bigint flavour) = 0 := by
  unfold headerHasBigint at h
  have := List.any_eq_false.mp h flavour (List.mem_finRange flavour)
  simpa using this

/-- **The per-class count of an M-only header.** It is the integer model's count on the P1
layout of the header's M capacities. It is `none` where Rust returns `PlanError::Catalog`: a
rectangle has no weight plan.

The count does not read the Xbigint flag. With only M classes present, Rust's `class_kind` is
`ClassKind::M` in both versions, and the Xbigint planner lays out M capacities as the M planner
does (`Piop/Integer/Proofs/Bigint/Layout/MPlanner.lean`).

`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def mPerClassFqMultiplications (entries : Full.Epoch1.RecordEntries) : Option ℕ :=
  Planner.layoutProducts (Planner.primaryLayout (headerMCapacities entries))

/-- **The `F_q` multiplications of a schedule request.** A request with a shared width uses the
shared count. A per-class request without Xbigint classes uses the M model. A per-class request
with an Xbigint class uses `xbigintPerClass`. A failed count reads as zero: Rust then aborts the
plan before it prices a schedule.

Read `requestFqMultiplicationsWith xbigintPerClass xbigint req`. `xbigintPerClass xbigint req` is
Rust's `frontend::multiplications` at a request with an Xbigint class present.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def requestFqMultiplicationsWith (xbigintPerClass : Bool → ScheduleRequest → ℕ) (xbigint : Bool)
    (req : ScheduleRequest) : ℕ :=
  match req.sharedWidth with
  | some width => (sharedFqMultiplications req.entries width req.logRecords).getD 0
  | none =>
    if headerHasBigint req.entries then xbigintPerClass xbigint req
    else (mPerClassFqMultiplications req.entries).getD 0

/-- **The frontend facts with the M per-class count as a definition.** Only the per-class count
of a header with an Xbigint class stays a parameter.

`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications` -/
def frontendFactsWith (xbigintPerClass : Bool → ScheduleRequest → ℕ) : FrontendFacts where
  fqMultiplications := requestFqMultiplicationsWith xbigintPerClass
  late := requestLate

/-- **The new facts are an instance of `frontendFactsOf`.** The per-class count is the M model
on an M-only header and `xbigintPerClass` otherwise. So every result about `frontendFactsOf`
holds for `frontendFactsWith`. -/
theorem frontendFactsWith_eq (xbigintPerClass : Bool → ScheduleRequest → ℕ) :
    frontendFactsWith xbigintPerClass =
      frontendFactsOf fun xbigint req =>
        if headerHasBigint req.entries then xbigintPerClass xbigint req
        else (mPerClassFqMultiplications req.entries).getD 0 := by
  unfold frontendFactsWith frontendFactsOf
  congr 1

end BinaryJoltQed.Spec.Full.Epoch1
