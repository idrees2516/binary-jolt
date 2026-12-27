import BinaryJoltQed.Piop.Integer.Defs.PrimePlan
import BinaryJoltQed.Spec.Full.Defs.Index
import BinaryJoltQed.Spec.Full.Epoch1.Planner.SamplerCharge

/-!
# The prime sampler's work meter, read from the joint plan

Rust's prime phase builds its work meter from three values of the BitZ schedule: the total work
`work`, the expected sampler charge `sampler_work`, and the prime source with its projection
grind. The meter reserves `work - sampler_work` and rejects the proof (`WorkReservation`) when
`sampler_work` exceeds `work` or the reservation exceeds the version's budget. The sampler gets
the rest of the budget, less the projection grind's two transcript operations. Each raw draw
then costs the permutations of its 16-byte squeeze, which depend on the transcript cursor when
the prime phase starts.

The joint plan `JointPlan` records the prime source but not the two work figures. `PlanWork`
holds them beside the plan, and `JointPlan.primeSourceWith` builds the integer argument's prime
source from the plan, the figures and the entry cursor.

## What the source reads

* The plan's prime source, with its row exponent, interval and projection grind. Rust's replay
  reads the recorded grind. The verifier recomputes the whole plan from the capacity header, so
  the recorded grind is the one the defect bound gives
  (`Spec.Full.Epoch1.plannerPlan_grind`).
* The work figures, only through the reservation `work - samplerWork`.
* The transcript cursor at the start of the prime phase. It depends on the proof's transcript,
  so neither the plan nor the shape fixes it.

## Which figures the plan fixes

The planner sets `sampler_work` to the expected charge of the chosen source, so the plan alone
fixes it (`JointPlan.plannedSamplerWork`). The total `work` also prices the integer verifier's
`F_q` multiplications, the late sparse batch and the transcript of the chosen chain, so it
depends on the capacity header as well (`Placement/PlannedWork.lean`).

## Main definitions

* `PlanWork`, `PlanWork.reservation`, `PlanWork.Admitted`: the work figures and Rust's check.
* `PrimeSource.row`, `PrimeSource.column`, `PrimeSource.projectionGrind`: the source's row and
  column in the published prime tables, and its projection grind.
* `PlanWork.samplerWorkAt`: the sampler's meter at a projection grind and an entry cursor.
* `JointPlan.primeSourceWith`: the integer argument's prime source of a joint plan.
* `JointPlan.plannedSamplerWork`, `JointPlan.planWork`: the figures that the plan fixes.

## Main results

* `fixedPrime_eq_fixedPrimeAt`: the two tables of fixed primes agree.
* `primeSourceWith_eq_source`: the source is `PrimeSchedule.source` of a schedule with the plan's
  row, interval, projection grind and reservation.

`Spec/Full/Epoch1/Planner/SelectedWork.lean` proves that the planner's selected schedule records
`JointPlan.planWork` at `JointPlan.plannedWork`, and that its recorded grind is the defect
bound's.
-/

namespace BinaryJoltQed.Full

open Piop.Integer (BitzVersion LaneCursor PrimeSchedule ProthPrimesPrime PublishedPrimeCountBound
  SamplerWork fixedPrimeAt grindBytes meterScale permutationCharge productCharge
  publishedInterval rawDrawBytes sieveCharge)

/-! ### The work figures -/

/-- **The work figures of a BitZ schedule that the prime phase's meter reads**, in weight units.
`work` is the total verifier work of the selected schedule. `samplerWork` is the expected
charge of the prime sampler, zero for a fixed prime.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Schedule` (`sampler_work`, `work`) -/
structure PlanWork where
  /-- The total BitZ verifier work, rounded up. -/
  work : ℕ
  /-- The expected sampler charge, rounded up. -/
  samplerWork : ℕ
  deriving DecidableEq, Repr

namespace PlanWork

/-- **The fixed work reservation**: the work of every check except the sampler.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
def reservation (figures : PlanWork) : ℕ :=
  figures.work - figures.samplerWork

/-- **The meter accepts the figures.** Rust rejects with `WorkReservation` when the sampler
charge exceeds the total work or the reservation exceeds the version's budget. It checks this
for a fixed prime too, before it reads the source.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
def Admitted (figures : PlanWork) (version : BitzVersion) : Prop :=
  figures.samplerWork ≤ figures.work ∧ figures.reservation ≤ version.workBudget

instance (figures : PlanWork) (version : BitzVersion) : Decidable (figures.Admitted version) := by
  unfold Admitted
  infer_instance

/-- **The sampler's meter** at the projection grind `grind` and the entry cursor `cursor`. The
meter starts with the budget less the reservation, in scaled units. A positive grind first
charges an absorbed nonce and a squeezed check. Each raw draw charges the permutations of its
squeeze from the cursor after the earlier draws. Trial division and modular products have fixed
charges.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` (`grind`, `raw_draw`),
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::replay` -/
def samplerWorkAt (figures : PlanWork) (version : BitzVersion) (grind : ℕ)
    (cursor : LaneCursor) : SamplerWork :=
  let initial := (version.workBudget - figures.reservation) * meterScale
  let preSampling : ℕ × LaneCursor :=
    if grind = 0 then (0, cursor) else
      let (noncePermutations, afterNonce) := cursor.absorb grindBytes
      let (checkPermutations, afterCheck) := afterNonce.squeeze grindBytes
      (permutationCharge * (noncePermutations + checkPermutations), afterCheck)
  { allowance := initial - preSampling.1
    rawDraw := fun index => permutationCharge *
      ((preSampling.2.afterRawDraws index).squeeze rawDrawBytes).1
    sieve := sieveCharge
    product := productCharge }

end PlanWork

/-! ### The prime source of a joint plan -/

namespace PrimeSource

/-- The largest row exponent `r_max` that the source was chosen for. -/
def rMax : PrimeSource → ℕ
  | .fixed r .. | .sampled r .. => r

/-- **The row of the published prime tables**: `r_max - 1`. Admission keeps `r_max` between 1
and 12, so the bound never binds on an admitted source. -/
def row (source : PrimeSource) : Fin 12 :=
  ⟨min (source.rMax - 1) 11, by omega⟩

/-- **The column of the published intervals**: `eighths - 2` for a sampled source, where the
interval's low end is `eighths / 8` of its high end. Admission keeps `eighths` between 2 and 6.
A fixed source has no interval, and its column is never read. -/
def column : PrimeSource → Fin 5
  | .fixed .. => 0
  | .sampled _ eighths .. => ⟨min (eighths - 2) 4, by omega⟩

/-- The projection grind bits of the source, zero for a fixed prime.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::projection_bits` -/
def projectionGrind : PrimeSource → ℕ
  | .fixed .. => 0
  | .sampled _ _ _ _ grind => grind

end PrimeSource

/-- **The prime source of the integer argument for a joint plan**, at the work figures
`figures` and the transcript cursor `cursor` when the prime phase starts. A fixed plan source
gives the published fixed prime of its row. A sampled one gives the published interval of its
row and column, with the meter that the figures, the recorded projection grind and the cursor
fix. It needs the primality of the fixed primes and the external prime-count bound, as
`PrimeSchedule.source` does.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::bind_prime` -/
def JointPlan.primeSourceWith (plan : JointPlan) (version : BitzVersion)
    (hProth : ProthPrimesPrime) (hCount : PublishedPrimeCountBound) (figures : PlanWork)
    (cursor : LaneCursor) : Piop.Integer.PrimeSource :=
  match plan.prime with
  | .fixed .. =>
    .fixed (fixedPrimeAt plan.prime.row) (hProth plan.prime.row)
      (by have large : ∀ rank, 2 ^ 64 < fixedPrimeAt rank := by decide
          exact large plan.prime.row)
      (by have fits : ∀ rank, fixedPrimeAt rank < 2 ^ 128 := by decide
          exact fits plan.prime.row)
  | .sampled .. =>
    .sampled (publishedInterval hCount plan.prime.row plan.prime.column)
      (figures.samplerWorkAt version plan.prime.projectionGrind cursor)

/-- **The expected sampler charge of the plan's source**, the `sampler_work` that the planner
records: zero for a fixed prime. Every admitted source lies in the published table
(`Spec.Full.Epoch1.samplerChargeAt_isSome`), so the default zero is read only for a fixed prime.
`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` -/
def JointPlan.plannedSamplerWork (plan : JointPlan) : ℕ :=
  (Spec.Full.Epoch1.expectedCharge plan.prime).getD 0

/-- **The work figures of a plan whose total work is `work`.** The plan fixes the sampler
charge; the total work also reads the capacity header. -/
def JointPlan.planWork (plan : JointPlan) (work : ℕ) : PlanWork :=
  ⟨work, plan.plannedSamplerWork⟩

/-! ### Agreement with the integer argument's schedule -/

/-- **The two tables of fixed primes agree**: the admission table `fixedPrime` at `r_max` holds
the integer argument's `fixedPrimeAt` at row `r_max - 1`. -/
theorem fixedPrime_eq_fixedPrimeAt (rank : Fin 12) :
    (fixedPrime (rank.val + 1)).map Prod.fst = some (fixedPrimeAt rank) := by
  revert rank
  decide

/-- A row exponent with a published fixed prime lies between 1 and 12. -/
theorem fixedPrime_isSome {r : ℕ} (h : (fixedPrime r).isSome) : 1 ≤ r ∧ r ≤ 12 := by
  unfold fixedPrime at h
  by_cases hr : 1 ≤ r
  · refine ⟨hr, ?_⟩
    by_contra hBig
    have hNone : prothPrimes[r - 1]? = none :=
      List.getElem?_eq_none (by simp only [prothPrimes, List.length_cons, List.length_nil]; omega)
    simp [hr, hNone] at h
  · simp [hr] at h

/-- On an admitted source, the plan's row is `r_max - 1` and the published fixed prime of the
row is the one admission reads. -/
theorem fixedPrime_row {source : PrimeSource} (h : (fixedPrime source.rMax).isSome) :
    (fixedPrime source.rMax).map Prod.fst = some (fixedPrimeAt source.row) := by
  obtain ⟨low, high⟩ := fixedPrime_isSome h
  have hRow : source.row.val + 1 = source.rMax := by
    simp only [PrimeSource.row]
    omega
  rw [← fixedPrime_eq_fixedPrimeAt, hRow]

/-- **The plan's source is the integer argument's source.** Take a candidate schedule of the
integer argument whose row and interval are the plan source's, whose defect bound admits that
source, whose projection grind is the one the plan records, whose reservation is that of the
figures and whose entry cursor is `cursor`. Then `PrimeSchedule.source` is the source of
`JointPlan.primeSourceWith`, and for a sampled source its meter `PrimeSchedule.samplerWork` is
`PlanWork.samplerWorkAt`.

The planner computes the recorded grind from the defect bound
(`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose`). Admission
does not check a recorded grind but recomputes the plan from the header, so the statement takes
the grind as a hypothesis, and `Spec.Full.Epoch1.plannerPlan_primeSourceWith` discharges it for
every plan of the planner. -/
theorem primeSourceWith_eq_source {version : BitzVersion} (schedule : PrimeSchedule version)
    (plan : JointPlan) (hProth : ProthPrimesPrime) (hCount : PublishedPrimeCountBound)
    (figures : PlanWork) (cursor : LaneCursor)
    (hAdmitted : plan.prime.admitted schedule.system.logBound plan.prime.rMax = true)
    (hRow : schedule.rank = plan.prime.row) (hColumn : schedule.choice = plan.prime.column)
    (hGrind : ∀ r eighths low high grind, plan.prime = .sampled r eighths low high grind →
      grind = schedule.projectionGrindBits)
    (hReservation : schedule.reservation = figures.reservation)
    (hCursor : schedule.entryCursor = cursor) :
    plan.primeSourceWith version hProth hCount figures cursor = schedule.source hProth hCount := by
  have hSome : (fixedPrime plan.prime.rMax).isSome := by
    revert hAdmitted
    unfold PrimeSource.admitted
    cases fixedPrime plan.prime.rMax <;> simp
  obtain ⟨⟨q0, witness⟩, hq0⟩ := Option.isSome_iff_exists.mp hSome
  have hTable := fixedPrime_row hSome
  rw [hq0] at hTable
  simp only [Option.map_some, Option.some.injEq] at hTable
  have hLog : Nat.log2 q0 = Nat.log 2 (fixedPrimeAt schedule.rank) := by
    rw [Nat.log2_eq_log_two, hRow, hTable]
  rcases hPrime : plan.prime with ⟨r, q, w⟩ | ⟨r, eighths, low, high, grind⟩
  · rw [hPrime] at hAdmitted hq0
    simp only [PrimeSource.rMax] at hq0
    simp only [PrimeSource.admitted, PrimeSource.rMax, hq0, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hAdmitted
    have hFixed : schedule.UsesFixedPrime := by
      unfold PrimeSchedule.UsesFixedPrime
      omega
    simp only [JointPlan.primeSourceWith, PrimeSchedule.source, hPrime, hFixed, ↓reduceIte,
      Piop.Integer.PrimeSource.fixed.injEq]
    rw [hRow, hPrime]
  · rw [hPrime] at hAdmitted hq0
    simp only [PrimeSource.rMax] at hq0
    simp only [PrimeSource.admitted, PrimeSource.rMax, hq0, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hAdmitted
    have hSampled : ¬ schedule.UsesFixedPrime := by
      unfold PrimeSchedule.UsesFixedPrime
      omega
    simp only [JointPlan.primeSourceWith, PrimeSchedule.source, hPrime, hSampled, ↓reduceIte,
      hRow, hColumn]
    congr 1
    simp only [PrimeSchedule.samplerWork, PrimeSchedule.initialWork, PrimeSchedule.preSampling,
      PlanWork.samplerWorkAt, PrimeSource.projectionGrind,
      hGrind r eighths low high grind hPrime, hReservation, hCursor]

end BinaryJoltQed.Full
