import BinaryJoltQed.Spec.Full.Defs.Index
import BinaryJoltQed.Piop.Integer.Defs.PrimePlan
import Mathlib.Data.NNRat.Defs

/-!
# The planner's prime choice and its expected grind

For each row cap the planner chooses where the prime of the integer argument comes from. Rust's
`PrimeSource::choose` takes the published fixed prime `q0(r)` when the defect bound `D` has fewer
bits than `q0`. Otherwise it samples from one of five published intervals, and takes the
interval of least expected grind work. That work is the expected work of the `F_q` grinding
sites plus the projection grind. The select loop then skips a source that fails the prime gate.

This module defines that choice. The fixed primes, the gate and the exact grind of a site are
those of `Spec/Full/Defs/Index.lean`. The intervals, their prime-count floors and the projection
grind are those of `Piop/Integer/Defs/PrimePlan.lean`.

Overflow: Rust fails with `Overflow` when a shift or sum leaves `u128`. The model uses natural
numbers. It agrees with Rust whenever no such overflow occurs.

## Main definitions

* `fixedSiteWork`: the grind work of the sites at a fixed prime.
* `expectedSiteWork`: the expected grind work of the sites over a sampling interval.
* `sampledChoice`, `chooseSource`: Rust's `PrimeSource::choose`, the source and its grind.
* `primeChoice`: the prime part of the planner, with the prime gate.
* `expectedGrind`: the grind that the score ranks.

## Main results

* `projectionGrind_below_first`: Rust's later start of the projection grind search agrees.
* `chooseSource_fixed`: when `D` has fewer bits than `q0(r)`, the choice is the fixed prime.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open BinaryJoltQed.Piop.Integer (projectionGrindBitsAt modulusHighAt modulusLowAt
  intervalEighths)

/-- **The grind work of the sites at a fixed prime.** Each site of loss `c` and count `k` adds
`k 2^g`, for the exact grind `g` of `c` at the prime.

Read `fixedSiteWork sites q0`. `sites` lists `(loss, count)` pairs, as `fqSites` gives them.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::fixed_work` -/
def fixedSiteWork (sites : List (ℕ × ℕ)) (q0 : ℕ) : ℕ :=
  (sites.map fun site => site.2 * 2 ^ _root_.BinaryJoltQed.Full.exactQGrind site.1 q0).sum

/-- **The work units of one site over an interval.** All boundaries are multiples of a common
unit. `high` and `low` are the interval's ends in that unit, and `t` is the grind threshold.
Only `t` and `t/2` lie above `low`.

Read `siteUnits width r low high c`. `width` sets the unit, `r` is the row cap and `c` the loss.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::expected_work` -/
def siteUnits (width r low high c : ℕ) : ℕ :=
  if c = 0 then high - low
  else
    let t := c * 2 ^ (1 + width - Nat.size c)
    (high - low + (t - low) + 2 * (t / 2 - low)) * 2 ^ (r + Nat.size c)

/-- **The expected grind work of the sites over a sampling interval.** It is the sum over the
sites of `count · E[2^g(q)]`, for `q` uniform in `[L, U)`, `U = 2^(128 - r)` and `L = (e/8) U`.

Read `expectedSiteWork joint outer inner r e`. `joint` is the loss of the joint draw. `outer`
and `inner` count the outer and inner rounds, each of loss 2. The `λ` draw has loss 1.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::expected_work` -/
def expectedSiteWork (joint outer inner r e : ℕ) : ℚ≥0 :=
  let width := max (Nat.size joint) 2
  let high := 2 ^ (1 + width)
  let low := high / 8 * e
  let site := siteUnits width r low high
  ((site 2 * (outer + inner) + site joint + site 1 : ℕ) : ℚ≥0) / ((high - low : ℕ) : ℚ≥0)

/-- **The best sampled source of a row cap.** It runs over the five intervals in order. Each
interval's work is its expected site work plus `2^g` for a projection grind `g > 0`. It keeps
the first interval of least work. `none` is Rust's `Overflow`: a projection grind above 128.

Read `sampledChoice D rank joint outer inner`. The row cap is `rank + 1`.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose`,
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::projection_grind` -/
def sampledChoice (defectBits : ℕ) (rank : Fin 12) (joint outer inner : ℕ) :
    Option (_root_.BinaryJoltQed.Full.PrimeSource × ℚ≥0) := do
  let best ← (List.finRange 5).foldlM
    (fun (best : Option (ℚ≥0 × _root_.BinaryJoltQed.Full.PrimeSource)) choice => do
      let grind := projectionGrindBitsAt defectBits rank choice
      guard (grind ≤ 128)
      let e := intervalEighths choice
      let work := expectedSiteWork joint outer inner (rank.val + 1) e +
        if grind = 0 then 0 else ((2 ^ grind : ℕ) : ℚ≥0)
      let source := _root_.BinaryJoltQed.Full.PrimeSource.sampled (rank.val + 1) e
        (modulusLowAt rank choice) (modulusHighAt rank) grind
      pure <| match best with
        | some (least, kept) => if work < least then some (work, source) else some (least, kept)
        | none => some (work, source))
    none
  best.map fun kept => (kept.2, kept.1)

/-- **Rust's prime choice for a row cap, with its expected grind.** The fixed prime `q0(r)`
serves when `D < ⌊log₂ q0⌋`. Its grind is exact. Otherwise the best sampled interval serves.
`none` is Rust's `Overflow`: a row cap outside `[1, 12]` or a failed projection grind.

Read `chooseSource D rMax joint outer inner`. `D` is the defect bound. The last three describe
the `F_q` sites, as in `expectedSiteWork`.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
def chooseSource (defectBits rMax joint outer inner : ℕ) :
    Option (_root_.BinaryJoltQed.Full.PrimeSource × ℚ≥0) :=
  match _root_.BinaryJoltQed.Full.fixedPrime rMax with
  | none => none
  | some (q0, witness) =>
    if defectBits < Nat.log2 q0 then
      some (.fixed rMax q0 witness,
        (fixedSiteWork [(joint, 1), (2, outer), (1, 1), (2, inner)] q0 : ℚ≥0))
    else if h : rMax - 1 < 12 then sampledChoice defectBits ⟨rMax - 1, h⟩ joint outer inner
    else none

/-- **The prime part of the planner.** `none` aborts the plan. `some none` skips the row cap:
the chosen source fails the prime gate. `some (some source)` uses `source`.

Read `primeChoice D m n guards rMax`. `m` is the record exponent and `n` the bit exponent. The
joint draw has loss `m + 1` with guards and `m` without. There are `m` outer and `n` inner rounds.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::new` -/
def primeChoice (defectBits logRecords logN : ℕ) (guards : Bool) (rMax : ℕ) :
    Option (Option _root_.BinaryJoltQed.Full.PrimeSource) :=
  (chooseSource defectBits rMax (logRecords + if guards then 1 else 0) logRecords logN).map
    fun choice =>
      if choice.1.admissible (_root_.BinaryJoltQed.Full.fqSites logRecords logN guards) then
        some choice.1
      else none

/-- **The expected grind that the score ranks.** It is the grind of `chooseSource`, and zero
where the choice aborts; the search never prices a candidate there.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def expectedGrind (defectBits logRecords logN : ℕ) (guards : Bool) (rMax : ℕ) : ℚ≥0 :=
  ((chooseSource defectBits rMax (logRecords + if guards then 1 else 0) logRecords logN).map
    (·.2)).getD 0

/-- **Rust's projection grind may start its search late.** Rust's `projection_grind` tries `g`
from `128 + |bad| - |P|` up, for the bit widths `|bad|` and `|P|`. No smaller `g` meets the
bound, so the search from zero in `projectionGrindBitsOf` finds the same grind.

Read `projectionGrind_below_first hbad hg hle`. `bad` counts the bad primes and `P` is the
prime-count floor. The premise `0 < bad` excludes the zero grind of no bad prime. -/
theorem projectionGrind_below_first {bad primeCount g : ℕ} (hbad : 0 < bad)
    (hg : g < 128 + Nat.size bad - Nat.size primeCount) (hle : g ≤ 128) :
    ¬ bad * 2 ^ (128 - g) ≤ primeCount - (primeCount + 2 ^ g - 1) / 2 ^ g := by
  intro h
  have hsize : 0 < Nat.size bad := Nat.size_pos.2 hbad
  have hlow : 2 ^ (Nat.size bad - 1) ≤ bad := Nat.lt_size.1 (by omega)
  have hP : primeCount < 2 ^ Nat.size primeCount := Nat.lt_size_self primeCount
  have hexp : Nat.size primeCount ≤ Nat.size bad - 1 + (128 - g) := by omega
  have hpow : 2 ^ Nat.size primeCount ≤ bad * 2 ^ (128 - g) :=
    calc 2 ^ Nat.size primeCount ≤ 2 ^ (Nat.size bad - 1 + (128 - g)) :=
          Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 ^ (Nat.size bad - 1) * 2 ^ (128 - g) := pow_add _ _ _
      _ ≤ bad * 2 ^ (128 - g) := Nat.mul_le_mul_right _ hlow
  generalize bad * 2 ^ (128 - g) = need at h hpow
  generalize (primeCount + 2 ^ g - 1) / 2 ^ g = composite at h
  generalize 2 ^ Nat.size primeCount = top at hP hpow
  omega

/-- **A small defect bound takes the fixed prime.** When `D` has fewer bits than `q0(r)`, the
choice is `q0(r)` with its witness, and its grind is the exact site work at `q0`. -/
theorem chooseSource_fixed {defectBits rMax q0 witness : ℕ} (joint outer inner : ℕ)
    (hfixed : _root_.BinaryJoltQed.Full.fixedPrime rMax = some (q0, witness))
    (hsmall : defectBits < Nat.log2 q0) :
    chooseSource defectBits rMax joint outer inner =
      some (.fixed rMax q0 witness,
        (fixedSiteWork [(joint, 1), (2, outer), (1, 1), (2, inner)] q0 : ℚ≥0)) := by
  simp [chooseSource, hfixed, hsmall]

end BinaryJoltQed.Spec.Full.Epoch1
