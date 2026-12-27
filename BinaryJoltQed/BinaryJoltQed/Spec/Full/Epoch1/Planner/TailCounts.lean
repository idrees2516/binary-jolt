import BinaryJoltQed.Spec.Full.Epoch1.Planner.Pricing
import BinaryJoltQed.Piop.Integer.Exponent.Defs.Schedule

/-!
# The counts of one candidate chain

The score of a candidate reads three counts of its row chain: the proof elements, the input
claims and the scaled work. Rust computes them in `Suffix::of_rows` and `Suffix::price`. Each
level adds its own operation counts. The exponent batch shared by all levels adds its sent values,
its input claims and its GKR work.

This module defines those counts from the row chain. The batch geometry agrees with that of the
exponent argument, `ExponentSchedule.rowLog` and `ExponentSchedule.slotLog`.

## Main definitions

* `LevelCounts`, `LevelCounts.work`: Rust's operation counts and their scaled work.
* `levelCounts`: the counts of one level.
* `batchRowLog`, `batchSlotLog`, `batchCounts`: the exponent batch and its counts.
* `tailCosts`: the counts of a row chain, as the score reads them.

## Main results

* `batchRowLog_eq`, `batchSlotLog_eq`: the batch geometry is the exponent argument's.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **Verifier operation counts.** They count elements, input claims, `H` products, `F_q`
products, exponentiations and Keccak permutations.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Counts` -/
structure LevelCounts where
  /-- The proof elements. -/
  elements : ℕ := 0
  /-- The input claims. -/
  inputClaims : ℕ := 0
  /-- The `H` products. -/
  h : ℕ := 0
  /-- The `F_q` products. -/
  fq : ℕ := 0
  /-- The exponentiations. -/
  exps : ℕ := 0
  /-- The Keccak permutations. -/
  rounds : ℕ := 0

/-- **The scaled work of some counts.** Each count is weighted by Rust's scaled weight.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Counts::work` -/
def LevelCounts.work (c : LevelCounts) : ℕ :=
  hWeight * c.h + fqWeight * c.fq + expWeight * c.exps + permWeight * c.rounds

/-- **The counts of one level outside the shared exponent batch.**

Read `levelCounts n r terminal first`. The level has `2^n` bits in `2^r` rows. `first` marks the
first level of the chain. A level checks three claims, or two when terminal. The row tables
are scaled by `2^r` products, plus 128 for the right leaf of a nonterminal level. The first
level pays its rows in `F_q`. A later level of at least `2^7` rows pays one `F_q` seed per
`2^7` rows. A terminal level pays its columns, and a nonterminal one its partial rows.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::counts`,
`crates/binary-jolt-verifier/src/bitz/exponent/claims.rs::planned_equation_count`,
`crates/binary-jolt-verifier/src/bitz/exponent/claims.rs::planned_row_scalings` -/
def levelCounts (n r : ℕ) (terminal first : Bool) : LevelCounts :=
  let rows := 2 ^ r
  let claims := if terminal then 2 else 3
  let scalings := if terminal then rows else rows + 2 ^ 7
  let h := 2 * rows + scalings + claims
  let (fq, exps, h) :=
    if first then (rows, rows + (if terminal then 0 else 1), h)
    else if 7 ≤ r then (rows / 2 ^ 7, rows / 2 ^ 7, h + 2 * (rows - rows / 2 ^ 7))
    else (0, 0, h)
  if terminal then
    let columns := 2 ^ (n - r)
    { elements := columns, h := h + 3 * columns, fq := fq + columns, exps := exps + columns }
  else { h := h + 2 * 2 ^ 7, fq := fq, exps := exps }

/-- **The row exponent of the exponent batch.** It is the largest row exponent, at least 7 when
there are several levels, rounded up to an even number.

`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::new` -/
def batchRowLog (maxR levels : ℕ) : ℕ :=
  let rows := if 1 < levels then max maxR 7 else maxR
  rows + rows % 2

/-- **The slot exponent of the exponent batch.** It is the bit width of `F - 1`, for the
`F = 2L - 1` forests of `L` levels.

`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::new` -/
def batchSlotLog (levels : ℕ) : ℕ := Nat.size (levels + (levels - 1) - 1)

/-- **The counts of the exponent batch.** Layer `i` of the `D/2` layers has parents of
`C + s + 2i` variables. Each layer costs one permutation per parent variable. It costs 5 `H`
products per round and 6 per layer. It sends `4(v + 1)` values for parents of `v` variables, one
value per root and one per forest. A layer with parent variables has one input claim.

Read `batchCounts maxR columnLog levels`. `C` is `columnLog`, `D` is `batchRowLog` and `s` is
`batchSlotLog`.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::batch_counts`,
`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::layers`,
`crates/binary-jolt-verifier/src/bitz/exponent/batch.rs::BatchGeometry::sent_values`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::DEFAULT` -/
def batchCounts (maxR columnLog levels : ℕ) : LevelCounts :=
  let layers := batchRowLog maxR levels / 2
  let parentVars := fun i => columnLog + batchSlotLog levels + 2 * i
  let rounds := ((List.range layers).map parentVars).sum
  { elements := (levels - 1) + ((List.range layers).map fun i => 4 * (parentVars i + 1)).sum +
      (levels + (levels - 1))
    inputClaims := ((List.range layers).filter fun i => parentVars i ≠ 0).length
    h := 5 * rounds + 6 * layers
    rounds := rounds }

/-- **The counts of a row chain, as the score reads them.** The work adds every level's work and
the batch's. The elements are the terminal columns and the batch's sent values. The input claims
are the batch's.

Read `tailCosts n rows`. The chain starts at `2^n` bits; `chainOf` gives its levels. The first
level is the head of the list.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::Suffix::of_rows`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::Suffix::price` -/
def tailCosts (n : ℕ) (rows : List ℕ) : TailCosts :=
  let levels := chainOf n rows
  let counts := levels.zipIdx.map fun (level, i) =>
    levelCounts level.n level.r level.terminal (i == 0)
  let maxR := levels.foldl (fun acc level => max acc level.r) 0
  let maxColumnLog := levels.foldl (fun acc level => max acc (level.n - level.r)) 0
  let batch := batchCounts maxR maxColumnLog levels.length
  { elements := ((levels.getLast?.map fun level =>
        (levelCounts level.n level.r true (levels.length == 1)).elements).getD 0) +
      batch.elements
    inputClaims := batch.inputClaims
    work := (counts.map LevelCounts.work).sum + batch.work }

/-! ### Agreement with the exponent argument -/

open BinaryJoltQed.Piop.Integer in
/-- **The batch row exponent is the exponent argument's.** -/
theorem batchRowLog_eq {inputLogBits : ℕ} (s : ExponentSchedule inputLogBits) :
    batchRowLog s.maxRowLog s.levelCount = s.rowLog := by
  have h : (1 < s.levelCount) = (0 < s.nonterminalCount) := by
    simp only [ExponentSchedule.levelCount, eq_iff_iff]
    omega
  simp only [batchRowLog, ExponentSchedule.rowLog, h, partialRowLog]

open BinaryJoltQed.Piop.Integer in
/-- **The batch slot exponent is the exponent argument's.** -/
theorem batchSlotLog_eq {inputLogBits : ℕ} (s : ExponentSchedule inputLogBits) :
    batchSlotLog s.levelCount = s.slotLog := by
  simp only [batchSlotLog, ExponentSchedule.slotLog, ExponentSchedule.slotCount,
    ExponentSchedule.levelCount]
  congr 1
  omega

end BinaryJoltQed.Spec.Full.Epoch1
