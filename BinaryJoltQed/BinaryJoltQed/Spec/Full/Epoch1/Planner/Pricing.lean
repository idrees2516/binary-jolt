import BinaryJoltQed.Spec.Full.Epoch1.Planner.Score
import BinaryJoltQed.Spec.Full.Epoch1.Planner.ClosingCost
import BinaryJoltQed.Spec.Full.Epoch1.Planner.RankedSelection
import BinaryJoltQed.Spec.Full.Epoch1.Planner.TabledBucket
import Mathlib.Data.Nat.Log

/-!
# The score of one candidate schedule

Rust's select loop scores each chain of a bucket
(`plan/schedule.rs::ScheduleRequest::select`, `:535-604`). This module defines that arithmetic. It
takes four inputs that other Rust code computes:

* the chain's own counts (`TailCosts`), from `schedule/generate.rs::Suffix::price`;
* the request's fixed counts (`RequestCosts`), from `ScheduleRequest::fixed_costs`;
* the sampler charge of the prime choice, from `expected_charge`;
* the expected grind of the prime choice, from `PrimeSource::choose`.

From these it computes the plain and derived bytes, the permutation work, the budget test, the
terminal bound, the work in whole units, the auxiliary closing and symbols, and the cost.

The weights are Rust's `Pricing`: every weight times the least common multiple of their
denominators, so that work sums stay exact. `pricing_values` gives their values.

Overflow: Rust fails with `Overflow` when a sum leaves `u64` or `u128`. The model uses natural
numbers. It agrees with Rust whenever no such sum overflows.

## Main definitions

* `pricingScale`, `hWeight`, `fqWeight`, `expWeight`, `permWeight`: Rust's scaled weights.
* `terminalMaxLog`, `terminalAllows`: Rust's terminal column bound.
* `auxCharge`: the closing cost and symbol bytes of the chain's auxiliary root.
* `scoreOfCosts`: the score of a candidate from its inputs.
* `PriceInputs`, `PriceInputs.price`: the price of the select loop, with its inputs named.

## Main results

* `pricing_values`: the scaled weights are 25, 25, 41, 375 and 765.
* `terminalMaxLog_default`, `terminalMaxLog_xbigint`: the bound is `2^13` columns, and `2^12`
  for Xbigint.
* `selectSchedule_pricedParts`: the natural-number search with ranked prices picks what the
  search over the scores picks.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-! ### Rust's work weights -/

/-- **Rust's work weights**, as (numerator, denominator): `h = 1`, `fq = 41/25`, `exp = 15`
and `perm = 153/5`. Both versions use them.

`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::DEFAULT` -/
def workWeights : List (ℕ × ℕ) := [(1, 1), (41, 25), (15, 1), (153, 5)]

/-- **The common scale of the weights.** It is the least common multiple of the denominators.

`crates/binary-jolt-verifier/src/bitz/plan/version.rs::Pricing::new` -/
def pricingScale : ℕ := workWeights.foldl (fun acc w => Nat.lcm acc w.2) 1

/-- **A weight on the common scale.** It is `scale / den * num`.

`crates/binary-jolt-verifier/src/bitz/plan/version.rs::Pricing::new` -/
def scaledWeight (w : ℕ × ℕ) : ℕ := pricingScale / w.2 * w.1

/-- **The scaled weight of one `H` product.** -/
def hWeight : ℕ := scaledWeight (1, 1)

/-- **The scaled weight of one `F_q` product.** -/
def fqWeight : ℕ := scaledWeight (41, 25)

/-- **The scaled weight of one exponentiation.** -/
def expWeight : ℕ := scaledWeight (15, 1)

/-- **The scaled weight of one Keccak permutation.** -/
def permWeight : ℕ := scaledWeight (153, 5)

/-- **The scaled weights have the values Rust computes.** The scale is 25. -/
theorem pricing_values :
    pricingScale = 25 ∧ hWeight = 25 ∧ fqWeight = 41 ∧ expWeight = 375 ∧ permWeight = 765 := by
  decide

/-- **The work budget of a version**, in weight units. Xbigint halves it.

`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::DEFAULT`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzConfiguration::parameters` -/
def workBudget (xbigint : Bool) : ℕ := if xbigint then 131072 else 262144

/-- **The work budget on the common scale.**

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def scaledBudget (xbigint : Bool) : ℕ := pricingScale * workBudget xbigint

/-- **Work in whole units, rounded up.** It is `⌈scaled / scale⌉`.

`crates/binary-jolt-verifier/src/bitz/plan/version.rs::Pricing::units` -/
def workUnits (scaled : ℕ) : ℕ := (scaled + pricingScale - 1) / pricingScale

/-! ### The terminal column bound -/

/-- **The scaled work of one terminal column.** It is three `H` products, one `F_q` product and
one exponentiation.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::TerminalColumnBound::from_budget` -/
def terminalColumnWork : ℕ := hWeight * 3 + fqWeight + expWeight

/-- **The largest terminal column exponent the budget allows.** `none` allows no column.

Read `terminalMaxLog xbigint`. Rust takes the difference of the binary logarithms of the budget
and the column work. It subtracts one when the column work, shifted by that much, exceeds the
budget. The column work is never zero, so Rust's unbounded case does not arise.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::TerminalColumnBound::from_ratio` -/
def terminalMaxLog (xbigint : Bool) : Option ℕ :=
  let budget := scaledBudget xbigint
  let work := terminalColumnWork
  if budget < work then none
  else
    let shift := Nat.log 2 budget - Nat.log 2 work
    some (shift - if budget < work * 2 ^ shift then 1 else 0)

/-- **The terminal bound allows a column exponent.**

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::TerminalColumnBound::allows` -/
def terminalAllows (xbigint : Bool) (columnLog : ℕ) : Bool :=
  match terminalMaxLog xbigint with
  | none => false
  | some top => decide (columnLog ≤ top)

private theorem log_two_column : Nat.log 2 491 = 8 :=
  Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

private theorem terminalColumnWork_eq : terminalColumnWork = 491 := by decide

private theorem scaledBudget_eq (xbigint : Bool) :
    scaledBudget xbigint = if xbigint then 3276800 else 6553600 := by
  cases xbigint <;> decide

/-- **The default bound allows terminal columns up to `2^13`.** -/
theorem terminalMaxLog_default : terminalMaxLog false = some 13 := by
  simp only [terminalMaxLog, scaledBudget_eq, terminalColumnWork_eq, log_two_column]
  decide

/-- **The Xbigint bound allows terminal columns up to `2^12`.** -/
theorem terminalMaxLog_xbigint : terminalMaxLog true = some 12 := by
  simp only [terminalMaxLog, scaledBudget_eq, terminalColumnWork_eq, log_two_column]
  decide

/-! ### The score of a candidate -/

/-- **The counts of one chain that the score reads.** Rust's `Tail` holds them.

* `elements` counts the proof elements of the chain and its exponent batch.
* `inputClaims` counts the batch's input claims.
* `work` is the chain's scaled work, the batch's included.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Tail` -/
structure TailCosts where
  /-- The proof elements of the chain and its batch. -/
  elements : ℕ
  /-- The input claims of the batch. -/
  inputClaims : ℕ
  /-- The scaled work of the chain and its batch. -/
  work : ℕ

/-- **The counts of a request that every candidate pays.** Rust's `RequestFixed` holds them.

* `baseElements` counts the `F_q` elements and the late batch's elements.
* `fqInputs` counts the derived input claims, one per nonzero exponent.
* `fixedWork` is the scaled work of the `F_q` verifier and the late batch.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::RequestFixed` -/
structure RequestCosts where
  /-- The `F_q` and late-batch elements. -/
  baseElements : ℕ
  /-- The derived input claims. -/
  fqInputs : ℕ
  /-- The scaled fixed work. -/
  fixedWork : ℕ

/-- **The exponent equations of a chain of `levels` levels.** Each level but the last has three,
and the last has two.

`crates/binary-jolt-verifier/src/bitz/exponent/claims.rs::schedule_equation_count` -/
def equationCount (levels : ℕ) : ℕ :=
  (levels - 1) * 3 + if levels = 0 then 0 else 2

/-- **The auxiliary capacity exponent of a chain.** A chain of one level has no auxiliary root.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def auxLogCapacity (n : ℕ) : List ℕ → Option ℕ
  | r :: _ :: more => some (auxCapacityOf n r more)
  | _ => none

/-- **The closing cost and symbol bytes of the chain's auxiliary root.** The closing cost is in
units of `2^-128` bytes. A chain with no root, or no rate, pays nothing; the search skips a chain
of several levels without a rate before it prices it.

Read `auxCharge n rows`. Its parts are the closing cost and `2^(c + ρ) / 8` symbol bytes, for
the capacity exponent `c` and the rate exponent `ρ` that `chooseRate` picks.

`crates/binary-jolt-verifier/src/bitz/plan/aux.rs::choose_rate`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def auxCharge (n : ℕ) (rows : List ℕ) : ℕ × ℕ :=
  match auxLogCapacity n rows with
  | none => (0, 0)
  | some c =>
    match chooseRate closingKey c with
    | none => (0, 0)
    | some rate => (closingKey c rate, 2 ^ (c + rate) / 8)

/-- **`⌈a / b⌉` for natural numbers.** -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- **The scaled work of a candidate.** It adds the chain's work, the request's fixed work, the
sampler charge and the permutations of the transcript. The transcript absorbs the plain and
derived bytes, and squeezes 16 bytes per exponent equation, 128 bytes per permutation.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/leaves.rs::combination_transcript_bytes` -/
def scaledWorkOf (levels : ℕ) (fixed : RequestCosts) (sampler : ℕ) (tail : TailCosts) : ℕ :=
  let plain := (tail.elements + fixed.baseElements) * 16
  let derived := (tail.inputClaims + fixed.fqInputs) * 16
  let squeezed := equationCount levels * 16
  tail.work + (fixed.fixedWork + pricingScale * sampler) +
    permWeight * (ceilDiv (plain + derived) 128 + ceilDiv squeezed 128)

/-- **The score of a candidate from its inputs.** `none` skips the candidate: its terminal
columns exceed the bound, or its work exceeds the budget.

Read `scoreOfCosts xbigint n rows fixed sampler grind tail`. The bytes are the closing cost plus
16 bytes per plain element. The cost is the bytes for Xbigint. Otherwise it adds `work / 64`,
512 per level and `symbols / 2^16` whole bytes.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::cost` -/
def scoreOfCosts (xbigint : Bool) (n : ℕ) (rows : List ℕ) (fixed : RequestCosts) (sampler : ℕ)
    (grind : ℚ≥0) (tail : TailCosts) : Option Score :=
  match terminalColumnLog n rows with
  | none => none
  | some columnLog =>
    let scaled := scaledWorkOf rows.length fixed sampler tail
    if !terminalAllows xbigint columnLog || scaledBudget xbigint < scaled then none
    else
      let work := workUnits scaled
      let charge := auxCharge n rows
      let bytes := charge.1 + (tail.elements + fixed.baseElements) * 16 * 2 ^ 128
      some
        { cost := if xbigint then bytes
            else bytes + (work / 64 + rows.length * 512 + charge.2 / 2 ^ 16) * 2 ^ 128
          bytes := bytes
          work := work
          grind := grind
          symbols := charge.2
          rows := rows }

/-- **The inputs of the price that other Rust code computes.**

Read a value `inputs`.

* `tail xbigint n rows` gives the chain's counts.
* `request xbigint req` gives the request's fixed counts.
* `sampler xbigint req rMax` gives the sampler charge of the prime at row cap `rMax`.
* `grind xbigint req rMax` gives the expected grind of that prime.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::Suffix::price`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::fixed_costs`,
`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge`,
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
structure PriceInputs where
  /-- The chain's counts. -/
  tail : Bool → ℕ → List ℕ → TailCosts
  /-- The request's fixed counts. -/
  request : Bool → ScheduleRequest → RequestCosts
  /-- The sampler charge at a row cap. -/
  sampler : Bool → ScheduleRequest → ℕ → ℕ
  /-- The expected grind at a row cap. -/
  grind : Bool → ScheduleRequest → ℕ → ℚ≥0

/-- **The price of the select loop, as Rust's score.** -/
def PriceInputs.price (inputs : PriceInputs) :
    Bool → ScheduleRequest → ℕ → List ℕ → Option Score :=
  fun xbigint req rMax rows =>
    scoreOfCosts xbigint req.logN rows (inputs.request xbigint req)
      (inputs.sampler xbigint req rMax) (inputs.grind xbigint req rMax)
      (inputs.tail xbigint req.logN rows)

/-- **The planner parts with Rust's score, ranked into natural numbers.** The price is the rank
of the score among the request's candidates. `selectSchedule_pricedParts` shows that the search
then picks what the search over the scores picks. -/
def PriceInputs.pricedParts (inputs : PriceInputs) (parts : TabledParts) : TabledParts :=
  { parts with price := rankedPrice parts.toParts inputs.price }

/-- **The natural-number search with ranked prices picks what the search over Rust's score
picks.** So the laws of `TabledBucket.lean` hold for the planner priced by Rust's score.

Read `selectSchedule_pricedParts inputs parts xbigint req`. The right side reads `parts` except
its price, and scores each candidate by `inputs.price`. -/
theorem selectSchedule_pricedParts (inputs : PriceInputs) (parts : TabledParts) (xbigint : Bool)
    (req : ScheduleRequest) :
    selectSchedule (inputs.pricedParts parts).toParts xbigint req =
      selectScheduleBy parts.toParts inputs.price xbigint req :=
  selectSchedule_rankedParts parts.toParts inputs.price xbigint req

end BinaryJoltQed.Spec.Full.Epoch1
