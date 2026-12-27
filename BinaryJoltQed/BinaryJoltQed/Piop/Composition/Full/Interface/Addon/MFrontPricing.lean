import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.TickPricing

/-!
# Exact pricing of the M front

With Xbigint off and a reserved M table, the ledger opens with the M front: the prime phase, the
integer argument over $\mathbb{F}_q$, the auxiliary commitment and the exponent forest, with the
Keccak GKR in shared ticks when the forest has a layer (`FullShape.mFrontEvents_eq`). Rust runs
it through `verify_prepared_stream`, which calls the same `verify_arithmetic_stream` as the
front under Xbigint, at the M version. So the spec of the M front is the library's spec of the
BitZ front, `Integer.fullBitzFrontProtocolSpec`, or `wholeFrontProtocolSpec` with shared ticks.

The two fronts differ only in the dimensions they read. The M front's prime phase reads the
defect bound of the M layout, and its integer argument has the M layout's $E$ equation slots.
Neither changes the number of priced draws, so each phase is priced by the same counts as under
Xbigint.

## Main definitions

* `MAgrees`: the spec's prime source and integer system give the M front's dimensions.
* `MFrontAgrees`: the spec's inputs are the M front's.

## Main results

* `FullShape.mFrontEvents_eq`: the M front is its four phases in order.
* `mPrime_exactlyPricedBy`, `mIntegerArgument_exactlyPricedBy`: the first two phases are exactly
  priced by their rows.
* `mFront_exactlyPricedBy`: the M front, with the forest alone, is exactly priced by its rows.
* `mWholeFront_exactlyPricedBy`, `mWholeFront_mergedTicks_exactlyPricedBy`: the same with the
  Keccak GKR in shared ticks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger (BridgePlan ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates FrontShape)
open Integer (PrimeSource IntegerSystem ExponentSchedule LeafSources)
open Ledger.Full (FullShape KeccakShape lift)
open Piop.Keccak (Params)
open Piop.Keccak.Link (gkrShape)

/-! ### The rows -/

/-- **The M front is its four phases in order.** With Xbigint off and a reserved M table, the
front is the prime phase, the integer argument, the auxiliary commitment, then the exponent
forest, alone or with the Keccak GKR in shared ticks.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_prepared_stream` -/
theorem FullShape.mFrontEvents_eq (full : FullShape) {bridge : BridgePlan} (front : FrontShape)
    (xbigint : full.xbigint = false) (reserved : full.base.m = .reserved bridge front) :
    full.frontEvents =
      lift front.primeEvents ++ lift front.arithmeticEvents ++
        lift front.auxiliaryCommitEvents ++ FullShape.frontForestRows full front := by
  simp only [Ledger.Full.FullShape.frontEvents, xbigint, Bool.false_eq_true, ite_false, reserved,
    Ledger.Full.FullShape.chainedFront]
  unfold FullShape.frontForestRows
  cases full.keccak with
  | none => simp [List.append_assoc]
  | some shape => split_ifs <;> simp [List.append_assoc]

/-- **The M prime phase has one node for a sampled prime.** As under Xbigint, the sampler's draws
are one priced squeeze, and the work-reservation check has no node.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_stream` -/
theorem length_ledgerNodes_mPrimeEvents (front : FrontShape) :
    (ledgerNodes (lift front.primeEvents)).length = primeDraws front.plan.prime := by
  rw [length_ledgerNodes_lift]
  unfold FrontShape.primeEvents
  cases front.plan.prime with
  | fixed => simp [Ledger.Epoch1.Event.nodes, primeDraws]
  | sampled choice =>
    have pos : coordinates (group (.linear front.primeDraws) 0) ≠ 0 := by
      rw [coordinates_group]
      simp [GroupKind.len, FrontShape.primeDraws]
    simp [Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes, Ledger.Epoch1.Guard.priced,
      primeDraws, pos]

/-- **The M integer argument has a node per priced draw.** One for the joint draw of
$m + E - 1$ coordinates when it is nonempty, one per outer round, one for the $3E \ge 3$
coefficients $\lambda$, and one per inner round, at the M layout's $E \ge 1$.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` -/
theorem length_ledgerNodes_mArithmeticEvents (front : FrontShape) :
    (ledgerNodes (lift front.arithmeticEvents)).length =
      (if front.plan.logSlots + (front.equations - 1) = 0 then 0 else 1) +
        front.plan.logSlots + 1 + front.plan.logBits := by
  have joint : coordinates (group (.point front.plan.logSlots) 0 ++
      group (.linear (front.equations - 1)) 0) = front.plan.logSlots + (front.equations - 1) := by
    rw [coordinates_append, coordinates_group, coordinates_group]
    rfl
  have lambda : coordinates (group (.linear (3 * front.equations)) 0) ≠ 0 := by
    rw [coordinates_group]
    have := front.layout.equationCount_pos
    simp only [GroupKind.len, FrontShape.equations]
    omega
  rw [length_ledgerNodes_lift]
  simp only [FrontShape.arithmeticEvents, List.flatMap_append, List.length_append,
    length_nodes_fieldDraw _ _ (show (Ledger.Epoch1.Guard.phase 1).priced = true from rfl),
    length_nodes_sumcheck, joint, lambda]
  simp [Ledger.Epoch1.Event.nodes]

/-! ### Each phase -/

/-- **The M prime phase is exactly priced by its rows.**

`agrees` says that the plan and the spec's prime source agree on whether the prime is sampled.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_stream` -/
theorem mPrime_exactlyPricedBy (front : FrontShape) (source : PrimeSource)
    (agrees : primeDraws front.plan.prime = sourceDraws source) :
    ExactlyPricedBy (lift front.primeEvents) (Integer.primeProtocolSpec source) :=
  nodeCount_prime source _ (by rw [length_ledgerNodes_mPrimeEvents, agrees])

/-- **The M integer argument is exactly priced by its rows.**

The premises say that the spec's system has the M front's dimensions: $m$ record slots in log,
$n$ bits in log and the M layout's $E$ equation slots.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` -/
theorem mIntegerArgument_exactlyPricedBy (front : FrontShape) (system : IntegerSystem)
    (logRecords : system.logRecords = front.plan.logSlots)
    (logBits : system.logBits = front.plan.logBits)
    (equations : system.equationCount = front.equations) :
    ExactlyPricedBy (lift front.arithmeticEvents) (Integer.modularFrontProtocolSpec system) :=
  nodeCount_modularFront system _ (by
    rw [length_ledgerNodes_mArithmeticEvents, IntegerSystem.jointDrawCount, logRecords, logBits,
      equations]
    omega)

/-! ### The whole front -/

/-- **The spec's prime source and integer system give the M front's dimensions.** The prime
source is sampled when the plan's prime is. The integer system has the plan's $m$ and $n$ and
the M layout's $E$. -/
structure MAgrees (front : FrontShape) (source : PrimeSource) (system : IntegerSystem) :
    Prop where
  /-- Both sample the prime, or neither does. -/
  prime : primeDraws front.plan.prime = sourceDraws source
  /-- The record slots, in log. -/
  logRecords : system.logRecords = front.plan.logSlots
  /-- The bits, in log. -/
  logBits : system.logBits = front.plan.logBits
  /-- The equation slots of the M layout. -/
  equations : system.equationCount = front.equations

/-- **The spec's inputs are the M front's.** The prime source and the integer system give its
dimensions (`MAgrees`), and the exponent schedule is the plan's forest.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
structure MFrontAgrees (front : FrontShape) (source : PrimeSource) (system : IntegerSystem)
    (schedule : ExponentSchedule system.logBits) : Prop extends MAgrees front source system where
  /-- The plan's forest is the schedule. -/
  forest : front.plan.toExponentSchedule = some (logBits ▸ schedule)

/-- **The M front, with the forest alone, is exactly priced by its rows.** The four phases are
priced in order, and the spec runs the same four parts in that order.

* `xbigint` and `reserved` say that the front is the M front.
* `lone` says that the forest runs alone: no Keccak GKR, or no forest layer.
* `agrees` says that the spec's inputs are the M front's.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem mFront_exactlyPricedBy (full : FullShape) {bridge : BridgePlan} (front : FrontShape)
    (xbigint : full.xbigint = false) (reserved : full.base.m = .reserved bridge front)
    (lone : full.keccak = none ∨ Ledger.Full.forestLayers front = 0)
    (source : PrimeSource) (system : IntegerSystem) (schedule : ExponentSchedule system.logBits)
    (sources : LeafSources) (agrees : MFrontAgrees front source system schedule) :
    ExactlyPricedBy full.frontEvents
      (Integer.fullBitzFrontProtocolSpec source system schedule sources) := by
  have forestRows : FullShape.frontForestRows full front = lift front.exponentEvents := by
    unfold FullShape.frontForestRows
    rcases lone with none | flat
    · rw [none]
    · split
      · simp [flat]
      · rfl
  rw [FullShape.mFrontEvents_eq full front xbigint reserved, forestRows,
    List.append_assoc (lift front.primeEvents ++ lift front.arithmeticEvents)]
  exact ((mPrime_exactlyPricedBy front source agrees.prime).append fun _ =>
    mIntegerArgument_exactlyPricedBy front system agrees.logRecords agrees.logBits
      agrees.equations).append fun _ =>
    (auxiliaryCommit_exactlyPricedBy front schedule schedule.hasAuxiliary).append
      fun _ => forest_exactlyPricedBy front schedule sources (by
        rw [agrees.forest, Option.map_some, forestDraws_cast])

/-- **The M front is exactly priced by its rows, with the Keccak GKR in shared ticks.** This is
`mFront_exactlyPricedBy` without the assumption that the forest runs alone. With Keccak and a
forest layer, the spec's forest part is the shared run of the ticks `shared`.

* `xbigint` and `reserved` say that the front is the M front.
* `forest` says that the plan's forest has the schedule `schedule`.
* `agrees` says that the prime source and the integer system give the M front's dimensions.
* `points` is needed: a product point set with one element draws nothing.
* `priced` prices the shared ticks; `mWholeFront_mergedTicks_exactlyPricedBy` discharges it.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem mWholeFront_exactlyPricedBy (params : Params F128)
    (shared : ℕ → ℕ → OracleProtocolSpec) (full : FullShape) {bridge : BridgePlan}
    (front : FrontShape) (xbigint : full.xbigint = false)
    (reserved : full.base.m = .reserved bridge front)
    (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule)
    (source : PrimeSource) (system : IntegerSystem) (sources : LeafSources)
    (agrees : MAgrees front source system) (points : 1 < params.productPoints.card)
    (priced : ∀ shape, full.keccak = some shape → SharedTickPriced schedule shape shared) :
    ExactlyPricedBy full.frontEvents
      (wholeFrontProtocolSpec params shared full.keccak source system schedule sources) := by
  rw [FullShape.mFrontEvents_eq full front xbigint reserved,
    List.append_assoc (lift front.primeEvents ++ lift front.arithmeticEvents)]
  exact ((mPrime_exactlyPricedBy front source agrees.prime).append fun _ =>
    mIntegerArgument_exactlyPricedBy front system agrees.logRecords agrees.logBits
      agrees.equations).append fun _ =>
    (auxiliaryCommit_exactlyPricedBy front schedule schedule.hasAuxiliary).append
      fun _ => frontForest_exactlyPricedBy params shared full front schedule forest sources points
        priced

/-- **The M front with merged shared ticks is exactly priced by its rows.** This is
`mWholeFront_exactlyPricedBy` with the verifier's shared ticks, the merged ticks `mergedTicks`
of the occupied Keccak shape `keccak`, for any pairing `index` of ticks with GKR layers.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem mWholeFront_mergedTicks_exactlyPricedBy {X : Type} {J : OracleBundle}
    (params : Params F128) [SampleableType params.productPoints] (full : FullShape)
    {bridge : BridgePlan} (front : FrontShape) (xbigint : full.xbigint = false)
    (reserved : full.base.m = .reserved bridge front)
    (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule)
    (source : PrimeSource) (system : IntegerSystem) (sources : LeafSources)
    (agrees : MAgrees front source system) (points : 1 < params.productPoints.card)
    (keccak : KeccakShape) (keccakOn : full.keccak = some keccak)
    (route : OracleMap J (Piop.Keccak.keccakTables (gkrShape keccak) F128))
    (steps : ∀ bitz, Integer.BitzLayerSteps J X schedule bitz)
    (index : ℕ → Fin (gkrShape keccak).depth) :
    ExactlyPricedBy full.frontEvents
      (wholeFrontProtocolSpec params (mergedTicks params schedule keccak route steps index)
        full.keccak source system schedule sources) :=
  mWholeFront_exactlyPricedBy params _ full front xbigint reserved schedule forest source system
    sources agrees points fun shape on => by
      obtain rfl := Option.some.inj (on.symm.trans keccakOn)
      exact mergedTicks_sharedTickPriced params schedule _ route steps index

end BinaryJoltQed.Piop.Composition.Full
