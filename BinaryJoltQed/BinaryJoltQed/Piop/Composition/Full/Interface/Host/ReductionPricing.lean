import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.SharedTickDraws
import BinaryJoltQed.Piop.Composition.Full.Interface.PathBound
import BinaryJoltQed.Piop.Reduce.Cycles.Proofs.PathError

/-!
# The ledger rows of the cycle reduction against its protocol

Rust's cycle reduction `reduce.cycles` draws the native coefficients, then one coefficient per
family claim, group by group in the order of the draw schedule, then the host batch: the batching
coefficients and one challenge per Sum-check round. The ledger has one row for the native
coefficients, one row per family group with a claim (`FullShape.familyEvents`), one for the
batching and one per round (`FullShape.reductionEvents`).

The protocol of the stage, `Reduce.Cycles.reduceCyclesProtocolSpec`, draws the native and the
family coefficients as one challenge (`MemberCoefficients`). Rust sends no prover message between
these draws, and each is a plain transcript draw with no grinding nonce. So the joint challenge
is the concatenation of the draws of the native row and of the family rows: it takes
$1 + f$ rows, where $f$ counts the family groups with a claim
(`length_ledgerNodes_reductionLeadEvents`).

`ExactlyPricedBy` gives each priced draw one row. `JointlyPricedBy lead rest` extends it to a
first challenge that takes all the rows of `lead`, with `rest` pricing the continuation exactly;
for one row it is `ExactlyPricedBy` (`JointlyPricedBy.exactlyPricedBy`). The joint challenge's
error is the sum of the errors of the `lead` rows (`jointError`), and on every path the errors
sum to at most the ledger total of `lead ++ rest` (`sum_jointError_le`), as `ledgerError` does
under `ExactlyPricedBy`. The rows of the cycle reduction price the stage in this sense at every
shape, whatever the family groups (`reductionEvents_jointlyPricedBy`), and the round error of the
stage's joint challenge is at most its joint error (`reduceCyclesRoundError_root_le`).

The statements read the ledger shape's family claim counts. The only link to the protocol's
parameters is the trace length: the admitted $\log T$ is the ledger shape's.

## Main definitions

* `JointlyPricedBy`: a first challenge takes several consecutive rows, and the rest of the
  protocol is priced exactly.
* `jointError`: the error of each challenge under a joint first draw.
* `reductionFamilyCounts`: the claim counts of the family groups, in Rust's draw order.
* `reductionLeadEvents`, `reductionHostEvents`: the rows of the joint challenge and of the host
  batch of the cycle reduction.

## Main results

* `sum_jointError_le`: on every path the errors sum to at most the ledger total.
* `length_ledgerNodes_reductionLeadEvents`: the joint challenge of the cycle reduction takes
  $1 + f$ rows.
* `reductionEvents_jointlyPricedBy`: the rows of the cycle reduction price the stage at every
  shape.
* `reduceCyclesRoundError_root_le`: the stage's error of the joint challenge is at most the sum of
  the errors of its rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger.Full (FullShape lift gammaEvents)
open Reduce.Cycles (TableView BatchShape MemberCoefficients reduceCyclesProtocolSpec
  reduceCyclesRoundError nativeShape familyShapes)
open scoped ENNReal
open private Reduce.Cycles.cycle_host_rounds from
  BinaryJoltQed.Piop.Reduce.Cycles.Proofs.PathError

/-! ### Joint draws -/

section Joint

variable {lead rest : List Ledger.Full.Event} {A : Type} {q : OracleProtocolSpec}

/-- **A first challenge takes several consecutive rows, and the rest of the protocol is priced
exactly.** The protocol draws `A`, then runs `q`. The challenge takes every node of `lead`: the
verifier draws the rows of `lead` one after another, with no prover message between them, and
the challenge is their values together. The rows `rest` price `q` exactly, so a segment that
follows starts right after `lead ++ rest`. -/
structure JointlyPricedBy (lead rest : List Ledger.Full.Event) (A : Type)
    (q : OracleProtocolSpec) : Prop where
  /-- The joint challenge has more than one value, so it is a priced draw. -/
  priced : ¬ Subsingleton A
  /-- The joint challenge takes at least one row. -/
  nonempty : ledgerNodes lead ≠ []
  /-- The rows after the joint challenge price the rest of the protocol exactly. -/
  rest : ExactlyPricedBy rest q

/-- **A joint draw of one row is a priced draw.** When `lead` has one node, the rows
`lead ++ rest` price the protocol exactly. -/
theorem JointlyPricedBy.exactlyPricedBy (h : JointlyPricedBy lead rest A q)
    (one : (ledgerNodes lead).length = 1) :
    ExactlyPricedBy (lead ++ rest) (OracleProtocolSpec.challenge A q) :=
  ExactlyPricedBy.challenge (by rw [one, drawWidth_challenge, ite_eq_right h.priced]) h.rest

/-- **The error of each challenge under a joint first draw.** The joint challenge takes the sum
of the errors of the `lead` rows. Each later challenge takes the error of its row of `rest`, as
in `ledgerError`. -/
def jointError (lead rest : List Ledger.Full.Event) (A : Type) (q : OracleProtocolSpec) :
    ChallengeNode oracleRoles (OracleProtocolSpec.challenge A q) → ℝ≥0∞
  | ⟨.inl _, _⟩ => ((ledgerNodes lead).map (·.charge.error)).sum
  | ⟨.inr ⟨_, n⟩, own⟩ => ledgerError rest q ⟨n, own⟩

/-- **On every path of a jointly priced protocol the errors sum to at most the ledger total.**
The joint challenge counts the errors of all its rows, and the later challenges are priced by
`rest` as in `sum_ledgerError_le`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem sum_jointError_le (h : JointlyPricedBy lead rest A q)
    (path : FreeM.Path (OracleProtocolSpec.challenge A q)) :
    ∑ n ∈ challengeNodesOn oracleRoles _ path, jointError lead rest A q n ≤
      ((ledgerNodes (lead ++ rest)).map (·.charge.error)).sum := by
  obtain ⟨a, path⟩ := path
  rw [sum_challengeNodesOn_receiver rfl, ledgerNodes_append, List.map_append, List.sum_append]
  exact add_le_add le_rfl (sum_ledgerError_le h.rest.priced path)

end Joint

/-! ### The draws of the stage -/

section Draws

variable {admitted : Verifier.Admitted} {O : OracleBundle}

/-- The member coefficients have more than one value: their first part is five field elements. -/
theorem not_subsingleton_memberCoefficients (shape : BatchShape admitted) :
    ¬ Subsingleton (MemberCoefficients shape) := by
  rintro ⟨single⟩
  have first := congrFun (congrArg Prod.fst (single (0, 0, 0, 0, 0) (1, 0, 0, 0, 0))) 0
  exact zero_ne_one first

/-- **Every path of the host batch of the cycle reduction takes $\log T + 1$ priced draws.** The
batching coefficients are one Lean challenge, which groups Rust's consecutive draws of one
coefficient per member, and each of the $\log T$ rounds draws one field element. The trace column
values and the members' output claims are prover messages.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream`,
`crates/binary-jolt-verifier/src/stages/engine.rs:724-728` (the batching draws) -/
theorem reduceCyclesHost_pricedByNodeCount (view : TableView admitted O)
    (shape : BatchShape admitted) :
    PricedByNodeCount (admitted.logT + 1)
      ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
        fun _ => OracleProtocolSpec.done) := by
  have batching : ¬ Subsingleton (Fin ((nativeShape view shape).claimCount +
      (familyShapes view shape).length) → F128) := fun single => by
    have zero := (subsingleton_vector_iff F128 _).1 single
    simp only [nativeShape] at zero
    omega
  let native := nativeShape view shape
  let members := familyShapes view shape
  have terminal : PricedByNodeCount 0 (Hosted.hostTerminalProtocolSpec native members) :=
    PricedByNodeCount.message fun _ => PricedByNodeCount.message fun _ => PricedByNodeCount.done
  have rounds : PricedByNodeCount (Hosted.hostRounds native members + 0)
      (FreeM.append (Hosted.hostRoundsProtocolSpec native members) fun _ =>
        Hosted.hostTerminalProtocolSpec native members) :=
    PricedByNodeCount.append (scheduledRounds_pricedByNodeCount _ _ _) fun _ => terminal
  have host : PricedByNodeCount (0 + 1 + (Hosted.hostRounds native members + 0))
      (Hosted.hostProtocolSpec native members) :=
    PricedByNodeCount.append (PricedByNodeCount.challenge batching PricedByNodeCount.done)
      fun _ => rounds
  have count : 0 + 1 + (Hosted.hostRounds native members + 0) + 0 = admitted.logT + 1 := by
    rw [Reduce.Cycles.cycle_host_rounds]
    omega
  rw [← count]
  exact PricedByNodeCount.append (k₂ := 0) host fun _ => PricedByNodeCount.done

end Draws

/-! ### The rows of the stage -/

/-- **The claim counts of the family groups of the cycle reduction**, in Rust's draw order: GF
(kind 1), Keccak (2), M (3), CL (4), Xbigint (6), the crossings (9). A group's count is its tensor
claims plus its deferred claims, and Rust draws one coefficient per claim. Without the family
member there is no group.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::bind` -/
def reductionFamilyCounts (full : FullShape) : List ℕ :=
  if !full.familyReduction then [] else
    full.gfGroups.map (fun group => group.2.1 + group.2.2) ++
      (full.keccak.map (·.familyClaims)).toList ++
      full.integerCarrylessGroups.map (fun group => group.2.1 + group.2.2) ++
      (full.bigint.map (·.familyClaims)).toList ++
      full.straddleGroups.map fun group => group.2.1 + group.2.2

/-- A plain draw of the full ledger has one node, or none when it draws nothing. -/
theorem length_ledgerNodes_fullPlainLinear (site : Ledger.Full.Site) (n : ℕ) :
    (ledgerNodes (Ledger.Full.plainLinear site n)).length = if n = 0 then 0 else 1 := by
  rw [Ledger.Full.plainLinear, ledgerNodes_draw_length site _ rfl, coordinates_group]
  rfl

/-- A count's row: one node for a positive count, none for zero. -/
private theorem row_count (n : ℕ) :
    (if n = 0 then 0 else 1) = [n].countP (· ≠ 0) := by
  by_cases zero : n = 0 <;> simp [zero]

/-- The coefficient rows of a list of family groups have one node per group with a claim. -/
theorem length_ledgerNodes_gammaEvents :
    ∀ groups : List (Ledger.Epoch1.FamilyGroup × ℕ × ℕ),
      (ledgerNodes (lift (gammaEvents groups))).length =
        (groups.map fun group => group.2.1 + group.2.2).countP (· ≠ 0)
  | [] => rfl
  | (family, tensor, deferred) :: groups => by
    change (ledgerNodes (lift (Ledger.Epoch1.plainLinear (.familyGammas family)
      (tensor + deferred) ++ gammaEvents groups))).length = _
    rw [Ledger.Full.lift_append, ledgerNodes_append, List.length_append,
      length_ledgerNodes_plainLinear, length_ledgerNodes_gammaEvents groups, List.map_cons,
      ← List.singleton_append, List.countP_append, row_count, Nat.add_comm]

/-- The coefficient row of an optional family group has one node when the group has a claim. -/
theorem length_ledgerNodes_optionGamma {α : Type} (site : Ledger.Full.Site) (count : α → ℕ) :
    ∀ group : Option α,
      (ledgerNodes ((group.map fun x => Ledger.Full.plainLinear site (count x)).getD [])).length =
        (group.map count).toList.countP (· ≠ 0)
  | none => rfl
  | some x => by
    rw [Option.map_some, Option.getD_some, length_ledgerNodes_fullPlainLinear, row_count]
    rfl

/-- **The family rows have one node per family group with a claim.** -/
theorem length_ledgerNodes_familyEvents (full : FullShape) :
    (ledgerNodes full.familyEvents).length = (reductionFamilyCounts full).countP (· ≠ 0) := by
  unfold FullShape.familyEvents reductionFamilyCounts
  cases full.familyReduction
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ledgerNodes_append,
      List.length_append, List.countP_append, length_ledgerNodes_gammaEvents,
      length_ledgerNodes_optionGamma]

/-- The rounds of the cycle reduction have one node per cycle variable. -/
theorem length_ledgerNodes_reductionRounds (full : FullShape) :
    (ledgerNodes (lift (Ledger.Epoch1.sumcheck ⟨.reduction, .binary, full.base.logT,
      full.base.reduceDegree, full.reductionMembers, [], []⟩))).length = full.base.logT := by
  have total : (Ledger.hostedDegrees full.base.logT full.base.reduceDegree
      full.reductionMembers).length = full.base.logT := by
    unfold FullShape.reductionMembers
    cases full.familyReduction <;> simp [Ledger.hostedDegrees]
  unfold Ledger.Epoch1.sumcheck
  split_ifs with empty
  · rw [← total, List.isEmpty_iff.1 empty]
    rfl
  · simp [ledgerNodes, lift, Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes,
      Ledger.Epoch1.Window.nodes, Ledger.Epoch1.Window.degrees, total]

/-- **The rows of the joint challenge of the cycle reduction**: the native row, then the family
rows. Rust draws the native coefficients, then the coefficients of each family group in the
order of the draw schedule, with no message between them.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`
(the family draws) -/
def reductionLeadEvents (full : FullShape) : List Ledger.Full.Event :=
  lift (Ledger.Epoch1.plainLinear (.challenges .reduction) full.reduceChallenges) ++
    full.familyEvents

/-- **The rows of the host batch of the cycle reduction**: the batching, the Sum-check rounds,
the terminal check and the absorb of the outputs.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
def reductionHostEvents (full : FullShape) : List Ledger.Full.Event :=
  lift (Ledger.Epoch1.plainLinear (.batching .reduction) (4 + full.reductionMembers.length) ++
    Ledger.Epoch1.sumcheck ⟨.reduction, .binary, full.base.logT, full.base.reduceDegree,
      full.reductionMembers, [], []⟩ ++
    Ledger.Epoch1.exit .reduction full.closure)

/-- The rows of the cycle reduction are the rows of its joint challenge, then of its host
batch. -/
theorem reductionEvents_eq (full : FullShape) :
    full.reductionEvents = reductionLeadEvents full ++ reductionHostEvents full :=
  rfl

/-- The native row has one node: the stage draws at least the five column coefficients. -/
theorem reduceChallenges_ne_zero (full : FullShape) : full.reduceChallenges ≠ 0 := by
  unfold FullShape.reduceChallenges
  omega

/-- **The joint challenge of the cycle reduction takes $1 + f$ rows**, where $f$ counts the
family groups with a claim: the native row and one row per such group. -/
theorem length_ledgerNodes_reductionLeadEvents (full : FullShape) :
    (ledgerNodes (reductionLeadEvents full)).length =
      1 + (reductionFamilyCounts full).countP (· ≠ 0) := by
  rw [reductionLeadEvents, ledgerNodes_append, List.length_append, length_ledgerNodes_plainLinear,
    ite_eq_right (reduceChallenges_ne_zero full), length_ledgerNodes_familyEvents]

/-- **The host batch of the cycle reduction has $\log T + 1$ nodes**: the batching row and one
row per round. -/
theorem length_ledgerNodes_reductionHostEvents (full : FullShape) :
    (ledgerNodes (reductionHostEvents full)).length = full.base.logT + 1 := by
  rw [reductionHostEvents, Ledger.Full.lift_append, Ledger.Full.lift_append, ledgerNodes_append,
    ledgerNodes_append, List.length_append, List.length_append, length_ledgerNodes_plainLinear,
    length_ledgerNodes_reductionRounds, ite_eq_right (by omega)]
  change 1 + full.base.logT + 0 = _
  omega

/-! ### Pricing -/

section Pricing

variable {admitted : Verifier.Admitted} {O : OracleBundle} (view : TableView admitted O)
  (shape : BatchShape admitted) (full : FullShape)

/-- **The rows of the cycle reduction price the stage at every shape.** The stage's protocol,
`reduceCyclesProtocolSpec view shape`, is by definition the draw of the member coefficients
followed by the host batch. The member coefficients take the native row and every family row,
whatever the family groups; the host batch is priced exactly by its rows. So the next stage's
draws start right after `full.reductionEvents` (`reductionEvents_eq`). `logT` says that the
ledger shape has the admitted trace length.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`
(the family draws) -/
theorem reductionEvents_jointlyPricedBy (logT : admitted.logT = full.base.logT) :
    JointlyPricedBy (reductionLeadEvents full) (reductionHostEvents full)
      (MemberCoefficients shape)
      ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
        fun _ => OracleProtocolSpec.done) where
  priced := not_subsingleton_memberCoefficients shape
  nonempty := by
    rw [← List.length_pos_iff, length_ledgerNodes_reductionLeadEvents]
    omega
  rest := reduceCyclesHost_pricedByNodeCount view shape _ <| by
    rw [length_ledgerNodes_reductionHostEvents, logT]

/-- The native row of the cycle reduction costs one inverse field size: it draws one linear
group. -/
theorem sum_error_reductionNative (n : ℕ) :
    ((ledgerNodes (lift (Ledger.Epoch1.plainLinear (.challenges .reduction) (n + 1)))).map
      (·.charge.error)).sum = (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  change ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) + 0 = _
  rw [add_zero, Nat.cast_one, one_div]

/-- **The stage's error of the joint challenge is at most the errors of its rows.** The round
error of the member coefficients is $1/|\mathbb{F}|$ (`reduceCyclesRoundError`), the error of
the native row; the family rows only add to the sum. -/
theorem reduceCyclesRoundError_root_le :
    reduceCyclesRoundError view shape ⟨.inl ⟨⟩, rfl⟩ ≤
      jointError (reductionLeadEvents full) (reductionHostEvents full) (MemberCoefficients shape)
        ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
          fun _ => OracleProtocolSpec.done) ⟨.inl ⟨⟩, rfl⟩ := by
  obtain ⟨n, succ⟩ := Nat.exists_eq_succ_of_ne_zero (reduceChallenges_ne_zero full)
  change (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤
    ((ledgerNodes (reductionLeadEvents full)).map (·.charge.error)).sum
  rw [reductionLeadEvents, succ, ledgerNodes_append, List.map_append, List.sum_append,
    sum_error_reductionNative]
  exact le_self_add

end Pricing

end BinaryJoltQed.Piop.Composition.Full
