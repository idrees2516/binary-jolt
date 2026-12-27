import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.Batch
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PricedJoin
import BinaryJoltQed.Piop.Router.Slots.Proofs.Virtual.Security

/-!
# The slot batch after its lane pair, from the epoch-1 prefix

The slot batch with gathers draws the lane pair, then the mix $(a_0, \alpha)$, then runs its 17
rounds (`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`). The mix is
one draw of two coefficients: $a_0$ for the native input claim and a single $\alpha$ that every
gather's share takes (`crates/binary-jolt-verifier/src/stages/engine.rs::verify` draws $a_0$, and
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` draws $\alpha$ once). The rounds
start from $a_0 \cdot \mathrm{input} + \alpha \sum_g v_g$.

Epoch 1 models the mix and the rounds as one script, the prefix
(`Router.Slots.Virtual.prefixProtocol`): it batches the native claim and the gathers' joint value
with independent weights, which are exactly $(a_0, \alpha)$, and runs the prefix rounds. This file
takes the slot rounds of `SlotHandoff` to be the prefix after its mix
(`SlotHandoff.prefixRounds`), and proves the certificate of the batch after the lane pair from
the epoch-1 prefix's soundness. With a closing gather, the ledger's rows of `router.slots` charge
each of the 17 rounds two losses, at least what the prefix charges, so the slot batch's split
soundness holds at those prices.

## Main definitions

* `prefixAfterMix`: the epoch-1 prefix after its mix.
* `Schedule.SlotHandoff.prefixRounds`: the epoch-1 slot rounds after the mix, as the rounds of
  `SlotHandoff`.

## Main results

* `prefixProtocol_eq_bind`, `eval_prefixProtocol`: the epoch-1 prefix is its mix followed by
  `prefixAfterMix`.
* `checked_mapStmt`: a certificate survives a map of the output statement.
* `Schedule.SlotHandoff.prefixRounds_tail`: with the epoch-1 rounds, the batch after the lane
  pair is certified from the gathers' registered sum and the lane test, at the prefix's errors.
* `Schedule.SlotHandoff.prefixRoundError_mix`: those errors charge the mix one loss.
* `prefixRoundError_le`, `nodeError_two_le_routerSlotsRows`: they charge each round at most two
  losses, and with a closing gather the rows of `router.slots` charge each round two losses.
* `Schedule.SlotHandoff.BatchSound.ofPrefixRounds`: the slot batch's split soundness with the
  epoch-1 rounds, at the prices of the rows of `router.slots`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Router.Slots (Checked Errors)
open Verifier.Transcript (F128)
open VirtualOperands (ExitShape)
open Router.Slots (slotsShape)
open Router.Slots.Virtual (Weights RoutedGather VirtualOutput jointShape)
open Integer.Bridge (wordBits)
open Ledger.Full (FullShape)
open scoped ENNReal

open private atExit checkedAt prefixSecure prefixClaims_iff prefix_of_output from
  BinaryJoltQed.Piop.Router.Slots.Proofs.Virtual.Security
open private native_sum native_degree from BinaryJoltQed.Piop.Router.Slots.Proofs.Gathers

/-- **A certificate survives a map of the output statement**: the checks are the same, and the
output test reads the mapped output. -/
theorem checked_mapStmt {O M : OracleBundle} {A A' : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base O) M Unit Unit A p}
    {f : A → A'} {d : O.Data} {state : Prop} {post : A' → M.Data → Prop} {err : Errors p}
    (cert : Checked s d state (fun a data => post (f a) data) err) :
    Checked (s.mapStmt f) d state post err := by
  unfold Checked at cert ⊢
  simpa only [Choreo.eval_mapStmt] using cert

/-- **The epoch-1 prefix after its mix**, at the combined claim `c`: the target
$a_0 v + \alpha \sum_g v_g$ and the weights $(a_0, \alpha)$. The verifier checks the prefix
shape, runs the six word-bit rounds with the joint gather from the target, and then the exit,
port and native rounds (`Router.Slots.Virtual.prefixProtocol` after its batching draw,
`prefixProtocol_eq_bind`).
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def prefixAfterMix {B : OracleBundle} (native : Hosted.NativePart B slotsShape) (logT : ℕ)
    (gathers : List (RoutedGather B)) (exit : ExitShape)
    (c : Hosted.Combined slotsShape [jointShape]) :
    Choreo .oracle (.base B) B Unit Unit (Router.Slots.Virtual.PrefixOutput exit)
      (slotRoundsSpec exit) :=
  Choreo.check "StageClaimSumcheckFailed: prefix-exit"
    (decide (Hosted.PrefixShape slotsShape [jointShape] wordBits))
    ((Hosted.runRounds (O := B)
      (Finset.univ.sup (Hosted.prefixDegreeSchedule slotsShape [jointShape] wordBits))
      (Hosted.prefixDegreeSchedule slotsShape [jointShape] wordBits)
      (Hosted.prefixHeadPolynomial native (Router.Slots.Virtual.jointMembers logT gathers)
        wordBits c.2.1) c.1).bind
      (atExit native logT gathers exit c.2.1))

/-- **The epoch-1 prefix is its batching draw followed by the prefix after the mix.** -/
theorem prefixProtocol_eq_bind {B : OracleBundle} (native : Hosted.NativePart B slotsShape)
    (logT : ℕ) (gathers : List (RoutedGather B)) (exit : ExitShape) :
    Router.Slots.Virtual.prefixProtocol native logT gathers exit = fun claims =>
      (Hosted.drawWeights (O := B) slotsShape [jointShape] claims).bind
        (prefixAfterMix native logT gathers exit) :=
  rfl

/-- **A batching draw followed by a script runs as that script** at the combined claim, on a
transcript that starts with the weights. -/
theorem eval_drawWeights_bind {B M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    (k : Hosted.Combined slotsShape [jointShape] → Choreo .oracle (.base B) M Unit Unit A p)
    (claims mix : Weights) (data : B.Data) (tr : Generic.Transcript oracleRoles p) :
    ((Hosted.drawWeights (O := B) slotsShape [jointShape] claims).bind k).eval data
        ⟨mix, tr⟩ = (k (mix ⬝ᵥ claims, mix, fun _ => ())).eval data tr :=
  Choreo.eval_bind (Hosted.drawWeights (O := B) slotsShape [jointShape] claims) k data
    ⟨mix, ⟨⟩⟩ tr

/-- **The epoch-1 prefix runs as the prefix after the mix** on a transcript that starts with the
mix $(a_0, \alpha)$, at the combined claim. -/
theorem eval_prefixProtocol {B : OracleBundle} (native : Hosted.NativePart B slotsShape)
    (logT : ℕ) (gathers : List (RoutedGather B)) (exit : ExitShape) (claims mix : Weights)
    (data : B.Data) (tr : Generic.Transcript oracleRoles (slotRoundsSpec exit)) :
    (Router.Slots.Virtual.prefixProtocol native logT gathers exit claims).eval data ⟨mix, tr⟩ =
      (prefixAfterMix native logT gathers exit (mix ⬝ᵥ claims, mix, fun _ => ())).eval data tr :=
  eval_drawWeights_bind (prefixAfterMix native logT gathers exit) claims mix data tr

/-- **Every draw of a counted protocol has two values or more.** -/
theorem _root_.BinaryJoltQed.Piop.Composition.Count.not_subsingleton_range
    {p : OracleProtocolSpec} {n : ℕ} (h : Count p n) :
    ∀ c : ChallengeNode oracleRoles p, ¬ Subsingleton ((challengeSpec oracleRoles p).Range c) := by
  induction h with
  | done => exact fun c => (show PEmpty from c.val).elim
  | message _ ih =>
    rintro ⟨root | ⟨x, m⟩, own⟩
    · cases own
    · exact ih x ⟨m, own⟩
  | oracle _ ih =>
    rintro ⟨root | ⟨_, m⟩, own⟩
    · cases own
    · exact ih ⟨m, own⟩
  | @challenge X _ _ _ _ ih =>
    rintro ⟨root | ⟨_, m⟩, own⟩
    · exact not_subsingleton X
    · exact ih ⟨m, own⟩

/-- **Every draw of the epoch-1 prefix errs at most two losses**: the mix at one loss, and each
round, of the joint gather's six or of the native eleven, at its degree, two. -/
theorem prefixRoundError_le (exit : ExitShape)
    (c : ChallengeNode oracleRoles (Router.Slots.Virtual.prefixProtocolSpec exit)) :
    Router.Slots.Virtual.prefixRoundError exit c ≤ Ledger.nodeError 2 := by
  have rounds (bound n : ℕ) (degrees : Fin n → ℕ) (two : ∀ i, degrees i = 2) c :
      Hosted.scheduledRbrError bound (Hosted.degreeLeftOf degrees) n c ≤ Ledger.nodeError 2 := by
    unfold Hosted.scheduledRbrError
    refine Choreo.repeatDownNodes_le n OracleProtocolSpec.done _ _ (fun k _ => ?_)
      (fun _ => zero_le) c
    have left : Hosted.degreeLeftOf degrees k = 2 := by simp [Hosted.degreeLeftOf, k.isLt, two]
    rw [left, codecError_eq]
  have mix : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ Ledger.nodeError 2 := by
    rw [← nodeError_one_eq]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr one_le_two) _
  unfold Router.Slots.Virtual.prefixRoundError
  apply combineDraw_le
  · exact fun _ => mix
  intro _ c
  apply combineDraw_le
  · exact rounds _ _ _ Router.Slots.Virtual.prefixDegreeSchedule_joint
  intro _ c
  apply combineDraw_le
  · exact fun _ => zero_le
  intro _ c
  apply combineDraw_le
  · exact rounds _ _ _ fun _ => native_degree
  · exact fun _ _ => zero_le

/-- **With a closing gather, the rows of `router.slots` charge two losses at each round**: they
are the 17 slot rounds, each of degree two, the six that host the joint gather included. -/
theorem routerSlotsRows_errors_of_closing (full : FullShape)
    (closing : full.base.gathered = true) :
    (ledgerNodes (FullShape.routerSlotsRows full)).map (·.charge.error) =
      List.replicate 17 (Ledger.nodeError 2) := by
  simp only [FullShape.routerSlotsRows, closing, ↓reduceIte, List.nil_append]
  cases full.slotPrefix <;> rfl

/-- **With a closing gather, each draw of the slot rounds is charged two losses or more.** -/
theorem nodeError_two_le_routerSlotsRows (full : FullShape)
    (closing : full.base.gathered = true) (exit : ExitShape)
    (c : ChallengeNode oracleRoles (slotRoundsSpec exit)) :
    Ledger.nodeError 2 ≤ ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec exit) c := by
  unfold ledgerError
  rw [ite_eq_right ((count_slotRoundsSpec exit).not_subsingleton_range c), ← List.getElem?_map,
    routerSlotsRows_errors_of_closing full closing, List.getElem?_replicate]
  split <;> simp

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type} {d : CycleJoinStage I B σ}

namespace SlotHandoff

/-- **The epoch-1 slot rounds after the mix.** At the outer output `y`, the gather draw
$(\sigma, \lambda)$, the lane pair and the mix $(a_0, \alpha)$: the rest after the mix of the
epoch-1 prefix (`prefixAfterMix`) on the native part at the lane pair and
the gathers `gathersOf y sigma lambdas`, from the native claim and the gathers' joint value. Its
output is the batch's output (`Router.Slots.Virtual.virtualOutput`), read into the output of the
step before the join by `toPre`.

* `routing`, `inputOf` and `exit` are the batch's routing, native input and exit shape.
* `gathersOf y sigma lambdas` are the gathers that close the slot inputs, at the gather draw.

`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def prefixRounds (routing : Router.Slots.NativeRouting ⟨d.view.logT⟩ B)
    (inputOf : d.host.Outer → Router.Slots.Input ⟨d.view.logT⟩) (exit : ExitShape)
    (gathersOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      List (RoutedGather B))
    (toPre : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      VirtualOutput ⟨d.view.logT⟩ exit → d.link.Pre)
    (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128) (lambdas : Fin 5 → F128)
    (lanes : Fin 2 → F128) (mix : Weights) :
    Choreo .oracle (.base B) B Unit Unit d.link.Pre (slotRoundsSpec exit) :=
  (prefixAfterMix (Router.Slots.slotsNative routing (inputOf y) lanes) d.view.logT
    (gathersOf y sigma lambdas) exit
    (mix ⬝ᵥ Router.Slots.Virtual.prefixClaims (inputOf y) lanes (gathersOf y sigma lambdas), mix,
      fun _ => ())).mapStmt fun out =>
    toPre y sigma lambdas
      (Router.Slots.Virtual.virtualOutput (inputOf y) lanes (gathersOf y sigma lambdas) out)

variable {h : SlotHandoff d} {data : B.Data}
  {gathersOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    List (RoutedGather B)}
  {toPre : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    VirtualOutput ⟨d.view.logT⟩ h.exit → d.link.Pre}

/-- **The batch after the lane pair is certified, with the epoch-1 rounds.** If the handoff's
rounds are the epoch-1 prefix after its mix (`rounds_eq`), the mix and the rounds are certified
from the gathered part and the lane test, at the prefix's errors.

Why each premise is there:
* `sums`, `terminal`: the batch's identity and its final check, so that the lane test is the
  native claim of the prefix (`Router.Slots.NativeRouting.SumsToClaim`,
  `Router.Slots.NativeRouting.FinalValueMatches`).
* `registered`: the gathers' registered sum (their joint value is the sum of the joint gather
  polynomial over the word-bit cube) gives the gathered part.
* `post_output`: the end condition at a stored output gives the batch's output language: the
  folds are true and the gather residual is $\alpha$ times the joint polynomial at
  $r_{\mathrm{bit}}$.

`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` -/
theorem prefixRounds_tail
    (rounds_eq : h.rounds = prefixRounds h.routing h.inputOf h.exit gathersOf toPre)
    (sums : h.routing.SumsToClaim) (terminal : h.routing.FinalValueMatches)
    {gathered : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
    (registered : ∀ y sigma lambdas, Router.Slots.Virtual.RegisteredSum d.view.logT
      (gathersOf y sigma lambdas) (Router.Slots.Virtual.jointValue (gathersOf y sigma lambdas))
      data → gathered y sigma lambdas)
    {post : d.link.Pre → B.Data → Prop}
    (post_output : ∀ y sigma lambdas out data', post (toPre y sigma lambdas out) data' →
      (out, data') ∈ Router.Slots.Virtual.outputLanguage h.routing (gathersOf y sigma lambdas)
        h.exit)
    (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128) (lambdas : Fin 5 → F128)
    (lanes : Fin 2 → F128) :
    Checked (h.afterLanesScript y sigma lambdas lanes) data
      (gathered y sigma lambdas ∧ h.LaneTest data y lanes) post
      (Router.Slots.Virtual.prefixRoundError h.exit) := by
  have sound := (prefixSecure (Router.Slots.slotsNative h.routing (h.inputOf y) lanes)
    (Router.Slots.slotsNative_terms_agree _ B h.routing terminal (h.inputOf y) lanes) d.view.logT
    (gathersOf y sigma lambdas) h.exit).sound
  have start (held : (Router.Slots.Virtual.prefixClaims (h.inputOf y) lanes
      (gathersOf y sigma lambdas), data) ∈ Hosted.hostInputLanguage
        (Router.Slots.slotsNative h.routing (h.inputOf y) lanes)
        (Router.Slots.Virtual.jointMembers d.view.logT (gathersOf y sigma lambdas))) :
      gathered y sigma lambdas ∧ h.LaneTest data y lanes := by
    obtain ⟨claim, joint⟩ :=
      (prefixClaims_iff h.routing (gathersOf y sigma lambdas) (h.inputOf y) lanes data).mp held
    exact ⟨registered y sigma lambdas joint,
      claim.trans (native_sum h.routing sums terminal (h.inputOf y) data lanes)⟩
  have mapped := checked_mapStmt (f := fun out => toPre y sigma lambdas
    (Router.Slots.Virtual.virtualOutput (h.inputOf y) lanes (gathersOf y sigma lambdas) out))
    (post := post) ((checkedAt (Router.Slots.Virtual.prefixClaims (h.inputOf y) lanes
      (gathersOf y sigma lambdas)) data sound id).weaken start
      fun out data' held => prefix_of_output h.routing (gathersOf y sigma lambdas) h.exit
        (h.inputOf y) lanes out data' (post_output y sigma lambdas _ data' held))
  refine Checked.of_eval (fun tr => ?_) mapped
  obtain ⟨mix, tr⟩ := tr
  change _ = (h.rounds y sigma lambdas lanes mix).eval data tr
  rw [rounds_eq, prefixRounds, Choreo.eval_mapStmt, Choreo.eval_mapStmt, eval_prefixProtocol]

/-- **The prefix's errors charge the mix one loss**: its batching draw of $(a_0, \alpha)$ errs at
$1/|\mathbb{F}_{2^{128}}|$, the independent generator's error.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` -/
theorem prefixRoundError_mix (exit : ExitShape) :
    (Router.Slots.Virtual.prefixRoundError exit :
        Errors (OracleProtocolSpec.challenge Weights (slotRoundsSpec exit))) ⟨.inl ⟨⟩, rfl⟩ ≤
      Ledger.nodeError 1 := by
  change (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞)
  rw [Nat.cast_one, one_div]

/-- **The slot batch's split soundness with the epoch-1 rounds**, at the prices of the rows of
`router.slots` when a gather closes the slot inputs. The batch after the lane pair is certified
by `prefixRounds_tail`. The prefix charges the mix one loss (`prefixRoundError_mix`) and each
round at most two losses, which its row charges (`prefixRoundError_le`,
`nodeError_two_le_routerSlotsRows`). The premises are those of `prefixRounds_tail`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def BatchSound.ofPrefixRounds (full : FullShape) (closing : full.base.gathered = true)
    (rounds_eq : h.rounds = prefixRounds h.routing h.inputOf h.exit gathersOf toPre)
    (sums : h.routing.SumsToClaim) (terminal : h.routing.FinalValueMatches)
    {gathered : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
    (registered : ∀ y sigma lambdas, Router.Slots.Virtual.RegisteredSum d.view.logT
      (gathersOf y sigma lambdas) (Router.Slots.Virtual.jointValue (gathersOf y sigma lambdas))
      data → gathered y sigma lambdas)
    {post : d.link.Pre → B.Data → Prop}
    (post_output : ∀ y sigma lambdas out data', post (toPre y sigma lambdas out) data' →
      (out, data') ∈ Router.Slots.Virtual.outputLanguage h.routing (gathersOf y sigma lambdas)
        h.exit) :
    h.BatchSound data gathered (fun y _ _ => h.NativeClaimsHold data y) post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec h.exit)) :=
  BatchSound.ofLaneTest (prefixRounds_tail rounds_eq sums terminal registered post_output)
    (prefixRoundError_mix h.exit) fun _ c =>
      (prefixRoundError_le h.exit _).trans (nodeError_two_le_routerSlotsRows full closing h.exit c)

end SlotHandoff

end Schedule

end BinaryJoltQed.Piop.Composition.Full
