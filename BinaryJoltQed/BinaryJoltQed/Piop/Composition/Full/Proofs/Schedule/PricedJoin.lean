import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.CycleJoinPricing

/-!
# The ledger's rows of `router.cycles` price the configured join

The configured cycle join draws, in order: the vector of link challenges when a link phase is
present, the batching coefficients, and one challenge per Sum-check round of degree five. Its
round-by-round error is the link phase's error at the link draw, $1/q$ at the batching draw and
$5/q$ at each round (`Router.Cycles.configuredRoundError`). The ledger's rows of `router.cycles`
(`FullShape.routerCyclesRows`) have one node for each of these draws, in the same order: the link
draw at the loss of the link groups, the batching draw at loss one and the rounds at degree five.
Their absorbs and checks have no node. So the rows price the join exactly, and each row charges at
least the join's error at its draw, once the join has the ledger's dimensions (`CycleShapeMatch`).

A price bound for protocols run one after another (`ChargedBelow.append`) reduces this to each
part: a draw in front (`ChargedBelow.challenge`), a prover message in front
(`ChargedBelow.message`) and the rounds (`cycleRounds_charged`).

## Main definitions

* `ChargedBelow`: each challenge's error is at most the price of its ledger row.
* `CycleShapeMatch`: the configured join has the dimensions of the ledger's cycle stage.

## Main results

* `ChargedBelow.append`: price bounds of two parts give the bound of the protocols run one after
  another.
* `cycleWindow_errors`: the ledger prices each cycle round at degree five.
* `FullShape.routerCyclesRows_priceJoin`: the ledger's rows of `router.cycles` price the
  configured join (`CycleRowsPriceJoin`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Router.Slots (Errors)
open scoped ENNReal NNReal

/-! ### Errors below the ledger's prices -/

/-- **Each challenge's error is at most the price of its ledger row.** -/
def ChargedBelow (events : List Ledger.Full.Event) (p : OracleProtocolSpec) (err : Errors p) :
    Prop :=
  ∀ c, err c ≤ ledgerError events p c

/-- A node of the first protocol takes the first family's value in a combined family. -/
theorem combineDraw_of_split_left :
    (p : OracleProtocolSpec) → (q : FreeM.Path p → OracleProtocolSpec) →
    (ε₁ : Errors p) → (ε₂ : (path : FreeM.Path p) → Errors (q path)) →
    (n : ChallengeNode oracleRoles (p.append q)) → (m : ChallengeNode oracleRoles p) →
    Node.appendSplit p q n.1 = .inl m.1 →
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q ε₁ ε₂ n = ε₁ m
  | .pure _, _, _, _, _, m, _ => m.1.elim
  | .liftBind _ _, _, _, _, ⟨.inl _, _⟩, ⟨_, _⟩, split => by
    cases split
    rfl
  | .liftBind _ next, q, ε₁, ε₂, ⟨.inr ⟨b, c⟩, h⟩, ⟨m, hm⟩, split => by
    rcases inner : Node.appendSplit (next b) (fun path => q ⟨b, path⟩) c with m' | ⟨path', m'⟩
    · simp only [Node.appendSplit, inner] at split
      cases Sum.inl.inj split
      exact combineDraw_of_split_left (next b) (fun path => q ⟨b, path⟩) _ _ ⟨c, h⟩ ⟨m', hm⟩
        inner
    · simp only [Node.appendSplit, inner, reduceCtorEq] at split

/-- A node of a protocol that follows takes the second family's value in a combined family. -/
theorem combineDraw_of_split_right :
    (p : OracleProtocolSpec) → (q : FreeM.Path p → OracleProtocolSpec) →
    (ε₁ : Errors p) → (ε₂ : (path : FreeM.Path p) → Errors (q path)) →
    (n : ChallengeNode oracleRoles (p.append q)) → (path : FreeM.Path p) →
    (m : ChallengeNode oracleRoles (q path)) →
    Node.appendSplit p q n.1 = .inr ⟨path, m.1⟩ →
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q ε₁ ε₂ n = ε₂ path m
  | .pure _, _, _, _, ⟨_, _⟩, ⟨⟩, ⟨_, _⟩, split => by
    cases split
    rfl
  | .liftBind _ _, _, _, _, ⟨.inl _, _⟩, _, _, split => by
    simp only [Node.appendSplit, reduceCtorEq] at split
  | .liftBind _ next, q, ε₁, ε₂, ⟨.inr ⟨b, c⟩, h⟩, ⟨b', path⟩, ⟨m, hm⟩, split => by
    rcases inner : Node.appendSplit (next b) (fun path => q ⟨b, path⟩) c with m' | ⟨path', m'⟩
    · simp only [Node.appendSplit, inner, reduceCtorEq] at split
    · simp only [Node.appendSplit, inner, Sum.inr.injEq] at split
      obtain ⟨⟨⟩, ⟨⟩⟩ := split
      exact combineDraw_of_split_right (next b) (fun path => q ⟨b, path⟩) _ _ ⟨c, h⟩ path'
        ⟨m', hm⟩ inner

/-- **Errors below the prices of two parts are below the prices of the protocols run one after
another.** The first part uses exactly its rows, so the second part's draws read the rows after
them. -/
theorem ChargedBelow.append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec} {ε₁ : Errors p}
    {ε₂ : (path : FreeM.Path p) → Errors (q path)} (first : ExactlyPricedBy e₁ p)
    (h₁ : ChargedBelow e₁ p ε₁) (h₂ : ∀ path, ChargedBelow e₂ (q path) (ε₂ path)) :
    ChargedBelow (e₁ ++ e₂) (p.append q)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q ε₁ ε₂) := by
  intro n
  rcases split : Node.appendSplit p q n.1 with m | ⟨path, m⟩
  · let c : ChallengeNode oracleRoles p := ⟨m, owner_of_split_left n split⟩
    rw [combineDraw_of_split_left p q ε₁ ε₂ n c split,
      ledgerError_append_left first.priced n c split]
    exact h₁ c
  · let c : ChallengeNode oracleRoles (q path) := ⟨m, owner_of_split_right n split⟩
    rw [combineDraw_of_split_right p q ε₁ ε₂ n path c split,
      ledgerError_append_right first.exact n path c split]
    exact h₂ path c

/-- A protocol without challenges charges nothing. -/
theorem ChargedBelow.of_isEmpty {e : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (empty : IsEmpty (ChallengeNode oracleRoles p)) (err : Errors p) : ChargedBelow e p err :=
  fun c => (empty.false c).elim

/-- A prover message, then nothing, has no challenge. -/
theorem isEmpty_challengeNode_message_done (X : Type) :
    IsEmpty (ChallengeNode oracleRoles
      (OracleProtocolSpec.message X fun _ => OracleProtocolSpec.done)) := by
  refine ⟨fun ⟨n, own⟩ => ?_⟩
  rcases n with root | ⟨_, m⟩
  · cases own
  · exact m.elim

/-- **Errors depend only on the prices of the nodes.** Rows whose nodes have the same prices in
the same order give every challenge the same price. -/
theorem ledgerError_of_errors_eq {e e' : List Ledger.Full.Event} (p : OracleProtocolSpec)
    (same : (ledgerNodes e).map (·.charge.error) = (ledgerNodes e').map (·.charge.error)) :
    ledgerError e p = ledgerError e' p := by
  funext c
  unfold ledgerError
  rw [← List.getElem?_map, ← List.getElem?_map, same]

/-- A challenge in front, with a constant error: the first row prices it. -/
theorem ChargedBelow.challenge {C : Type} {rest : OracleProtocolSpec} {e : List Ledger.Full.Event}
    {ε : ℝ≥0∞} (noRest : IsEmpty (ChallengeNode oracleRoles rest))
    (head : ¬ Subsingleton C → ∃ node ∈ (ledgerNodes e)[0]?, ε ≤ node.charge.error)
    (single : Subsingleton C → ε = 0) :
    ChargedBelow e (OracleProtocolSpec.challenge C rest) (fun _ => ε) := by
  rintro ⟨n, own⟩
  rcases n with root | ⟨_, m⟩
  · by_cases many : Subsingleton C
    · rw [single many]
      exact bot_le
    · obtain ⟨node, mem, le⟩ := head many
      unfold ledgerError
      rw [ite_eq_right (show ¬ Subsingleton ((challengeSpec oracleRoles
        (OracleProtocolSpec.challenge C rest)).Range ⟨.inl root, own⟩) from many)]
      change ε ≤ (((ledgerNodes e)[0]?).map (·.charge.error)).getD ⊤
      rw [Option.mem_def.1 mem]
      exact le
  · exact (noRest.false ⟨m, own⟩).elim

/-- A prover message in front, with a constant error: it takes no row. -/
theorem ChargedBelow.message {X : Type} {rest : X → OracleProtocolSpec}
    {e : List Ledger.Full.Event} {ε : ℝ≥0∞} (h : ∀ x, ChargedBelow e (rest x) (fun _ => ε)) :
    ChargedBelow e (OracleProtocolSpec.message X rest) (fun _ => ε) := by
  rintro ⟨n, own⟩
  rcases n with root | ⟨x, m⟩
  · cases own
  · have idx : challengeIndex oracleRoles (OracleProtocolSpec.message X rest) (.inr ⟨x, m⟩) =
        challengeIndex oracleRoles (rest x) m := by
      change drawWidth oracleRoles (OraclePos.message X) + _ = _
      rw [drawWidth_message, Nat.zero_add]
    refine (h x ⟨m, own⟩).trans_eq ?_
    unfold ledgerError
    dsimp only
    rw [idx]
    rfl

/-! ### The rows of the cycle stage -/

open Ledger (nodeError phaseLoss hostedDegrees)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (FullShape lift)
open Router.Cycles (LinkPhase quinticCodec)
open BinaryJoltQed.Piop.Binary (CycleStage)

/-- A loss of one is one over the field size. -/
theorem nodeError_one_eq : nodeError 1 = (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  change ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) = _
  rw [Nat.cast_one, one_div]

/-- A Sum-check codec of degree `d` charges `nodeError d` at each round. -/
theorem codecError_eq (d : ℕ) :
    (((d : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) = nodeError d := by
  rw [ENNReal.coe_div (by simp : (Fintype.card F128 : ℝ≥0) ≠ 0), ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  rfl

/-- A max fold whose terms are at most its start value is its start value. -/
theorem foldr_max_of_le {α : Type} (f : α → ℕ) (init : ℕ) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ init) → l.foldr (fun x c => max (f x) c) init = init
  | [], _ => rfl
  | x :: l, h => by
    rw [List.foldr_cons, foldr_max_of_le f init l fun y mem => h y (List.mem_cons_of_mem x mem)]
    exact max_eq_right (h x List.mem_cons_self)

/-- **Hosted members of a lower degree over the native window leave the native degrees.** -/
theorem hostedDegrees_replicate (rounds degree d k : ℕ) (low : d ≤ degree) (pos : 1 ≤ degree) :
    hostedDegrees rounds degree (List.replicate k (List.replicate rounds d)) =
      List.replicate rounds degree := by
  have total : (List.replicate k (List.replicate rounds d)).foldr
      (fun degrees longest => max degrees.length longest) rounds = rounds :=
    foldr_max_of_le List.length rounds _ fun x mem => by
      rw [List.eq_of_mem_replicate mem, List.length_replicate]
  unfold hostedDegrees
  dsimp only
  rw [total]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_ofFn, List.getElem_replicate]
  have native : Hosted.paddedDegree rounds rounds (fun _ => degree) i = degree := by
    unfold Hosted.paddedDegree
    split_ifs with window
    · rfl
    · simp only [List.length_ofFn] at hi
      omega
  rw [native]
  refine foldr_max_of_le _ degree _ fun x mem => ?_
  rw [List.eq_of_mem_replicate mem]
  unfold Hosted.paddedDegree
  split_ifs
  · rw [List.get_eq_getElem, List.getElem_replicate]
    exact low
  · exact pos

/-- The cycle Sum-check window of the ledger. -/
abbrev cycleWindow (full : FullShape) : Ledger.Epoch1.Window :=
  ⟨.cycles, .binary, full.base.logT, 5, full.cycleMembers, [], []⟩

/-- **The ledger prices each cycle round at degree five.** The hosted members have degree two
over the same rounds, so the native degree five sets every round. -/
theorem cycleWindow_errors (full : FullShape) :
    (ledgerNodes (lift (Ledger.Epoch1.sumcheck (cycleWindow full)))).map (·.charge.error) =
      List.replicate full.base.logT (nodeError 5) := by
  have degrees : hostedDegrees full.base.logT 5 full.cycleMembers =
      List.replicate full.base.logT 5 :=
    hostedDegrees_replicate _ 5 2 _ (by omega) (by omega)
  have window : (cycleWindow full).degrees = List.replicate full.base.logT 5 := by
    simp only [Ledger.Epoch1.Window.degrees, degrees, List.getD_nil, Nat.max_zero]
    exact List.zipIdx_map_fst 0 _
  unfold Ledger.Epoch1.sumcheck
  split_ifs with empty
  · rw [degrees, List.isEmpty_replicate] at empty
    rw [of_decide_eq_true empty]
    rfl
  · simp only [lift, ledgerNodes, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes,
      Ledger.Epoch1.Window.nodes, List.map_map, window]
    calc _ = ((List.replicate full.base.logT 5).zipIdx.map Prod.fst).map nodeError := by
          rw [List.map_map]
          rfl
      _ = _ := by rw [List.zipIdx_map_fst, List.map_replicate]

/-- One Sum-check round of degree five, as a ledger row. -/
def cycleRoundRow : List Ledger.Full.Event :=
  lift [.rounds ⟨.cycles, .binary, 1, 5, [], [], []⟩]

/-- `n` rounds of degree five, one row each. -/
def cycleRoundRows (n : ℕ) : List Ledger.Full.Event :=
  (List.replicate n cycleRoundRow).flatten

/-- The rows of `n` rounds have the prices of the ledger's cycle rounds. -/
theorem cycleRoundRows_errors (n : ℕ) :
    (ledgerNodes (cycleRoundRows n)).map (·.charge.error) = List.replicate n (nodeError 5) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ledgerNodes (cycleRoundRow ++ cycleRoundRows n)).map _ = _
    rw [ledgerNodes_append, List.map_append, ih, List.replicate_succ]
    rfl

/-- **The rounds of the cycle Sum-check are priced by their rows**: exactly, and each round's
error $5/q$ is the price of its row. -/
theorem cycleRounds_charged : ∀ n : ℕ,
    ExactlyPricedBy (cycleRoundRows n) (quinticCodec.sumcheckProtocolSpec n) ∧
      ChargedBelow (cycleRoundRows n) (quinticCodec.sumcheckProtocolSpec n)
        (quinticCodec.sumcheckRbrError n)
  | 0 => ⟨exactlyPricedBy_done, fun c => (show PEmpty from c.1).elim⟩
  | n + 1 => by
    have exact : ExactlyPricedBy cycleRoundRow quinticCodec.roundProtocolSpec :=
      PricedByNodeCount.message (fun _ => PricedByNodeCount.challenge (not_subsingleton F128)
        PricedByNodeCount.done) cycleRoundRow rfl
    have charged : ChargedBelow cycleRoundRow quinticCodec.roundProtocolSpec
        (fun _ => (((5 : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) :=
      ChargedBelow.message fun _ => ChargedBelow.challenge ⟨fun c => (show PEmpty from c.1).elim⟩
        (fun _ => ⟨⟨.base (.round .cycles 0), .base (.binary 5)⟩, rfl, (codecError_eq 5).le⟩)
        (fun single => absurd single (not_subsingleton F128))
    exact ⟨ExactlyPricedBy.append exact fun _ => (cycleRounds_charged n).1,
      ChargedBelow.append exact charged fun _ => (cycleRounds_charged n).2⟩

/-- A plain draw of a positive number of coefficients has one node at loss one. -/
theorem ledgerNodes_plainLinear (site : Ledger.Epoch1.Site) (n : ℕ) (pos : n ≠ 0) :
    ledgerNodes (lift (Ledger.Epoch1.plainLinear site n)) =
      [⟨.base (.draw site 0), .base (.binary 1)⟩] := by
  cases n with
  | zero => exact absurd rfl pos
  | succ m => rfl

/-- **The batch core is priced by the batching row and the round rows.** The batching draw of
`5 + m` coefficients charges $1/q$ at its row of loss one. -/
theorem cycleCore_charged (n m : ℕ) (Opening : Type) :
    let rows := lift (Ledger.Epoch1.plainLinear (.batching .cycles) (5 + m)) ++
      (cycleRoundRows n ++ [])
    ExactlyPricedBy rows (Router.Cycles.configuredCoreSpec n (5 + m) Opening) ∧
      ChargedBelow rows (Router.Cycles.configuredCoreSpec n (5 + m) Opening)
        (Router.Cycles.configuredCoreRoundError n (5 + m) Opening) := by
  intro rows
  have batch : ExactlyPricedBy (lift (Ledger.Epoch1.plainLinear (.batching .cycles) (5 + m)))
      (OracleProtocolSpec.challenge (Fin (5 + m) → F128) OracleProtocolSpec.done) := by
    have h := exactlyPricedBy_plainLinear (.batching .cycles) (5 + m) exactlyPricedBy_done
    rwa [List.append_nil] at h
  have charged : ChargedBelow (lift (Ledger.Epoch1.plainLinear (.batching .cycles) (5 + m)))
      (OracleProtocolSpec.challenge (Fin (5 + m) → F128) OracleProtocolSpec.done)
      (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) :=
    ChargedBelow.challenge ⟨fun c => (show PEmpty from c.1).elim⟩
      (fun _ => ⟨⟨.base (.draw (.batching .cycles) 0), .base (.binary 1)⟩,
        by rw [ledgerNodes_plainLinear _ _ (by omega)]; rfl, nodeError_one_eq.ge⟩)
      (fun single => absurd ((subsingleton_vector_iff F128 _).1 single) (by omega))
  have tail : ExactlyPricedBy [] (OracleProtocolSpec.message Opening fun _ =>
      OracleProtocolSpec.done) := ExactlyPricedBy.message fun _ => exactlyPricedBy_done
  have rounds := cycleRounds_charged n
  exact ⟨ExactlyPricedBy.append batch fun _ => ExactlyPricedBy.append rounds.1 fun _ => tail,
    ChargedBelow.append batch charged fun _ => ChargedBelow.append rounds.1 rounds.2 fun _ =>
      ChargedBelow.of_isEmpty (isEmpty_challengeNode_message_done Opening) _⟩

/-- The link draw has one node at the loss of its groups, when it draws a coordinate. -/
theorem ledgerNodes_linkDraw (groups : List Ledger.ChallengeGroup) (pos : coordinates groups ≠ 0) :
    ledgerNodes (lift (Ledger.Epoch1.draw .link (.phase 1) [groups])) =
      [⟨.base (.draw .link 0), .base (.binary (phaseLoss groups))⟩] := by
  simp [Ledger.Epoch1.draw, Ledger.Epoch1.fieldDraw, pos, lift, ledgerNodes,
    Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes,
    Ledger.Epoch1.Guard.priced, Ledger.Full.Node.ofBase, Ledger.Epoch1.Field.price]

/-- The link draw has no node when it draws no coordinate. -/
theorem lift_linkDraw_of_zero (groups : List Ledger.ChallengeGroup)
    (zero : coordinates groups = 0) :
    lift (Ledger.Epoch1.draw .link (.phase 1) [groups]) = [] := by
  simp [Ledger.Epoch1.draw, Ledger.Epoch1.fieldDraw, zero]

/-- **The configured batch is priced by the link row, the batching row and the round rows.** The
link phase is present exactly when the link groups draw a coordinate, and then it draws as many
field elements as they do. Its error is at most the link row's price. -/
theorem configured_charged (n m : ℕ) (Opening : Type) (phase : Option LinkPhase)
    (groups : List Ledger.ChallengeGroup) (linkError : ℝ≥0∞)
    (draws : (phase.map (·.draws)).getD 0 = coordinates groups)
    (present : ∀ link ∈ phase, link.draws ≠ 0) (link : linkError ≤ nodeError (phaseLoss groups)) :
    let rows := lift (Ledger.Epoch1.draw .link (.phase 1) [groups]) ++
      (lift (Ledger.Epoch1.plainLinear (.batching .cycles) (5 + m)) ++ (cycleRoundRows n ++ []))
    ExactlyPricedBy rows (Router.Cycles.configuredProtocolSpec n phase (5 + m) Opening) ∧
      ChargedBelow rows (Router.Cycles.configuredProtocolSpec n phase (5 + m) Opening)
        (Router.Cycles.configuredRoundError n linkError phase (5 + m) Opening) := by
  intro rows
  have core := cycleCore_charged n m Opening
  cases phase with
  | none =>
    change ExactlyPricedBy rows _ ∧ ChargedBelow rows _ _
    rw [show rows = _ from congrArg (· ++ _) (lift_linkDraw_of_zero groups draws.symm),
      List.nil_append]
    exact core
  | some phase =>
    have count : phase.draws = coordinates groups := draws
    have pos : phase.draws ≠ 0 := present phase rfl
    have nodes := ledgerNodes_linkDraw groups (count ▸ pos)
    have many : ¬ Subsingleton (Fin phase.draws → F128) :=
      fun single => pos ((subsingleton_vector_iff F128 _).1 single)
    have exact : ExactlyPricedBy (lift (Ledger.Epoch1.draw .link (.phase 1) [groups]))
        (Router.Cycles.linkPhaseSpec phase) :=
      PricedByNodeCount.challenge many (PricedByNodeCount.message fun _ => PricedByNodeCount.done)
        _ (by rw [nodes]; rfl)
    have charged : ChargedBelow (lift (Ledger.Epoch1.draw .link (.phase 1) [groups]))
        (Router.Cycles.linkPhaseSpec phase) (fun _ => linkError) :=
      ChargedBelow.challenge (isEmpty_challengeNode_message_done _)
        (fun _ => ⟨⟨.base (.draw .link 0), .base (.binary (phaseLoss groups))⟩,
          by rw [nodes]; rfl, link⟩) (fun single => absurd single many)
    exact ⟨ExactlyPricedBy.append exact fun _ => core.1,
      ChargedBelow.append exact charged fun _ => core.2⟩

/-! ### The join at the ledger's rows of `router.cycles` -/

/-- The optional absorb of the cycle inputs has no node. -/
theorem ledgerNodes_cycleInputs (b : Bool) :
    ledgerNodes (lift (if b = true then [] else [.absorb .cycleInputs])) = [] := by
  cases b <;> rfl

/-- **The ledger's rows of `router.cycles` have the prices of the model rows**: the link draw,
the batching draw, then one row of degree five per cycle round. The absorb and the exit have no
node. -/
theorem routerCyclesRows_errors (full : FullShape) :
    (ledgerNodes (lift (FullShape.routerCyclesRows full))).map (·.charge.error) =
      (ledgerNodes (lift (Ledger.Epoch1.draw .link (.phase 1) [full.linkGroups]) ++
        (lift (Ledger.Epoch1.plainLinear (.batching .cycles) (5 + full.cycleMembers.length)) ++
          (cycleRoundRows full.base.logT ++ [])))).map (·.charge.error) := by
  have window := cycleWindow_errors full
  have exit : ledgerNodes (lift (full.base.exit .cycles)) = [] := rfl
  simp only [FullShape.routerCyclesRows, Ledger.Full.lift_append, ledgerNodes_append,
    ledgerNodes_cycleInputs, exit, List.append_nil, List.map_append] at window ⊢
  rw [window, cycleRoundRows_errors, List.append_assoc]

/-- **The ledger's rows of `router.cycles` price a configured batch of their dimensions.** -/
theorem routerCyclesRows_charged (logCycles count : ℕ) (Opening : Type)
    (phase : Option LinkPhase) (full : FullShape) (linkError : ℝ≥0∞)
    (logT : logCycles = full.base.logT) (members : count = 5 + full.cycleMembers.length)
    (draws : (phase.map (·.draws)).getD 0 = coordinates full.linkGroups)
    (present : ∀ link ∈ phase, link.draws ≠ 0)
    (link : linkError ≤ nodeError (phaseLoss full.linkGroups)) :
    ExactlyPricedBy (lift (FullShape.routerCyclesRows full))
        (Router.Cycles.configuredProtocolSpec logCycles phase count Opening) ∧
      ChargedBelow (lift (FullShape.routerCyclesRows full))
        (Router.Cycles.configuredProtocolSpec logCycles phase count Opening)
        (Router.Cycles.configuredRoundError logCycles linkError phase count Opening) := by
  subst logT members
  obtain ⟨exact, charged⟩ := configured_charged full.base.logT full.cycleMembers.length Opening
    phase full.linkGroups linkError draws present link
  have same := routerCyclesRows_errors full
  exact ⟨exact.of_length_eq (by simpa using congrArg List.length same.symm),
    fun c => (charged c).trans_eq (congrFun (ledgerError_of_errors_eq _ same.symm) c)⟩

variable {O : OracleBundle}

/-- **The configured join has the dimensions of the ledger's cycle stage.** The full
configuration builds its join with these dimensions; this records them for a join given as a
parameter.

* `logT`: the join runs one round per cycle variable.
* `count`: the members are the five routers, then one per port link, the pending claim when the
  stage hosts it, and one per crossing (`FullShape.cycleMembers`).
* `draws`, `present`: the link phase is present exactly when the link groups draw a coordinate,
  and it draws as many field elements as they do.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`, `:619-623`
(the link draws) and `:661` (the hosted members) -/
structure CycleShapeMatch (stage : CycleStage O) (full : FullShape) : Prop where
  /-- One round per cycle variable. -/
  logT : stage.admitted.logT = full.base.logT
  /-- The five routers, then the hosted members. -/
  count : stage.batch.count = 5 + full.cycleMembers.length
  /-- The link phase draws the coordinates of the link groups. -/
  draws : (stage.phase.map (·.draws)).getD 0 = coordinates full.linkGroups
  /-- A present link phase draws a field element. -/
  present : ∀ link ∈ stage.phase, link.draws ≠ 0

/-- **The ledger's rows of `router.cycles` price the configured join.** The join's draws are the
link draw, the batching draw and the cycle rounds. The ledger has one node for each, in that
order, so the rows price the join exactly. The batching row charges $1/q$ and each round row
$5/q$, the join's own errors there. The link row charges the loss of the link groups, at least
the link phase's error `linkError`.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem FullShape.routerCyclesRows_priceJoin (stage : CycleStage O) (full : FullShape)
    (shape : CycleShapeMatch stage full) (linkError : ℝ≥0∞)
    (link : linkError ≤ nodeError (phaseLoss full.linkGroups)) :
    CycleRowsPriceJoin stage linkError (lift (FullShape.routerCyclesRows full)) := by
  have priced := routerCyclesRows_charged stage.admitted.logT stage.batch.count
    stage.batch.Opening stage.phase full linkError shape.logT shape.count shape.draws
    shape.present link
  exact ⟨priced.1, priced.2⟩

end BinaryJoltQed.Piop.Composition.Full
