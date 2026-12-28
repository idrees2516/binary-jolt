import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.Reduction
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PricedJoin

/-!
# The cycle reduction's later draws are priced by the full ledger's rows

After the member coefficients, the cycle reduction runs the host batch: the batching
coefficients, then one challenge per Sum-check round
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream`). Rust draws
the batching coefficients one per member, with no prover message between them
(`crates/binary-jolt-verifier/src/stages/engine.rs:724-728`); the Lean batch groups these
consecutive draws into one challenge. The full ledger's rows of that batch
(`reductionHostEvents`) are the batching row at loss one and one row per round at the round's
degree. The family member hosted in the batch has degree two in every cycle variable
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:181-182`), below the native
degree $D \ge 3$, so every round row is priced at $D$, as in the configured
ledger. Each draw of the host batch is then priced by its row
(`reductionHostRowsPriced`), once the admitted degree is at most the ledger shape's; the two
are equal when the admitted chunk widths are the ledger shape's.

## Main definitions

* `EveryDrawPriced`: every challenge of a protocol has more than one value.

## Main results

* `challengeIndex_eq_localIndex`: when every challenge is priced, a challenge's ledger position
  is its index among the challenges.
* `reductionHostEvents_errors`: the host batch's rows charge $1/q$, then $D/q$ per round.
* `reductionHostRowsPriced`: the host batch's draws cost at most their rows.
* `Schedule.ReductionBatchRuns.hasShape`: a host stage that runs the reduction has the
  reduction's shape, once the admitted trace length is the ledger shape's.
* `Schedule.HostBatches.reduceCycles_spanCheckedAt_of_widths`: the host's stage `reduce.cycles`
  is certified at its joint draw when it runs the reduction at the ledger shape's trace length
  and chunk widths.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Ledger (nodeError)
open Ledger.Full (FullShape lift)
open Reduce.Cycles (TableView BatchShape reduceCyclesRoundError reduceCyclesProtocolSpec nativeShape
  familyShapes ConfiguredInput CyclesOutput inputLanguage outputLanguage)
open scoped ENNReal
open private Reduce.Cycles.cycle_degree_schedule from
  BinaryJoltQed.Piop.Reduce.Cycles.Proofs.PathError

/-! ### Challenge positions -/

/-- **Every challenge of the protocol is a priced draw**: each has more than one value, so each
takes a ledger row. -/
def EveryDrawPriced (p : OracleProtocolSpec) : Prop :=
  ∀ n : ChallengeNode oracleRoles p, ¬ Subsingleton ((challengeSpec oracleRoles p).Range n)

/-- **When every challenge is priced, a challenge's ledger position is its index among the
challenges.** The ledger position counts the priced draws above the node, and the index counts
all draws above it. -/
theorem challengeIndex_eq_localIndex :
    ∀ {p : OracleProtocolSpec}, EveryDrawPriced p → ∀ n : ChallengeNode oracleRoles p,
      challengeIndex oracleRoles p n.1 = PhaseMap.localIndex n
  | .pure _, _, n => n.1.elim
  | .liftBind _ _, _, ⟨.inl _, _⟩ => rfl
  | .liftBind a next, priced, ⟨.inr ⟨b, n⟩, own⟩ => by
    have rest := challengeIndex_eq_localIndex (p := next b)
      (fun m => priced (ChallengeNode.child b m)) ⟨n, own⟩
    change drawWidth oracleRoles a + challengeIndex oracleRoles (next b) n =
      (match owner oracleRoles a with
        | .sender => 0
        | .receiver => 1) + PhaseMap.localIndex (spec := next b) ⟨n, own⟩
    rw [rest]
    congr 1
    unfold drawWidth
    cases role : owner oracleRoles a with
    | sender => exact ite_eq_right fun both => nomatch both.1
    | receiver => exact ite_eq_left ⟨rfl, priced ⟨.inl ⟨⟩, role⟩⟩

/-- **The rounds of the host batch draw field elements.** Each round's challenge is one element
of $\mathbb{F}_{2^{128}}$, and the messages after the rounds draw nothing. -/
theorem everyDrawPriced_scheduledRounds (bound : ℕ) (left : ℕ → ℕ)
    (shape : Hosted.NativeShape) (ss : List Hosted.MemberShape) :
    ∀ n : ℕ, EveryDrawPriced
      (FreeM.append (FreeM.append (Hosted.scheduledSumcheckProtocolSpec bound left n) fun _ =>
        Hosted.hostTerminalProtocolSpec shape ss) fun _ => OracleProtocolSpec.done)
  | 0 => by
    rintro ⟨_ | ⟨_, _ | ⟨_, e⟩⟩, h⟩
    · exact nomatch h
    · exact nomatch h
    · cases e
  | n + 1 => by
    rintro ⟨_ | ⟨_, _ | ⟨⟨⟩, child⟩⟩, h⟩
    · exact nomatch h
    · exact not_subsingleton F128
    · exact everyDrawPriced_scheduledRounds bound left shape ss n ⟨child, h⟩

/-- **Every draw of the cycle reduction's host batch is priced**: the batching coefficients are
at least four field elements, and each round draws one. -/
theorem everyDrawPriced_reduceCyclesHost {admitted : Verifier.Admitted} {O : OracleBundle}
    (view : TableView admitted O) (shape : BatchShape admitted) :
    EveryDrawPriced
      ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
        fun _ => OracleProtocolSpec.done) := by
  rintro ⟨_ | ⟨⟨⟩, n⟩, own⟩
  · intro single
    have zero := (subsingleton_vector_iff F128 _).1 single
    simp only [nativeShape] at zero
    omega
  · exact everyDrawPriced_scheduledRounds _ _ _ _ _ ⟨n, own⟩

/-! ### The rows of the host batch -/

/-- A larger loss is a larger error. -/
theorem nodeError_le_nodeError {d d' : ℕ} (le : d ≤ d') : nodeError d ≤ nodeError d' :=
  ENNReal.div_le_div_right (Nat.cast_le.2 le) _

/-- **The ledger prices each round of the cycle reduction at the native degree.** The family
member has degree two over the same rounds, below $D \ge 3$. -/
theorem reductionRounds_errors (full : FullShape) :
    (ledgerNodes (lift (Ledger.Epoch1.sumcheck ⟨.reduction, .binary, full.base.logT,
      full.base.reduceDegree, full.reductionMembers, [], []⟩))).map (·.charge.error) =
      List.replicate full.base.logT (nodeError full.base.reduceDegree) := by
  have three : 3 ≤ full.base.reduceDegree := le_max_left _ _
  have degrees : Ledger.hostedDegrees full.base.logT full.base.reduceDegree
      full.reductionMembers = List.replicate full.base.logT full.base.reduceDegree := by
    unfold FullShape.reductionMembers
    split
    · exact hostedDegrees_replicate _ _ 2 1 (by omega) (by omega)
    · exact hostedDegrees_replicate _ _ 2 0 (by omega) (by omega)
  have window : Ledger.Epoch1.Window.degrees ⟨.reduction, .binary, full.base.logT,
      full.base.reduceDegree, full.reductionMembers, [], []⟩ =
      List.replicate full.base.logT full.base.reduceDegree := by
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
    calc _ = ((List.replicate full.base.logT full.base.reduceDegree).zipIdx.map Prod.fst).map
          nodeError := by
          rw [List.map_map]
          rfl
      _ = _ := by rw [List.zipIdx_map_fst, List.map_replicate]

/-- **The host batch's rows charge $1/q$, then $D/q$ per round.** The batching row draws one
linear group, each round row is priced at the native degree $D$, and the terminal check and the
absorb of the outputs have no node.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
theorem reductionHostEvents_errors (full : FullShape) :
    (ledgerNodes (reductionHostEvents full)).map (·.charge.error) =
      nodeError 1 :: List.replicate full.base.logT (nodeError full.base.reduceDegree) := by
  rw [reductionHostEvents, Ledger.Full.lift_append, Ledger.Full.lift_append, ledgerNodes_append,
    ledgerNodes_append, List.map_append, List.map_append,
    ledgerNodes_plainLinear _ _ (by omega), reductionRounds_errors]
  exact congrArg (nodeError 1 :: ·) (List.append_nil _)

/-! ### Pricing -/

/-- **The host batch's draws cost at most their ledger rows.** The batching coefficients cost
$1/q$, the error of the batching row. Round $j$ costs $D_{\rm adm}/q$, at most the $D/q$ of its
row when the admitted degree $D_{\rm adm}$ is at most the ledger shape's $D$ (`degree`). The
hosted family member does not change either side: it has degree two, below both.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
theorem reductionHostRowsPriced {admitted : Verifier.Admitted} {B : OracleBundle}
    (view : TableView admitted B) (shape : BatchShape admitted) (full : FullShape)
    (degree : Verifier.Stages.Reduce.Cycles.degree admitted ≤ full.base.reduceDegree) :
    ReductionHostRowsPriced view shape full := by
  intro c
  let f : ℕ → ℝ≥0∞ := fun i =>
    if i = 0 then nodeError 1 else nodeError (Verifier.Stages.Reduce.Cycles.degree admitted)
  have own : reduceCyclesRoundError view shape ⟨.inr ⟨(), c.1⟩, c.2⟩ =
      f (PhaseMap.localIndex c) :=
    Configured.priced_done _ f
      (Configured.host_cost _ _ _ (Reduce.Cycles.cycle_degree_schedule view shape) f
        (ite_eq_left rfl)
        fun _ _ => ite_eq_right (by omega)) c
  have priced := everyDrawPriced_reduceCyclesHost view shape
  rw [own]
  unfold ledgerError
  rw [ite_eq_right (priced c), challengeIndex_eq_localIndex priced c, ← List.getElem?_map,
    reductionHostEvents_errors]
  rcases PhaseMap.localIndex c with _ | j
  · exact le_rfl
  · change nodeError _ ≤ ((List.replicate full.base.logT _)[j]?).getD ⊤
    by_cases lt : j < full.base.logT
    · rw [List.getElem?_replicate_of_lt lt]
      exact nodeError_le_nodeError degree
    · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
      exact le_top

/-! ### The host's stage -/

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type} {admitted : Verifier.Admitted}

/-- **A host stage that runs the reduction has the reduction's wire**: its one segment is the
reduction's protocol. -/
theorem ReductionBatchRuns.wireIs {host : HostBatches I B σ} {view : TableView admitted B}
    {shape : BatchShape admitted} {inputOf : I → σ → ConfiguredInput view shape}
    {merge : σ → CyclesOutput view shape → σ}
    (runs : ReductionBatchRuns host view shape inputOf merge) :
    (host.step .reduceCycles).toRawStep.WireIs [reduceCyclesProtocolSpec view shape] := by
  rw [runs]
  exact RawStep.wireIs_ofScript _ _ merge

/-- **A host stage that runs the reduction has the reduction's shape**, once the admitted trace
length is the ledger shape's (`logT`). The wire follows from the stage's script; the trace
length is a fact about the admission, not about the script.
`crates/binary-jolt-verifier/src/verifier/openings.rs:114` (`reduce::verify_stream`) -/
theorem ReductionBatchRuns.hasShape {host : HostBatches I B σ} {view : TableView admitted B}
    {shape : BatchShape admitted} {inputOf : I → σ → ConfiguredInput view shape}
    {merge : σ → CyclesOutput view shape → σ} {full : FullShape}
    (runs : ReductionBatchRuns host view shape inputOf merge)
    (logT : admitted.logT = full.base.logT) : ReductionBatchHasShape view shape full host :=
  ⟨logT, runs.wireIs⟩

/-- **The host's stage `reduce.cycles` is certified at its joint draw** when it runs the cycle
reduction (`runs`) at the ledger shape's trace length (`logT`) and chunk widths (`widths`). The
widths fix the round degree $D$ on both sides, so the rows price every later draw
(`reductionHostRowsPriced`), and the shape follows from the stage's script
(`ReductionBatchRuns.hasShape`). This is `HostBatches.reduceCycles_spanCheckedAt` with those two
premises discharged.
`crates/binary-jolt-verifier/src/verifier/openings.rs:114` (`reduce::verify_stream`),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
theorem HostBatches.reduceCycles_spanCheckedAt_of_widths (view : TableView admitted B)
    (shape : BatchShape admitted) (full : FullShape) (host : HostBatches I B σ)
    (inputOf : I → σ → ConfiguredInput view shape) (merge : σ → CyclesOutput view shape → σ)
    (i : I) (d : B.Data) {pre post : σ → Prop}
    (logT : admitted.logT = full.base.logT) (widths : admitted.widths = full.base.widths)
    (runs : ReductionBatchRuns host view shape inputOf merge)
    (start : ∀ x, (inputOf i x, d) ∈ inputLanguage view shape → pre x)
    (finish : ∀ x y, post (merge x y) → (y, d) ∈ outputLanguage view shape) :
    (host.step .reduceCycles).SpanCheckedAt full.reductionEvents
      [⟨reduceCyclesProtocolSpec view shape,
        jointSpan (1 + (reductionFamilyCounts full).countP (· ≠ 0)) _ _⟩] i d pre post :=
  HostBatches.reduceCycles_spanCheckedAt view shape full host inputOf merge i d
    (runs.hasShape logT) runs
    (reductionHostRowsPriced view shape full
      (le_of_eq (congrArg Verifier.Stages.Reduce.Cycles.degreeFor widths)))
    start finish

end Schedule

end BinaryJoltQed.Piop.Composition.Full
