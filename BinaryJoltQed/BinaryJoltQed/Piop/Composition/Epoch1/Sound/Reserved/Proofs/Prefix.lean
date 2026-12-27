import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Position.Native
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PrependBudget
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PrefixData

/-!
# Passing a fixed assertion through the reserved front

The arithmetic prefix may extend the oracle bundle. Its original projection is
unchanged. The sparse draw and joint host then preserve this extended datum.
Only the number of charged draws matters for the price of the continuation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.Prefix

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open Classical Ledger Hosted Integer Integer.Bridge
open Integer.Records (SparsePlan SparseOutput sparseDraw sparseDrawProtocolSpec)
open CrossingRegistration CrossingRegistration.IntegerHost
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)
open PathBudget (atNode onDraw)
open private PathBudget.cut_receiver from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PrependBudget
open private width from BinaryJoltQed.Piop.Composition.Proofs.Position.Path
open private countVector countHost from BinaryJoltQed.Piop.Composition.Proofs.Position.Native

variable {p q : OracleProtocolSpec}

/-- Locate a challenge on either side of a prefix with public phase identifiers.
Oracle messages extend the datum and singleton draws leave the position fixed. -/
theorem cut_at_spelled_phase {names : PhaseMap p} {ids : List PhaseId}
    (h : Spells names ids) (q : OracleProtocolSpec) : PathBudget.ChallengeSplit p q ids.length := by
  induction h with
  | done =>
    intro c
    exact .inr ⟨c, (Nat.zero_add _).symm, rfl, fun _ _ => rfl⟩
  | message _ ih =>
    rintro ⟨_ | ⟨x, child⟩, hc⟩
    · exact nomatch hc
    rcases ih x ⟨child, hc⟩ with ⟨d, pos, carrier, cost⟩ | ⟨d, pos, carrier, cost⟩
    · refine .inl ⟨⟨.inr ⟨x, d.val⟩, d.property⟩, congrArg (0 + ·) pos, carrier, ?_⟩
      exact fun e f => cost (fun z => e ⟨.inr ⟨x, z.val⟩, z.property⟩) f
    · refine .inr ⟨d, (Nat.zero_add _).trans pos, carrier, ?_⟩
      exact fun e f => cost (fun z => e ⟨.inr ⟨x, z.val⟩, z.property⟩) f
  | oracle _ ih =>
    rintro ⟨_ | ⟨⟨⟩, child⟩, hc⟩
    · exact nomatch hc
    rcases ih ⟨child, hc⟩ with ⟨d, pos, carrier, cost⟩ | ⟨d, pos, carrier, cost⟩
    · refine .inl ⟨⟨.inr ⟨⟨⟩, d.val⟩, d.property⟩, congrArg (0 + ·) pos, carrier, ?_⟩
      exact fun e f => cost (fun z => e ⟨.inr ⟨⟨⟩, z.val⟩, z.property⟩) f
    · refine .inr ⟨d, (Nat.zero_add _).trans pos, carrier, ?_⟩
      exact fun e f => cost (fun z => e ⟨.inr ⟨⟨⟩, z.val⟩, z.property⟩) f
  | challenge _ _ ih => exact PathBudget.cut_receiver (not_subsingleton _) ih
  | @skip X _ single rest _ _ _ _ ih =>
    rintro ⟨⟨⟩ | ⟨⟨⟩, child⟩, hc⟩
    · exact .inl ⟨⟨.inl ⟨⟩, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
    rcases ih ⟨child, hc⟩ with ⟨d, pos, carrier, cost⟩ | ⟨d, pos, carrier, cost⟩
    · refine .inl ⟨⟨.inr ⟨⟨⟩, d.val⟩, d.property⟩,
        congrArg (width (.challenge X) + ·) pos, carrier, ?_⟩
      exact fun e f => cost (fun z => e ⟨.inr ⟨⟨⟩, z.val⟩, z.property⟩) f
    · refine .inr ⟨d, ?_, carrier, ?_⟩
      · change width (.challenge X) + before (s := rest.append fun _ => q) ⟨child, hc⟩ = _
        rw [width, ite_eq_left single, Nat.zero_add, pos]
      · exact fun e f => cost (fun z => e ⟨.inr ⟨⟨⟩, z.val⟩, z.property⟩) f

/-- A counted prefix cuts the appended schedule. Let the prefix `p` take `n` positions in
the ordinary count, which skips singleton draws. Then every challenge node of `p` followed by
`q` lies in `p`, or lies in `q` shifted by `n` positions. The premise `h` is that count. -/
theorem cut_of_count {n : ℕ} (h : Count p n) (q : OracleProtocolSpec) :
    PathBudget.ChallengeSplit p q n := by
  let name : PhaseId := ⟨.bitzArithmetic, 0, .draw 0⟩
  have names := h.spells (fun _ => some name) (fun _ => name) (fun _ _ => rfl)
  simpa only [List.length_map, List.length_range] using cut_at_spelled_phase names q

/-- The continuation reads the rows left after the prefix. Cut a schedule after `n`
positions. The ledger prices of the appended schedule then combine the prefix prices from `ns`
with the continuation prices from `ns.drop n`. The equality also covers a continuation whose
draws outnumber the remaining rows. The premise `cut` locates every node in one of the parts. -/
theorem atNode_append_eq {n : ℕ} (cut : PathBudget.ChallengeSplit p q n)
    (u : Choreo.UniformChallenges p) (v : Choreo.UniformChallenges q)
    (w : Choreo.UniformChallenges (p.append fun _ => q)) (ns : List Ledger.Epoch1.Node) :
    atNode w ns = errors (atNode u ns) (atNode v (ns.drop n)) := by
  funext c
  rcases cut c with ⟨d, pos, carrier, cost⟩ | ⟨d, pos, carrier, cost⟩
  · rw [cost]
    simp only [atNode, onDraw, carrier, ← before_eq, pos]
  · rw [cost]
    simp only [atNode, onDraw, carrier, ← before_eq, pos, PathBudget.lookup, List.getElem?_drop]

variable {B C : OracleBundle}

/-- Evaluate the earlier script before applying the continuation. The datum
and the reported value are the ones produced on that very transcript. -/
theorem carry_evaluated {X : Type} (a b : Moves) (first : Script B C X a.spec)
    (next : X → Script C .empty Unit b.spec) (d : B.Data) (state : Prop)
    (ns : List Ledger.Epoch1.Node) {n : ℕ} (cut : PathBudget.ChallengeSplit a.spec b.spec n)
    (later : ∀ tr, let r := first.eval d tr
      @Checked C .empty Unit b.spec ⟨b.uniform⟩ (next r.2.1) r.2.2 state
        (fun _ _ => True) (atNode b.uniform (ns.drop n))) :
    @Checked B .empty Unit (a.followedBy b).spec ⟨(a.followedBy b).uniform⟩ (first.bind next)
      d state (fun _ _ => True) (atNode (a.followedBy b).uniform ns) := by
  let ua : Choreo.HasUniformChallenges a.spec := ⟨a.uniform⟩
  let ub : Choreo.HasUniformChallenges b.spec := ⟨b.uniform⟩
  have start : Checked first d state (fun _ _ => state) (atNode a.uniform ns) :=
    ⟨HostProofs.staticTree fun _ accepted => accepted.2⟩
  have cert := Checked.bind_evaluated (s := first) (k := next) (post := fun _ _ => True)
    (cost := atNode b.uniform (ns.drop n)) start (fun tr _ => later tr)
  erw [atNode_append_eq cut a.uniform b.uniform (a.followedBy b).uniform ns]
  exact CrossingRegistration.rbrTree_change_sampler (p := a.spec.append fun _ => b.spec)
    (u := @Choreo.HasUniformChallenges.append a.spec (fun _ => b.spec) ua (fun _ => ub))
    (v := ⟨(a.followedBy b).uniform⟩) cert

/-- The sparse draw counts at most one position. The sparse vector draw is absent at width
zero. A nonempty vector is one draw with one price. -/
theorem count_sparseDraw (n : ℕ) :
    Count (sparseDrawProtocolSpec n) (if n = 0 then 0 else 1) := by
  cases n with
  | zero => exact .done
  | succ n => exact .challenge .done

/-- The joint outer batch counts its draws and its rounds. The outer point and the batching
draw take two positions. The tail-aligned rounds of the host follow them. -/
theorem count_outerMoves (t : ℕ) (shapes : List MemberShape) :
    Count (CoverageJoin.outerMoves t shapes).spec (2 + hostRounds (outerShape t) shapes) := by
  rw [show 2 = 1 + 1 by rfl, Nat.add_assoc]
  exact countVector (Nat.add_pos_left (by decide : 0 < 6) _)
    (countHost (outerShape t) shapes Nat.one_pos)

variable {front : CommittedFront} {queries : FrontOracles B front.stage}
    {plan : SparsePlan} (setup : FrontSetup front queries)
    (configuration : setup.bridge.bytecode.configuration =
      setup.placed.frame.registration.configuration)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ) (seed : B.Data)
    (pinned : front.Pinned plan) (d : B.Data) (state : Prop) (ns : List Ledger.Epoch1.Node)

/-- Sparse and outer outputs may depend on the challenges, but neither
script changes the extended data used by the coverage check. -/
theorem report_preserves_data (result : front.stage.Stage × front.stage.Split)
    (later : ∀ x output,
      let tail := ReboundCoverage.moves setup
      let sparse := if plan.shape.drawCount = 0 then 0 else 1
      let joint := 2 + hostRounds (outerShape setup.bridge.logT) (sparseWindows plan.shape)
      @Checked B .empty Unit tail.spec ⟨tail.uniform⟩
        (ReboundCoverage.afterReport setup configuration pointer route seed result.2 x output)
        d state (fun _ _ => True) (atNode tail.uniform ((ns.drop sparse).drop joint))) :
    let steps := SparseReport.splitMoves setup plan
    @Checked B .empty Unit steps.spec ⟨steps.uniform⟩
      (SparseReport.afterSplit setup configuration pointer route seed pinned result)
      d state (fun _ _ => True) (atNode steps.uniform ns) := by
  intro steps
  let same := congrArg (fun shape : Integer.Records.SparseShape => sparseDrawProtocolSpec shape.drawCount)
    (pinned_shape pinned result.2)
  let draw := sparseDraw front.stage.Stage B (front.stage.sparseShape result.2).drawCount result.1
  refine carry_evaluated (Moves.batch (sparseDrawProtocolSpec plan.shape.drawCount))
    (SparseReport.reportMoves setup plan) (CoverageJoin.align same draw)
    (SparseReport.afterDraw setup configuration pointer route seed pinned result.2)
    d state ns (cut_of_count (count_sparseDraw _) _) ?_
  intro tr r
  have kept : r.2.2 = d := by
    have eq := CoverageJoin.align_eval same draw d tr
    have kept := sparse_eval (bundle := B) result.1 d
      (front.stage.sparseShape result.2).drawCount
      ((congrArg (fun w => OracleTranscript w) same).mpr tr)
    exact congrArg Prod.snd (congrArg Prod.snd (eq.trans kept))
  rw [kept]
  let x := r.2.1
  let windows := congrArg (fun shapes => (CoverageJoin.outerMoves setup.bridge.logT shapes).spec)
    (prologue_windows pinned queries result.2 x)
  let batch := CoverageJoin.joint setup (Prologue.ofSparse queries result.2 x)
  refine carry_evaluated (CoverageJoin.outerMoves setup.bridge.logT (sparseWindows plan.shape))
    (ReboundCoverage.moves setup) (CoverageJoin.align windows batch)
    (ReboundCoverage.afterReport setup configuration pointer route seed result.2 x)
    d state _ (cut_of_count (count_outerMoves _ _) _) ?_
  intro t y
  have held : y.2.2 = d := by
    have eq := CoverageJoin.align_eval windows batch d t
    exact (congrArg Prod.snd (congrArg Prod.snd eq)).trans
      (SparseReport.joint_data setup (Prologue.ofSparse queries result.2 x) d _)
  rw [held]
  exact later x y.2.1

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.Prefix
