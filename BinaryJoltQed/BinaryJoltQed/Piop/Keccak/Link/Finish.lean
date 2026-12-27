import BinaryJoltQed.Piop.Keccak.Link.Split
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The Keccak finish stage as a script

After the GKR, the prover sends the split values of the two boundary openings: an input target
and one checkpoint per partition for each, then the two short-partition flags. The verifier
checks that the GKR claims have a middle opening and that both openings pass the split check
`SplitHolds`. It draws nothing. Rust reads the values in `NativeStatement::finish`
(`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:310-349`) and checks them in
`Routing::finish` (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370-472`).

## Main statements

* `finishScript`: the stage as a script that keeps the committed data.
* `finishScript_accepts`: a run passes every check exactly when its split values give a
  `CheckedSplit`.
* `finishScript_bind_checked`: the stage followed by any rest is certified from a certificate of
  the rest at every `CheckedSplit`. The stage adds no error.

## What the model leaves out

Rust also checks the counts of outputs, flags and checkpoints against the partition count, and
that the short flags are present exactly when a short partition is occupied
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:381-399`). The types here fix those
counts, so the checks always pass. Rust appends the split values to the transcript
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:400-402`), which matters only to later
draws.
-/

namespace BinaryJoltQed.Piop.Keccak.Link

open Interactive Interaction
open scoped ENNReal
open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Router.Slots (Checked Errors)

/-- The protocol of the finish stage: one message of split values and no challenge. -/
abbrev finishSpec (keccak : KeccakShape) : OracleProtocolSpec :=
  OracleProtocolSpec.message (SplitTargets keccak) fun _ => OracleProtocolSpec.done

/-- The split check is an equation in the field, so a script can test it. -/
instance (keccak : KeccakShape) (point : Fin (keccak.instanceLog + 12) → F128) (value : F128)
    (targets : BoundaryTargets keccak) : Decidable (SplitHolds keccak point value targets) :=
  inferInstanceAs (Decidable (_ = _))

/-- **The finish stage.** The prover sends the split values; `honest` gives the honest prover's
values from the committed data. The verifier fails when the claims have no middle opening
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:377-380`), then checks the split of the
middle and of the input opening (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:468-472`).
It outputs the split values and keeps the committed data. -/
def finishScript (keccak : KeccakShape) (claims : Piop.Keccak.Claims (gkrShape keccak) F128)
    (B : OracleBundle) (honest : B.Data → SplitTargets keccak) :
    Choreo .oracle (.base B) B Unit Unit (SplitTargets keccak) (finishSpec keccak) :=
  Choreo.sendDet (SplitTargets keccak) (fun _ d => ⟨honest d, ()⟩) fun targets =>
    match claims.middle with
    | none => Choreo.check "depth-12 Keccak needs its middle obligation" false
        (Choreo.done targets (OracleMap.id B))
    | some middle =>
      Choreo.check "Keccak boundary split"
        (decide (SplitHolds keccak (boundaryPoint middle) middle.value targets.middle))
        (Choreo.check "Keccak boundary split"
          (decide (SplitHolds keccak (boundaryPoint claims.inputs) claims.inputs.value
            targets.inputs))
          (Choreo.done targets (OracleMap.id B)))

variable {keccak : KeccakShape} {claims : Piop.Keccak.Claims (gkrShape keccak) F128}
  {B : OracleBundle} {honest : B.Data → SplitTargets keccak}

/-- **The finish keeps its message and the data.** The output is the sent split values and the
committed data are unchanged. -/
theorem finishScript_eval_output (d : B.Data) (targets : SplitTargets keccak)
    (tail : Generic.Transcript oracleRoles OracleProtocolSpec.done) :
    ((finishScript keccak claims B honest).eval d ⟨targets, tail⟩).2 = (targets, d) := by
  unfold finishScript
  cases claims.middle <;> rfl

/-- **A run of the finish passes exactly when its split values pass Rust's checks**, that is,
when they are the targets of a `CheckedSplit` of the claims. -/
theorem finishScript_accepts (d : B.Data) (targets : SplitTargets keccak)
    (tail : Generic.Transcript oracleRoles OracleProtocolSpec.done) :
    (∀ chk ∈ ((finishScript keccak claims B honest).eval d ⟨targets, tail⟩).1,
      chk.holds = true) ↔ ∃ split : CheckedSplit keccak claims, split.targets = targets := by
  unfold finishScript
  rcases h : claims.middle with _ | middle
  · refine ⟨fun hc => absurd (hc _ List.mem_cons_self) Bool.false_ne_true, ?_⟩
    rintro ⟨split, -⟩
    exact (Option.some_ne_none _ (h.symm.trans split.middle_eq).symm).elim
  · refine ⟨fun hc => ⟨⟨targets, middle, h, of_decide_eq_true (hc _ List.mem_cons_self),
      of_decide_eq_true (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩, rfl⟩, ?_⟩
    rintro ⟨split, rfl⟩
    obtain rfl := Option.some.inj (h.symm.trans split.middle_eq)
    intro chk hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact decide_eq_true split.middle_split
    rcases List.mem_cons.mp hm with rfl | hm
    · exact decide_eq_true split.inputs_split
    exact absurd hm List.not_mem_nil

/-- **The finish followed by a rest is certified from the rest at every checked split.** The
finish draws nothing and adds no error. A run that passes its checks gives a `CheckedSplit` whose
targets are the run's output, and leaves the data unchanged, so the rest needs a certificate only
at the targets of a checked split and at the same data. -/
theorem finishScript_bind_checked {N : OracleBundle} {C : Type} {q : OracleProtocolSpec}
    [Choreo.HasUniformChallenges q]
    {k : SplitTargets keccak → Choreo .oracle (.base B) N Unit Unit C q} {d : B.Data}
    {state : Prop} {post : C → N.Data → Prop} {cost : Errors q}
    (rest : ∀ split : CheckedSplit keccak claims, Checked (k split.targets) d state post cost) :
    Checked ((finishScript keccak claims B honest).bind k) d state post
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finishSpec keccak) (fun _ => q)
        (fun _ => 0) fun _ => cost) := by
  refine Checked.bind_of_accepts (mid := fun _ _ => state) ?_ ?_
  · by_cases hs : state
    · exact Checked.of_holds hs
    · exact Checked.impossible fun _ h => hs h
  · rintro ⟨targets, tail⟩ ok
    obtain ⟨split, rfl⟩ := (finishScript_accepts d targets tail).1 ok
    rw [finishScript_eval_output]
    exact rest split

end BinaryJoltQed.Piop.Keccak.Link
