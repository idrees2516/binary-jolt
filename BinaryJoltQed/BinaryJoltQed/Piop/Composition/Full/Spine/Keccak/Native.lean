import BinaryJoltQed.Piop.Composition.Full.Spine.Keccak.Gkr

/-!
# The Keccak GKR as a script on the host's committed data

The native Keccak chain runs the GKR between the statement and the finish
(`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263`,
`Routing::verify_stream`). The GKR reads the committed Keccak tables, which the host sees through
a view `tables` of its committed data. This file writes the GKR as a host script: it reads the
tables through the view and ends with the host's data beside the GKR's output tables. The
script satisfies `RunsGkr` with the view of the second component, so `RunsGkr.finish_checked`
applies to the GKR followed by `finishScript` with no premise on the script.

## Main definitions

* `alongsideView`: a script run on a view of the data, that ends with the data it started
  from beside its own output data.
* `gkrOnHost`: the Keccak GKR on the host's data.

## Main statements

* `eval_alongsideView`: the script's checks and output are those of the script on the
  view; its output data is the start data beside the script's output data.
* `gkrOnHost_runs`: `gkrOnHost` runs the GKR.
* `gkrOnHost_finish_checked`: the GKR on the host's data, then the finish, then any rest, is
  certified from the rest's certificate at every `CheckedSplit`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Piop.Keccak (Params OutputClaim Claims keccakTables keccakGkr keccakGkrProtocolSpec
  keccakGkrRoundError)
open Piop.Keccak.Link (CheckedSplit SplitTargets finishSpec finishScript gkrShape)
open Ledger.Full (KeccakShape)
open scoped ENNReal
open Interactive.Choreo (Mode OracleScope VerifierComp)

/-- **Run a script on a view of the data and keep the data.** `alongsideView s m keep` runs `s`
on the view `m` of the data, with the same messages, challenges and checks. It ends with the data
`keep` reads from its start data, beside the output data of `s`. It is `Choreo.mapBundle` with
that output. -/
def alongsideView : {mode : Mode} → {c c' : OracleScope} → {Out N : OracleBundle} →
    {P Q StmtOut : Type} → {p : mode.Tree} →
    Choreo mode c Out P Q StmtOut p → OracleMap c'.bundle c.bundle → OracleMap c'.bundle N →
    Choreo mode c' (N.sum Out) P Q StmtOut p
  | _, _, _, _, _, _, _, _, _, .finish outputOracles decision, m, keep =>
      .finish (keep.pair (outputOracles.comp m)) (decision.mapBundle m)
  | _, _, _, _, _, _, _, _, _, .send X msg k, m, keep =>
      .send X (fun p d' => msg p (m.f d')) fun x => alongsideView (k x) m keep
  | .oracle, c, c', _, _, _, _, _, _, .sendOracle X I msg k, m, keep =>
      .sendOracle X I (fun p d' => msg p (m.f d')) fun _ =>
        alongsideView (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
          (c' := .extend c' (OracleBundle.of X I))
          (m.par (OracleMap.id (OracleBundle.of X I)))
          (keep.comp (OracleMap.fst c'.bundle (OracleBundle.of X I)))
  | _, _, _, _, _, _, _, _, _, .challenge C k, m, keep =>
      .challenge C fun ch => alongsideView (k ch) m keep
  | _, _, _, _, _, _, _, _, _, .proverUpdate step k, m, keep =>
      .proverUpdate (fun p d' => step p (m.f d')) (alongsideView k m keep)
  | _, _, _, _, _, _, _, _, _, .verifierRun prog k, m, keep =>
      .verifierRun (prog.mapBundle m) fun a => alongsideView (k a) m keep

/-- **The evaluation of a script run alongside a view.** Its checks and output statement are
those of the script on the view of the data. Its output data is the kept data beside the
script's output data. -/
theorem eval_alongsideView : {mode : Mode} → {c c' : OracleScope} → {Out N : OracleBundle} →
    {P Q StmtOut : Type} → {p : mode.Tree} →
    (s : Choreo mode c Out P Q StmtOut p) → (m : OracleMap c'.bundle c.bundle) →
    (keep : OracleMap c'.bundle N) → (d' : c'.bundle.Data) →
    (tr : Generic.Transcript mode.roles p) →
    (alongsideView s m keep).eval d' tr =
      ((s.eval (m.f d') tr).1, (s.eval (m.f d') tr).2.1, keep.f d', (s.eval (m.f d') tr).2.2)
  | _, _, _, _, _, _, _, _, _, .finish _ _, _, _, _, ⟨⟩ => by
      simp only [alongsideView, Choreo.eval, VerifierComp.eval_mapBundle]
      rfl
  | .plain, _, _, _, _, _, _, _, _, .send _ _ k, m, keep, d', ⟨x, tr⟩ =>
      eval_alongsideView (k x) m keep d' tr
  | .oracle, _, _, _, _, _, _, _, _, .send _ _ k, m, keep, d', ⟨x, tr⟩ =>
      eval_alongsideView (k x) m keep d' tr
  | .oracle, c, c', _, _, _, _, _, _, .sendOracle X I _ k, m, keep, d', ⟨x, tr⟩ => by
      have ih := eval_alongsideView (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (c' := .extend c' (OracleBundle.of X I)) (m.par (OracleMap.id (OracleBundle.of X I)))
        (keep.comp (OracleMap.fst c'.bundle (OracleBundle.of X I))) (d', x) tr
      simpa [alongsideView, Choreo.eval, OracleMap.par, OracleMap.id, OracleMap.comp,
        OracleMap.fst] using ih
  | .plain, _, _, _, _, _, _, _, _, .challenge _ k, m, keep, d', ⟨ch, tr⟩ =>
      eval_alongsideView (k ch) m keep d' tr
  | .oracle, _, _, _, _, _, _, _, _, .challenge _ k, m, keep, d', ⟨ch, tr⟩ =>
      eval_alongsideView (k ch) m keep d' tr
  | _, _, _, _, _, _, _, _, _, .proverUpdate _ k, m, keep, d', tr =>
      eval_alongsideView k m keep d' tr
  | _, _, _, _, _, _, _, _, _, .verifierRun _ k, m, keep, d', tr => by
      simp only [alongsideView, Choreo.eval, VerifierComp.eval_mapBundle,
        eval_alongsideView (k _) m keep d' tr]

variable (params : Params F128) [SampleableType params.productPoints] (shape : Piop.Keccak.Shape)
  {O : OracleBundle}

/-- **The Keccak GKR on the host's data.** It runs `keccakGkr` from the claim `claim` on the
tables that `tables` views, and ends with the host's data beside the GKR's output tables.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:260-262`
(`Routing::verify_stream`, which calls `verify_reduction_stream`),
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`) -/
def gkrOnHost (tables : OracleMap O (keccakTables shape F128)) (claim : OutputClaim shape F128) :
    Choreo .oracle (.base O) (O.sum (keccakTables shape F128)) Unit Unit (Claims shape F128)
      (keccakGkrProtocolSpec params shape) :=
  alongsideView (c' := .base O) (keccakGkr params shape claim) tables (OracleMap.id O)

omit [SampleableType params.productPoints] in
/-- **The GKR on the host's data runs the GKR**, with the view of the second component as the
output view. -/
theorem gkrOnHost_runs (tables : OracleMap O (keccakTables shape F128))
    (claim : OutputClaim shape F128) :
    RunsGkr params shape tables claim (OracleMap.snd O (keccakTables shape F128))
      (gkrOnHost params shape tables claim) := fun d tr => by
  rw [gkrOnHost, eval_alongsideView]
  exact ⟨rfl, rfl, rfl⟩

/-- **The GKR on the host's data, then the finish, then a rest.** This is
`RunsGkr.finish_checked` for `gkrOnHost`, with no premise on the GKR script. The rest is
certified from true claims on the GKR's output tables, at every `CheckedSplit`. The errors are
the GKR's, none for the finish, then the rest's.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263` (`verify_stream`) -/
theorem gkrOnHost_finish_checked (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) {keccak : KeccakShape}
    (boundary : OracleMap O (keccakTables (gkrShape keccak) F128))
    (claim : OutputClaim (gkrShape keccak) F128)
    (honest : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    {N : OracleBundle} {C : Type} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    {k : Claims (gkrShape keccak) F128 → SplitTargets keccak →
      Choreo .oracle (.base (O.sum (keccakTables (gkrShape keccak) F128))) N Unit Unit C q}
    {post : C → N.Data → Prop} {cost : Router.Slots.Errors q}
    (rest : ∀ claims m (split : CheckedSplit keccak claims), Checked (k claims split.targets) m
      (claims.Holds m.2.start m.2.outputs) post cost)
    (d : O.Data) :
    Checked ((gkrOnHost params (gkrShape keccak) boundary claim).bind fun claims =>
        (finishScript keccak claims _ (honest claims)).bind (k claims))
      d (claim.Holds params (boundary.f d).start (boundary.f d).outputs) post
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
        (keccakGkrProtocolSpec params (gkrShape keccak))
        (fun _ => PFunctor.FreeM.append (finishSpec keccak) fun _ => q)
        (keccakGkrRoundError params (gkrShape keccak)) fun _ =>
          combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finishSpec keccak)
            (fun _ => q) (fun _ => 0) fun _ => cost) :=
  RunsGkr.finish_checked params hcorrect htail
    (gkrOnHost_runs params (gkrShape keccak) boundary claim) honest rest d

end BinaryJoltQed.Piop.Composition.Full.Spine
