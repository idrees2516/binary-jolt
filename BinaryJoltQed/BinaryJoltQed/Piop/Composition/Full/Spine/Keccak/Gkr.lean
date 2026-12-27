import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.WrittenLanes
import BinaryJoltQed.Piop.Composition.Full.Sound.Transport
import BinaryJoltQed.Piop.Keccak.Link.Finish

/-!
# The Keccak GKR certificate on the host's committed data

`Piop.Keccak.keccakGkr_rbrSound` certifies the Keccak GKR over its own oracle, the committed
Keccak tables. The host verifier reads committed data of another shape. An oracle map `tables`
answers the GKR's table queries from the host's data: it is the view of the committed sheets as
Keccak tables. This file restates the GKR's certificate there.

Two forms. The first runs the GKR through the map (`Choreo.mapBundle`), and its output oracles
are the tables. The second is for a host script that keeps the host's data: it needs only that
the script's checks and output claims are the GKR's on the viewed tables, and that its output
data views as the GKR's output tables (`RunsGkr`). The native Keccak exchange runs the GKR in
this second form, between the statement and the finish.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::verify_native_stream`,
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`)

## Main definitions

* `RunsGkr`: a host script runs the Keccak GKR on the tables that `tables` views.

## Main statements

* `keccakGkr_checked_mapBundle`: the GKR through the map is certified from a true output claim.
* `RunsGkr.checked`: a host script that runs the GKR has the same certificate.
* `RunsGkr.segments_checked`: the same for the segment part alone, with no output table.
* `RunsGkr.lanes_checked`: the same for the segment part and each partition's written lanes,
  with the written-lane side on the output opening.
* `RunsGkr.finish_checked`: the GKR, then the finish stage `finishScript`, then any rest, is
  certified from the rest's certificate at every `CheckedSplit`. The finish adds no error.

## What the native exchange must be

The native exchange is `KeccakParts.native` (`Slots.lean`), the chain `nativeChain`
(`Chain.lean`) on the host's data. Rust's native chain is
`KeccakChain::verify_native_stream`
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::verify_native_stream`,
called at `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:173-180`), then
`register_ram` (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:181`). Its GKR
segment is `gkrOnHost` (`Native.lean`), which satisfies `RunsGkr` (`gkrOnHost_runs`), so
`gkrOnHost_finish_checked` certifies it with the finish. `nativeChain` (`Chain.lean`) is the whole
chain as one script, with the RAM openings of the routing pass (`routingOpenings`). The host's
transcript after the chain is the field `KeccakParts.afterNative`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Piop.Keccak (Params OutputClaim Claims keccakTables keccakGkr keccakGkrProtocolSpec
  keccakGkrRoundError)
open Piop.Keccak.Link (CheckedSplit SplitTargets finishSpec finishScript gkrShape
  finishScript_bind_checked)
open Ledger.Full (KeccakShape)
open scoped ENNReal

variable (params : Params F128) [SampleableType params.productPoints] (shape : Piop.Keccak.Shape)
  {O : OracleBundle} (tables : OracleMap O (keccakTables shape F128))

/-- **The Keccak GKR on the host's data.** Run the GKR on the claim `claim`, reading the tables
through `tables`. If the output claim is false on the viewed tables, a run passes every check and
ends with true openings only after a bad challenge, at the errors `keccakGkrRoundError`.

The premises are those of `keccakGkr_rbrSound`: the packing is correct and the word tail is
defined.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`) -/
theorem keccakGkr_checked_mapBundle (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) (claim : OutputClaim shape F128) (d : O.Data) :
    Checked ((keccakGkr params shape claim).mapBundle (c' := .base O) tables) d
      (claim.Holds params (tables.f d).start (tables.f d).outputs)
      (fun out t => out.Holds t.start t.outputs) (keccakGkrRoundError params shape) :=
  Transport.checked_mapBundle tables
    (Checked.of_sound (Piop.Keccak.keccakGkr_rbrSound params hcorrect htail) id fun _ h => h)

/-- **A host script runs the Keccak GKR** on the tables that `tables` views, from the claim
`claim`. On every data and transcript, the script makes the GKR's checks and outputs the GKR's
claims, and its output data views as the GKR's output tables.

A script that keeps the host's data meets the last condition when the GKR hands its tables on
unchanged. -/
def RunsGkr (claim : OutputClaim shape F128)
    {M : OracleBundle} (view : OracleMap M (keccakTables shape F128))
    (g : Choreo .oracle (.base O) M Unit Unit (Claims shape F128)
      (keccakGkrProtocolSpec params shape)) : Prop :=
  ∀ d tr,
    (g.eval d tr).1 = ((keccakGkr params shape claim).eval (tables.f d) tr).1 ∧
      (g.eval d tr).2.1 = ((keccakGkr params shape claim).eval (tables.f d) tr).2.1 ∧
        view.f (g.eval d tr).2.2 = ((keccakGkr params shape claim).eval (tables.f d) tr).2.2

/-- **A host script that runs the Keccak GKR is certified as the GKR is.** If the output claim is
false on the viewed tables, a run passes every check and ends with openings true on the viewed
output tables only after a bad challenge, at the errors `keccakGkrRoundError`. -/
theorem RunsGkr.checked (hcorrect : params.rmfe.Correct) (htail : params.WordTailDefined)
    {claim : OutputClaim shape F128} {M : OracleBundle}
    {view : OracleMap M (keccakTables shape F128)}
    {g : Choreo .oracle (.base O) M Unit Unit (Claims shape F128)
      (keccakGkrProtocolSpec params shape)}
    (runs : RunsGkr params shape tables claim view g) (d : O.Data) :
    Checked g d (claim.Holds params (tables.f d).start (tables.f d).outputs)
      (fun out m => out.Holds (view.f m).start (view.f m).outputs)
      (keccakGkrRoundError params shape) := by
  obtain ⟨tree⟩ := Checked.of_sound (a := claim) (d := tables.f d)
    (post := fun out t => out.Holds t.start t.outputs)
    (Piop.Keccak.keccakGkr_rbrSound params hcorrect htail) id fun _ h => h
  refine ⟨tree.weaken id fun tr h => ?_⟩
  obtain ⟨checks, out, data⟩ := runs d tr
  rw [← checks, ← out, ← data]
  exact h

/-- **A host script that runs the Keccak GKR is certified for the segment part alone.** If the
segment part of the output claim fails on the viewed starts (`OutputClaim.SegmentsHold`), a run
passes every check and ends with boundary openings true on the viewed starts only after a bad
challenge, at the errors `keccakGkrRoundError`, whatever the output table holds
(`Piop.Keccak.keccakGkr_segments_rbrSound`).
`crates/binary-jolt-keccak-gkr/src/claims.rs:22-29` (`Claims`) -/
theorem RunsGkr.segments_checked (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) {claim : OutputClaim shape F128} {M : OracleBundle}
    {view : OracleMap M (keccakTables shape F128)}
    {g : Choreo .oracle (.base O) M Unit Unit (Claims shape F128)
      (keccakGkrProtocolSpec params shape)}
    (runs : RunsGkr params shape tables claim view g) (d : O.Data) :
    Checked g d (claim.SegmentsHold params (tables.f d).start)
      (fun out m => out.BoundaryHolds (view.f m).start)
      (keccakGkrRoundError params shape) := by
  obtain ⟨tree⟩ := Checked.of_sound (a := claim) (d := tables.f d)
    (post := fun out t => out.BoundaryHolds t.start)
    (Piop.Keccak.keccakGkr_segments_rbrSound params hcorrect htail) id fun _ h => ⟨h, trivial⟩
  refine ⟨tree.weaken id fun tr h => ?_⟩
  obtain ⟨checks, out, data⟩ := runs d tr
  rw [← checks, ← out, ← data]
  exact h

/-- **A host script that runs the Keccak GKR is certified for the segment part and the written
lanes.** Fix per index `c` the claimed lanes `claimed c`, the true lanes `actual c` read from the
tables and the written width `width c`. If the segment part of the output claim fails on the
viewed starts, or some claimed lane below its width is not the true one, a run passes every check
and ends with true boundary openings and an output opening that meets `lanesSide` only after a
bad challenge, at the errors `keccakGkrRoundError` (`Piop.Keccak.keccakGkr_lanes_rbrSound`).
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`) -/
theorem RunsGkr.lanes_checked (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) {ι : Type} (width : ι → ℕ) (claimed : ι → Fin 25 → F128)
    (actual : ι → Piop.Keccak.KeccakTables → Fin 25 → F128) {claim : OutputClaim shape F128}
    {M : OracleBundle} {view : OracleMap M (keccakTables shape F128)}
    {g : Choreo .oracle (.base O) M Unit Unit (Claims shape F128)
      (keccakGkrProtocolSpec params shape)}
    (runs : RunsGkr params shape tables claim view g) (d : O.Data) :
    Checked g d (claim.SegmentsHold params (tables.f d).start ∧
        Piop.Keccak.LanesHold width claimed actual (tables.f d))
      (fun out m => out.BoundaryHolds (view.f m).start ∧
        Piop.Keccak.lanesSide width claimed actual out.output (view.f m))
      (keccakGkrRoundError params shape) := by
  obtain ⟨tree⟩ := Checked.of_sound (a := claim) (d := tables.f d)
    (post := fun out t => out.BoundaryHolds t.start ∧
      Piop.Keccak.lanesSide width claimed actual out.output t)
    (Piop.Keccak.keccakGkr_lanes_rbrSound params hcorrect htail width claimed actual) id
    fun _ h => h
  refine ⟨tree.weaken id fun tr h => ?_⟩
  obtain ⟨checks, out, data⟩ := runs d tr
  rw [← checks, ← out, ← data]
  exact h

/-- **The GKR, then the finish, then a rest.** A host script `g` runs the GKR of a Keccak
instance, then the finish stage checks the split values of its claims, then `k` runs on the
claims and split values. Suppose the rest is certified from true claims on the viewed output
tables, at every claims and data that `g` may return and every `CheckedSplit` of those claims.
Then the whole is certified from a true output claim on the viewed tables. The errors are the
GKR's, then none for the finish, then the rest's.

`honest` gives the honest prover's split values; soundness does not depend on it.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:310` (`NativeStatement::finish`) -/
theorem RunsGkr.finish_checked (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) {keccak : KeccakShape}
    {boundary : OracleMap O (keccakTables (gkrShape keccak) F128)}
    {claim : OutputClaim (gkrShape keccak) F128} {M : OracleBundle}
    {view : OracleMap M (keccakTables (gkrShape keccak) F128)}
    {g : Choreo .oracle (.base O) M Unit Unit (Claims (gkrShape keccak) F128)
      (keccakGkrProtocolSpec params (gkrShape keccak))}
    (runs : RunsGkr params (gkrShape keccak) boundary claim view g)
    (honest : Claims (gkrShape keccak) F128 → M.Data → SplitTargets keccak)
    {N : OracleBundle} {C : Type} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    {k : Claims (gkrShape keccak) F128 → SplitTargets keccak →
      Choreo .oracle (.base M) N Unit Unit C q}
    {post : C → N.Data → Prop} {cost : Router.Slots.Errors q}
    (rest : ∀ claims m (split : CheckedSplit keccak claims), Checked (k claims split.targets) m
      (claims.Holds (view.f m).start (view.f m).outputs) post cost)
    (d : O.Data) :
    Checked (g.bind fun claims => (finishScript keccak claims M (honest claims)).bind (k claims))
      d (claim.Holds params (boundary.f d).start (boundary.f d).outputs) post
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
        (keccakGkrProtocolSpec params (gkrShape keccak))
        (fun _ => PFunctor.FreeM.append (finishSpec keccak) fun _ => q)
        (keccakGkrRoundError params (gkrShape keccak)) fun _ =>
          combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finishSpec keccak)
            (fun _ => q) (fun _ => 0) fun _ => cost) :=
  Checked.bind (RunsGkr.checked params _ boundary hcorrect htail runs d) fun claims m =>
    finishScript_bind_checked (rest claims m)

end BinaryJoltQed.Piop.Composition.Full.Spine
