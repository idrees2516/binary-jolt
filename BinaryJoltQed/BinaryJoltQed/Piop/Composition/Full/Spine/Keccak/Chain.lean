import BinaryJoltQed.Piop.Composition.Full.Spine.Keccak.Statement
import BinaryJoltQed.Piop.Composition.Full.Spine.KeccakDraws
import BinaryJoltQed.Piop.Composition.Full.KeccakLink.RamGathers
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.KeccakNative
import BinaryJoltQed.Piop.Keccak.Link.Routed
import BinaryJoltQed.Piop.Keccak.ArkLib.KeepsTables
import BinaryJoltQed.Piop.Keccak.ArkLib.ReductionAgreement
import BinaryJoltQed.Piop.Keccak.Link.Proofs.NativeRun

/-!
# The native Keccak chain as one script on the host's data

Before `spartan.outer` the verifier runs the native Keccak chain and then draws the RAM gather
coefficients (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:173-181`). The
chain draws the low instance coordinates
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs:212-213`), then reads
the partitions' outputs, draws the partition coordinate, runs the Keccak GKR, and reads and checks
the split values (`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263`). The
routing pass then gives the RAM endpoints (`Routing::finish`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370-496`), and the verifier draws one
coefficient per endpoint (`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:192-197`).

This file writes that chain as one script on the host's data, prices it by its ledger rows, and
certifies it from a correct Keccak trace: the low and top draws at their ledger rows
(`Statement.lean`), then the GKR's certificate and the RAM draw's.

## Main definitions

* `NativeRouted`: what the chain returns, the RAM draw and the routed claims.
* `ramDrawOf`, `ramDrop`: the RAM draw at the routing pass's endpoints with the pass's routed
  claims, then the step that drops the GKR tables.
* `nativeChain`: `routingStep`, `statementStep`, `gkrOnHost`, `finishScript`, then `ramDrop`.
* `RoutedDrawCloses`: the RAM draw closes the router's sum and its routed claims hold.
* `TailCertifiesSegments`: closed RAM endpoints make a native tail's boundary openings true.
* `OutputHalfWritten`: the unproved fact that closed RAM endpoints bind each partition's written
  lanes at the head's lane point.
* `afterStatementError`: the errors of the chain after the statement.

## Main statements

* `nativeChain_exactlyPricedBy`: the chain is exactly priced by the native rows, then the RAM row.
* `gkrOnHost_keepsTables`: the GKR on the host's data ends with the host's data and its view.
* `ramDrop_checked`: the RAM step is certified at its ledger row from "every endpoint closes".
* `ramDrop_routed_checked`: the same, from "every endpoint closes and the routed claims hold".
* `gkrOnHost_nativeTail`: an accepting GKR run on the native statement is a native tail.
* `afterStatement_checked`: after the statement, the chain is certified from a true segment part
  and true written lanes, given `TailCertifiesSegments` and `OutputHalfWritten`.
* `afterStatement_segments_checked`: after the statement, the chain is certified from a true
  segment part of the native statement, with no output table.
* `nativeChain_checked`: the whole chain is certified from a correct Keccak trace on the viewed
  tables on the written lanes, given `TailCertifiesSegments` and `OutputHalfWritten`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Piop.Keccak (Params OutputClaim Claims LanesHold eqAt maskLanes lanePointOf
  lanePointOf_wordClaim keccakTables keccakGkrProtocolSpec
  keccakGkrRoundError keccakGkr_keepsData)
open Piop.Keccak.Link (WrittenChainHolds cornerWidth writtenActual)
open Piop.Keccak.Link (CheckedSplit SplitTargets NativeOutputs NativeTail RamOpenings finishSpec
  finishScript gkrShape nativeStatement ramEndpoints ramEndpoints_length routingOpenings
  routingOpenings_checked checkedOpenings RamGathersClose RoutedClaim routedOf ramGathers_checked
  ramEvents_rootError finishScript_bind_checked)
open Ledger.Full (KeccakShape)
open VirtualOperands (RecordTable)
open Router.Slots.Virtual (RamSources)
open scoped ENNReal

variable {O : OracleBundle}

variable (keccak : KeccakShape) (tables : Fin keccak.partitions.length → RecordTable)
  (low : Fin keccak.low → F128) (outputs : NativeOutputs keccak)

/-- **What the native chain returns**: the RAM draw, and the claims that the routing pass hands
to the cycle reduction (`RoutedClaims`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:492-495`). -/
structure NativeRouted where
  /-- The RAM endpoints with their coefficients. -/
  draw : KeccakRamDraw
  /-- The routed claims, in Rust's order. -/
  routed : List (RoutedClaim keccak)

/-- **The RAM draw at the routing pass's endpoints, with the pass's routed claims.** The
endpoints are `ramEndpoints` at the openings the pass reads (`routingEndpoints_eq`). Coefficient
`i` is entry `i` of the drawn vector of `2 + n` values, cast along `ramEndpoints_length`. The
routed claims are `routedOf` at the same openings. Without a middle opening there is no draw:
Rust has failed already (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:377-380`). -/
def ramDrawOf (claims : Claims (gkrShape keccak) F128) (targets : SplitTargets keccak)
    (c : Fin (2 + keccak.partitions.length) → F128) : Option (NativeRouted keccak) :=
  (routingOpenings keccak claims targets).map fun r =>
    ⟨⟨ramEndpoints keccak tables low outputs r,
      fun i => c (Fin.cast (ramEndpoints_length keccak tables low outputs r) i)⟩,
      routedOf targets outputs r⟩

/-- **The RAM draw, then the drop.** It is `Piop.Keccak.Link.keccakRamDraw` of `2 + n`
coefficients, whose output becomes `ramDrawOf`, and its final step keeps the host's data and
drops the GKR tables `T`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:131` (`RoutedClaims::register_ram`) -/
def ramDrop (T : OracleBundle) (claims : Claims (gkrShape keccak) F128)
    (targets : SplitTargets keccak) :
    Choreo .oracle (.base (O.sum T)) O Unit Unit (Option (NativeRouted keccak))
      (keccakRamProtocolSpec (2 + keccak.partitions.length)) :=
  .challenge _ fun c =>
    Choreo.done (ramDrawOf keccak tables low outputs claims targets c) (OracleMap.fst O T)

/-- The protocol of the chain: the routing, the statement, the GKR, the finish, then the RAM
draw. -/
abbrev nativeChainSpec (params : Params F128) : OracleProtocolSpec :=
  PFunctor.FreeM.append (keccakRoutingProtocolSpec keccak) fun _ =>
    PFunctor.FreeM.append (keccakStatementProtocolSpec keccak) fun _ =>
      PFunctor.FreeM.append (keccakGkrProtocolSpec params (gkrShape keccak)) fun _ =>
        PFunctor.FreeM.append (keccakFinishProtocolSpec keccak) fun _ =>
          keccakRamProtocolSpec (2 + keccak.partitions.length)

variable (params : Params F128)

/-- Every challenge of the chain is a uniform draw, given a uniform sampler of the GKR's product
points. -/
instance nativeChainSpec_uniform [SampleableType params.productPoints] :
    Choreo.HasUniformChallenges (nativeChainSpec keccak params) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
      @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
        @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-- **The native Keccak chain on the host's data.** The verifier draws the low instance
coordinates (`routingStep`); the prover sends the outputs (`honestOutputs` gives the honest ones)
and the verifier draws the partition coordinate (`statementStep`). The GKR runs from the native
statement on the tables `view` reads (`gkrOnHost`), the finish reads and checks the split values
(`honestSplit` gives the honest ones), and `ramDrop` draws the RAM coefficients and drops the GKR
tables.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263` (`verify_stream`),
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::verify_native_stream`,
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::register_ram` -/
def nativeChain (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (tables : Fin keccak.partitions.length → RecordTable)
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    [SampleableType params.productPoints] :
    Choreo .oracle (.base O) O Unit Unit (Option (NativeRouted keccak))
      (nativeChainSpec keccak params) :=
  (routingStep (O := O) keccak).bind fun low =>
    (statementStep keccak low honestOutputs).bind fun r =>
      (gkrOnHost params (gkrShape keccak) view (nativeStatement keccak low r.2 r.1)).bind
        fun claims =>
          (finishScript keccak claims _ (honestSplit claims)).bind fun targets =>
            ramDrop keccak tables low r.1 _ claims targets

/-- **The chain is exactly priced by the native rows, then the RAM row.** The premise `points`
is that of `keccakNative_exactlyPricedBy`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:173-181` (`read_body`) -/
theorem nativeChain_exactlyPricedBy (points : 1 < params.productPoints.card) :
    ExactlyPricedBy (keccak.nativeEvents ++ keccak.ramEvents) (nativeChainSpec keccak params) := by
  rw [nativeEvents_eq]
  simp only [List.append_assoc]
  exact ExactlyPricedBy.append (keccakRouting_exactlyPricedBy keccak) fun _ =>
    ExactlyPricedBy.append (keccakStatement_exactlyPricedBy keccak) fun _ =>
      ExactlyPricedBy.append (keccakGkr_exactlyPricedBy params points keccak) fun _ =>
        ExactlyPricedBy.append (keccakFinish_exactlyPricedBy keccak) fun _ =>
          keccakRam_exactlyPricedBy keccak

variable {keccak} in
/-- **The RAM draw closes the router's sum**: the chain drew, and the two Keccak RAM gathers of
the draw have residuals that sum with `other` to zero on the data `d`. -/
def RamDrawCloses {M : OracleBundle} (logT : ℕ) (sources : RamSources M) (other : F128)
    (out : Option (NativeRouted keccak)) (d : M.Data) : Prop :=
  ∃ res : NativeRouted keccak, out = some res ∧
    RamGathersClose logT sources d res.draw.endpoints other res.draw.coefficients

variable {keccak} in
/-- **The RAM draw closes the router's sum and its routed claims hold.** `routedHold` is what the
opening stage certifies of the routed claims: the checkpoint values and flags read on the
committed columns (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:492-495`,
`Routing::finish`, which builds `RoutedClaims`). The chain hands the routed claims on, so its
certificate ends with them. -/
def RoutedDrawCloses {M : OracleBundle} (logT : ℕ) (sources : RamSources M) (other : F128)
    (routedHold : List (RoutedClaim keccak) → Prop) (out : Option (NativeRouted keccak))
    (d : M.Data) : Prop :=
  RamDrawCloses logT sources other out d ∧ ∀ res ∈ out, routedHold res.routed

/-- The RAM step at any count equal to the endpoint count, with any routed claims. -/
theorem ramDrop_checked_of_eq {T : OracleBundle} (logT : ℕ) (r : RamOpenings keccak)
    (routed : List (RoutedClaim keccak))
    (sources : RamSources (O.sum T)) (other : F128) (m : (O.sum T).Data) {count : ℕ}
    (h : (ramEndpoints keccak tables low outputs r).length = count)
    {err : Router.Slots.Errors (keccakRamProtocolSpec count)}
    (price : err ⟨.inl ⟨⟩, rfl⟩ = (Fintype.card F128 : ℝ≥0∞)⁻¹) :
    Checked (.challenge (Fin count → F128) fun c => Choreo.done
        (some (⟨⟨ramEndpoints keccak tables low outputs r, fun i => c (Fin.cast h i)⟩,
          routed⟩ : NativeRouted keccak)) (OracleMap.fst O T)) m
      (∀ e ∈ ramEndpoints keccak tables low outputs r, e.residual sources m = 0)
      (fun out _ => RamDrawCloses logT sources other out m) err := by
  subst h
  refine ramGathers_checked logT keccak tables low outputs r sources m other price fun c => ?_
  by_cases close : RamGathersClose logT sources m (ramEndpoints keccak tables low outputs r) other c
  · exact Checked.of_holds close
  · refine Checked.impossible fun _ ⟨res, eq, closes⟩ => close ?_
    cases eq
    exact closes

/-- **The RAM step is certified at its ledger row.** At a checked split, if some endpoint of the
routing pass does not close, the router's sum closes at the drawn coefficients for at most a
$1/q$ share of them.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:177` (`register_port_gathers`) -/
theorem ramDrop_checked {T : OracleBundle} (logT : ℕ) {claims : Claims (gkrShape keccak) F128}
    (split : CheckedSplit keccak claims) (sources : RamSources (O.sum T)) (other : F128)
    (m : (O.sum T).Data) :
    Checked (ramDrop keccak tables low outputs T claims split.targets) m
      (∀ e ∈ ramEndpoints keccak tables low outputs (checkedOpenings keccak claims split),
        e.residual sources m = 0)
      (fun out _ => RamDrawCloses logT sources other out m)
      (ledgerError keccak.ramEvents (keccakRamProtocolSpec (2 + keccak.partitions.length))) := by
  unfold ramDrop ramDrawOf
  rw [routingOpenings_checked keccak split]
  exact ramDrop_checked_of_eq keccak tables low outputs logT _ _ sources other m _
    (ramEvents_rootError keccak)

/-- **The RAM step with its routed claims is certified at its ledger row.** At a checked split,
if some endpoint of the routing pass does not close or the routed claims are false, the router's
sum closes with true routed claims for at most a $1/q$ share of the drawn coefficients. The
routed claims do not depend on the coefficients, so false routed claims fail at every draw.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-495` (`Routing::finish`) -/
theorem ramDrop_routed_checked {T : OracleBundle} (logT : ℕ)
    {claims : Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (sources : RamSources (O.sum T)) (other : F128)
    (routedHold : List (RoutedClaim keccak) → Prop) (m : (O.sum T).Data) :
    Checked (ramDrop keccak tables low outputs T claims split.targets) m
      ((∀ e ∈ ramEndpoints keccak tables low outputs (checkedOpenings keccak claims split),
        e.residual sources m = 0) ∧
        routedHold (routedOf split.targets outputs (checkedOpenings keccak claims split)))
      (fun out _ => RoutedDrawCloses logT sources other routedHold out m)
      (ledgerError keccak.ramEvents (keccakRamProtocolSpec (2 + keccak.partitions.length))) := by
  by_cases holds : routedHold (routedOf split.targets outputs (checkedOpenings keccak claims split))
  · exact (ramDrop_checked keccak tables low outputs logT split sources other m).weaken
      (fun closes => ⟨closes, holds⟩) fun _ _ h => h.1
  · refine Checked.impossible fun tr h => holds ?_
    have routed := h.2
    unfold ramDrop ramDrawOf at routed
    rw [routingOpenings_checked keccak split] at routed
    exact routed _ rfl

/-- **The GKR on the host's data keeps the host's data and the viewed tables.** The Keccak GKR
reads its tables and hands them on unchanged (`keccakGkr_keepsData`), so its run on the host's
data ends with the host's data beside the tables it viewed.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`, which reads the tables only through
openings) -/
theorem gkrOnHost_keepsTables [SampleableType params.productPoints]
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (claim : OutputClaim (gkrShape keccak) F128) (d : O.Data) (tr) :
    ((gkrOnHost params (gkrShape keccak) view claim).eval d tr).2.2 = (d, view.f d) := by
  rw [gkrOnHost, eval_alongsideView, keccakGkr_keepsData params _ claim (view.f d) tr]
  rfl

/-- **An accepting GKR run on the native statement is a native tail.** If every check of the GKR
on the host's data passes on `tr`, its claims are those of a native tail with the same low draw
and outputs: the transcript decodes into an accepting run of the GKR verifier
(`Piop.Keccak.exists_reduction_of_eval`), and `NativeTail.ofReduction` reads its tail.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:626-627` (`Routing::verify`) -/
theorem gkrOnHost_nativeTail [SampleableType params.productPoints]
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (top : Fin keccak.top.toNat → F128) (d : O.Data) (tr)
    (checks : ∀ chk ∈ ((gkrOnHost params (gkrShape keccak) view
      (nativeStatement keccak low top outputs)).eval d tr).1, chk.holds = true) :
    ∃ run : NativeTail keccak params, run.low = low ∧ run.outputs = outputs ∧
      run.claims = ((gkrOnHost params (gkrShape keccak) view
        (nativeStatement keccak low top outputs)).eval d tr).2.1 := by
  obtain ⟨sameChecks, sameOut, -⟩ := gkrOnHost_runs params (gkrShape keccak) view
    (nativeStatement keccak low top outputs) d tr
  rw [sameChecks] at checks
  obtain ⟨messages, challenges, -, accepts⟩ :=
    Piop.Keccak.exists_reduction_of_eval params _ (view.f d) tr _ checks sameOut.symm
  exact ⟨NativeTail.ofReduction low top outputs messages challenges accepts, rfl, rfl, rfl⟩

/-- **The errors of the chain after the statement**: the GKR's, none for the finish, then the RAM
row's. -/
abbrev afterStatementError : Router.Slots.Errors
    (PFunctor.FreeM.append (keccakGkrProtocolSpec params (gkrShape keccak)) fun _ =>
      PFunctor.FreeM.append (finishSpec keccak) fun _ =>
        keccakRamProtocolSpec (2 + keccak.partitions.length)) :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (keccakGkrProtocolSpec params (gkrShape keccak))
    (fun _ => PFunctor.FreeM.append (finishSpec keccak) fun _ =>
      keccakRamProtocolSpec (2 + keccak.partitions.length))
    (keccakGkrRoundError params (gkrShape keccak)) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finishSpec keccak)
        (fun _ => keccakRamProtocolSpec (2 + keccak.partitions.length)) (fun _ => 0)
        fun _ => ledgerError keccak.ramEvents
          (keccakRamProtocolSpec (2 + keccak.partitions.length))

/-- **Closed RAM endpoints and true routed claims make a native tail's boundary openings
true.** For every native tail and checked split of its claims: if every RAM endpoint
closes on the RAM sources of the host's data `d` beside its viewed tables, and the routed claims
hold, the tail's middle and input openings hold on the viewed starts.

It asks nothing of the output opening, which no RAM endpoint reads in full: the post-state
endpoint reads only the written lanes
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:137`). The pre-state endpoints and
the routed checkpoint claims read the boundary openings
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-474`).
`TailCertifiesSegments.of_reads` proves it from the RAM sources' content and the starts read
from the RAM. -/
def TailCertifiesSegments (routedHold : List (RoutedClaim keccak) → Prop)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128))) (d : O.Data) : Prop :=
  ∀ (run : NativeTail keccak params) (split : CheckedSplit keccak run.claims),
    (∀ e ∈ ramEndpoints keccak tables run.low run.outputs
      (checkedOpenings keccak run.claims split), e.residual sources (d, view.f d) = 0) →
    routedHold (routedOf split.targets run.outputs (checkedOpenings keccak run.claims split)) →
    run.claims.BoundaryHolds (view.f d).start

/-- **The chain after the statement is certified for the segment part of the statement.** Fix
the low and partition draws and the outputs. If the native statement's segment part is false on
the starts viewed from `d` (its 25 claimed lanes are not the permutation of the viewed starts at
the instance point), a run of the GKR, the finish and the RAM step passes every check, closes
the router's sum and ends with true routed claims only after a bad challenge, at the errors
`afterStatementError`.

This is what binds the output lanes that no RAM endpoint reads: the GKR's segment part
(`Piop.Keccak.keccakGkr_segments_rbrSound`), not the output opening. The premises: the packing
is correct and the word tail is defined, and closed RAM endpoints and true routed claims make
the boundary openings true (`TailCertifiesSegments`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:196-227` (`Routing::native_statement`) -/
theorem afterStatement_segments_checked [SampleableType params.productPoints]
    (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (top : Fin keccak.top.toNat → F128)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (routedHold : List (RoutedClaim keccak) → Prop) (d : O.Data)
    (bridge : TailCertifiesSegments keccak tables params routedHold view sources d) :
    Checked ((gkrOnHost params (gkrShape keccak) view
        (nativeStatement keccak low top outputs)).bind fun claims =>
        (finishScript keccak claims _ (honestSplit claims)).bind fun targets =>
          ramDrop keccak tables low outputs _ claims targets)
      d ((nativeStatement keccak low top outputs).SegmentsHold params (view.f d).start)
      (fun out _ => RoutedDrawCloses logT sources other routedHold out (d, view.f d))
      (afterStatementError keccak params) := by
  refine Checked.bind_of_accepts (RunsGkr.segments_checked params _ view hcorrect htail
    (gkrOnHost_runs params (gkrShape keccak) view _) d) fun tr checks => ?_
  obtain ⟨run, rfl, rfl, claims_eq⟩ :=
    gkrOnHost_nativeTail keccak low outputs params view top d tr checks
  rw [gkrOnHost_keepsTables keccak params view _ d tr, ← claims_eq]
  refine finishScript_bind_checked fun split => ?_
  exact (ramDrop_routed_checked keccak tables run.low run.outputs logT split sources other
    routedHold _).weaken (fun h => bridge run split h.1 h.2) fun _ _ h => h

variable {keccak params} in
/-- **The output opening's lane point is the head's lane point** for a native tail. -/
theorem NativeTail.lanePointOf_output (run : NativeTail keccak params) :
    lanePointOf run.claims.output = run.head.2 := by
  rw [run.output_eq]
  exact lanePointOf_wordClaim params _ _ _

/-- **Closed post-state RAM endpoints and true routed claims bind each partition's written lanes
at the head's lane point.** For every native tail and checked split of its claims: if
every RAM endpoint closes on the RAM sources of the host's data `d` beside its viewed tables, and
the routed claims hold, then for every partition `c` the claimed lanes below its written width,
weighted by the lane factor at the head's lane point, sum to the same as the output table's lanes
at the tail's low draw within corner `c` (`writtenActual`), weighted the same way.

How to read it: the post-state endpoint of partition `c` is one equation. Its value sums, over
the written lanes, the lane factor at the opening's lane point times the claimed lane plus the
padded dead output, and its weights read the written RAM words of the partition's records at the
output record point (`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs:117-146`,
`RamGatherPoint::output`). With the viewed output table holding those written words and the dead
output at unallocated records, and the routed output flags true, that equation is this one. It
asks nothing of a lane past the written width, so raising an unwritten lane
(`NativeTail.bump_not_both`) leaves both sides unchanged. It is one equation per partition, not
one per lane: two written lanes can err with opposite weights, which the lane point catches
(`Piop.Keccak.lanesSide_prob`). `OutputHalfWritten.of_tables` proves it from the viewed output
table through the endpoint's multilinear identity (`outputEndpoint_residual_written`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:475-491` (`Routing::finish`) -/
def OutputHalfWritten (routedHold : List (RoutedClaim keccak) → Prop)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128))) (d : O.Data) : Prop :=
  ∀ (run : NativeTail keccak params) (split : CheckedSplit keccak run.claims),
    (∀ e ∈ ramEndpoints keccak tables run.low run.outputs
      (checkedOpenings keccak run.claims split), e.residual sources (d, view.f d) = 0) →
    routedHold (routedOf split.targets run.outputs (checkedOpenings keccak run.claims split)) →
    ∀ c, ∑ l : Fin 25, eqAt run.head.2 l.val *
        maskLanes (cornerWidth keccak c) (run.outputs.lanes c) l =
      ∑ l : Fin 25, eqAt run.head.2 l.val *
        maskLanes (cornerWidth keccak c) (writtenActual params keccak run.low c (view.f d)) l

/-- **The chain after the statement is certified on the written lanes.** Fix the low and
partition draws and the outputs. If the native statement's segment part is false on the viewed
starts, or some partition's claimed lane below its written width is not the output table's at
`low` (`LanesHold`), a run of the GKR, the finish and the RAM step passes every check, closes the
router's sum and ends with true routed claims only after a bad challenge. The errors are the
GKR's (its head's lane point catches a wrong written lane, `RunsGkr.lanes_checked`), none for the
finish, then $1/q$ at the RAM draw.

The premises: the packing is correct and the word tail is defined, closed RAM endpoints and true
routed claims make the boundary openings true (`TailCertifiesSegments`) and bind the written
lanes at the head's lane point (`OutputHalfWritten`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:370-496` (`Routing::finish`) -/
theorem afterStatement_checked [SampleableType params.productPoints]
    (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (top : Fin keccak.top.toNat → F128)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (routedHold : List (RoutedClaim keccak) → Prop) (d : O.Data)
    (bridge : TailCertifiesSegments keccak tables params routedHold view sources d)
    (output : OutputHalfWritten keccak tables params routedHold view sources d) :
    Checked ((gkrOnHost params (gkrShape keccak) view
        (nativeStatement keccak low top outputs)).bind fun claims =>
        (finishScript keccak claims _ (honestSplit claims)).bind fun targets =>
          ramDrop keccak tables low outputs _ claims targets)
      d ((nativeStatement keccak low top outputs).SegmentsHold params (view.f d).start ∧
        LanesHold (cornerWidth keccak) outputs.lanes (writtenActual params keccak low)
          (view.f d))
      (fun out _ => RoutedDrawCloses logT sources other routedHold out (d, view.f d))
      (afterStatementError keccak params) := by
  refine Checked.bind_of_accepts (RunsGkr.lanes_checked params _ view hcorrect htail
    (cornerWidth keccak) outputs.lanes (writtenActual params keccak low)
    (gkrOnHost_runs params (gkrShape keccak) view _) d) fun tr checks => ?_
  obtain ⟨run, rfl, rfl, claims_eq⟩ :=
    gkrOnHost_nativeTail keccak low outputs params view top d tr checks
  rw [gkrOnHost_keepsTables keccak params view _ d tr, ← claims_eq]
  refine finishScript_bind_checked fun split => ?_
  refine (ramDrop_routed_checked keccak tables run.low run.outputs logT split sources other
    routedHold _).weaken (fun h => ⟨bridge run split h.1 h.2, fun c => ?_⟩) fun _ _ h => h
  rw [NativeTail.lanePointOf_output]
  exact output run split h.1 h.2 c

/-- **The native Keccak chain is certified from a Keccak trace on the written lanes.** If the
tables viewed from `d` are not a Keccak trace on the lanes each partition writes
(`WrittenChainHolds`), a run of the whole chain passes every check, closes the router's sum and
ends with true routed claims only after a bad challenge: a bad low draw (at most $L/q$ of the
routing row's $2L/q$), a bad top draw (at most $T/q$ of the statement row's $2T/q$), a bad GKR
challenge, or a bad RAM draw ($1/q$). The errors are the routing and statement rows, then those
of `afterStatement_checked`.

The premises: distinct words have distinct packed values, the packing is correct and the word
tail is defined (`keccakGkr_rbrSound`), and closed RAM endpoints and true routed claims make a
native tail's boundary openings true (`TailCertifiesSegments`) and bind its written lanes at the
head's lane point (`OutputHalfWritten`).
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263` (`verify_stream`) -/
theorem nativeChain_checked [SampleableType params.productPoints]
    (hwords : params.WordsInjective) (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) (view : OracleMap O (keccakTables (gkrShape keccak) F128))
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak)
    (honestSplit : Claims (gkrShape keccak) F128 →
      (O.sum (keccakTables (gkrShape keccak) F128)).Data → SplitTargets keccak)
    (logT : ℕ) (sources : RamSources (O.sum (keccakTables (gkrShape keccak) F128)))
    (other : F128) (routedHold : List (RoutedClaim keccak) → Prop) (d : O.Data)
    (bridge : TailCertifiesSegments keccak tables params routedHold view sources d)
    (output : OutputHalfWritten keccak tables params routedHold view sources d) :
    Checked (nativeChain keccak params view tables honestOutputs honestSplit) d
      (WrittenChainHolds keccak (view.f d))
      (fun out _ => RoutedDrawCloses logT sources other routedHold out (d, view.f d))
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakRoutingProtocolSpec keccak) _
        (ledgerError keccak.routingEvents (keccakRoutingProtocolSpec keccak)) fun _ =>
          combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (keccakStatementProtocolSpec keccak) _
            (ledgerError keccak.statementEvents (keccakStatementProtocolSpec keccak)) fun _ =>
              afterStatementError keccak params) := by
  refine Checked.bind_of_accepts (routingStep_checked keccak params hwords view d)
    fun trLow _ => ?_
  refine Checked.bind_of_accepts (statementStep_checked keccak params view _ honestOutputs d)
    fun trStatement _ => ?_
  exact afterStatement_checked keccak tables _ _ params hcorrect htail view _ honestSplit logT
    sources other routedHold d bridge output

end BinaryJoltQed.Piop.Composition.Full.Spine
