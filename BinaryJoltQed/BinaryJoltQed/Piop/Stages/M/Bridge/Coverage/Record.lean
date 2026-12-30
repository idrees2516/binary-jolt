import BinaryJoltQed.Piop.Integer.Bridge.Proofs.VertexReads
import BinaryJoltQed.Piop.Stages.M.Bridge.Coverage.Bridge
import BinaryJoltQed.Piop.Stages.M.Tail.RecordReduction

/-!
# From the M checks after `router.cycles` to the M record reduction

The pointer certificate draws after `router.cycles` end with the input claim of the record member
that `memory.bytecode` hosts. Rust builds that input in
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`
(lines 159-219): one coefficient $c_j$ per gather, the coverage coefficient $\beta$, the
certificate point $\tau \in \mathbb{F}^m$ and the mirror coefficients $\mu$, drawn in that order
in one phase, and the claim $c_{\mathrm{rec}} = \sum_j c_j W_j + \beta\,\mathrm{count}_M$
(`input`, lines 176-187). It passes the word-bit point $r_{\mathrm{bit}}$ and the cycle point
$r_3$ of `router.cycles` beside it
(`crates/binary-jolt-verifier/src/verifier/lanes.rs:768-774`).

`M.recordInputOfCoverage` is that input, built from the output of the pointer certificate draws
on the bridge view `M.bridgeRecordView`. `M.mRecordClaimHolds_of_coverage` proves that the output
claims of the M checks after `router.cycles` give the input claim of the record reduction,
`MRecordClaimHolds`: the record claim equals the sum of the record summand over the record cube.

The proof has two halves. The output claims say $c_{\mathrm{rec}} = \sum_j c_j \bar W_j + \beta\,
\overline{\mathrm{count}} + \sum_i \mathrm{eq}(\tau, i)\,\mathrm{res}_\mu(i)$
(`RecordView.recordTotal`). Summing the record summand over the cube vertex by vertex gives the
same three terms, once each true pushed weight $\bar W_j$ is written as its record sum
$\sum_i \Omega_j(i, r_{\mathrm{bit}}) \prod_u D_u(i)$ (`M.bridgeRecordView_truePushed`).

## Main definitions

* `M.recordDrawVector`: the pointer certificate vector in Rust's draw order.
* `M.recordInputOfCoverage`: the record reduction's input from the pointer certificate draws.

## Main statements

* `M.cubeSum_recordSummand`: the cube sum of the record summand is the record input claim at the
  record sums of the pushed weights plus the residual sum at $\tau$.
* `M.mRecordClaimHolds_of_coverage`: the output claims of `M.postCyclesMStage` on the bridge view
  give `MRecordClaimHolds` at `M.recordInputOfCoverage`.

## Implementation notes

The vertex evaluation of the record summand is the shared lemma `eval_recordSummand_vertex`
(`Integer/Bridge/Proofs/VertexReads.lean`). Two premises of the main statement are facts about
other components: `M.CycleSources.PushesRecords` (the cycle gather's weight tables are the
bridge's pushed weights) and `Integer.Bridge.DigitsMatchPointer` at $r_3$, which
`Integer.Bridge.pointerIdentities_holds` proves outside this layer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive MvPolynomial
open BinaryJoltQed.Piop.Hosted (cubeSum)
open BinaryJoltQed.Verifier.Transcript (F128)
open Integer (cubeWeight multilinearAt)
open Integer.Bridge

namespace M

variable {O : OracleBundle} (view : BridgeView O) (certificate : PointerCertificateView view)

/-- **The pointer certificate vector** in Rust's draw order: the gather coefficients $c_j$ (the
first `sourceCount` entries of `combined`), the coverage coefficient $\beta$ (its last entry), the
certificate point $\tau$ and the mirror coefficients $\mu$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:179-190` -/
def recordDrawVector (combined : Fin (view.sourceCount + 1) → F128)
    (τ : Fin view.logRecords → F128) (μ : Fin certificate.mirrorCount → F128) :
    Fin (pointerDrawCount view certificate) → F128 :=
  Fin.append (fun j => combined j.castSucc)
    (Fin.append (fun _ : Fin 1 => combined (Fin.last _)) (Fin.append τ μ))

section Draws

variable (combined : Fin (view.sourceCount + 1) → F128) (τ : Fin view.logRecords → F128)
  (μ : Fin certificate.mirrorCount → F128)

/-- The gather coefficients of the vector are the first entries of `combined`. -/
@[simp] theorem gatherCoefficients_recordDrawVector :
    gatherCoefficients (recordDrawVector view certificate combined τ μ) =
      fun j => combined j.castSucc := by
  funext j
  simp only [gatherCoefficients, recordDrawVector, Fin.append_left]

/-- The coverage coefficient of the vector is the last entry of `combined`. -/
@[simp] theorem coverageCoefficient_recordDrawVector :
    coverageCoefficient (recordDrawVector view certificate combined τ μ) =
      combined (Fin.last _) := by
  simp only [coverageCoefficient, recordDrawVector, Fin.append_right, Fin.append_left]

/-- The certificate point of the vector is `τ`. -/
@[simp] theorem certificatePoint_recordDrawVector :
    certificatePoint (recordDrawVector view certificate combined τ μ) = τ := by
  funext k
  simp only [certificatePoint, recordDrawVector, Fin.append_right, Fin.append_left]

/-- The mirror coefficients of the vector are `μ`. -/
@[simp] theorem mirrorCoefficients_recordDrawVector :
    mirrorCoefficients (recordDrawVector view certificate combined τ μ) = μ := by
  funext k
  simp only [mirrorCoefficients, recordDrawVector, Fin.append_right]

end Draws

section CubeSum

variable
  (weights : Fin view.sourceCount → Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
  (bits : Fin wordBits → F128) (cycles : Fin view.logT → F128)
  (draws : Fin (pointerDrawCount view certificate) → F128) (d : O.Data)

/-- **The cube sum of the record summand**: the record input claim
$\sum_j c_j \sum_i \Omega_j(i, r_{\mathrm{bit}}) \prod_u D_u(i) + \beta \sum_{i < \mathit{live}}
\prod_u D_u(i)$ plus the residual sum $\sum_i \mathrm{eq}(\tau, i)\,\mathrm{res}_\mu(i)$, with
every digit product read at the cycle point. No certified pointer is assumed: the residual sum
is kept. -/
theorem cubeSum_recordSummand :
    cubeSum (recordSummand view certificate weights bits cycles draws d) =
      recordInputClaim draws
          (fun j => ∑ i, weightAtBit (weights j) bits i * digitProduct certificate d cycles i)
          (∑ i : Fin (2 ^ view.logRecords),
            if i.val < view.live then digitProduct certificate d cycles i else 0) +
        multilinearAt (certificatePoint draws)
          (pointerResidual certificate d cycles (mirrorCoefficients draws)) := by
  rw [cubeSum_eq_sum, recordInputClaim]
  simp only [eval_recordSummand_vertex, recordWeightTable, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, multilinearAt]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]

end CubeSum

variable {Γ NOut : Type} (T : CycleSources O Γ view.logT view.sourceCount)
  (advice : NOut → F128)

/-- **The input of the M record reduction built from the pointer certificate draws** on the
bridge view: the word-bit point $r_{\mathrm{bit}}$ and the cycle point $r_3$ of `router.cycles`,
the pointer certificate vector $(c, \beta, \tau, \mu)$ in draw order, and the claim
$\sum_j c_j W_j + \beta\,\mathrm{count}_M$ over the sent pushed weights and coverage
contribution.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`
(lines 159-219) -/
def recordInputOfCoverage (w : (bridgeRecordView view certificate T advice).Mirrored) :
    MRecordInput view certificate where
  bitPoint := T.bitPoint w.input
  cyclePoint := T.cyclePoint w.input
  draws := recordDrawVector view certificate w.combined.value w.pointed.point w.mirror
  claim := (bridgeRecordView view certificate T advice).recordClaim w

/-- **The M checks after `router.cycles` give the input claim of the M record reduction.** Let
`u` be an output of `M.postCyclesMStage` over the bridge view whose output claims hold, and let
the gather weights be those of the gather member's input claims, `T.gatherState u.input`. Then
the record reduction's input built from `u` (`recordInputOfCoverage` of `u.mirrored`: the points
`T.bitPoint u.input` and `T.cyclePoint u.input`, the draws $(c, \beta, \tau, \mu)$ and the
record claim $c_{\mathrm{rec}}$) holds (`MRecordClaimHolds`): $c_{\mathrm{rec}}$ is the sum of the
record summand over the record cube. These are the challenges Rust hands to the record
reduction. The statement reads the claims through the named accessors `Folded.input`,
`Folded.mirrored` and `CycleSources.cyclePoint`/`gatherState`/`bitPoint`, which unfold to the
positional reads of the earlier form by definition.

Premises: `push`, the cycle gather's weight tables are the bridge's pushed weight tables of the
gather weights $\Omega_j$, which may depend on the gather member's input; `digits`, the direct
digit products of the live records extend their pointer indicators at $r_3$
(`Integer.Bridge.pointerIdentities_holds` proves it outside this layer); `live`, each gather
weight vanishes off the live records. -/
theorem mRecordClaimHolds_of_coverage {Rest : NOut × T.gather.Out → O.Data → Prop}
    {gatherWeights : RouterCyclesInput Γ view.sourceCount → Fin view.sourceCount →
      Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128}
    (u : (bridgeRecordView view certificate T advice).Folded) (d : O.Data)
    (post : (postCyclesMStage (bridgeRecordView view certificate T advice) Rest).Post u d)
    (push : T.PushesRecords view gatherWeights)
    (digits : DigitsMatchPointer certificate d (T.cyclePoint u.input))
    (live : ∀ j, WeightsOnLive view.live
      (gatherWeights (T.gatherState u.input) j)) :
    MRecordClaimHolds view certificate
      (gatherWeights (T.gatherState u.input))
      (recordInputOfCoverage view certificate T advice u.mirrored) d := by
  have folded : (bridgeRecordView view certificate T advice).FoldedPost Rest u d := post
  unfold MRecordClaimHolds mRecordReductionSummand recordInputOfCoverage
  dsimp only
  rw [folded.2.1, RecordView.recordTotal, RecordView.recordBase, RecordView.mirrorSum,
    cubeSum_recordSummand, recordInputClaim]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_) ?_
  · rw [bridgeRecordView_truePushed view certificate T advice _ d push digits live j]
    exact congrArg (· * _)
      (congrFun (gatherCoefficients_recordDrawVector view certificate _ _ _) j).symm
  · exact congrArg (· * _) (coverageCoefficient_recordDrawVector view certificate _ _ _).symm
  · exact congrArg₂ multilinearAt (certificatePoint_recordDrawVector view certificate _ _ _).symm
      (congrArg (pointerResidual certificate d _)
        (mirrorCoefficients_recordDrawVector view certificate _ _ _).symm)

end M

end BinaryJoltQed.Piop.Stages
