import BinaryJoltQed.Piop.Integer.Bridge.Proofs.CertificateLinear
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Coverage
import BinaryJoltQed.Piop.Stages.M.Bridge.CoverageCert
import BinaryJoltQed.Piop.Stages.M.Bridge.CyclesCert
import BinaryJoltQed.Piop.Stages.M.Outer.AuxHost

/-!
# The M checks after `router.cycles` on the bridge

`M.bridgeRecordView` is the record view of the M checks for RV64IM, read from the BitZ bridge:
the residual is the M pointer certificate's residual at the cycle point $r_3$ of
`router.cycles`, the true coverage contribution is the sum of the live records' direct digit
products at $r_3$, and the true $\mathrm{Advice}(r_3)$ is the advice selector's extension at $r_3$
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`,
lines 159-191, and `check_coverage`, lines 262-280). The residual is linear in the mirror
coefficients (`Integer.Bridge.pointerResidual_linear`), so the view carries its affine form and
`M.postCyclesMStage_cert` applies with no premise.

The output claims of `M.rv64imRouterCyclesStage` give the input claims of the M checks on this
view, from the trace facts: one-hot digits with zero padding make the certificate identities
true at $r_3$, and the coverage identity at every cycle gives it at $r_3$. The pushed weights that
the cycle gather outputs are then the record sums over the digit products that the record member
of `memory.bytecode` reduces.

## Main definitions

* `M.bridgeRecordView`: the record view on the bridge.
* `M.CycleSources.PushesRecords`: the cycle gather's weight tables are the bridge's pushed
  weight tables at $r_{\mathrm{bit}}$.

## Main statements

* `M.bridgeRecordView_coveragePre_iff`: on the output claims of `router.cycles`, the input claims
  of the M checks are the carried claims, the certificate identities at $r_3$ and the coverage
  identity at $r_3$.
* `M.bridgeRecordView_coveragePre`: the trace facts give them.
* `M.bridgeRecordView_truePushed`: each true pushed weight is its record sum.

## Implementation notes

The pointer identities (`Integer.Bridge.PointerIdentities`) are a premise here: their proof
(`Integer.Bridge.pointer_identities_iff` and `pointer_residual_degrees`) reads files that this
layer does not import. `Integer.Bridge.pointerIdentities_holds` proves them outside it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open Integer (multilinearAt)
open Integer.Bridge (BridgeView PointerCertificateView pointerResidual pointerResidual_linear
  digitProduct PointerCertified DigitsMatchPointer PointerIdentities liveCountTable
  pushedWeightTable atBitPoint weightAtBit WeightsOnLive wordBits
  multilinearAt_pushedWeightTable)

namespace M

variable {O : OracleBundle} {NIn NOut Γ : Type} {n : ℕ}

/-- **The record view of the M checks on the bridge**, for the cycle gather `T` over the
$\log T$ cycle variables and the native cell `advice`: the residual is the M pointer
certificate's residual at $r_3$, the true count is
$\sum_{i < \mathit{live}} \prod_u D_u(i)$ at $r_3$, and the true $\mathrm{Advice}(r_3)$ is the
extension of the advice selector.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare`
(lines 159-191) -/
def bridgeRecordView (view : BridgeView O) (certificate : PointerCertificateView view)
    (T : CycleSources O Γ view.logT n) (advice : NOut → F128) :
    RecordView O (NOut × T.gather.Out) n T.readCount :=
  cyclesRecordView T advice view.logRecords certificate.mirrorCount
    (fun z d => multilinearAt z.2.r₃ (view.adviceTable d))
    (fun z d => ∑ i : Fin (2 ^ view.logRecords),
      if i.val < view.live then digitProduct certificate d z.2.r₃ i else 0)
    (fun z d μ i => pointerResidual certificate d z.2.r₃ μ i)
    fun z d i =>
      let ⟨b, hb⟩ := pointerResidual_linear certificate d z.2.r₃ i
      ⟨0, b, fun μ => (hb μ).trans (zero_add _).symm⟩

/-- **The cycle gather pushes the bridge's record weights**: on every input $y$ of the gather
member, the weight table of source `j` is the bridge's pushed weight table
$W_j(r_{\mathrm{bit}}, \cdot)$ of the gather weight $\Omega_j(y)$. The gather weights depend on
$y$ because the registration draws them: $\Omega_j$ combines the endpoint and membership
weights with the gather coefficients at the membership point $\tau$.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` (lines 147-177) -/
def CycleSources.PushesRecords (view : BridgeView O) (T : CycleSources O Γ view.logT n)
    (gatherWeights : RouterCyclesInput Γ n → Fin n →
      Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128) : Prop :=
  ∀ y d j, cycleTable view.logT (T.weight y d j) =
    atBitPoint y.pending.bitPoint (pushedWeightTable view (gatherWeights y j) d)

variable {N : Batch O NIn NOut} {ι : Type} (S : N.Side ι) (view : BridgeView O)
  (certificate : PointerCertificateView view) (T : CycleSources O Γ view.logT n)
  {native : N.SentOut → T.Cell → F128} {bitOf : NIn → Fin Integer.Bridge.wordBits → F128}
  (advice : NOut → F128) (Rest : NOut × T.gather.Out → O.Data → Prop)
  (z : NOut × T.gather.Out) (d : O.Data)

/-- With only M and Zicclsm, no other family adds to the advice count. -/
private theorem multilinearAt_otherCountTable (p : Fin view.logT → F128) :
    multilinearAt p (view.otherCountTable d) = 0 := by
  simp only [BridgeView.otherCountTable, multilinearAt, mul_zero, Finset.sum_const_zero]

/-- **The input claims of the M checks on the output of `router.cycles`**: given the output
claims of `M.rv64imRouterCyclesStage`, they are the carried claims, the M certificate identities
at $r_3$, and the coverage identity
$\sum_{i < \mathit{live}} \prod_u D_u(i)(r_3) = \mathrm{Advice}(r_3)$. -/
theorem bridgeRecordView_coveragePre_iff
    (post : (rv64imRouterCyclesStage N S T native bitOf).Post z d) :
    (bridgeRecordView view certificate T advice).CoveragePre Rest z d ↔
      (bridgeRecordView view certificate T advice).Keep Rest z d ∧
        PointerCertified certificate d z.2.r₃ ∧
        (∑ i : Fin (2 ^ view.logRecords),
          if i.val < view.live then digitProduct certificate d z.2.r₃ i else 0) =
          multilinearAt z.2.r₃ (view.adviceTable d) := by
  obtain ⟨⟨-, gather⟩, -⟩ := post
  obtain ⟨pushed, reads⟩ := cyclesRecordView_holds T advice _ _ _ _ _ _ z d gather
  exact ⟨fun ⟨keep, _, _, certified, covered⟩ => ⟨keep, certified, CharTwo.add_eq_zero.mp covered⟩,
    fun ⟨keep, certified, covered⟩ =>
      ⟨keep, reads, pushed, certified, CharTwo.add_eq_zero.mpr covered⟩⟩

/-- **The trace facts give the input claims of the M checks** on the output of `router.cycles`:
one-hot digits with zero padding and the coverage identity at every cycle, with the carried
claims and the pointer identities. -/
theorem bridgeRecordView_coveragePre
    (post : (rv64imRouterCyclesStage N S T native bitOf).Post z d)
    (keep : (bridgeRecordView view certificate T advice).Keep Rest z d)
    (identities : PointerIdentities view certificate d) (hot : view.pointer.OneHot view.live d)
    (coverage : ∀ cycle, liveCountTable view d cycle + view.otherCountTable d cycle =
      view.adviceTable d cycle) :
    (bridgeRecordView view certificate T advice).CoveragePre Rest z d := by
  refine (bridgeRecordView_coveragePre_iff S view certificate T advice Rest z d post).mpr
    ⟨keep, identities.2.1 hot z.2.r₃, ?_⟩
  have h := identities.2.2 coverage z.2.r₃
  rwa [multilinearAt_otherCountTable, add_zero] at h

/-- **The record and cycle pushed weights agree**: when the cycle gather pushes the bridge's
record weights, each true pushed weight $W_j(r_{\mathrm{bit}}, r_3)$ is its record sum
$\sum_i \Omega_j(i, r_{\mathrm{bit}}) \prod_u D_u(i)(r_3)$, with $\Omega_j$ the gather weight on
the gather member's input, the sum the record member reduces
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:176-187`). -/
theorem bridgeRecordView_truePushed {gatherWeights : RouterCyclesInput Γ n → Fin n →
      Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128}
    (push : T.PushesRecords view gatherWeights) (digits : DigitsMatchPointer certificate d z.2.r₃)
    (live : ∀ j, WeightsOnLive view.live (gatherWeights z.2.state j)) (j : Fin n) :
    (bridgeRecordView view certificate T advice).truePushed z d j =
      ∑ i, weightAtBit (gatherWeights z.2.state j) z.2.state.pending.bitPoint i *
        digitProduct certificate d z.2.r₃ i := by
  change mleAt z.2.r₃ (cycleTable view.logT (T.weight z.2.state d j)) = _
  rw [push, ← multilinearAt_eq_mleAt]
  exact multilinearAt_pushedWeightTable view certificate d _ _ _ digits (live j)

end M

end BinaryJoltQed.Piop.Stages
