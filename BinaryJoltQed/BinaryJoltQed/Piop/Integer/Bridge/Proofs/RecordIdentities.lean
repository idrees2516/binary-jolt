import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Certificate
import BinaryJoltQed.Piop.Stages.M.Bridge.Coverage.Bridge

/-!
# The pointer identities of the M certificate

The M certificate's pointer identities (`PointerIdentities`) hold on every oracle: interpolation
makes the direct digit products the extensions of the pointer indicators, and characterizes the
certificate identities and the coverage identity at every cycle point
(`CertificateProofs.pointer_residual_degrees`, `CertificateProofs.pointer_identities_iff`). So
the trace facts alone give the input claims of the M checks after `router.cycles` on the bridge.

This is a proved fact, not a premise: the digit identity holds at every cycle point. It is
separate from `PointerTensorsHold`, which concerns the tensor claims that the record reduction's
reads become. The generic RV64IM tail certificate (`rv64imTailOStage_cert`) takes
`PointerTensorsHold` as a premise for any tensor-claim family, and `M.pointerFamily_holds` proves
it for the family that Rust builds, given that the table view reads the pointer layout's cells
(`PointerCellsAgree`) and the batch size equality.

## Main statements

* `Integer.Bridge.pointerIdentities_holds`: the pointer identities hold.
* `Stages.M.bridgeRecordView_coveragePre_of_trace`: the output claims of `router.cycles`, the
  carried claims, one-hot digits and the coverage identity at every cycle give the input claims
  of the M checks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open Interactive CertificateProofs

variable {O : OracleBundle}

/-- **The pointer identities of the M certificate hold** on every oracle. -/
theorem pointerIdentities_holds (view : BridgeView O) (certificate : PointerCertificateView view)
    (data : O.Data) : PointerIdentities view certificate data :=
  ⟨(pointer_residual_degrees view certificate data).1,
    (pointer_identities_iff view certificate data).1.mpr,
    (pointer_identities_iff view certificate data).2.mpr⟩

end BinaryJoltQed.Piop.Integer.Bridge

namespace BinaryJoltQed.Piop.Stages.M

open Interactive
open BinaryJoltQed.Verifier.Transcript (F128)
open Integer.Bridge (BridgeView PointerCertificateView liveCountTable)

variable {O : OracleBundle} {NIn NOut Γ : Type} {n : ℕ} {N : Batch O NIn NOut} {ι : Type}

/-- **The trace facts give the input claims of the M checks** on the output of `router.cycles`:
with the carried claims, one-hot digits with zero padding and the coverage identity at every
cycle. -/
theorem bridgeRecordView_coveragePre_of_trace (S : N.Side ι) (view : BridgeView O)
    (certificate : PointerCertificateView view) (T : CycleSources O Γ view.logT n)
    {native : N.SentOut → T.Cell → F128} {bitOf : NIn → Fin Integer.Bridge.wordBits → F128}
    (advice : NOut → F128) (Rest : NOut × T.gather.Out → O.Data → Prop)
    (z : NOut × T.gather.Out) (d : O.Data)
    (post : (rv64imRouterCyclesStage N S T native bitOf).Post z d)
    (keep : (bridgeRecordView view certificate T advice).Keep Rest z d)
    (hot : view.pointer.OneHot view.live d)
    (coverage : ∀ cycle, liveCountTable view d cycle + view.otherCountTable d cycle =
      view.adviceTable d cycle) :
    (bridgeRecordView view certificate T advice).CoveragePre Rest z d :=
  bridgeRecordView_coveragePre S view certificate T advice Rest z d post keep
    (Integer.Bridge.pointerIdentities_holds view certificate d) hot coverage

end BinaryJoltQed.Piop.Stages.M
