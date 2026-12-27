import BinaryJoltQed.Piop.Composition.Proofs.Reduction.Native

/-!
# One form for the original oracle terms

Elaboration writes the original bundle, the placed header and the native
configuration of a plan in two forms: through the oracle, placement and cycle
source projections, or directly. The equations below are definitional.
Rewriting a lemma instance and the goal with them gives both the same form, so
the final step of a proof compares equal terms instead of unfolding an
evaluated protocol.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1

open Verifier

namespace Original

variable {frame : Spec.Epoch1.PlacedHeader} {admitted : Admitted}
    {time : frame.logT = admitted.logT} {ram : frame.logKRam = admitted.logKRam}
    {widths : frame.widths = admitted.widths}

theorem oracles_bundle : (oracles frame admitted time).bundle = bundle frame := rfl

theorem placement_frame : (placement frame admitted time ram widths).frame = frame := rfl

theorem source_native
    (plan : Native (oracles frame admitted time) (placement frame admitted time ram widths)) :
    plan.source.native = plan.program := rfl

end Original

end BinaryJoltQed.Piop.Composition.Epoch1
