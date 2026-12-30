import BinaryJoltQed.Piop.Stages.Spartan.LaneCert
import BinaryJoltQed.Piop.Stages.Zicclsm.Outer

/-!
# The certificate of `spartan.outer` for `RV64I_Zicclsm`

`spartanOuterZicclsmStage_cert` certifies stage 1 of the mask-2 verifier with the error
`(4t + 25) / |F|` of `spartanOuterZicclsmStage_errBound`, for every straddle occupancy. The stage
is the outer stage over the mask-2 routed witness, which `laneOuterStage_cert` certifies for any
lane witness.

## Main definitions

None: the file certifies the stage that `Zicclsm/Outer.lean` defines.

## Main statements

* `spartanOuterZicclsmStage_cert`: the stage.
* `spartanOuterZicclsmStage_completeAt`: from the Zicclsm input claims every honest run accepts
  with true output claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive (OracleBundle)

variable (adm : ZicclsmAdmitted) {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable)

/-- **`spartan.outer` for `RV64I_Zicclsm` is certified**, with the error `(4t + 25) / |F|`: from
a vanishing mask-2 lane residual every honest run accepts with the true values of `A`, `B′`, `C″`
at `(ρ₁, r₁)`, and from a residual that does not vanish an accepting run ends with true output
claims only through a bad draw of `τ` or a bad batch challenge. -/
theorem spartanOuterZicclsmStage_cert : (spartanOuterZicclsmStage adm view bitsOf).Cert :=
  laneOuterStage_cert _ _

/-- **Completeness from the Zicclsm input claims**: at committed data `d` with `ZicclsmPre`, every
honest run of the stage accepts, keeps `d`, and ends with output claims true of `d`. -/
theorem spartanOuterZicclsmStage_completeAt {x : SpartanOuterInput} {d : O.Data}
    (h : ZicclsmPre adm view bitsOf d) :
    CompleteAt ((spartanOuterZicclsmStage adm view bitsOf).script x) d
      fun y e => e = d ∧ (spartanOuterZicclsmStage adm view bitsOf).Post y d :=
  (spartanOuterZicclsmStage_cert adm view bitsOf).completeAt
    (spartanOuterZicclsmStage_pre_of_zicclsmPre adm view bitsOf h x)

end BinaryJoltQed.Piop.Stages
