import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.Batching
import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.Report
import BinaryJoltQed.Piop.Memory.Read.Proofs.PairDegree

/-!
# The certificate of the pair batch

The pair batch carries true input claims to true output claims through every challenge. The
certificate chains the steps of the batch in order: the first draw (`pairOutput_step`), the
comparison phases (`pairComparisons_step`), the protection and batching draws
(`pairBatch_step`), the scheduled Sum-check rounds (`pairRounds_mapped_certificate`) and the
report (`pairReport_certificate`). It has the shape of the certificate of the batch without
pair reads (`configured_certificate`).

## Main statements

* `pair_certificate`: the pair batch has a certificate from `pairInputLanguage` to
  `pairOutputLanguage` with the errors of `pairRoundError`.
-/

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

/-- **The pair batch carries its claims through every challenge.** Fix the oracle data. True
input claims (`pairInputLanguage`) give true output claims (`pairOutputLanguage`) with the
honest prover. A false claim turns true at a challenge with at most the probability of
`pairRoundError`. The side condition `M` on the round challenges rides along. The premise
`carry` bounds how often a round challenge can make it true.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pair_certificate (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (data : oracle.Data) (input : PairReadInput config plan) (M : List F128 → Prop)
    (carry : CarriesThroughRounds M) :
    letI := pairUniformChallenges plan config.logKRam config.logT
    Certificate (pairPortProtocol config oracle bitsOf plan hooks reads input) data data
      ((input, data) ∈ pairInputLanguage config oracle bitsOf plan hooks reads ∧ M [])
      (fun y => (y, data) ∈ pairOutputLanguage config oracle bitsOf plan hooks reads ∧
        M (List.ofFn (Fin.append y.1.aRam y.1.r₄)))
      (pairRoundError plan config.logKRam config.logT) := by
  let _ := pairOutputDrawSampleable config.logKRam (portComparisons plan)
  let _ := protectionDrawSampleable config.logKRam plan
  let _ := pairComparisonsUniformChallenges (portComparisons plan)
  let _ := pairValuesUniformChallenges plan
  let claims := input.1.native plan
  let memory := input.1.memory plan
  let u := pairRegisterValues config (bitsOf data) (reads.tag data) (reads.high data) claims
  let v : PairRegisterValues := (registerClaims claims, input.2)
  refine Certificate.congr (P := pairBeforeOutput config hooks (bitsOf data) data claims memory
      u v ∧ M []) ?_ (and_congr_left' (pairInputLanguage_iff config bitsOf hooks reads data input))
    (fun _ => Iff.rfl)
  refine pairOutput_step config hooks (bitsOf data) data claims memory u v M rfl ?_
  intro τ
  refine Certificate.bind
    (pairComparisons_step config hooks (bitsOf data) data claims memory u v M τ) ?_
  intro out
  let x := pairOutputPoint (portComparisons plan) τ
  let γ := pairRegisterCoefficients (portComparisons plan) τ out
  let native := pairComparisonNative (portComparisons plan) out
  refine pairBatch_step config oracle bitsOf hooks reads data claims input.2 memory M x γ native
    rfl (fun _ => rfl) ?_
  intro d β
  let s := β ⬝ᵥ pairTargets γ claims.rs1Value claims.rs2Value claims.rdPreValue
    claims.ramReadValue input.2 (native, d) memory
  exact Certificate.bind
    (pairRounds_mapped_certificate config oracle bitsOf hooks reads data claims.p claims.r₃ x γ
      (native, d) β s _ M carry)
    (fun y => pairReport_certificate config oracle bitsOf hooks reads claims x γ (native, d) β y
      data M)

end BinaryJoltQed.Piop.Memory.Read
