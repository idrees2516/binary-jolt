import BinaryJoltQed.Piop.Memory.Read.Defs.Pair
import BinaryJoltQed.Piop.Memory.Read.Proofs.Security

/-!
# The memory read batch without pair reads

With the flag `false` the batch of `readProtocol` is `configuredProtocol`, so the configured
theorems give completeness and soundness for it. The batch with pair reads needs its own
certificate: the proofs of the configured batch fix three register coefficients, the cubic
codec and products of three tables.

## Main statements

* `readProtocol_false_complete`: the flag `false` case of `PairReadComplete`.
* `readProtocol_false_round_by_round_sound`: the flag `false` case of
  `PairReadRoundByRoundSound`.
* `readProtocol_false_knowledge_sound`: the flag `false` case of `PairReadKnowledgeSound`.
-/

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

/-- **Without pair reads the memory read batch is complete with error zero**, for every tag
table. It is `configured_complete`, because the batch is `configuredProtocol`. -/
theorem readProtocol_false_complete (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (challenges : StatefulOracle unifSpec
      (challengeSpec oracleRoles (readProtocolSpec false plan config.logKRam config.logT)))
    (occupied : PlanOccupied plan) :
    (Choreo.oracleReduction (readProtocol false config oracle bitsOf plan hooks reads)).completeness
      challenges
      {claim | claim.1 ∈ readInputLanguage false config oracle bitsOf plan hooks reads}
      {claim | claim.1 ∈ readOutputLanguage false config oracle bitsOf plan hooks reads} 0 :=
  configured_complete config oracle bitsOf plan hooks challenges occupied

/-- **Without pair reads the memory read batch is round-by-round sound** with the errors of
`configuredRoundError`, for every tag table. -/
theorem readProtocol_false_round_by_round_sound (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (occupied : PlanOccupied plan) :
    (Choreo.oracleVerifier (readProtocol false config oracle bitsOf plan hooks reads)).rbrSoundness
      (readInputLanguage false config oracle bitsOf plan hooks reads)
      (readOutputLanguage false config oracle bitsOf plan hooks reads)
      (readRoundError false plan config.logKRam config.logT) :=
  configured_round_by_round_sound config oracle bitsOf plan hooks occupied

/-- **Without pair reads the memory read batch is round-by-round knowledge sound** with an empty
auxiliary witness and the errors of `configuredRoundError`. -/
theorem readProtocol_false_knowledge_sound (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (occupied : PlanOccupied plan) :
    (Choreo.oracleVerifier
        (readProtocol false config oracle bitsOf plan hooks reads)).rbrKnowledgeSoundness
      (fun input (_ : Unit) =>
        input ∈ readInputLanguage false config oracle bitsOf plan hooks reads)
      (fun _ _ output (_ : Unit) =>
        output ∈ readOutputLanguage false config oracle bitsOf plan hooks reads)
      (readRoundError false plan config.logKRam config.logT) :=
  configured_knowledge_sound config oracle bitsOf plan hooks occupied

end BinaryJoltQed.Piop.Memory.Read
