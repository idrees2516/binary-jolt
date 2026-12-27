import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair
import BinaryJoltQed.Piop.Memory.Read.Proofs.PairDegree
import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.Assembly

/-!
# Completeness and soundness of the memory read batch with pair reads

With the flag `true` the memory read batch is `pairPortProtocol`. It reads true claims about the
register state with pair writes (`pairInputLanguage`) and gives true claims at the round point
(`pairOutputLanguage`). The honest prover always passes. Soundness is round by round: if the
claims before a challenge are false, they turn true at that challenge with probability at most
the error that `pairRoundError` gives it. A Sum-check round costs its degree over the field
size. The other draws cost the bounds listed in `pairRoundError`.

All three properties follow from one statement, `PairBatchCarries`: the batch carries true input
claims to true output claims, with the errors of `pairRoundError`. The configured batch proves
its counterpart as `configured_certificate`. `pairBatchCarries` proves it from the certificate
of the steps of the batch (`pair_certificate`).

## Main definitions

* `PairBatchCarries`: the pair batch carries its claims and a side condition through every
  challenge.

## Main statements

* `pairBatchCarries`: the pair batch carries its claims through every challenge.
* `pairRead_complete`: the pair batch is complete with error zero.
* `pairRead_round_by_round_sound`: it is round-by-round sound with the errors of
  `readRoundError true`.
* `pairRead_knowledge_sound`: it is round-by-round knowledge sound with the same errors.
* `readProtocol_complete`, `readProtocol_round_by_round_sound`, `readProtocol_knowledge_sound`:
  the statements `PairReadComplete`, `PairReadRoundByRoundSound`, `PairReadKnowledgeSound`,
  for both flags.
-/

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

-- Instance search does not see `readUniformChallenges true` through the reducible spec, so the
-- uniform draws of the pair batch are supplied directly. They are the same instance.
attribute [local instance] pairUniformChallenges

/-- **The pair batch carries its claims through every challenge.** Fix the oracle data. Then
the batch has a soundness certificate (`Certificate`) from true input claims to true output
claims. A false claim turns true at a challenge with at most the probability of
`pairRoundError`. The honest prover keeps true claims true.

The side condition `M` on the list of round challenges rides along, as in
`configured_certificate`. It lets the mirror claims share the rounds. `CarriesThroughRounds`
bounds how often a challenge can make it true. `PlanOccupied` is the premise of the configured
batch: every listed family does something.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
def PairBatchCarries : Prop :=
  ∀ (config : ReadConfig) (oracle : OracleBundle) (bitsOf : oracle.Data → ReadBits config)
    (plan : PortPlan) (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (data : oracle.Data) (input : PairReadInput config plan) (M : List F128 → Prop),
    PlanOccupied plan → CarriesThroughRounds M →
    Certificate (pairPortProtocol config oracle bitsOf plan hooks reads input) data data
      ((input, data) ∈ pairInputLanguage config oracle bitsOf plan hooks reads ∧ M [])
      (fun y => (y, data) ∈ pairOutputLanguage config oracle bitsOf plan hooks reads ∧
        M (List.ofFn (Fin.append y.1.aRam y.1.r₄)))
      (pairRoundError plan config.logKRam config.logT)

/-- **The pair batch carries its claims through every challenge**, for every plan. It is
`pair_certificate`, which does not need the plan to be occupied.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairBatchCarries : PairBatchCarries :=
  fun config oracle bitsOf plan hooks reads data input M _ carry =>
    pair_certificate config oracle bitsOf plan hooks reads data input M carry

/-- **With pair reads the memory read batch is complete with error zero.** The honest prover
passes from true input claims over the register state with pair writes to true output claims.
Its certificate is `pairBatchCarries`. `PlanOccupied` is the premise of the
configured batch: every listed family does something.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairRead_complete (config : ReadConfig)
    (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (challenges : StatefulOracle unifSpec
      (challengeSpec oracleRoles (readProtocolSpec true plan config.logKRam config.logT)))
    (occupied : PlanOccupied plan) :
    (Choreo.oracleReduction (readProtocol true config oracle bitsOf plan hooks reads)).completeness
      challenges
      {claim | claim.1 ∈ readInputLanguage true config oracle bitsOf plan hooks reads}
      {claim | claim.1 ∈ readOutputLanguage true config oracle bitsOf plan hooks reads} 0 := by
  apply Choreo.PerfectlyComplete.completeness
  rintro ⟨input, data⟩ ⟨⟩ valid obs hobs
  have cert := pairBatchCarries config oracle bitsOf plan hooks reads data input (fun _ => True)
    occupied noMirrors
  obtain ⟨ok, same, out, _⟩ := cert.honest ⟨valid, trivial⟩ obs hobs
  refine ⟨ok, ?_⟩
  change obs.2.1.1 ∈ pairOutputLanguage config oracle bitsOf plan hooks reads
  rw [← same] at out
  exact out

/-- **With pair reads the memory read batch is round-by-round sound.** If the claims before a
challenge are false, they turn true at that challenge with probability at most its error in
`readRoundError true`, which is `pairRoundError`. A Sum-check round costs $3/q$ in the low
address rounds and $4/q$ in the others. The draws before Sum-check cost the bounds that
`pairRoundError` lists for them. Its certificate is `pairBatchCarries`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairRead_round_by_round_sound (config : ReadConfig)
    (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (occupied : PlanOccupied plan) :
    (Choreo.oracleVerifier (readProtocol true config oracle bitsOf plan hooks reads)).rbrSoundness
      (readInputLanguage true config oracle bitsOf plan hooks reads)
      (readOutputLanguage true config oracle bitsOf plan hooks reads)
      (readRoundError true plan config.logKRam config.logT) := by
  apply sound_of_certificates
  intro input data
  exact (pairBatchCarries config oracle bitsOf plan hooks reads data input (fun _ => True) occupied
    noMirrors).congr ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)

/-- **With pair reads the memory read batch is round-by-round knowledge sound**, with an empty
auxiliary witness and the errors of `pairRead_round_by_round_sound`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairRead_knowledge_sound (config : ReadConfig)
    (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (plan : PortPlan)
    (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
    (occupied : PlanOccupied plan) :
    (Choreo.oracleVerifier
        (readProtocol true config oracle bitsOf plan hooks reads)).rbrKnowledgeSoundness
      (fun input (_ : Unit) =>
        input ∈ readInputLanguage true config oracle bitsOf plan hooks reads)
      (fun _ _ output (_ : Unit) =>
        output ∈ readOutputLanguage true config oracle bitsOf plan hooks reads)
      (readRoundError true plan config.logKRam config.logT) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (pairRead_round_by_round_sound config oracle bitsOf plan hooks reads occupied)

/-- **The memory read batch is complete with error zero, with or without pair reads.** -/
theorem readProtocol_complete : PairReadComplete := by
  intro pair config oracle bitsOf plan hooks reads challenges occupied
  cases pair
  · exact readProtocol_false_complete config oracle bitsOf plan hooks reads challenges occupied
  · exact pairRead_complete config oracle bitsOf plan hooks reads challenges occupied

/-- **The memory read batch is round-by-round sound, with or without pair reads.** -/
theorem readProtocol_round_by_round_sound :
    PairReadRoundByRoundSound := by
  intro pair config oracle bitsOf plan hooks reads occupied
  cases pair
  · exact readProtocol_false_round_by_round_sound config oracle bitsOf plan hooks reads occupied
  · exact pairRead_round_by_round_sound config oracle bitsOf plan hooks reads occupied

/-- **The memory read batch is round-by-round knowledge sound, with or without pair reads.** -/
theorem readProtocol_knowledge_sound : PairReadKnowledgeSound := by
  intro pair config oracle bitsOf plan hooks reads occupied
  cases pair
  · exact readProtocol_false_knowledge_sound config oracle bitsOf plan hooks reads occupied
  · exact pairRead_knowledge_sound config oracle bitsOf plan hooks reads occupied

end BinaryJoltQed.Piop.Memory.Read
