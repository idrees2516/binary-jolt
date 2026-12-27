import BinaryJoltQed.Piop.Memory.Value.Defs.GenesisRecord
import BinaryJoltQed.Piop.Memory.Value.Proofs.Record

/-!
# Security of the value evaluation with a general genesis term

The value evaluation with the genesis term $g$ (`genesisProtocol`) is `recordProtocol` on a view
whose RAM claims carry $g + \iota$. This module shows that the verifier combines the RAM claims
$\mathrm{RamVal} + g$ and $\mathrm{RamFinal} + g$, as Rust does. It then lifts completeness,
round-by-round soundness and knowledge soundness of `recordProtocol` to the general genesis term.

## Main statements

* `genesisView_ramClaims`: the RAM claims that the verifier combines are $\mathrm{RamVal} + g$
  and $\mathrm{RamFinal} + g$.
* `genesisInputLanguage_initial`: with the public initial-memory evaluation as genesis term, the
  language is `recordInputLanguage`, by definition.
* `genesisInputLanguage_publicImage`: the same for a public image without advice, whose words
  and the input words make up the public initial RAM.
* `genesisView_inputLanguage`: the input language of `genesisView` is `genesisInputLanguage`.
* `genesis_complete`, `genesis_round_by_round_sound`: completeness and round-by-round soundness
  of `genesisProtocol`, with the errors of `recordProtocol`.
* `record_knowledge_sound`, `genesis_knowledge_sound`: round-by-round knowledge soundness of
  `recordProtocol` and `genesisProtocol`, with an empty auxiliary witness.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Value

open scoped ENNReal
open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

variable (config : ValueConfig) {R : Type} (view : UpstreamView config R) (genesis : R → F128)

/-- Adding the same element twice changes nothing in characteristic two. -/
private theorem add_twice (a b : F128) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The verifier combines the claims with the genesis term.** On `genesisView`, the two RAM
claims that the first draw combines (`ramClaims`) are $\mathrm{RamVal} + g$ and
$\mathrm{RamFinal} + g$, with $g$ = `genesis record`.
`claims/val_evaluation.rs::RamValEvaluationSymbolic::input_expression` -/
theorem genesisView_ramClaims (record : R) :
    (fun index => (ramClaims config (projectInput (genesisView config view genesis) record)
      index).1) =
      ![view.ramVal record + genesis record, view.ramFinal record + genesis record] := by
  funext index
  fin_cases index
  · exact add_twice _ _
  · exact add_twice _ _

/-- **The epoch-1 genesis term is an instance.** With the public initial-memory evaluation as the
genesis term, `genesisInputLanguage` is `recordInputLanguage`, by definition. -/
theorem genesisInputLanguage_initial (Carried : R → config.Oracle.Data → Prop) :
    genesisInputLanguage config view
        (fun record => initialMemoryAt config (projectInput view record).aRam
          (projectInput view record).p) Carried =
      recordInputLanguage config view Carried :=
  rfl

/-- **A public image without advice is an instance.** Let every record carry the public image
words `imageWords` and no advice. Let the public initial RAM be the bitwise sum of the image
words and the input words. Then the genesis term of the source is the public initial-memory
evaluation, and `genesisInputLanguage` is `recordInputLanguage`.

The premise `hRam` ties the source to the public initial RAM of the configuration. Admission
keeps the image and the input on disjoint words, so their bitwise sum is the starting RAM. -/
theorem genesisInputLanguage_publicImage (source : GenesisSource config R)
    (imageWords : Fin (2 ^ config.logKRam) → BitVec 64)
    (hImage : ∀ record, source.image record = .publicImage imageWords)
    (hAdvice : ∀ record, source.advice record = none)
    (hRam : ∀ k, config.pub.initialRam k = imageWords k ^^^ source.inputWords k)
    (Carried : R → config.Oracle.Data → Prop) :
    genesisInputLanguage config view (source.termAt view) Carried =
      recordInputLanguage config view Carried := by
  have hTerm : source.termAt view = fun record =>
      initialMemoryAt config (projectInput view record).aRam (projectInput view record).p := by
    funext record
    rw [GenesisSource.termAt, hImage, hAdvice]
    exact genesisAt_public config _ _ hRam _ _
  rw [hTerm]
  rfl

/-- **The input language of the changed view.** A record is in `recordInputLanguage` of
`genesisView` exactly when it is in `genesisInputLanguage` with the genesis term `genesis`. -/
theorem genesisView_inputLanguage (Carried : R → config.Oracle.Data → Prop) :
    recordInputLanguage config (genesisView config view genesis) Carried =
      genesisInputLanguage config view genesis Carried := by
  ext ⟨record, witness⟩
  simp only [recordInputLanguage, genesisInputLanguage, inputLanguage, Set.mem_ofPred_eq,
    RegisterIdentity, RamValueIdentity, RamFinalIdentity, RamValueIdentityWith,
    RamFinalIdentityWith]
  dsimp only [projectInput, genesisView]
  simp only [add_twice]

/-- **Completeness with a general genesis term**, with error zero. If the register identity and
the RAM identities with the genesis term `genesis` hold on the record, and `Carried` holds, the
honest prover's run passes every check. Its appended claims are the true openings, and `Carried`
still holds. -/
theorem genesis_complete (Carried : R → config.Oracle.Data → Prop)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (valueEvaluationProtocolSpec config.logT config.portCount))) :
    (Choreo.oracleReduction (genesisProtocol config view genesis)).completeness oracle
      {claim | claim.1 ∈ genesisInputLanguage config view genesis Carried}
      {claim | claim.1 ∈ recordOutputLanguage config view Carried} 0 := by
  have hComplete := record_complete config R (genesisView config view genesis) Carried oracle
  rw [genesisView_inputLanguage] at hComplete
  exact hComplete

/-- **Round-by-round soundness with a general genesis term**, with the uniform challenges and
the error of each challenge of `RecordRoundByRoundSound`. The verifier of `genesisProtocol` is
round-by-round sound from `genesisInputLanguage` to `recordOutputLanguage`. -/
theorem genesis_round_by_round_sound (Carried : R → config.Oracle.Data → Prop) :
    (Choreo.oracleVerifier (genesisProtocol config view genesis)).rbrSoundness
      (genesisInputLanguage config view genesis Carried) (recordOutputLanguage config view Carried)
      (valueEvaluationRoundError config.logT config.portCount) := by
  have hSound := record_round_by_round_sound config R (genesisView config view genesis) Carried
  rw [genesisView_inputLanguage] at hSound
  exact hSound

/-- **Round-by-round knowledge soundness on interface records**, with the error of each challenge
of `RecordRoundByRoundSound`. The relations are `recordInputLanguage` and `recordOutputLanguage`
with an empty auxiliary witness (`Unit`). The committed data is attached as oracle data, so there
is nothing to extract. The statement is thus no stronger than `record_round_by_round_sound`. -/
theorem record_knowledge_sound (Carried : R → config.Oracle.Data → Prop) :
    (Choreo.oracleVerifier (recordProtocol config view)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ recordInputLanguage config view Carried)
      (fun _ _ output (_ : Unit) => output ∈ recordOutputLanguage config view Carried)
      (valueEvaluationRoundError config.logT config.portCount) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (record_round_by_round_sound config R view Carried)

/-- **Round-by-round knowledge soundness with a general genesis term**, with the error of each
challenge of `RecordRoundByRoundSound`. The input relation is `genesisInputLanguage` and the
output relation is `recordOutputLanguage`, each with an empty auxiliary witness. As for
`record_knowledge_sound`, nothing is extracted beyond the attached oracle data. -/
theorem genesis_knowledge_sound (Carried : R → config.Oracle.Data → Prop) :
    (Choreo.oracleVerifier (genesisProtocol config view genesis)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ genesisInputLanguage config view genesis Carried)
      (fun _ _ output (_ : Unit) => output ∈ recordOutputLanguage config view Carried)
      (valueEvaluationRoundError config.logT config.portCount) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (genesis_round_by_round_sound config view genesis Carried)

end BinaryJoltQed.Piop.Memory.Value
