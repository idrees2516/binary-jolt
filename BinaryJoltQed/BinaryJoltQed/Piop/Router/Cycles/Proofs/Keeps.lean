import BinaryJoltQed.Piop.Router.Cycles.Proofs.ConfiguredCore
import Batteries.Tactic.OpenPrivate

/-!
# The configured router cycle batch keeps the oracle data

The batch reads the committed trace through oracle maps and never changes it. On every
transcript, a run of the batch returns the oracle data it starts from. The batch core gives each
member the same copy of the data, the Sum-check rounds fix challenges in the members' statements
only, and the core returns the lead member's copy. The link phase returns its data unchanged.

## Main results

* `configuredCore_keeps`: the batch core returns the data it starts from.
* `configuredProtocol_keeps`: the configured batch, with or without a link phase, returns the
  data it starts from.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Router.Cycles

open Interactive Interaction Sumcheck PFunctor FreeM Verifier.Transcript Core
open private members rounds blocks from BinaryJoltQed.Piop.Router.Cycles.Proofs.ConfiguredCore

variable {admitted : Verifier.Admitted}

/-- **The batch core returns the data it starts from**, on every transcript.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
theorem configuredCore_keeps {B : OracleBundle} {Stmt : Type}
    (batch : MemberBatch admitted B Stmt) (lead : Fin batch.count) (input : Stmt) (data : B.Data)
    (tr : OracleTranscript (configuredCoreSpec admitted.logT batch.count batch.Opening)) :
    ((configuredCore admitted batch lead input).eval data tr).2.2 = data := by
  let tail := fun _ : Path (quinticCodec.sumcheckProtocolSpec admitted.logT) =>
    OracleProtocolSpec.message batch.Opening fun _ => OracleProtocolSpec.done
  let rest := fun _ : Path (Batching.combineClaimsProtocolSpec (Fin batch.count → F128)) =>
    FreeM.append (quinticCodec.sumcheckProtocolSpec admitted.logT) tail
  have fix (n : ℕ) (r : Fin n → F128) :
      ((members batch input).fixOracles r).f (fun _ => data) = fun _ => data := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih (Fin.tail r)
  have kept (claim : F128 × (members batch input).Stmt admitted.logT)
      (t : OracleTranscript (quinticCodec.sumcheckProtocolSpec admitted.logT)) :
      ((rounds batch input claim).eval data t).2.2 = fun _ => data := by
    unfold rounds
    dsimp only [Choreo.withInputOracles]
    erw [Choreo.eval_mapBundle, Summand.eval_sumcheckWith, Summand.eval_sumcheck_data]
    exact fix _ _
  rw [blocks, ← Generic.Transcript.append_split _ rest tr]
  erw [Choreo.eval_bind]
  dsimp only
  rw [← Generic.Transcript.append_split _ tail (Generic.Transcript.split _ rest tr).2]
  erw [Choreo.eval_bind]
  dsimp only
  erw [kept]
  rfl

/-- **The configured batch returns the data it starts from**, on every transcript, at every
link phase and hosted member list. The link phase returns its data unchanged, and so does the
core (`configuredCore_keeps`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem configuredProtocol_keeps {oracles : ConfiguredOracles admitted} {Stmt : Type}
    (phase : Option LinkPhase) (native : NativeConfiguration admitted oracles Stmt phase)
    (hosted : Option native.batch.Hosted) (input : Stmt) (data : oracles.bundle.Data)
    (tr : OracleTranscript (configuredProtocolSpec admitted.logT phase
      (native.batch.withHosted admitted hosted).count
      (native.batch.withHosted admitted hosted).Opening)) :
    ((configuredProtocol admitted phase native hosted input).eval data tr).2.2 = data := by
  cases phase with
  | none => exact configuredCore_keeps _ _ input data tr
  | some p =>
    let tail := fun _ : Path (linkPhaseSpec p) =>
      configuredCoreSpec admitted.logT (native.batch.withHosted admitted hosted).count
        (native.batch.withHosted admitted hosted).Opening
    rw [configuredProtocol, ← Generic.Transcript.append_split _ tail tr]
    dsimp only [Choreo.withInputOracles]
    erw [Choreo.eval_bind]
    generalize (Generic.Transcript.split _ tail tr).1 = linkTr
    obtain ⟨draws, targets, ⟨⟩⟩ := linkTr
    exact configuredCore_keeps _ _ _ data _

end BinaryJoltQed.Piop.Router.Cycles
