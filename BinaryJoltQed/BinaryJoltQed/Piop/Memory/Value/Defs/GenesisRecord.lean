import BinaryJoltQed.Piop.Memory.Value.Defs.Genesis
import BinaryJoltQed.Piop.Memory.Value.Defs.Languages
import BinaryJoltQed.Piop.Memory.Value.Defs.Protocol

/-!
# The value evaluation with a general genesis term

Both RAM identities of the value evaluation add the evaluation of the starting RAM, the genesis
term, to the claimed value. The value evaluation of the epoch-1 model uses the public
initial-memory evaluation `initialMemoryAt`. A full configuration adds three scalars instead
(`genesisAt`): the public input evaluation, the advice evaluation $e$ when there is advice, and
the image evaluation. For a committed program the image evaluation is the claim of the image
batch. The advice evaluation and the image claim come from earlier batches, so they are read
from the interface record.

This module states the RAM identities with a genesis term read from the record. It runs the
same value evaluation on a view of the record whose RAM claims carry the change of genesis term
(`genesisView`). The verifier then combines exactly $\mathrm{RamVal} + g$ and
$\mathrm{RamFinal} + g$ for the genesis term $g$, as Rust does.

## Main definitions

* `GenesisSource`: the public input words, and the image source and optional advice evaluation
  that a record carries.
* `GenesisSource.termAt`: the genesis term of a record, by `genesisAt`.
* `genesisInputLanguage`: the three identities on a record, with the genesis term `genesis`.
* `genesisView`: the view whose RAM claims carry the change of genesis term.
* `genesisProtocol`: the value evaluation on records with the genesis term `genesis`.

The statements are in `Piop/Memory/Value/Proofs/GenesisRecord.lean`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Value

open Interactive
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

variable (config : ValueConfig) {R : Type}

/-- **Where the genesis term of a record comes from.** The input words are public. A record of
type `R` carries the image source and the optional advice evaluation, which earlier batches
produce.
* `inputWords`: the public input words of the starting RAM.
* `image record`: the public image words, or the image claim that the image batch checks.
* `advice record`: `none` without advice, `some e` with the advice evaluation $e$.

`value/verify.rs::from_upstream_with_evaluators` -/
structure GenesisSource (R : Type) where
  /-- The public input words. -/
  inputWords : Fin (2 ^ config.logKRam) → BitVec 64
  /-- The image source of a record. -/
  image : R → ImageSource config.logKRam
  /-- The advice evaluation of a record, if the proof carries advice. -/
  advice : R → Option F128

/-- **The genesis term of a record** at the RAM point $(a_{\rm ram}, p)$ that the value
evaluation reads through `view`: the sum of the input, advice and image evaluations.
`value/verify.rs::from_upstream_with_evaluators` -/
def GenesisSource.termAt {config : ValueConfig} (source : GenesisSource config R)
    (view : UpstreamView config R) (record : R) : F128 :=
  genesisAt source.inputWords (source.advice record) (source.image record)
    (projectInput view record).aRam (projectInput view record).p

/-- **The true input claims with a general genesis term.** On a record, the register identity,
and the two RAM identities with the genesis term `genesis record` in place of the public
initial-memory evaluation, hold on the oracle data. The carried predicate `Carried` holds too.
With `genesis` the public initial-memory evaluation this is `recordInputLanguage`.
`claims/val_evaluation.rs::RamValEvaluationSymbolic::input_expression` -/
def genesisInputLanguage (view : UpstreamView config R) (genesis : R → F128)
    (Carried : R → config.Oracle.Data → Prop) : Set (R × config.Oracle.Data) :=
  {claim | (RegisterIdentity config (projectInput view claim.1) claim.2 ∧
    RamValueIdentityWith config (genesis claim.1) (projectInput view claim.1) claim.2 ∧
    RamFinalIdentityWith config (genesis claim.1) (projectInput view claim.1) claim.2) ∧
    Carried claim.1 claim.2}

/-- **The view with a changed genesis term.** It reads the record as `view` does, but adds
$g + \iota$ to both RAM claims, with $g$ = `genesis record` and $\iota$ the public
initial-memory evaluation. The value evaluation adds $\iota$ once more. In characteristic two
the claims it combines are then $\mathrm{RamVal} + g$ and $\mathrm{RamFinal} + g$
(`genesisView_ramClaims`). -/
def genesisView (view : UpstreamView config R) (genesis : R → F128) : UpstreamView config R :=
  { view with
    ramVal := fun record => view.ramVal record + genesis record +
      initialMemoryAt config (projectInput view record).aRam (projectInput view record).p
    ramFinal := fun record => view.ramFinal record + genesis record +
      initialMemoryAt config (projectInput view record).aRam (projectInput view record).p }

/-- **The value evaluation with the genesis term `genesis`**, on records of type `R`. It is
`recordProtocol` on `genesisView`: the same messages, challenges and checks, with the RAM claims
$\mathrm{RamVal} + g$ and $\mathrm{RamFinal} + g$.
`value/verify.rs::from_upstream_with_evaluators` -/
def genesisProtocol (view : UpstreamView config R) (genesis : R → F128) :
    Choreo.OracleScript R config.Oracle (R × ValueClaims config) config.Oracle
      (valueEvaluationProtocolSpec config.logT config.portCount) Unit Unit :=
  recordProtocol config (genesisView config view genesis)

end BinaryJoltQed.Piop.Memory.Value
