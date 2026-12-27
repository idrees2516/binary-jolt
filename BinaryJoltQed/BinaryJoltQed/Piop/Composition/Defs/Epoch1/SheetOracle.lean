import ArkLib.Interactive.Choreo.AttachWitness
import ArkLib.Interactive.Choreo.Draw
import ArkLib.Interactive.Composition
import BinaryJoltQed.Piop.Integer.Defs.Multilinear
import BinaryJoltQed.Piop.Integer.Records.Defs.Endpoints
import BinaryJoltQed.Spec.Defs.Instance.Admission
import BinaryJoltQed.Verifier.Transcript.Encode

/-!
# The first message of the epoch-1 verifier: the sheet oracle

The prover sends every committed sheet before the verifier draws a challenge. The verifier
receives oracle access to the sheets and runs the rest of the protocol on that oracle.

## Main definitions

* `sheetInterface` answers a query with the multilinear extension of the sheets at a point.
* `Remaining` is the type of a verifier that starts after the sheet message.
* `withSheetsSpec` puts the sheet message in front of a protocol shape.
* `withSheets` sends the sheets, then runs a remaining verifier.
* `withSheetsError` prices the challenges after the sheet message. The message has no price.

`Proofs/Reduction/SheetExtraction.lean` extracts a Sail run from the sheet message.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.SheetExtraction

open Interactive Interaction PFunctor.FreeM
open Integer (multilinearAt)
open Spec.Epoch1 (Instance Shape)
open Verifier.Transcript (F128)

variable {s : Shape}

/-- The oracle interface depends only on the shape, including the growth sheets.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::commitment_geometry` -/
@[reducible] def sheetInterface (s : Shape) : OracleInterface s.Sheets where
  Query := (Fin 8 → F128) × (Fin s.logT → F128) × (Fin s.placement.logSheets → F128)
  spec := ((Fin 8 → F128) × (Fin s.logT → F128) ×
    (Fin s.placement.logSheets → F128)) →ₒ F128
  answer sheets query :=
    multilinearAt query.2.2 fun sheet => multilinearAt query.2.1 fun cycle =>
      multilinearAt query.1 fun column => Integer.Records.boolField (sheets sheet cycle column)

/-- The remaining verifier receives the empty input bundle paired with the new oracle. -/
abbrev Remaining (s : Shape) (rest : OracleProtocolSpec) :=
  Choreo.OracleScript (Instance s) (.sum .empty (OracleBundle.of s.Sheets (sheetInterface s)))
    Unit .empty rest Unit Unit

/-- Place the original oracle before all draws and any auxiliary commitments. -/
def withSheetsSpec (s : Shape) (rest : OracleProtocolSpec) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle s.Sheets (sheetInterface s) rest

instance withSheetsUniform (s : Shape) (rest : OracleProtocolSpec)
    [u : Choreo.HasUniformChallenges rest] :
    Choreo.HasUniformChallenges (withSheetsSpec s rest) :=
  ⟨.oracle _ _ u.uniform⟩

variable {rest : OracleProtocolSpec}

/-- Send all sheets as the first message, then execute the supplied script.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def withSheets (remaining : Remaining s rest) :
    Choreo.OracleScript (Instance s) .empty Unit .empty (withSheetsSpec s rest) s.Sheets Unit :=
  fun i => (Choreo.attachWitness (In := .empty) (sheetInterface s) i).bind remaining

/-- No challenge occurs in the first message. Each later node keeps its local price. -/
def withSheetsError (s : Shape) (price : ChallengeNode oracleRoles rest → ENNReal) :
    ChallengeNode oracleRoles (withSheetsSpec s rest) → ENNReal :=
  let first := OracleProtocolSpec.oracle s.Sheets (sheetInterface s) OracleProtocolSpec.done
  combineDraw (m := fun _ => ENNReal) oracleRoles first (fun _ => rest) 0 (fun _ => price)

end BinaryJoltQed.Piop.Composition.Epoch1.SheetExtraction
