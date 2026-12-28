import BinaryJoltQed.Piop.Integer.Exponent.Defs.Interface
import BinaryJoltQed.Piop.Integer.Exponent.Defs.XbigintSources
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.LeafPieces

/-!
# The end claim of the Xbigint front

At the end of the forest the verifier binds one value per class and compiles each class's piece
from the logical weight (`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:190-206`,
`BigintChunk::weight`). Each piece becomes one endpoint
(`crates/binary-jolt-verifier/src/bitz/leaves.rs:272-363`, `normalize_endpoints`): the opening of
the committed advice checks the advice endpoints and the RAM gathers check the native ones. The
auxiliary claims go to the opening of the payload. This file shows that true endpoints and true
auxiliary claims put the front's claims in the library's language of exponent claims.

## Main statements

* `XbigintBoundLeaf.exists_endpoint`: a piece with compiled weights has an endpoint.
* `XbigintLayout.value_eq_classSum`: the piece's claim is the class's honest value.
* `XbigintLayout.claims_of_endpoints`: true endpoints and true auxiliary claims give
  `exponentClaimsLanguage` of the Xbigint front.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash

/-- **A piece with compiled weights has an endpoint**: compiled weights match the piece's class,
so the pairing is one that `normalize_endpoints` accepts. -/
theorem XbigintBoundLeaf.exists_endpoint {logBits : ℕ}
    {position : ℕ → ℕ → ℕ → Option (Fin (2 ^ logBits))} {count : ℕ → ℕ}
    {weight : Fin (2 ^ logBits) → ConcreteBF128Ghash} {piece : XbigintBoundLeaf}
    (compiled : piece.Compiled position count weight) :
    ∃ endpoint, piece.endpoint? = some endpoint := by
  obtain ⟨leafClass, pieceWeight, value⟩ := piece
  cases leafClass <;> cases pieceWeight
  · exact ⟨_, rfl⟩
  · exact compiled.elim
  · exact compiled.elim
  · exact ⟨_, rfl⟩

namespace XbigintLayout

variable {logBits : ℕ} (layout : XbigintLayout logBits)

/-- **The piece's claim is the class's honest value.** For a piece bound to a class with the
verifier's weights, the piece's claim on a logical vector says that the bound value is the
class's pairing with the weighted vector. -/
theorem value_eq_classSum {weight : Fin (2 ^ logBits) → ConcreteBF128Ghash}
    {cls : XbigintLeafClass} {value : ConcreteBF128Ghash} {piece : XbigintBoundLeaf}
    {vector : Fin (2 ^ logBits) → Bool} (binds : layout.Binds weight cls value piece)
    (claim : piece.PieceClaim layout.position layout.count weight vector) :
    value = layout.classSum (fun index => weight index * bitValue (vector index)) cls := by
  obtain ⟨hclass, hvalue, compiled, offsets⟩ := binds
  obtain ⟨leafClass, pieceWeight, value'⟩ := piece
  subst hclass hvalue
  cases leafClass with
  | advice ordinal firstBit bits =>
    cases pieceWeight with
    | original _ => exact claim
    | offsets _ => exact compiled.elim
  | native ordinal side =>
    cases pieceWeight with
    | original _ => exact compiled.elim
    | offsets weights =>
      change _ = ((layout.offsets ordinal side).map _).sum
      rw [← offsets ordinal side weights rfl rfl, List.map_map]
      exact claim

variable {base : SplitBase} (layout : XbigintLayout base.system.logBits)
  {region : Finset base.Index} {pad : base.Index → Bool}

/-- **True endpoints give the exponent claims of the Xbigint front.** Let the verifier bind the
value of class `i` to the piece `pieces i` with its compiled weights (`XbigintLayout.Binds`), and
let the records' logical bits `bits` have the layout's live counts and sit at their places in the
configured logical vector. If every piece's endpoint holds on `bits` and every auxiliary claim
holds on the committed payload, the claims are in `exponentClaimsLanguage` of the Xbigint front.
This is the `finish` premise of the lone Xbigint tail, with the endpoints and the auxiliary claims
the end claim that the later openings check.
`crates/binary-jolt-verifier/src/bitz/leaves.rs:272-363` (`normalize_endpoints`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:345-359` (`RegisteredBigint::register`) -/
theorem claims_of_endpoints {schedule : ExponentSchedule base.system.logBits}
    {claims : ExponentClaims (layout.toSplitSources region pad) schedule}
    {output : (exponentOracles (layout.toSplitSources region pad) schedule).Data}
    (bits : XbigintClassBits) (counts : bits.count = layout.count)
    (placed : ∀ ordinal record bit index, layout.position ordinal record bit = some index →
      base.bitsOf (configuredData (layout.toSplitSources region pad) schedule
        schedule.hasAuxiliary output) index = bits.bit ordinal record bit)
    (pieces : Fin layout.classes.length → XbigintBoundLeaf)
    (bound : ∀ i,
      layout.Binds claims.weight (layout.classes.get i) (claims.original i) (pieces i))
    (endpoints : ∀ i endpoint, (pieces i).endpoint? = some endpoint → endpoint.Holds bits)
    (deferred : ∀ level, (claims.auxiliary level).Holds
      (auxiliaryData (layout.toSplitSources region pad) schedule schedule.hasAuxiliary output)) :
    (claims, output) ∈ exponentClaimsLanguage (layout.toSplitSources region pad) schedule := by
  refine ⟨fun i => ?_, deferred⟩
  have compiled := (bound i).2.2.1
  obtain ⟨endpoint, hend⟩ := XbigintBoundLeaf.exists_endpoint compiled
  rw [← counts] at compiled
  have claim := xbigintEndpointsGivePieces _ layout.position bits claims.weight _ (pieces i)
    endpoint placed compiled hend (endpoints i endpoint hend)
  rw [counts] at claim
  exact layout.value_eq_classSum (bound i) claim

end XbigintLayout

end BinaryJoltQed.Piop.Integer
