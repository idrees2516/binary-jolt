import BinaryJoltQed.Piop.Composition.Full.Program.Oracle
import BinaryJoltQed.Piop.Memory.Bytecode.Defs.Committed
import BinaryJoltQed.Piop.Memory.Fold.Proofs

/-!
# The checks of a committed program: the column query and the halt term

The column query checks 256 claimed column values with one challenge. If some claim is false, then
the claimed and true partials agree for at most one $\rho_7$ (`Memory.Fold.columnPartials_root`).
A uniform column point hits that value with probability at most $1/|\mathbb{F}|$. This is the loss
1 that the ledger charges for the column point.

## Main results

* `columnQuery_checks`: the checks of the column query compare the 128 partials.
* `columnPartials_bound`: false claims pass with probability at most $1/|\mathbb{F}|$.
* `columnQuery_sound`: the column query is round-by-round sound with that error.
* `columnQuery_knowledge_sound`: the same for knowledge soundness, with no witness.
* `Memory.Bytecode.committedHaltTerm_ofBool`: on a Boolean row the halt term is the packed word.
* `Memory.Bytecode.committedHaltTerm_eq_one_iff`: the halt term is 1 exactly when that word is 1.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open scoped ENNReal
open Interactive Interactive.Choreo Interaction OracleComp
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **The checks of the column query.** On the column point `columnPoint`, the verifier accepts
exactly when each true partial equals the partial of the claims. Both use the last coordinate
`columnPoint 7`. The true partials are those of the table's columns at the claim's row point. -/
theorem columnQuery_checks (shape : StaticShape) (face : Face) (claim : ColumnClaim shape face)
    (table : (programSlot shape).bundle.Data) (columnPoint : Fin 8 → F128) :
    ((columnQuery shape face claim).eval table ⟨columnPoint, ⟨⟩⟩).1.all
        VerifierCheck.holds = true ↔
      ∀ b, Memory.Fold.columnPartials (columnValue table face claim.rowPoint) (columnPoint 7) b =
        Memory.Fold.columnPartials claim.columns (columnPoint 7) b := by
  simp only [columnQuery, withInputOracles, Choreo.eval,
    VerifierComp.eval_monadBind, VerifierComp.eval_check, VerifierComp.eval_monadPure]
  erw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ (fun _ => rfl)]
  simp only [VerifierComp.eval_query, List.nil_append, List.cons_append,
    List.all_cons, List.all_nil, Bool.and_true]
  exact decide_eq_true_iff

/-- **False column claims are caught except with probability $1/|\mathbb{F}|$.** Let `actual` be
the true columns and `claimed` the claims, with `claimed ≠ actual`. Draw a column point $\rho$
uniformly from $\mathbb{F}^8$. Then all 128 partials agree at $\rho_7$ with probability at most
$1/|\mathbb{F}|$. This is `Memory.Fold.columnPartials_agree_le`, read pointwise. -/
theorem columnPartials_bound (actual claimed : Fin 256 → F128) (wrong : claimed ≠ actual) :
    Pr{let columnPoint ← $ᵗ (Fin 8 → F128)}[∀ b,
        Memory.Fold.columnPartials actual (columnPoint 7) b =
          Memory.Fold.columnPartials claimed (columnPoint 7) b] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ :=
  le_trans (prEvent_mono _ _ _ fun _ he => funext he)
    (Memory.Fold.columnPartials_agree_le actual claimed (Ne.symm wrong))

/-- **Round-by-round soundness of the column query** with error $1/|\mathbb{F}|$ at its one
challenge. The input language holds the true column claims (`columnClaimLanguage`). The output
language is everything, so the verifier's checks alone carry the guarantee. The column point is
drawn uniformly from $\mathbb{F}^8$. -/
theorem columnQuery_sound (shape : StaticShape) (face : Face) :
    (Choreo.oracleVerifier (columnQuery shape face)).rbrSoundness
      (columnClaimLanguage shape face) Set.univ
      (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _
    fun ⟨claim, table⟩ hFalse => ?_
  refine .oracleChallenge (fun columnPoint => ∀ b,
      Memory.Fold.columnPartials (columnValue table face claim.rowPoint) (columnPoint 7) b =
        Memory.Fold.columnPartials claim.columns (columnPoint 7) b)
    (fun _ => columnPartials_bound _ _ fun h => hFalse fun column => congrFun h column)
    fun columnPoint => .done fun hMiss hAccept => hMiss ?_
  erw [Choreo.oracleVerifier_validAcceptance_iff (columnQuery shape face)] at hAccept
  exact (columnQuery_checks shape face claim table columnPoint).mp (List.all_eq_true.mpr hAccept.1)

/-- **Round-by-round knowledge soundness of the column query** with error $1/|\mathbb{F}|$. The
relation is the input language with no witness, and the output relation is everything. It follows
from `columnQuery_sound`: an accepting output needs no witness. -/
theorem columnQuery_knowledge_sound (shape : StaticShape) (face : Face) :
    (Choreo.oracleVerifier (columnQuery shape face)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ columnClaimLanguage shape face)
      (fun _ _ _ (_ : Unit) => True) (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (s := columnQuery shape face) (outputLanguage := Set.univ) (columnQuery_sound shape face)

end BinaryJoltQed.Piop.Composition.Full.Program

namespace BinaryJoltQed.Piop.Memory.Bytecode

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- On a Boolean row, the claimed value of a lane is the field element of its bit. -/
private theorem laneValue_ofBool (bits : Fin 256 → Bool) (lane : ℕ) :
    laneValue (fun c => Protocol.Tables.ofBool (bits c)) lane =
      Protocol.Tables.ofBool (laneBit bits lane) := by
  unfold laneValue laneBit
  split <;> simp [Protocol.Tables.ofBool]

/-- The halt lane's coefficient, of code 0, is the field element 1. -/
private theorem haltCoefficient_zero_toBitVec :
    BitVec.ofNat 128 (haltCoefficientWord 0) = 1#128 := by
  simp [haltCoefficientWord, haltOperandShift]

/-- **The halt term of a Boolean row is its packed halt word.** Let `bits` be a row of the
bytecode face. Then the halt term of its columns, read as 0 and 1, is the field element whose
coordinates are `packedHaltWord`. Field addition is XOR of coordinates, which gives the result.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded` -/
theorem committedHaltTerm_ofBool (cfg : Configuration) (panic : Bool) (bits : Fin 256 → Bool) :
    committedHaltTerm cfg panic (fun c => Protocol.Tables.ofBool (bits c)) =
      BF128Ghash.ofBitVec (packedHaltWord cfg panic bits) := by
  unfold committedHaltTerm packedHaltWord
  induction haltLanes cfg panic with
  | nil =>
    apply BF128Ghash.toBitVec_injective
    simp
  | cons lane rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.foldr_cons]
    apply BF128Ghash.toBitVec_injective
    rw [laneValue_ofBool]
    cases laneBit bits lane.1 <;> by_cases h0 : lane.2 = 0 <;>
      simp [h0, haltCoefficient, Protocol.Tables.ofBool, haltCoefficient_zero_toBitVec]

/-- **The halt term of a Boolean row is 1 exactly when its packed word is 1.** This is the check
that Rust makes on an encoded row. -/
theorem committedHaltTerm_eq_one_iff (cfg : Configuration) (panic : Bool)
    (bits : Fin 256 → Bool) :
    committedHaltTerm cfg panic (fun c => Protocol.Tables.ofBool (bits c)) = 1 ↔
      packedHaltWord cfg panic bits = 1#128 := by
  rw [committedHaltTerm_ofBool]
  constructor
  · intro h
    simpa using congrArg (fun x : F128 => x.toBitVec) h
  · intro h
    apply BF128Ghash.toBitVec_injective
    simp [h]

end BinaryJoltQed.Piop.Memory.Bytecode
