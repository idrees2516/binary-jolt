import BinaryJoltQed.Piop.Integer.Exponent.Defs.XbigintLeaves

/-!
# The leaf step for the Xbigint classes

At the end of the exponent forest the verifier binds one value per piece of the leaf classes,
and turns each Xbigint piece into one endpoint: an advice piece into an advice endpoint and a
RAM piece into a native endpoint (`crates/binary-jolt-verifier/src/bitz/leaves.rs:276-319`, in
`normalize_endpoints`). The endpoint keeps the piece's compiled weight and value, so a true
endpoint claims the value for the compiled weight on the class's logical bits. The compiled
weight pulls back the query weight along the placement of the logical bits
(`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:190-206`, `BigintChunk::weight`): it is
zero where a bit has no place, and the query weight at the bit's place otherwise. So the two sums
agree term by term, and the endpoint's claim is the piece's claim on the logical vector.

## Main statements

* `XbigintClassBits.chunkSum_eq_of_pulls`: a chunk sum at a pulled-back weight is the query
  weight's pairing with the logical vector on the chunk.
* `xbigintEndpointsGivePieces`: `XbigintEndpointsGivePieces`.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash

/-- **A chunk sum at a pulled-back weight is the pairing on the logical vector.** Let `w` agree,
on the live records and the chunk's `width` bits from `first`, with the query weight at each
bit's place and zero where a bit has none, and let the placement put each logical bit into the
vector. Then the weighted sum of the chunk's logical bits is the query weight's pairing with the
vector at the places of the chunk's bits. -/
theorem XbigintClassBits.chunkSum_eq_of_pulls {logBits : ℕ}
    {position : ℕ → ℕ → ℕ → Option (Fin (2 ^ logBits))} {bits : XbigintClassBits}
    {weight : Fin (2 ^ logBits) → ConcreteBF128Ghash} {vector : Fin (2 ^ logBits) → Bool}
    (placed : ∀ ordinal record bit index, position ordinal record bit = some index →
      vector index = bits.bit ordinal record bit)
    {ordinal first width : ℕ} {w : XbigintWeight}
    (pulls : ∀ record < bits.count ordinal, ∀ b < width,
      w record b = match position ordinal record (first + b) with
        | none => 0
        | some index => weight index) :
    bits.chunkSum ordinal first width w =
      ∑ record ∈ Finset.range (bits.count ordinal), ∑ b ∈ Finset.range width,
        match position ordinal record (first + b) with
        | none => 0
        | some index => weight index * bitValue (vector index) := by
  refine Finset.sum_congr rfl fun record hr => Finset.sum_congr rfl fun b hb => ?_
  rw [pulls record (Finset.mem_range.1 hr) b (Finset.mem_range.1 hb)]
  cases h : position ordinal record (first + b) with
  | none => exact MulZeroClass.zero_mul _
  | some index => exact congrArg (fun v => weight index * bitValue v) (placed _ _ _ _ h).symm

/-- **True endpoints give the pieces' claims** (`XbigintEndpointsGivePieces`). An advice piece's
endpoint claims its value for its compiled weight on its chunk, which is the piece's claim by
`XbigintClassBits.chunkSum_eq_of_pulls`. A RAM piece's endpoint claims its value for the sum over
its word offsets, and each offset's term is the piece's term on that word by the same lemma. A
piece whose class and weight do not match has no endpoint. -/
theorem xbigintEndpointsGivePieces : XbigintEndpointsGivePieces := by
  intro logBits position bits weight vector piece endpoint placed compiled hend holds
  obtain ⟨leafClass, pieceWeight, value⟩ := piece
  cases leafClass with
  | advice ordinal firstBit width =>
    cases pieceWeight with
    | original w =>
      cases Option.some.inj hend
      exact holds.trans (XbigintClassBits.chunkSum_eq_of_pulls placed compiled)
    | offsets _ => cases hend
  | native ordinal side =>
    cases pieceWeight with
    | original _ => cases hend
    | offsets weights =>
      cases Option.some.inj hend
      refine holds.trans (congrArg List.sum (List.map_congr_left fun entry mem => ?_))
      exact XbigintClassBits.chunkSum_eq_of_pulls placed (compiled entry mem)

end BinaryJoltQed.Piop.Integer
