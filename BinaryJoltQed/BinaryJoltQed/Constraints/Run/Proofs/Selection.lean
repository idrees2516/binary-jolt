import BinaryJoltQed.Constraints.Run.Defs.Routes
import BinaryJoltQed.Protocol.Bytecode
import BinaryJoltQed.Protocol.Constraints.Encoding
import BinaryJoltQed.Verifier.Transcript.Encode

/-!
# The vanishing lane residual selects a valid public row

On an invalid public row every committed field is zero except the geometric PC
(`Protocol.Configured.RowsEncoded.invalid`), so every lane selector that reads the row is zero.
The routed witness at such a cycle is then the constant control residual one, and the lane
residual of row 1 is $\theta^4 \neq 0$. A vanishing residual therefore forces every fetched row
to be valid. Rust's codec zeroes invalid rows in
`crates/binary-jolt-verifier/src/public/bytecode.rs::packed_columns` (lines 33-83).

## Main statements

* `validSelection`: a vanishing row-1 lane residual makes the fetched public row valid.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)
open Rv64i (Word StraddleRecord)
open Bytecode (Configuration)
open Tables (logKRam logKBytecode PublicRows ofBool)

/-- **A vanishing lane residual selects a valid public row**: if cycle `j` fetches row `k` and
the lane residual of row 1 of the configured routed witness vanishes at `j`, then `k` is a valid
text row. On an invalid row every selector vanishes, which leaves the control residual at one
and makes the residual $\theta^4$. -/
theorem validSelection {T : ℕ} {w : Layout.ChunkWidths}
    {pub : PublicRows (logKRam w) (logKBytecode w)} {cfg : Configuration}
    {low : Word} (encoded : Protocol.Configured.RowsEncoded cfg low pub)
    (B : Fin T → Fin 256 → Bool) (rs : List StraddleRecord) (rt : ConfiguredRoutes cfg)
    (j : Fin T) (k : Fin (2 ^ logKBytecode w))
    (read : ∀ f : Fin (2 ^ logKBytecode w) → F128,
      Tables.fetch w (fun t c => ofBool (B t c)) f j = f k)
    (zero : Tables.laneResidual Encoding.theta
      (routedWitness w (fun t c => ofBool (B t c)) rs pub rt) 1 j = 0) :
    pub.valid k = true := by
  cases hv : pub.valid k with
  | true => rfl
  | false =>
    obtain ⟨v, s, m, c, b, _⟩ := encoded.invalid k hv
    have sel (r : Tables.LaneRouter) (h : Fin (2 ^ r.selectBits)) :
        Tables.select w (fun t y => (ofBool (B t y) : F128)) pub r h j = 0 := by
      have no : (ofBool false : F128) = 0 := rfl
      cases r <;> simp only [Tables.select, Tables.variant, Tables.shiftKind, Tables.accessKind,
        Tables.keyKind, Tables.branch, read, s, m, c, b, no, mul_zero, zero_mul]
      exact (congrArg ofBool (v h)).trans no
    have invalid : Tables.laneResidual Encoding.theta
        (routedWitness w (fun t y => ofBool (B t y)) rs pub rt) 1 j = Encoding.theta ^ 4 := by
      simp [Tables.laneResidual, Tables.laneA, Tables.laneB, Tables.laneC, Tables.laneSmallC,
        Lane.controlResidualColumn, Lane.rightKeyBitColumn, routedWitness, sel]
    exact False.elim (pow_ne_zero 4 (by decide : Encoding.theta ≠ 0) (invalid.symm.trans zero))

end BinaryJoltQed.Constraints.Run
