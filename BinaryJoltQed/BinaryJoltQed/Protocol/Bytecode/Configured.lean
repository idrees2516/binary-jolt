import BinaryJoltQed.Protocol.Bytecode
import BinaryJoltQed.Verifier.Admit

/-!
# The native configuration of the bytecode table

The verifier reads the public bytecode table in the configured encoding: under mask 3 the rows carry
the `ADVICE` and `SUCCESS` variants, and the bytecode read-address batch has added claims and
coefficients for the `Advice` consumer and the straddle term (`Configuration::adv`,
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::FamilyOccupancy`). This file fixes the
configured public rows, the family occupancy, the claims present exactly when their producers are,
and the `Advice` row value. The batch itself is in `Piop/Memory/Bytecode/Defs/Configured.lean`;
these definitions sit apart from it so that the integer bridge can read the configured rows without
the memory batch.

## Main definitions

* `configuredRows`, `NativeConfiguration`: the configured public rows and the native configuration.
* `Occupancy`, `AddedClaim`, `advicePresent`, `addedDraws`: the family occupancy, the claims
  present exactly when their producers are, and the number of added coefficients.
* `rowVariant`, `adviceRowTable`: the variant of a row and the `Advice` row value.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Bytecode

open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Bytecode (Configuration Variant)

-- CHECK: crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::entry_pc obtains
-- the initial PC from the same program as the bytecode rows.
/-- The configured bytecode fields with the admitted program's PC base and entry PC
and the header's final PC. Only the row arrays vary with the codec. In particular, the selectors
may differ from RV64I even when the row names the same instruction.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points` -/
def configuredRows (admitted : Admitted) (rows : BytecodeRows) :
    Tables.PublicRows admitted.logKRam admitted.logKBytecode :=
  { (rows.withRam admitted.program.pcBase #[] default admitted.program.entryPc
      admitted.header.finalPc).toRows admitted.logKRam admitted.logKBytecode with
    initialRam := admitted.initialRam, ioMask := admitted.ioMask, valIo := admitted.valIo }

/-- The public bytecode table for the configured codec. Its size and PC range fix the address
domain on which the verifier checks the final row.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
-/
structure NativeConfiguration (admitted : Admitted) where
  /-- The configuration of the codec. -/
  configuration : Configuration
  /-- The program's bytecode fields in the configured encoding. -/
  rows : BytecodeRows
  /-- Each array covers the admitted bytecode domain. -/
  sized : rows.Sized admitted.program.logKBytecode
  /-- The rows satisfy the packed-row identities of `configuration`. -/
  encoded : Protocol.Configured.RowsEncoded configuration admitted.lowestAddress.toBitVec
    (configuredRows admitted rows)
  /-- The PC base is aligned and the address range does not wrap. -/
  pcRange : (configuredRows admitted rows).PcRangeFits

/-- The public rows that the halt check, input claim and packed columns all read. -/
def NativeConfiguration.pub {admitted : Admitted} (native : NativeConfiguration admitted) :
    Tables.PublicRows admitted.logKRam admitted.logKBytecode :=
  configuredRows admitted native.rows

/-- The base native configuration uses the admitted RV64I arrays. -/
def NativeConfiguration.base (admitted : Admitted) : NativeConfiguration admitted :=
  ⟨.rv64i, admitted.program.rows, admitted.program.sized,
    (Protocol.rowsEncoded_iff _ _).mp admitted.encoded, admitted.pcRange⟩

/-- The family occupancy that this batch reads.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::FamilyOccupancy` -/
structure Occupancy where
  /-- Some advice family has a record, so `router.cycles` makes the `Advice` claim. -/
  advice : Bool
  /-- Some straddle family is occupied, so `router.cycles` makes the shared straddle cells and
  the straddle coefficient is drawn. -/
  straddle : Bool

/-- The base occupancy: every family empty. -/
def Occupancy.base : Occupancy := ⟨false, false⟩

/-- A claim that is present exactly when `present` holds: a field element, or nothing. -/
def AddedClaim : Bool → Type
  | true => F128
  | false => Unit

/-- The value of an added claim, zero when it is absent, as Rust omits the term. -/
def AddedClaim.value : {present : Bool} → AddedClaim present → F128
  | true, value => value
  | false, _ => 0

/-- Whether the `Advice` claim is present: the family is occupied and the consumer exists
(`Configuration::adv`).
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::present` -/
def advicePresent {admitted : Admitted} (native : NativeConfiguration admitted)
    (occupancy : Occupancy) : Bool :=
  occupancy.advice && native.configuration.adv

/-- The number of coefficients drawn after the 17 native ones: the `Advice` coefficient when the
consumer exists, then the straddle coefficient when some straddle family is occupied.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressChallenges` -/
def addedDraws {admitted : Admitted} (native : NativeConfiguration admitted)
    (occupancy : Occupancy) : ℕ :=
  native.configuration.adv.toNat + occupancy.straddle.toNat

/-- The variant of bytecode row `k`: the configured variant at the first set selector, none on a
row with no set selector (an invalid row, by `Configured.RowsEncoded.invalid`). -/
def rowVariant {admitted : Admitted} (native : NativeConfiguration admitted)
    (k : Fin (2 ^ admitted.logKBytecode)) : Option Variant :=
  (List.finRange (2 ^ 6)).findSome? fun q =>
    if native.pub.variant k q then Protocol.Configured.variantAt native.configuration q.val
    else none

/-- The `Advice` row value at row `k`: one when the row's variant is `ADVICE`, zero elsewhere.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::row_value` -/
def adviceRowTable {admitted : Admitted} (native : NativeConfiguration admitted) :
    Fin (2 ^ admitted.logKBytecode) → F128 :=
  fun k => Tables.ofBool (decide (rowVariant native k = some .ADVICE))

end BinaryJoltQed.Piop.Memory.Bytecode
