import BinaryJoltQed.Piop.Binary.Proofs.ExitTensors.Records
import BinaryJoltQed.Piop.Binary.Proofs.RecordReads

/-!
# The record weight law, member by member, and the binary record's reads

`RecordTensors.Reads` asks the law of every record member at once. The record members come from
four kinds: integer, binary, Xbigint and Keccak. This file splits the law into one clause per
member, so each kind proves the clauses of its own members.

It then proves the part of the binary clause that the binary record's reads fix. Each pointer
read of the binary record has a tensor claim on the committed cells below the capacity. Its
value is the reported read plus the read's constant plus Rust's suffix correction
(`crates/binary-jolt-verifier/src/stages/link/binary.rs::read_claims`). So the committed
read is the member's true output plus a public term. That public term is the clause's offset.

## Main definitions

* `RecordTensors.ReadsAt`: the law at one record member.

## Main statements

* `RecordTensors.reads_of_each`: the law at each record member gives `RecordTensors.Reads`.
* `RecordReduction.committedRead_eq_output`: a binary pointer read over the committed cells is
  the member's true output plus the read's constant and the suffix correction.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Hosted
open Integer.Bridge (wordBits)
open Reduce.Cycles (TableView)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

section Split

variable {admitted : Verifier.Admitted} {O : OracleBundle} {S : Type}
  {contracts : PortId → PortFamilyContract O S} {ids : List PortId}
  {preceding : List (HostedClaim O)} {view : TableView admitted O} {A : Type}
  {shape : NativeShape}

/-- **The weight law at one record member.** At every earlier output, statement, draw vector,
datum and host point, the weight of output `k` of `member`, summed against the committed cells,
is the member's true output `k` plus the public term.

How to read it. It is the clause of `RecordTensors.Reads` for one member. Each record kind
proves it for its own members. -/
def RecordTensors.ReadsAt (t : RecordTensors contracts ids preceding view A shape)
    (member : Fin (claimShapes preceding ++ portShapes contracts ids).length) : Prop :=
  ∀ (a : A) (statement : S) (draws : Draws contracts ids) (data : O.Data)
    (point : Fin (hostRounds shape (claimShapes preceding ++ portShapes contracts ids)) → F128)
    (k : Fin ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount),
    ∑ j, ∑ z, t.weight a point member k.val j z * view.cells data j z =
      (membersAt contracts ids preceding statement draws member).outputs data
        (tailPoint ((claimShapes preceding ++ portShapes contracts ids).get member).windowLength
          point) k + t.offset a point member k.val

/-- **The law at each record member gives the whole record law.** -/
theorem RecordTensors.reads_of_each (t : RecordTensors contracts ids preceding view A shape)
    (each : ∀ member, member.val < preceding.length → t.ReadsAt member) : t.Reads :=
  fun a statement draws data point member below k =>
    each member below a statement draws data point k

end Split

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O) (data : O.Data)
  (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
  (draws : Fin R.drawCount → F128)

/-- **A binary pointer read over the committed cells is the true output plus a public term.**
Take an output of the binary record member that is a linear read of the stored pointer. Its
read over the committed cells below the capacity, at the member's point, is the member's true
output plus the read's constant plus the suffix correction.

How to read it. `read` is the pointer read at wire position `position`: `htable` says its
constant plus its record read is the record table at that position. The direct, mirrored,
padding and write reads all have this form (`directPointerRead_read` and its siblings). The
Xgf128 word read is not a pointer read; its claim is the read itself, with no public term.

Why each premise is there. `hCapacity` and `hRounds` are the checks of Rust's
`RecordPieces::new`: a positive capacity, and a record point of $\lceil \log_2 B \rceil$
coordinates.

`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::finish` -/
theorem committedRead_eq_output (pointer : CommittedPointer O R.logT)
    (hCapacity : 0 < pointer.family.capacity)
    (hRounds : R.logRecords = Full.clog2 pointer.family.capacity)
    (read : PointerRead) (position : Fin R.readCount)
    (htable : ∀ record, read.constant + pointer.recordRead data read.weight record =
      R.readTable data bitPoint cyclePoint writePoint draws position record)
    (point : Fin R.logRecords → F128) :
    pointer.committedRead data read.weight point =
      (R.member bitPoint cyclePoint writePoint draws).outputs data point position +
        (read.constant + pointer.suffixCorrection read.weight point) := by
  have holds := (pointer.readClaimHolds_iff_multilinearAt hCapacity hRounds data read
    ((R.member bitPoint cyclePoint writePoint draws).outputs data point position) _ htable
    point).2 rfl
  unfold CommittedPointer.ReadClaimHolds CommittedPointer.readClaimValue at holds
  rw [holds, add_assoc]

end RecordReduction

end BinaryJoltQed.Piop.Binary
