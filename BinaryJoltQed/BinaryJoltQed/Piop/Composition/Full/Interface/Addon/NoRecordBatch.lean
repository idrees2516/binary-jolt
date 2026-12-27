import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.PortBatchShape

/-!
# The port batch of a configuration with no binary product records

The port batch's statement type is `Schedule.BytecodeStatement host`, read from a binary view
and a binary host, so a port batch of a full shape (`FullPortBatch`) takes both even when it
hosts no binary record member (`AddonClaims.record = none`).

In that case the batch reads neither. Its earlier claims are the add-ons' own claims
(`AddonClaims.preceding_of_none`), their shapes are the add-ons' own shapes
(`AddonClaims.precedingShapes_of_none`), and the wire, the input language and the pricing read
only those. The view, the digit pointer, the write flag and the host enter only through the
types of the statement's fields: the outer output, the gather draw, the join's output and the
record draw. So they need satisfy nothing.

This file fixes one value of each: a view with no records over no cycle bits, a pointer with no
digits, and a host whose outer batch, join and bytecode batch are the empty protocol and whose
outer and join outputs are one value `S` that the earlier stages hand the batch. A port batch
with no record member then takes no binary parameter (`FullPortBatch.noRecord`).

Rust has no binary segment in that case: it hosts no product member when no binary product
family has a positive record capacity.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (one host input per product)

## Main definitions

* `Schedule.noRecordView`, `Schedule.noRecordDigits`, `Schedule.noRecordHost`: the binary
  values of a batch with no record member.
* `Schedule.noRecordStatement`: the batch's statement from the earlier stages' value.
* `FullPortBatch.noRecord`: a port batch of a full shape with those binary values.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript
open Ledger.Full (FullShape)
open Binary (BinaryView DigitPointer BinaryHost)
open Reduce.Ports.General (PortFamilyContract)
open Ports (PortId)
open Schedule (AddonClaims BytecodeStatement ScheduledPortBatchOutput)

namespace Schedule

/-- **The binary view of a batch with no record member**: no record, no cycle bit, and every
table zero. The batch reads none of it. The product kind is fixed to Zbc; no claim reads it. -/
def noRecordView (O : OracleBundle) : BinaryView O where
  kind := .carryless
  logT := 0
  logRecords := 0
  live := 0
  live_le := Nat.zero_le _
  classOf _ := none
  classOf_isSome _ := iff_of_false Bool.false_ne_true (Nat.not_lt_zero _)
  source _ _ _ _ := 0
  pointer _ _ := 0
  committed _ _ _ := 0

/-- **The record pointer of a batch with no record member**: no digit over no cycle bit. -/
def noRecordDigits (O : OracleBundle) : DigitPointer O (noRecordView O).logT where
  layout :=
    { digitCount := 0
      width := Fin.elim0
      width_pos := fun digit => digit.elim0
      covers := Fin.sum_univ_zero _ }
  stored _ _ digit := digit.elim0

/-- **The binary host of a batch with no record member.** The outer batch, the join and the
bytecode batch are the empty protocol and keep the oracle data. The outer and join outputs are
the value `S` that the earlier stages hand the batch, so the add-on claims and port contracts can
read it at `BytecodeStatement.joined`. Every point and reduced claim is zero; with no record
member nothing reads them. -/
def noRecordHost (O : OracleBundle) (S : Type) :
    BinaryHost (noRecordView O) ((noRecordView O).recordDrawCount (noRecordDigits O) false)
      .done .done .done where
  Input := S
  Outer := S
  Joined := S
  Output := Unit
  outer x _ := Choreo.done x (OracleMap.id (Choreo.OracleScope.base O).bundle)
  endpoint _ _ := 0
  values _ _ := 0
  prior _ _ _ := 0
  join y _ _ := Choreo.done y (OracleMap.id (Choreo.OracleScope.base O).bundle)
  bitPoint _ _ := 0
  cyclePoint _ _ := 0
  writePoint _ _ := 0
  recordInput _ := ⟨fun _ => 0, 0, 0⟩
  bytecode _ _ _ _ _ := Choreo.done () (OracleMap.id (Choreo.OracleScope.base O).bundle)
  outer_keeps _ _ _ _ := rfl
  join_keeps _ _ _ _ _ := rfl

/-- **The statement of a batch with no record member**: the earlier stages' value as the outer
and join outputs, and zero draws. -/
def noRecordStatement {O : OracleBundle} {S : Type} (value : S) :
    BytecodeStatement (noRecordHost O S) where
  outer := value
  sigma _ := 0
  lambdas _ := 0
  joined := value
  draws _ := 0

end Schedule

open Schedule (noRecordView noRecordDigits noRecordHost noRecordStatement)

/-- **A port batch of a full shape with no binary parameter.** The binary fields are the fixed
values of a batch with no record member; the earlier stages hand the batch a value of `S`
(`stmtOf`), which the add-on claims, the port contracts and the native claim read at
`BytecodeStatement.joined`. The other fields are those of `FullPortBatch`. -/
def FullPortBatch.noRecord {full : FullShape} {I : Type} {B : OracleBundle} {σ : Type}
    (S : Type) (cfg : Bytecode.Configuration)
    (addons : AddonClaims (O := B) cfg (BytecodeStatement (noRecordHost B S)))
    (contracts : PortId → PortFamilyContract B (BytecodeStatement (noRecordHost B S)))
    (ids : List PortId) (bytecode : 0 < full.base.logKBytecode)
    (native : BytecodeStatement (noRecordHost B S) →
      Hosted.NativePart B (bytecodeNativeShape full bytecode))
    (nativeTargets : BytecodeStatement (noRecordHost B S) → Fin 1 → F128)
    (stmtOf : I → σ → S)
    (merge : σ → ScheduledPortBatchOutput addons contracts ids full.base.committed
      (shape := bytecodeNativeShape full bytecode) → σ)
    (addon_members : AddonMembersOf full addons)
    (port_families : PortFamiliesOf full contracts ids) : FullPortBatch full I B σ where
  view := noRecordView B
  outerSpec := .done
  joinSpec := .done
  spec := .done
  digits := noRecordDigits B
  writes := false
  cfg := cfg
  binary := noRecordHost B S
  addons := addons
  contracts := contracts
  ids := ids
  bytecode := bytecode
  native := native
  nativeTargets := nativeTargets
  stmtOf i value := noRecordStatement (stmtOf i value)
  merge := merge
  addon_members := addon_members
  port_families := port_families

end BinaryJoltQed.Piop.Composition.Full
