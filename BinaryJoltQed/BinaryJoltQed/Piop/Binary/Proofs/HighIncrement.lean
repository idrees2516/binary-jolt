import BinaryJoltQed.Piop.Binary.Defs.CoreTable
import BinaryJoltQed.Piop.Binary.Proofs.Canonical
import BinaryJoltQed.Piop.Binary.Proofs.ReflectedWords
import BinaryJoltQed.Piop.Memory.Value.Defs.Pair

/-!
# Where the high increment comes from

`TraceSources.high` is an input of the binary view. This file says what Rust fixes it to.

* **No GF family.** Rust's register value evaluation has no pair term
  (`RegistersValEvaluation::with_pair_writes` is off). That is the pair identity at a zero high
  increment (`pairRegisterIdentity_zero_iff`). The register sources are then the native tables
  (`TraceSources.registerSources_of_highZero`).
* **A GF family.** `memory.value` opens `IncHi` at $(p, r_5)$, and the Xgf128 record reduction
  takes that claim as the write term of its input. Its input language binds the claim to the
  committed high words read through the record pointer (`highIncrement_of_inputLanguage`). So
  the high increment is the table that this record stage certifies (`HighCertified`).

## Main definitions

* `highExtension`: the extension $\mathrm{IncHi}(p, r)$ of a high increment table.
* `BinaryView.HighCertified`: the record stage's claim about the high increment at one point.
* `TraceSources.HighAsRust`: the high increment is zero without a GF family, and is certified
  by the Xgf128 record stage with one.

## Main statements

* `pairRegisterIdentity_zero_iff`: with a zero high increment the pair identity is the native one.
* `TraceSources.registerSources_of_highZero`: then the register sources are the native tables.
* `BinaryView.highCertified_of_inputLanguage`: the record stage certifies the value stage's claim.
* `TraceSources.highBoolean_of_highZero`: a zero high increment holds bits.

## What is not proved here

`HighBoolean` with a GF family needs three facts that no base stage hands over yet: at a Boolean
cycle point the pointer factor is the indicator of the record's cycle, at most one live record
points at each cycle, and the committed high words hold bits.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier Verifier.Transcript
open Protocol.EvalContext (mleAt)
open Integer.Bridge (wordBits)

/-- **The extension of a high increment table** at the bit point `p` and the cycle point `r`:
$\mathrm{IncHi}(p, r) = \sum_j \mathrm{eq}(r, j) \sum_i \mathrm{eq}(p, i)\,H(i, j)$.

How to read it: it is the value that `memory.value` opens for `IncHi`. The inner sum is
`Memory.Value.highIncrementTable` at one cycle.
`value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
def highExtension {logT : ℕ} (high : Fin 64 → Fin (2 ^ logT) → F128) (p : Fin wordBits → F128)
    (r : Fin logT → F128) : F128 :=
  mleAt r fun j => mleAt p fun i => high i j

/-! ### No GF family: the native batch -/

section Value

variable (config : Memory.Value.ValueConfig)

/-- **With a zero high increment the pair identity is the native identity.** Rust runs the
register value evaluation without the pair term when no GF family is present. That is the pair
identity with the high increment set to zero. So zero is the high increment Rust uses then.
`claims/val_evaluation.rs::RegistersValEvaluationSymbolic::output_expression`,
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::from_points` -/
theorem pairRegisterIdentity_zero_iff (input : Memory.Value.ValueInput config)
    (witness : config.Oracle.Data) :
    Memory.Value.PairRegisterIdentity config (fun _ _ _ => 0) input witness ↔
      Memory.Value.RegisterIdentity config input witness := by
  have hZero : ∀ cycle, Memory.Value.highIncrementTable config (fun _ _ _ => 0) witness
      input.p cycle = 0 := fun cycle => by
    simp [Memory.Value.highIncrementTable, mleAt]
  unfold Memory.Value.PairRegisterIdentity Memory.Value.RegisterIdentity
  simp only [hZero, mul_zero, add_zero, mul_assoc]

end Value

namespace TraceSources

variable {admitted : Admitted} {O : OracleBundle} (sources : TraceSources admitted O)

/-- **The high increment is zero** on every datum. -/
def HighZero : Prop :=
  ∀ data, sources.high data = fun _ _ => 0

/-- **Without high increments the register sources are the native tables.** The register words
`Rs1Value`, `Rs2Value` and `RdPreValue` read `Rs1`, `Rs2` and `RdPre` of sheet zero.

Why the premise is there: `HighZero` is what Rust uses when no GF family is present
(`pairRegisterIdentity_zero_iff`). -/
theorem registerSources_of_highZero (hZero : sources.HighZero) (data : O.Data) :
    sources.wordTable data .rs1Value =
        Protocol.Tables.rs1 admitted.widths (sources.bits data) sources.bytecode.pub ∧
      sources.wordTable data .rs2Value =
        Protocol.Tables.rs2 admitted.widths (sources.bits data) sources.bytecode.pub ∧
      sources.wordTable data .rdPreValue =
        Protocol.Tables.rdPre admitted.widths (sources.bits data) sources.bytecode.pub := by
  have h := registerRead_zero admitted.widths (sources.bits data) sources.bytecode.pub
  refine ⟨?_, ?_, ?_⟩ <;> funext i j <;> simp [wordTable, hZero data, h]

/-- **A zero high increment holds bits.** -/
theorem highBoolean_of_highZero (hZero : sources.HighZero) (data : O.Data) :
    sources.HighBoolean data := fun i j => by
  rw [hZero data]
  exact Or.inl rfl

end TraceSources

/-! ### A GF family: the record stage certifies the high increment -/

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O) (digits : DigitPointer O view.logT)

/-- **The record stage's claim about the high increment** at one point. The extension of the
high increment at $(p, r)$ is the committed high words read at bit point $p$ through the record
pointer at cycle point $r$: $\sum_i P_i(r)\,W_i(p)$.

How to read it: `digitProduct data r i` is the pointer factor of record `i`, which is
$\mathrm{eq}(r, c_i)$ for a record at cycle $c_i$. `bitWeight` reads the committed word of
record `i` at the bit point. At every point this says that the high increment is the committed
high words scattered to their cycles.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim` -/
def HighCertified (data : O.Data) (high : Fin 64 → Fin (2 ^ view.logT) → F128)
    (p : Fin wordBits → F128) (r : Fin view.logT → F128) : Prop :=
  highExtension high p r = ∑ record : Fin (2 ^ view.logRecords),
    digits.digitProduct data r record * RecordReduction.bitWeight (view.committed data) p record

/-- **The Xgf128 record stage certifies the value stage's claim.** Suppose `memory.value`
reports the extension of the high increment at $(p, r_5)$. If the canonical record reduction's
input language holds, the high increment is certified at that point.

Why each premise is there: `hKind` turns the write term on. `hReport` is the claim the value
stage hands over: its `IncHi` opening is the extension of the high increment. `hInput` is the
input language that the record draw checks.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem highCertified_of_inputLanguage (rho sigma : Fin view.logRecords → F128)
    (lambdas : Fin 5 → F128) (hKind : view.kind = .gf128)
    {p : Fin wordBits → F128} {cyclePoint writePoint : Fin view.logT → F128}
    {pushed : Fin view.kind.sources.length → F128} {count highIncrement : F128} {data : O.Data}
    {high : Fin 64 → Fin (2 ^ view.logT) → F128}
    (hReport : highIncrement = highExtension high p writePoint)
    (hInput : (view.recordClaims pushed count highIncrement, data) ∈
      (view.canonicalRecords digits rho sigma lambdas).inputLanguage p cyclePoint writePoint) :
    view.HighCertified digits data high p writePoint :=
  hReport.symm.trans (view.highIncrement_of_inputLanguage digits rho sigma lambdas hKind hInput)

end BinaryView

namespace TraceSources

variable {admitted : Admitted} {O : OracleBundle} (sources : TraceSources admitted O)

/-- **The high increment Rust uses.** Without a GF family it is zero. With one, it is the table
that the Xgf128 record stage certifies, at every point.

How to read it: `gf` says whether an Xgf128 family has records
(`Schedule.familyOccupied s .gfMultiply`). `view` and `digits` are the Xgf128 family's view and
pointer, whose trace exponent is the admitted one (`hLogT`).

Why it is a named statement: base extraction does not produce the GF family's view, so no stage
proves the second case for `sources` yet. `highCertified_of_inputLanguage` proves it at the
value stage's point.
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::from_points`,
`crates/binary-jolt-verifier/src/proof/router_cycle.rs::LinkPresence::of_families` -/
def HighAsRust (gf : Bool) (view : BinaryView O) (digits : DigitPointer O view.logT)
    (hLogT : view.logT = admitted.logT) : Prop :=
  if gf then ∀ data p r, view.HighCertified digits data
      (fun i j => sources.high data i (Fin.cast (by rw [hLogT]) j)) p r
  else sources.HighZero

/-- **Without a GF family Rust's high increment is zero.** -/
theorem highZero_of_highAsRust {view : BinaryView O} {digits : DigitPointer O view.logT}
    {hLogT : view.logT = admitted.logT}
    (h : sources.HighAsRust false view digits hLogT) : sources.HighZero := h

end TraceSources

end BinaryJoltQed.Piop.Binary
