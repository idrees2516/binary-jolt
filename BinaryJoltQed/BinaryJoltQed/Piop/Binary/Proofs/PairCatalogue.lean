import BinaryJoltQed.Piop.Binary.Proofs.PairOpenings
import BinaryJoltQed.Protocol.Catalogue.Semantics

/-!
# Catalogue readings of the tag and the reflected words

The protocol catalogue maps the `Tag` opening and the openings `Rs1HiValue`, `Rs2HiValue` and
`RdHiPreValue` to `none` (`Protocol.VirtualPolynomial.table`). Their tables need two things the
catalogue's context does not hold: the configured program's pair bits and the high increment.
Twenty modules read the catalogue's tables, so this file adds the four readings as an extension
instead of changing the catalogue.

* **The pair context.** `PairContext ctx` adds the configuration and the high increment table.
* **The readings.** `VirtualPolynomial.pairTable` reads `Tag` as `pairTag` and the three high
  words as `reflectedRead`. It agrees with the catalogue on every other opening.
* **The tag is a fact.** If the read batch's tag table is the catalogue's `Tag` reading, it is
  `pairTag`, so the true high reads are the extensions of the reflected reads
  (`trueHighReads_of_tagReading`).

## Main definitions

* `PairContext`: the configuration and the high increment, over a catalogue context.
* `readConfigOf`: the read batch's public data, from a catalogue context.
* `VirtualPolynomial.pairTable`: the catalogue's tables with the four pair readings.

## Main statements

* `pairTable_tag`, `pairTable_rs1HiValue`, `pairTable_rs2HiValue`, `pairTable_rdHiPreValue`:
  the four readings.
* `pairTable_of_table_isSome`: every opening the catalogue reads keeps its reading.
* `BooleanTable.ofOne_injective`, `BooleanTable.ofTwo_injective`: a table is its reading.
* `tag_eq_pairTag_of_reading`, `trueHighReads_of_tagReading`: the tag premise as a fact.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Protocol (EvalContext BooleanTable VirtualPolynomial)
open Protocol.BooleanTable (ofOne ofTwo)
open Verifier.Transcript (F128)

/-! ### Two table readings determine their functions -/

/-- **A one-part table determines its function.** `ofOne n f` reads `f` at the index of a
Boolean vector, and the index is a bijection. -/
theorem BooleanTable.ofOne_injective {R : Type} {n : ℕ} {f g : Fin (2 ^ n) → R}
    (h : ofOne n f = ofOne n g) : f = g := by
  funext k
  simp only [ofOne, BooleanTable.mk.injEq, heq_eq_eq, true_and] at h
  have := congrFun h (finFunctionFinEquiv.symm k)
  simpa [Protocol.BooleanTable.index] using this

/-- **A two-part table determines its function.** `ofTwo m n f` reads `f` at the indices of the
low and high parts of a Boolean vector, and splitting a vector is a bijection. -/
theorem BooleanTable.ofTwo_injective {R : Type} {m n : ℕ} {f g : Fin (2 ^ m) → Fin (2 ^ n) → R}
    (h : ofTwo m n f = ofTwo m n g) : f = g := by
  funext k l
  simp only [ofTwo, BooleanTable.mk.injEq, heq_eq_eq, true_and] at h
  have hLow : Protocol.BooleanTable.low (m := m) (n := n)
      (Fin.append (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm l)) =
        finFunctionFinEquiv.symm k := funext fun i => Fin.append_left _ _ i
  have hHigh : Protocol.BooleanTable.high (m := m) (n := n)
      (Fin.append (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm l)) =
        finFunctionFinEquiv.symm l := funext fun i => Fin.append_right _ _ i
  have := congrFun h (Fin.append (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm l))
  simp only [Protocol.BooleanTable.index, hLow, hHigh, Equiv.apply_symm_apply] at this
  exact this

/-! ### The pair context and the readings -/

/-- **What the pair readings need beyond the catalogue's context.**

How to read it: `cfg` is the configuration, which decides each program row's pair bit
(`Protocol.Configured.rowPair`). `high i j` is bit `i` of the high increment of cycle `j`, as in
`TraceSources.high`.

Why the high increment is here: the reflected words read the register state with the high
halves of pair writes. Rust fixes it in `memory.value` (`TraceSources.HighAsRust`).
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
structure PairContext {F : Type} [Field F] [CharP F 2] (ctx : EvalContext F) where
  /-- The configuration, which fixes each row's pair bit. -/
  cfg : Bytecode.Configuration
  /-- The high increment of each cycle, by word bit and cycle. -/
  high : Fin 64 → Fin (2 ^ ctx.logT) → F

/-- **The read batch's public data** of a catalogue context: its trace exponent, widths, public
rows and protected words. The register bound is the catalogue's RAM exponent bound. -/
def readConfigOf (ctx : EvalContext F128) : Memory.Read.ReadConfig where
  logT := ctx.logT
  widths := ctx.widths
  pub := ctx.pub
  protectedWords := ctx.protectedWords
  ramBound := ctx.dims.ram.1

section Readings

variable {F : Type} [Field F] [CharP F 2] (ctx : EvalContext F)
  (B : Fin (2 ^ ctx.logT) → Fin 256 → F) (pc : PairContext ctx)

/-- **The catalogue's tables with the four pair readings.** `Tag` reads the fetched pair bit
`pairTag` on $t$ variables. `Rs1HiValue`, `Rs2HiValue` and `RdHiPreValue` read the reflected
words `reflectedRead` on $6 + t$ variables, bit part first. Every other opening reads as in
`Protocol.VirtualPolynomial.table`.

How to read it: `B` is the committed row, as in the catalogue. The opening points are those of
Rust: the tag at $r_4$, the high words at $(p, r_3)$.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::row_value`,
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
def VirtualPolynomial.pairTable : VirtualPolynomial → Option (BooleanTable F)
  | .tag => some (ofOne ctx.logT (pairTag pc.cfg ctx.widths B ctx.pub))
  | .rs1HiValue => some (ofTwo 6 ctx.logT (reflectedRead pc.cfg ctx.widths B ctx.pub pc.high 0))
  | .rs2HiValue => some (ofTwo 6 ctx.logT (reflectedRead pc.cfg ctx.widths B ctx.pub pc.high 1))
  | .rdHiPreValue =>
      some (ofTwo 6 ctx.logT (reflectedRead pc.cfg ctx.widths B ctx.pub pc.high 2))
  | q => Protocol.VirtualPolynomial.table ctx B q

/-- The `Tag` reading is the pair tag. -/
theorem pairTable_tag : VirtualPolynomial.pairTable ctx B pc .tag =
    some (ofOne ctx.logT (pairTag pc.cfg ctx.widths B ctx.pub)) := rfl

/-- The `Rs1HiValue` reading is the reflected read of `Rs1`. -/
theorem pairTable_rs1HiValue : VirtualPolynomial.pairTable ctx B pc .rs1HiValue =
    some (ofTwo 6 ctx.logT (reflectedRead pc.cfg ctx.widths B ctx.pub pc.high 0)) := rfl

/-- The `Rs2HiValue` reading is the reflected read of `Rs2`. -/
theorem pairTable_rs2HiValue : VirtualPolynomial.pairTable ctx B pc .rs2HiValue =
    some (ofTwo 6 ctx.logT (reflectedRead pc.cfg ctx.widths B ctx.pub pc.high 1)) := rfl

/-- The `RdHiPreValue` reading is the reflected read of `RdPre`. -/
theorem pairTable_rdHiPreValue : VirtualPolynomial.pairTable ctx B pc .rdHiPreValue =
    some (ofTwo 6 ctx.logT (reflectedRead pc.cfg ctx.widths B ctx.pub pc.high 2)) := rfl

/-- **Every opening the catalogue reads keeps its reading.** The extension only fills four
openings that the catalogue maps to `none`. -/
theorem pairTable_of_table_isSome {q : VirtualPolynomial}
    (h : (Protocol.VirtualPolynomial.table ctx B q).isSome) :
    VirtualPolynomial.pairTable ctx B pc q = Protocol.VirtualPolynomial.table ctx B q := by
  cases q <;> first | rfl | simp [Protocol.VirtualPolynomial.table] at h

end Readings

/-! ### The tag premise as a fact -/

section ReadBatch

variable (ctx : EvalContext F128) (readBits : Memory.Read.ReadBits (readConfigOf ctx))
  (pc : PairContext ctx)

/-- **A tag table that is the catalogue's `Tag` reading is the pair tag.**

Why the premise is there: the read batch takes its tag as a parameter
(`Memory.Read.PairReads.tag`). Rust's bytecode read checks the `Tag` opening against the
catalogue's reading, the fetched pair bit.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::row_value` -/
theorem tag_eq_pairTag_of_reading {tag : Fin (2 ^ ctx.logT) → F128}
    (hTag : VirtualPolynomial.pairTable ctx (Memory.Read.readFieldTable readBits) pc .tag =
      some (ofOne ctx.logT tag)) :
    tag = pairTag pc.cfg ctx.widths (Memory.Read.readFieldTable readBits) ctx.pub :=
  (BooleanTable.ofOne_injective (Option.some.inj hTag)).symm

/-- **The true high reads are the catalogue's high-word readings.** Take the read batch with
the tag table that the catalogue reads for `Tag`. Its true values of `Rs1Hi`, `Rs2Hi` and
`RdHiPre` at $(p, r_3)$ are the extensions of the readings of `Rs1HiValue`, `Rs2HiValue` and
`RdHiPreValue`, which are the reflected reads.

Why each premise is there: `hTag` says the tag table is the catalogue's reading, which Rust's
bytecode read checks. The high increment is the pair context's.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
theorem trueHighReads_of_tagReading {tag : Fin (2 ^ ctx.logT) → F128}
    (hTag : VirtualPolynomial.pairTable ctx (Memory.Read.readFieldTable readBits) pc .tag =
      some (ofOne ctx.logT tag))
    (p : Fin 6 → F128) (r₃ : Fin ctx.logT → F128) (r : Fin 3) :
    Memory.Read.trueHighReads (readConfigOf ctx) readBits tag pc.high p r₃ r =
      Memory.Read.twoPartValue (m := 6) p r₃
        (reflectedRead pc.cfg ctx.widths (Memory.Read.readFieldTable readBits) ctx.pub
          pc.high r) := by
  rw [tag_eq_pairTag_of_reading ctx readBits pc hTag]
  exact trueHighReads_eq_reflectedRead pc.cfg (readConfigOf ctx) readBits pc.high p r₃ r

end ReadBatch

end BinaryJoltQed.Piop.Binary
