import BinaryJoltQed.Piop.Memory.Bytecode.Defs.Configured

/-!
# The halt term of batch `memory.bytecode` for a committed program

With a public program the verifier reads the final row and checks that it halts. With a committed
program the verifier cannot read rows. Instead the batch ends at an address point $a$. The proof
claims all 256 columns of the bytecode table at $a$. The terminal value adds one linear form of
those claims, the committed halt term, times $\kappa \cdot \mathrm{eq}(a, f)$. Here $f$ is the
final row. The term replaces the variant lane sum of the public batch.

At a Boolean point $a$ the column claims are row $a$, and so the halt term reads row $a$. The
factor $\mathrm{eq}(a, f)$ is zero there unless $a = f$. In the sum over Boolean points the halt
term therefore counts on the final row only.

The halt term gives each relevant lane a coefficient with its own bits. The halt lane of the
claimed panic bit gets 1. Immediate bit `i` gets $2^{i+1}$. The register lanes of name `n` get
$n \cdot 2^{33}$. On a Boolean row the sum is the field element of a packed word,
`packedHaltWord`. That word is 1 exactly when three things hold. The halt lane is set and the low
immediate word is zero. The XOR of the set `rs1` names equals the XOR of the set `rs2` names.

This is a test on bits. On arbitrary bits it does not mean that the row is a halt. The other
variant lanes are outside the term. So a row may set both halt lanes, or a halt lane and another
variant. On a valid lowered row exactly one variant lane is set. Each register field sets at most
one name lane. There the test reads as follows: the instruction is the claimed halt, its low
immediate is zero, and its `rs1` and `rs2` names agree. No lemma here proves this reading yet.

## Main definitions

* `haltOperandShift`, `haltCoefficientWord`, `haltCoefficient`: the coefficient of each lane.
* `haltLanes`: the lanes of the halt term with their coefficient codes.
* `laneValue`, `committedHaltTerm`: the halt term of 256 column claims.
* `committedTerminalValue`: the value that the last round claim must take.
* `laneBit`, `packedHaltWord`: the packed word of a Boolean row, which Rust compares with 1.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Bytecode

open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Bytecode (Configuration)

/-- The bit where the register part of a halt coefficient starts: one bit for the halt lane and
32 bits for the low immediate word.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::OPERANDS_SHIFT` -/
def haltOperandShift : ℕ := 33

/-- The coefficient of the lane with code `code`, as a 64-bit integer. Codes below 33 give the
power $2^{\mathrm{code}}$. Code 0 is the halt lane and codes 1 to 32 are the immediate bits. A
larger code is a register lane of name $\mathrm{code} - 32$, which gets that name times $2^{33}$.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::coefficient` -/
def haltCoefficientWord (code : ℕ) : ℕ :=
  if code < haltOperandShift then 2 ^ code else (code - haltOperandShift + 1) * 2 ^ haltOperandShift

/-- The coefficient of the lane with code `code` as a field element. Its coordinate vector is the
binary expansion of `haltCoefficientWord code`. This is not the cast from `ℕ`, which in
characteristic two keeps only the parity.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::halt_coefficient` -/
def haltCoefficient (code : ℕ) : F128 :=
  BF128Ghash.ofBitVec (BitVec.ofNat 128 (haltCoefficientWord code))

/-- The lanes of the halt term, each with its coefficient code, in Rust's order. First comes the
selector lane of the halt variant that `panic` claims, with code 0. It is absent when the
configuration has no such variant. Then come the 32 low immediate lanes with codes 1 to 32. Last
come the `rs1` and then the `rs2` lanes of names 1 to 31, with code $32 + \mathrm{name}$. The
lanes are the fields of `Protocol.Configured.laneLayout`. The variant selector starts at lane 0.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::columns` -/
def haltLanes (cfg : Configuration) (panic : Bool) : List (ℕ × ℕ) :=
  let layout := Configured.laneLayout cfg
  ((cfg.selector (haltVariant panic)).map fun offset => (offset, 0)).toList ++
    (List.range 32).map (fun i => (layout.immLow + i, i + 1)) ++
    (List.range 31).map (fun i => (layout.rs1 + i, haltOperandShift + i)) ++
    (List.range 31).map (fun i => (layout.rs2 + i, haltOperandShift + i))

/-- The claimed value of column `lane`, and zero for a lane past the 256 columns. Every lane of
`haltLanes` is below 256, so the zero case never occurs there. -/
def laneValue (columns : Fin 256 → F128) (lane : ℕ) : F128 :=
  if h : lane < 256 then columns ⟨lane, h⟩ else 0

/-- **The committed halt term.** It sums the claimed column values of `haltLanes`, each times
its coefficient. The halt lane, with code 0, enters without a coefficient. Here `columns` holds
the 256 column claims of the bytecode table at the address point. The term replaces the variant
lane sum of the public batch. On a Boolean row it is the field element of `packedHaltWord`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value` -/
def committedHaltTerm (cfg : Configuration) (panic : Bool) (columns : Fin 256 → F128) : F128 :=
  ((haltLanes cfg panic).map fun lane =>
    if lane.2 = 0 then laneValue columns lane.1
    else laneValue columns lane.1 * haltCoefficient lane.2).sum

/-- **The terminal value of the committed batch.** It is the public terminal value
`terminalValueOf` with the committed halt term in place of the lane sum:
$\beta (z + \kappa \cdot \mathrm{eqFinal} \cdot \mathrm{halt})$. Here `coefficients` are the 17
native batching coefficients and `β` is the batch coefficient. `addressClaim` is the claim $z$.
`eqFinal` is the value $\mathrm{eq}(a, f)$ at the final row $f$. The claimed columns come from
the proof, and the static opening later checks them.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeReadAddressSymbolic::output_value`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points` -/
def committedTerminalValue (coefficients : Fin 17 → F128) (β addressClaim eqFinal : F128)
    (cfg : Configuration) (panic : Bool) (columns : Fin 256 → F128) : F128 :=
  terminalValueOf coefficients β addressClaim eqFinal (committedHaltTerm cfg panic columns)

/-- Bit `lane` of a Boolean row, and `false` past the 256 columns. -/
def laneBit (bits : Fin 256 → Bool) (lane : ℕ) : Bool :=
  if h : lane < 256 then bits ⟨lane, h⟩ else false

/-- **The packed halt word of a Boolean row.** It is the XOR of the coefficient words of the lanes
of `haltLanes` that are set in `bits`. Rust's halt test asks that this word is 1.
`Piop/Composition/Full/Program/Proofs/Committed.lean` shows that the halt term of the row is the
field element of this word.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::matches_encoded` -/
def packedHaltWord (cfg : Configuration) (panic : Bool) (bits : Fin 256 → Bool) : BitVec 128 :=
  (haltLanes cfg panic).foldr (fun lane acc =>
    if laneBit bits lane.1 then BitVec.ofNat 128 (haltCoefficientWord lane.2) ^^^ acc else acc) 0

end BinaryJoltQed.Piop.Memory.Bytecode
