import BinaryJoltQed.Piop.Bigint.Defs.CycleMember
import BinaryJoltQed.InstructionSet.Sets.Bigint

/-!
# The class code of a registered Xbigint class

The `Imm` membership claim of a class is its class code times the live mass. Rust computes the
code as `PortCall::Bigint(flavour).advice_code()`, read as a raw field element. The code is
$768 + f$ for the flavour index $f$: block 3 of the port calls, then the flavour.

This file defines that code for a registered class and fills it into `ClassRecords`. Distinct
flavours give distinct codes, so the registered classes have pairwise distinct codes.

The membership gathers do not use distinctness. It is what makes a row of one class's code a
call of that class and of no other.

## Main definitions

* `RegisteredClass.code`: Rust's advice code of the class, as a field element.
* `RegisteredClass.classRecords`: the class's records, with that code.

## Main statements

* `RegisteredClass.code_eq`: the code is $768 + f$ as a raw field element.
* `RegisteredClass.flavour_eq_of_code_eq`: equal codes mean equal flavours.
* `registration_codes_nodup`: the registered classes have pairwise distinct codes.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer.Bridge (rawField)

namespace RegisteredClass

variable (c : RegisteredClass)

/-- **The class code**: Rust's advice code of the class's instruction, as a raw field element.

How to read it: `Full.Bigint.adviceCode` is `PortCall::advice_code` on an Xbigint call.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register`,
`crates/binary-jolt-isa/src/ports.rs::PortCall::advice_code` -/
def code : F128 := rawField (Full.Bigint.adviceCode c.call)

/-- **The records of a registered class**: its record reduction, the cycle of each record's
call, and the class's code.

How to read it: `reduction` and `pointer` are given. The code is fixed by the flavour.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def classRecords {O : OracleBundle} (reduction : RecordReduction O) (pointer : ℕ → ℕ) :
    ClassRecords O :=
  ⟨reduction, pointer, c.code⟩

/-- The records of a registered class carry the class's code. -/
@[simp] theorem classRecords_code {O : OracleBundle} (reduction : RecordReduction O)
    (pointer : ℕ → ℕ) : (c.classRecords reduction pointer).code = c.code := rfl

/-- The index of the class's instruction is its flavour.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::bigint_arithmetic` -/
theorem call_index : c.call.index = c.flavour := by
  unfold call
  generalize c.flavour = flavour
  fin_cases flavour <;> rfl

/-- **The code is $768 + f$** for the flavour index $f$, as a raw field element.
`crates/binary-jolt-isa/src/ports.rs::PortCall::advice_code` -/
theorem code_eq : c.code = rawField (768 + c.flavour) := by
  rw [code, Full.Bigint.adviceCode, call_index]

private theorem code_lt (flavour : Fin 10) : 768 + flavour.val < 2 ^ 128 :=
  calc 768 + flavour.val < 768 + 10 := by omega
    _ ≤ 2 ^ 128 := by norm_num

/-- **Equal codes mean equal flavours.** The raw field element keeps all 128 bits of the code,
and every code is below $2^{128}$. -/
theorem flavour_eq_of_code_eq {c d : RegisteredClass} (h : c.code = d.code) :
    c.flavour = d.flavour := by
  rw [code_eq, code_eq] at h
  have hBits := congrArg (fun x : F128 => x.toBitVec.toNat) h
  simp only [rawField, BF128Ghash.toBitVec_ofBitVec, BitVec.toNat_ofNat] at hBits
  rw [Nat.mod_eq_of_lt (code_lt _), Nat.mod_eq_of_lt (code_lt _)] at hBits
  exact Fin.ext (by omega)

end RegisteredClass

/-- **The registered classes have pairwise distinct codes.** Registration takes each flavour at
most once, and the code determines the flavour.
`crates/binary-jolt-verifier/src/statement/bigint.rs::place_classes` -/
theorem registration_codes_nodup (capacities : Fin 10 → ℕ) :
    ((registration capacities).map RegisteredClass.code).Nodup := by
  refine List.Nodup.map_on (fun c hc d hd h => ?_) ?_
  · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hd
    have := RegisteredClass.flavour_eq_of_code_eq h
    simp only at this
    rw [this]
  · exact (List.nodup_finRange 10 |>.filter _).map fun f g h => by
      simpa using congrArg RegisteredClass.flavour h

end BinaryJoltQed.Piop.Bigint
