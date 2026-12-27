import BinaryJoltQed.Ext.Disjoint
import BinaryJoltQed.InstructionSet.Sets.Rv64im
import BinaryJoltQed.InstructionSet.Sets.Zbc
import BinaryJoltQed.InstructionSet.Sets.Gf128
import BinaryJoltQed.InstructionSet.Sets.Keccak
import BinaryJoltQed.InstructionSet.Sets.Bigint

/-!
# No word decodes in two member sets

The full instruction set joins five member sets: the base set RV64IM, Zbc, Xgf128, Xkeccak and
Xbigint. `InstructionSet.Lawful.union` needs one fact across members: no 32-bit word decodes in
two of them. This module proves that fact for each of the ten pairs.

Each proof reads only two fields of the word: the major opcode and `funct7`.
* The base decoder accepts no custom-0 word. Its private halt word `jolt.success` has opcode
  custom-2.
* A Zbc word has opcode OP (`0x33`) and `funct7 = 5`. Under OP the base decoder accepts only
  `funct7` 0, 1 and `0x20`.
* Xgf128, Xkeccak and Xbigint words have opcode custom-0. Their `funct7` fields differ, as
  `Ext/Disjoint.lean` shows.

Rust's decoder dispatches on the same two fields before it calls the base decoder.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction`

## Main statements

* `rv64im_zbcSet_disjoint`, `rv64im_gf128Set_disjoint`, `rv64im_keccakSet_disjoint`,
  `rv64im_bigintSet_disjoint`: the base set against each extension.
* `zbcSet_gf128Set_disjoint`, `zbcSet_keccakSet_disjoint`, `zbcSet_bigintSet_disjoint`: Zbc
  against the three custom-0 sets.
* `gf128Set_keccakSet_disjoint`, `gf128Set_bigintSet_disjoint`, `keccakSet_bigintSet_disjoint`:
  the custom-0 sets against each other.
-/

namespace BinaryJoltQed.Full

open BinaryJoltQed.Rv64i (Instr SourceDecodes)
open BinaryJoltQed.Ext (RType custom0)

variable {bits : BitVec 32}

/-! ## The opcode and `funct7` fields of each member -/

/-- The base decoder accepts no word whose major opcode is custom-0.

Read `Decode.joltDecode w advice = none` as "Jolt's standard decoder rejects `w`". The advice
word is the unused division operand. It plays no part here.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
theorem joltDecode_eq_none_of_custom0 {w : BitVec 32} (advice : BitVec 64)
    (custom : (RType.ofWord w).opcode = custom0) : Decode.joltDecode w advice = none := by
  have opcode : (w.extractLsb 6 0).toNat = 0x0b := congrArg BitVec.toNat custom
  unfold Decode.joltDecode
  rw [opcode]
  rfl

/-- The base decoder accepts no word with opcode OP (`0x33`) and `funct7 = 5`. These are the
fields of every Zbc word. Under OP the base decoder accepts only `funct7` 0, 1 and `0x20`.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
theorem joltDecode_eq_none_of_zbcFields {w : BitVec 32} (advice : BitVec 64)
    (opcode : (RType.ofWord w).opcode = 0x33) (funct7 : (RType.ofWord w).funct7 = 5) :
    Decode.joltDecode w advice = none := by
  have major : (w.extractLsb 6 0).toNat = 0x33 := congrArg BitVec.toNat opcode
  have function : Decode.funct7 w = 5 := congrArg BitVec.toNat funct7
  have small : Decode.funct3 w < 8 := (w.extractLsb 14 12).isLt
  unfold Decode.joltDecode
  rw [major, function]
  generalize Decode.funct3 w = f at small ⊢
  interval_cases f <;> rfl

/-- A base word never has the custom-0 opcode. Its standard words are rejected under custom-0.
The private halt word `jolt.success` is `0x0000305B`, whose opcode is custom-2. -/
theorem rv64im_opcode_ne_custom0 {i : Instr} (decodes : rv64im.Decodes bits i) :
    (RType.ofWord bits).opcode ≠ custom0 := by
  intro custom
  change SourceDecodes bits i at decodes
  unfold SourceDecodes at decodes
  split at decodes
  · subst decodes
    exact absurd custom (by decide)
  · obtain ⟨_, -, decoded⟩ := decodes
    rw [joltDecode_eq_none_of_custom0 0 custom] at decoded
    cases decoded

/-- A base word never has both opcode OP and `funct7 = 5`, the fields of a Zbc word. -/
theorem rv64im_not_zbcFields {i : Instr} (decodes : rv64im.Decodes bits i) :
    ¬ ((RType.ofWord bits).opcode = 0x33 ∧ (RType.ofWord bits).funct7 = 5) := by
  rintro ⟨opcode, funct7⟩
  change SourceDecodes bits i at decodes
  unfold SourceDecodes at decodes
  split at decodes
  · subst decodes
    exact absurd opcode (by decide)
  · obtain ⟨_, -, decoded⟩ := decodes
    rw [joltDecode_eq_none_of_zbcFields 0 opcode funct7] at decoded
    cases decoded

/-- A Zbc word has opcode OP (`0x33`) and `funct7 = 5`. The Zbc decoder checks both.
`crates/binary-jolt-isa/src/binary_multiply.rs::BinaryMultiply::from_key` -/
theorem zbcSet_fields {i : Zbc.Instr} (decodes : zbcSet.Decodes bits i) :
    (RType.ofWord bits).opcode = 0x33 ∧ (RType.ofWord bits).funct7 = 5 := by
  change Zbc.decode bits = some i at decodes
  simp only [Zbc.decode] at decodes
  split at decodes
  · assumption
  · cases decodes

/-- An Xgf128 word has the custom-0 opcode. -/
theorem gf128Set_opcode {i : Ext.Gf128.Instr} (decodes : gf128Set.Decodes bits i) :
    (RType.ofWord bits).opcode = custom0 := by
  exact (Ext.fields_of_gf128 (Option.isSome_iff_exists.mpr ⟨i, decodes⟩)).1

/-- An Xkeccak word has the custom-0 opcode. -/
theorem keccakSet_opcode {c : Ext.Keccak.Call} (decodes : keccakSet.Decodes bits c) :
    (RType.ofWord bits).opcode = custom0 := by
  exact (Ext.fields_of_keccak (Option.isSome_iff_exists.mpr ⟨c, decodes⟩)).1

/-- An Xbigint word has the custom-0 opcode. -/
theorem bigintSet_opcode {c : Ext.Bigint.Call} (decodes : bigintSet.Decodes bits c) :
    (RType.ofWord bits).opcode = custom0 := by
  exact (Ext.fields_of_bigint (Option.isSome_iff_exists.mpr ⟨c, decodes⟩)).1

/-! ## The ten pairs -/

/-- No word decodes both as a base instruction and as a Zbc instruction. The Zbc fields, OP with
`funct7 = 5`, are outside the base decoder. -/
theorem rv64im_zbcSet_disjoint {i : Instr} {j : Zbc.Instr} (base : rv64im.Decodes bits i)
    (zbc : zbcSet.Decodes bits j) : False := by
  exact rv64im_not_zbcFields base (zbcSet_fields zbc)

/-- No word decodes both as a base instruction and as an Xgf128 instruction. The Xgf128 opcode
custom-0 is outside the base decoder. -/
theorem rv64im_gf128Set_disjoint {i : Instr} {j : Ext.Gf128.Instr} (base : rv64im.Decodes bits i)
    (gf128 : gf128Set.Decodes bits j) : False := by
  exact rv64im_opcode_ne_custom0 base (gf128Set_opcode gf128)

/-- No word decodes both as a base instruction and as an Xkeccak instruction. The Xkeccak opcode
custom-0 is outside the base decoder. -/
theorem rv64im_keccakSet_disjoint {i : Instr} {c : Ext.Keccak.Call}
    (base : rv64im.Decodes bits i) (keccak : keccakSet.Decodes bits c) : False := by
  exact rv64im_opcode_ne_custom0 base (keccakSet_opcode keccak)

/-- No word decodes both as a base instruction and as an Xbigint instruction. The Xbigint opcode
custom-0 is outside the base decoder. -/
theorem rv64im_bigintSet_disjoint {i : Instr} {c : Ext.Bigint.Call}
    (base : rv64im.Decodes bits i) (bigint : bigintSet.Decodes bits c) : False := by
  exact rv64im_opcode_ne_custom0 base (bigintSet_opcode bigint)

/-- No word decodes both as a Zbc and as an Xgf128 instruction. Their opcodes, OP and custom-0,
differ. -/
theorem zbcSet_gf128Set_disjoint {i : Zbc.Instr} {j : Ext.Gf128.Instr}
    (zbc : zbcSet.Decodes bits i) (gf128 : gf128Set.Decodes bits j) : False := by
  exact absurd ((zbcSet_fields zbc).1.symm.trans (gf128Set_opcode gf128)) (by decide)

/-- No word decodes both as a Zbc and as an Xkeccak instruction. Their opcodes, OP and custom-0,
differ. -/
theorem zbcSet_keccakSet_disjoint {i : Zbc.Instr} {c : Ext.Keccak.Call}
    (zbc : zbcSet.Decodes bits i) (keccak : keccakSet.Decodes bits c) : False := by
  exact absurd ((zbcSet_fields zbc).1.symm.trans (keccakSet_opcode keccak)) (by decide)

/-- No word decodes both as a Zbc and as an Xbigint instruction. Their opcodes, OP and custom-0,
differ. -/
theorem zbcSet_bigintSet_disjoint {i : Zbc.Instr} {c : Ext.Bigint.Call}
    (zbc : zbcSet.Decodes bits i) (bigint : bigintSet.Decodes bits c) : False := by
  exact absurd ((zbcSet_fields zbc).1.symm.trans (bigintSet_opcode bigint)) (by decide)

/-- No word decodes both as an Xgf128 and as an Xkeccak instruction. Their `funct7` fields,
`0x60` and `0x61`, differ. -/
theorem gf128Set_keccakSet_disjoint {i : Ext.Gf128.Instr} {c : Ext.Keccak.Call}
    (gf128 : gf128Set.Decodes bits i) (keccak : keccakSet.Decodes bits c) : False := by
  exact Ext.gf128_keccak_disjoint bits
    ⟨Option.isSome_iff_exists.mpr ⟨i, gf128⟩, Option.isSome_iff_exists.mpr ⟨c, keccak⟩⟩

/-- No word decodes both as an Xgf128 and as an Xbigint instruction. The Xgf128 `funct7` field
is `0x60`, and the Xbigint one is `0x62` or `0x63`. -/
theorem gf128Set_bigintSet_disjoint {i : Ext.Gf128.Instr} {c : Ext.Bigint.Call}
    (gf128 : gf128Set.Decodes bits i) (bigint : bigintSet.Decodes bits c) : False := by
  exact Ext.gf128_bigint_disjoint bits
    ⟨Option.isSome_iff_exists.mpr ⟨i, gf128⟩, Option.isSome_iff_exists.mpr ⟨c, bigint⟩⟩

/-- No word decodes both as an Xkeccak and as an Xbigint instruction. The Xkeccak `funct7` field
is `0x61`, and the Xbigint one is `0x62` or `0x63`. -/
theorem keccakSet_bigintSet_disjoint {c : Ext.Keccak.Call} {d : Ext.Bigint.Call}
    (keccak : keccakSet.Decodes bits c) (bigint : bigintSet.Decodes bits d) : False := by
  exact Ext.keccak_bigint_disjoint bits
    ⟨Option.isSome_iff_exists.mpr ⟨c, keccak⟩, Option.isSome_iff_exists.mpr ⟨d, bigint⟩⟩

end BinaryJoltQed.Full
