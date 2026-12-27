import BinaryJoltQed.InstructionSet.Full.Disjoint
import BinaryJoltQed.InstructionSet.Laws
import BinaryJoltQed.InstructionSet.Sets.Rv64imLaws
import BinaryJoltQed.InstructionSet.Sets.ZbcLaws
import BinaryJoltQed.InstructionSet.Sets.Gf128Laws
import BinaryJoltQed.InstructionSet.Sets.KeccakLaws
import BinaryJoltQed.InstructionSet.Sets.BigintLaws

/-!
# The full instruction set

`fullSet cfg` is the instruction set of the configuration `cfg`. It is the disjoint union of the
member sets that `cfg` has: the base set RV64IM always, and Zbc, Xgf128, Xkeccak and Xbigint when
their flags are on. The run, the code image and the relation to Sail are written once over it.

Each member has its own reference semantics.
* The base set RV64IM and Zbc run Sail's own decoder and execute clauses.
* Sail has no model of Xgf128, Xkeccak and Xbigint. Each of them supplies an execute clause
  written in Lean, in Sail's monad.
* The Xkeccak and Xbigint clauses access RAM directly. They skip the PMP, PMA and MMIO checks of
  an ordinary Sail load or store.

## Main definitions

* `Member`: the five members.
* `Member.present`: whether a configuration has a member's extension.
* `PresentMember`: the members that a configuration has.
* `fullSet`: the union of the present members.
* `BaseConfiguration`: a configuration without Zbc, Xgf128, Xkeccak and Xbigint.

## Main statements

* `fullSet_lawful`: the laws of `fullSet cfg`, from those of its members.
* `not_decodes_of_absent`: a word of a member that `cfg` lacks decodes in no instruction of
  `fullSet cfg`.
* `BaseConfiguration.eq_base`: under a base configuration, the base set is the only member.
-/

open BinaryJoltQed.Bytecode (Configuration)

namespace BinaryJoltQed.Full

/-- The five member sets of the full instruction set. -/
inductive Member
  /-- RV64I with M, `EBREAK` and the halt `jolt.success`. Sail runs it. -/
  | base
  /-- `CLMUL`, `CLMULH` and `CLMULR`. Sail runs them. -/
  | zbc
  /-- Field operations on register pairs. A Lean clause in Sail's monad runs them. -/
  | gf128
  /-- The four Keccak memory calls. A Lean clause in Sail's monad runs them on raw RAM. -/
  | keccak
  /-- The ten modular big-integer calls. A Lean clause in Sail's monad runs them on raw RAM. -/
  | bigint
  deriving DecidableEq, Repr

/-- The instruction set of each member.

* `base` is `rv64im`. Its reference semantics is Sail's own decoder and execute clauses.
* `zbc` is `zbcSet`. Its reference semantics is Sail's own decoder and execute clauses.
* `gf128` is `gf128Set`. Sail has no model of it. Its reference semantics is the Lean clause
  `Gf128Set.execute`, written in Sail's monad.
* `keccak` is `keccakSet`. Its reference semantics is the Lean clause `Keccak.sailExecute` in
  Sail's monad. The clause reads and writes Sail memory directly, without PMP, PMA or MMIO checks.
* `bigint` is `bigintSet`. Its reference semantics is the Lean clause `Bigint.execute` in Sail's
  monad. It uses Sail's physical `read_ram` and `write_ram`, without PMP, PMA or MMIO checks.

`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
def Member.set : Member → InstructionSet
  | .base => rv64im
  | .zbc => zbcSet
  | .gf128 => gf128Set
  | .keccak => keccakSet
  | .bigint => bigintSet

/-- Whether the configuration has the member's extension. The base set is in every
configuration. Each other member has its own flag: `zbc`, `xgf128`, `xkeccak` or `xbigint`.
The M flag gates single base instructions, through `rv64im.Enabled`.
`crates/binary-jolt-arith/src/configuration.rs::Configuration` -/
def Member.present (cfg : Configuration) : Member → Bool
  | .base => true
  | .zbc => cfg.zbc
  | .gf128 => cfg.xgf128
  | .keccak => cfg.xkeccak
  | .bigint => cfg.xbigint

/-- The members that the configuration has, each with the proof that its flag is on. -/
abbrev PresentMember (cfg : Configuration) : Type := {m : Member // m.present cfg = true}

/-- **The instruction set of a configuration.** It is the disjoint union of the members that
`cfg` has: RV64IM always, and Zbc, Xgf128, Xkeccak and Xbigint when their flags are on.

Read an instruction of `fullSet cfg` as a pair `⟨m, i⟩` of a present member `m` and an
instruction `i` of `m.1.set`. Every field of the set reads the field of that member. A member
whose flag is off contributes no instruction and decodes no word (`not_decodes_of_absent`).

The reference semantics differ by member, as `Member.set` lists. Sail runs the base set and Zbc
itself. Xgf128, Xkeccak and Xbigint run Lean clauses in Sail's monad, since Sail has no model of
them. The Xkeccak and Xbigint clauses access RAM without PMP, PMA or MMIO checks.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
abbrev fullSet (cfg : Configuration) : InstructionSet :=
  InstructionSet.union fun m : PresentMember cfg => m.1.set

/-! ## The laws -/

/-- Each member set satisfies the laws of an instruction set. Each member file proves them. -/
theorem Member.set_lawful : (m : Member) → m.set.Lawful
  | .base => rv64im_lawful
  | .zbc => zbcSet_lawful
  | .gf128 => gf128Set_lawful
  | .keccak => keccakSet_lawful
  | .bigint => bigintSet_lawful

/-- A word decodes in at most one member. If it decodes in members `m` and `m'`, they are the
same member. `InstructionSet/Full/Disjoint.lean` proves this for each pair.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
theorem Member.decodes_apart {bits : BitVec 32} {m m' : Member} {i : m.set.Instr}
    {j : m'.set.Instr} (first : m.set.Decodes bits i) (second : m'.set.Decodes bits j) :
    m = m' := by
  cases m <;> cases m' <;>
    first
    | rfl
    | exact (rv64im_zbcSet_disjoint first second).elim
    | exact (rv64im_zbcSet_disjoint second first).elim
    | exact (rv64im_gf128Set_disjoint first second).elim
    | exact (rv64im_gf128Set_disjoint second first).elim
    | exact (rv64im_keccakSet_disjoint first second).elim
    | exact (rv64im_keccakSet_disjoint second first).elim
    | exact (rv64im_bigintSet_disjoint first second).elim
    | exact (rv64im_bigintSet_disjoint second first).elim
    | exact (zbcSet_gf128Set_disjoint first second).elim
    | exact (zbcSet_gf128Set_disjoint second first).elim
    | exact (zbcSet_keccakSet_disjoint first second).elim
    | exact (zbcSet_keccakSet_disjoint second first).elim
    | exact (zbcSet_bigintSet_disjoint first second).elim
    | exact (zbcSet_bigintSet_disjoint second first).elim
    | exact (gf128Set_keccakSet_disjoint first second).elim
    | exact (gf128Set_keccakSet_disjoint second first).elim
    | exact (gf128Set_bigintSet_disjoint first second).elim
    | exact (gf128Set_bigintSet_disjoint second first).elim
    | exact (keccakSet_bigintSet_disjoint first second).elim
    | exact (keccakSet_bigintSet_disjoint second first).elim

/-- **The instruction set of a configuration satisfies the laws of an instruction set.** A word
encodes at most one instruction. Lowering accepts exactly the enabled instructions and sets no
`Exit`. A machine step of an ordinary instruction agrees with its reference semantics, in both
directions.

The laws come from the members' laws through `InstructionSet.Lawful.union`. The one fact across
members is `Member.decodes_apart`. -/
theorem fullSet_lawful (cfg : Configuration) : (fullSet cfg).Lawful := by
  exact InstructionSet.Lawful.union (fun m => Member.set_lawful m.1)
    fun first second => Subtype.ext (Member.decodes_apart first second)

/-! ## Absent members -/

/-- **A member that the configuration lacks decodes no word.** If a word decodes in member `m`
and `cfg` has the flag of `m` off, the word encodes no instruction of `fullSet cfg`. So a run
of `fullSet cfg` leaves that word to Sail, as an undecoded word. A program of `fullSet cfg` also
lists no instruction of `m`, by the type of its instructions.

Why `decodes` is a premise: decoding is disjoint across members (`Member.decodes_apart`). So
the word decodes in no present member either.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
theorem not_decodes_of_absent {cfg : Configuration} {m : Member} (absent : m.present cfg = false)
    {bits : BitVec 32} {j : m.set.Instr} (decodes : m.set.Decodes bits j)
    (i : (fullSet cfg).Instr) : ¬(fullSet cfg).Decodes bits i := by
  obtain ⟨⟨m', present⟩, i⟩ := i
  intro decoded
  obtain rfl := Member.decodes_apart decodes decoded
  exact Bool.false_ne_true (absent.symm.trans present)

/-! ## Base configurations -/

/-- The configuration has none of Zbc, Xgf128, Xkeccak and Xbigint. M and Zicclsm are free.
These are masks 0 to 3, today's configurations.
`crates/binary-jolt-arith/src/configuration.rs::Configuration` -/
def BaseConfiguration (cfg : Configuration) : Prop :=
  cfg.zbc = false ∧ cfg.xgf128 = false ∧ cfg.xkeccak = false ∧ cfg.xbigint = false

/-- Under a base configuration, the base set is the only present member. -/
theorem BaseConfiguration.present_iff {cfg : Configuration} (base : BaseConfiguration cfg)
    (m : Member) : m.present cfg = true ↔ m = .base := by
  obtain ⟨zbc, gf128, keccak, bigint⟩ := base
  cases m <;> simp [Member.present, zbc, gf128, keccak, bigint]

/-- Under a base configuration, every member of `fullSet cfg` is the base set. -/
theorem BaseConfiguration.eq_base {cfg : Configuration} (base : BaseConfiguration cfg)
    (m : PresentMember cfg) : m.1 = .base :=
  (base.present_iff m.1).mp m.2

end BinaryJoltQed.Full
