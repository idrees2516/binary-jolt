import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Machine.Run.Defs

/-!
# Admissible runs of any instruction set

`AdmissibleRun I` is today's `Machine.Run.AdmissibleSailRun` with the instruction set as a
parameter. The program is an `InstructionSet.Program I`, a partial map from PCs to instructions
of `I`. The run keeps the same six conditions. Three of them change in form only.

* A step retires the fetched instruction by `InstructionSet.Retires I`. Sail runs the base
  instructions. The execute clause of the set runs the instructions that Sail does not decode.
* A fetched instruction is ordinary by `InstructionSet.role`, not by a test on `Rv64i.Instr`.
* The halt at the final PC comes from a `HaltSelector`. It maps the public panic bit to an
  instruction of the halt role, as `Run.haltInstr` does for the base set.

Every condition after the first one reads only Sail states, as in today's run.

## Main definitions

* `HaltSelector`: the halt instruction that each panic bit selects.
* `HaltSelector.lift`: the selector of a member set, as a selector of a union.
* `AdmissibleRun`: an admissible run of a program of any instruction set.

`Machine/Run/Full/Rv64imRun.lean` shows that at the base set `rv64im`, this is today's run.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Full

open BinaryJoltQed.Rv64i (Window Word)
open BinaryJoltQed.Machine.Run (SailPcIs SailKeepsWords SailOutputsMatch)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open InstructionSet (Represents Retires)

/-- The halt instruction that each value of the public panic bit selects.

A run ends at the selected halt. In the base set the selector is `Run.haltInstr`: `EBREAK`
for a panic and `jolt.success` otherwise. A union selects the halt of its base member.
`isHalt` says that each selected instruction has the halt role. So an ordinary instruction,
such as a no-op, never counts as the end of a run.

`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::variant` -/
structure HaltSelector (I : InstructionSet) where
  /-- The halt that a panic bit selects. -/
  instr : Bool → I.Instr
  /-- Each selected instruction has the halt role. -/
  isHalt : ∀ panic, I.role (instr panic) = .halt

/-- The halt selector of one member of a union, as a selector of the union. The union selects
the same halts, tagged with the member. A union of sets has its halts in the base member. -/
def HaltSelector.lift {Id : Type} {sets : Id → InstructionSet} (id : Id)
    (halts : HaltSelector (sets id)) : HaltSelector (InstructionSet.union sets) where
  instr panic := ⟨id, halts.instr panic⟩
  isHalt := halts.isHalt

/-- An admissible run of `n` steps of a program `prog` of the instruction set `I`. It is a
sequence of Sail states `s 0` to `s n` with six conditions.

* `initial`: `s 0` represents the machine's initial state `Run.initialState pub`. Its memory
  also holds the code image `image` of `prog`.
* `steps`: each state retires one fetched instruction to the next (`InstructionSet.Retires`).
* `fetches`: each state before the last is at an aligned listed PC. The instruction there has
  the ordinary role, and its data accesses stay inside the window `w`.
* `keeps`: each step keeps every byte of every protected word.
* `halts`: the last state is at the declared final PC `pub.final`. That PC is aligned and lists
  the halt that `halts` selects for the panic bit `panic`.
* `outputs`: the last state holds the public outputs on the I/O mask.

Read `AdmissibleRun I prog image w pub halts panic isProtected n s` as "the states `s` form
such a run". The trace bound `n ≤ T` is a premise of the statements that use the run.

Which instruction counts as the halt: the one that `halts` selects for the public panic bit.
For a set built on the base set, that is `EBREAK` on a panic and `jolt.success` otherwise.
The verifier checks the same thing: the row at the final PC is the halt the panic bit claims.
The run ends at that PC and does not execute the halt.

Why the other conditions are there:
* `steps` is the Sail meaning of each cycle. Retirement excludes traps and illegal words.
* `fetches` keeps the run to ordinary instructions. The bytecode table has rows for `ECALL`,
  `EBREAK` and `jolt.success`. Sail traps on `ECALL`, so it never retires. A run executes no
  halt, since it ends at the selected one.
* `keeps` is what the verifier's protection check enforces on code, inputs and advice.
* `outputs` is the end state that the public statement declares.

`crates/binary-jolt-tracer/src/source_trace.rs::SourceTracerBackend::trace`;
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
structure AdmissibleRun (I : InstructionSet) {a b : ℕ} (prog : I.Program)
    (image : Bytes) (w : Window (2 ^ a)) (pub : PublicRows a b) (halts : HaltSelector I)
    (panic : Bool) (isProtected : Fin (2 ^ a) → Prop) (n : ℕ) (s : Fin (n + 1) → SailState) :
    Prop where
  /-- The first state represents the initial machine state and holds the code image. -/
  initial : Represents prog image w (BinaryJoltQed.Run.initialState pub) (s 0)
  /-- Each state retires one fetched instruction to the next. -/
  steps : ∀ m : Fin n, Retires I (s m.castSucc) (s m.succ)
  /-- Each state before the last fetches a listed, aligned, ordinary instruction whose data
  accesses stay inside the window. -/
  fetches : ∀ m : Fin n, ∃ pc i, SailPcIs (s m.castSucc) pc ∧ pc.toNat % 4 = 0 ∧
    prog pc = some i ∧ I.role i = .ordinary ∧ I.AccessesInWindow w (s m.castSucc) i
  /-- Each step keeps every protected word. -/
  keeps : ∀ m : Fin n, SailKeepsWords w isProtected (s m.castSucc) (s m.succ)
  /-- The last state is at the declared final PC. That PC is aligned and lists the halt that
  the panic bit selects. -/
  halts : SailPcIs (s (Fin.last n)) pub.final ∧ pub.final.toNat % 4 = 0 ∧
    prog pub.final = some (halts.instr panic)
  /-- The last state holds the public outputs. -/
  outputs : SailOutputsMatch w pub (s (Fin.last n))

end BinaryJoltQed.Full
