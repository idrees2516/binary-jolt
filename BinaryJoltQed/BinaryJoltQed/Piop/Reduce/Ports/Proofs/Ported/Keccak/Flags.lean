import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.IdleRows

/-!
# The flags of a Keccak row from the link's checks

`cubeSum_keccakIncrement_of_idle` asks each row of a Keccak table to set no flag, or the one flag
of a called flavour. This file splits that premise into the two facts that Rust's checks give.

* At most one flag is set (`KeccakFlagsExclusive`). Each flag is one committed bit. The Keccak
  link's `GroupFlags` member is a zero-check of `eq · prefix · Fl_1 · Fl_0` with claimed sum
  zero, which forces `Fl_0 · Fl_1 = 0` on every row up to its soundness error.
* A set flag is of a flavour that the port plan activates (`KeccakFlagsCalled`). A key's plan
  activates both flavours of each occupied partition, so for a key this holds for every row
  (`keccakFlagsCalled_keyCalls`). It is a real premise only for the port fixture's plan.

Both facts are named premises here. `keccakFlagsExclusive_of_groupFlags` derives the first from a
zero `GroupFlags` sum, off a bad draw of probability at most $(m + 1)/|F|$.

## Main definitions

* `KeccakFlagsExclusive`, `KeccakFlagsCalled`: the two facts about a row's flags.

## Main statements

* `keccakCalledOrIdle_of_flags`: together they give `KeccakCalledOrIdle`.
* `keccakFlagsCalled_keyCalls`: every row meets `KeccakFlagsCalled` under a key's plan.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open BinaryJoltQed.Piop.Ports (KeccakPortRecord)

/-- **At most one flag of a row is set.** This is what the Keccak link's `GroupFlags` member
checks: the product of the two flags is zero on every row. The flags are bits by construction.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::KeccakPortShape::members`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::input_terms`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::FLAG_BITS` -/
def KeccakFlagsExclusive (record : KeccakPortRecord) : Prop :=
  ¬(record.flags[(0 : Fin 2)] = true ∧ record.flags[(1 : Fin 2)] = true)

/-- **Every set flag of a row is of a flavour that the port plan activates.** Read `called f`
as: the port plan activates flavour `f`.

A key's plan activates every flavour of each occupied partition (`keccakKeyCalls`), so under a
key this premise holds for every row. Only the port fixture's plan, built from its port
bytecode, can leave a flavour out.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::of_configuration`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::new` -/
def KeccakFlagsCalled (called : Fin 2 → Bool) (record : KeccakPortRecord) : Prop :=
  ∀ f : Fin 2, record.flags[f] = true → called f = true

/-- A vector of two flags is the vector of its two entries. -/
theorem flags_eq_pair (flags : Vector Bool 2) :
    flags = #v[flags[(0 : Fin 2)], flags[(1 : Fin 2)]] := by
  refine Vector.ext fun i hi => ?_
  interval_cases i <;> rfl

/-- **A row with at most one flag, of a called flavour, is called or idle.** -/
theorem keccakCalledOrIdle_of_flags {called : Fin 2 → Bool} {record : KeccakPortRecord}
    (exclusive : KeccakFlagsExclusive record) (calledFlags : KeccakFlagsCalled called record) :
    KeccakCalledOrIdle called record := by
  unfold KeccakFlagsExclusive at exclusive
  unfold KeccakCalledOrIdle KeccakIdle KeccakCalled
  have flag0 := calledFlags 0
  have flag1 := calledFlags 1
  rw [flags_eq_pair record.flags]
  cases h0 : record.flags[(0 : Fin 2)] <;> cases h1 : record.flags[(1 : Fin 2)] <;>
    simp_all +decide

/-- **Under a key's plan every row meets `KeccakFlagsCalled`**, because the plan activates both
flavours. -/
theorem keccakFlagsCalled_keyCalls (record : KeccakPortRecord) :
    KeccakFlagsCalled keccakKeyCalls record :=
  fun _ _ => rfl

end BinaryJoltQed.Piop.Reduce.Ports.Ported
