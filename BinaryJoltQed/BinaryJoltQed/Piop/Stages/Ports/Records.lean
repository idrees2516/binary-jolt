import BinaryJoltQed.Ext.Memory

/-!
# Committed port records and their RAM writes

A port family (a straddle family, a Keccak partition or an Xbigint class) reads and writes RAM
through memory ports beside the native loads and stores. Its committed record names a cycle and,
for each port, the first RAM word, the word count, the direction and the increments of the
written lanes. No record holds an old word: a port reads its words from RAM before its cycle.

Lane `ℓ` of a writing port adds its increment `Δ(ℓ)` to RAM word `A + ℓ` at the record's cycle,
and words add by XOR. The port write at word `k` and cycle `j` is the XOR of the increments at `k`
of the records whose cycle is `j`. Rust opens the write table `WA_P` of each writing family
separately, and `memory.read` and `memory.value` use their sum `Σ_P WA_P[k, j]`
(`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs:79-85`,
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:300-310`), the port write summed over
the writing families. The protection check of `memory.read`
bounds that summed write at the protected words, so the property that the check gives is
aggregate (`PortsKeepProtected`), not per record.

## Main definitions

* `PortAccess`, `PortAccess.writeAt`: one port of a record and its increment at a RAM word.
* `CommittedRecord`, `CommittedRecord.writeAt`: a committed record and its increment at a word.
* `portWrite`: the summed port increment at a word and a cycle.
* `PortsKeepProtected`: at every cycle the summed port increment is zero at every protected word.

## Main statements

* `portWrite_append`: the port write of two record lists is the XOR of their port writes.
* `portWrite_eq_zero_of_forall_ne`: a cycle that no record names has no port write.
* `PortsKeepProtected.append`: protection of two record lists gives protection of their union.

## References

* `crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering` (lines
  57-64) and `PortLowering::increment_forms` (lines 122-135): the ports and their increments.
* `crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::plan_write`
  (lines 183-214): the write table of a family, one term per increment word.
* `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortFamily` (lines 51-57): the
  family index `256 · kind + class` and whether the family writes.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Ext
open BinaryJoltQed.Rv64i (Word)

/-- **One port of a committed record**: its first RAM word, its words, its direction and its
increments. Lane `ℓ` of the port is RAM word `base + ℓ`.
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering` (lines 57-64) -/
structure PortAccess where
  /-- The RAM word index `A` of the first word, counted from the start of the RAM window. -/
  base : Nat
  /-- The number `n` of words of the port. -/
  words : Nat
  /-- Whether the record reads the words, writes them, or does both. -/
  direction : Direction
  /-- The increment `Δ(ℓ)` of lane `ℓ`. -/
  increment : Nat → Word

/-- **The increment of a port at RAM word `k`**: `Δ(k − A)` when the port writes and `k` is one
of its words, and zero otherwise.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::plan_write`
(lines 183-214) -/
def PortAccess.writeAt (access : PortAccess) (k : Nat) : Word :=
  if access.direction.writes = true ∧ access.base ≤ k ∧ k < access.base + access.words then
    access.increment (k - access.base)
  else 0

/-- **A committed port record**: the RAM event index `256 · kind + class` of its family, the cycle
that its cycle pointer names and its ports in the order `rs1`, `rs2`, `rd`. No field holds an old
word.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortFamily` (lines 51-57),
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::increment_forms`
(lines 122-135) -/
structure CommittedRecord where
  /-- The RAM event index `256 · kind + class` of the record's family. -/
  family : Nat
  /-- The cycle `σ` of the record. -/
  cycle : Nat
  /-- The ports, in the order `rs1`, `rs2`, `rd`. -/
  accesses : List PortAccess

/-- **The increment of a committed record at RAM word `k`**: the XOR of the increments of its
ports at `k`. -/
def CommittedRecord.writeAt (record : CommittedRecord) (k : Nat) : Word :=
  record.accesses.foldl (fun sum access => sum ^^^ access.writeAt k) 0

/-- **The port write at RAM word `k` and cycle `j`**: the XOR of the increments at `k` of the
records whose cycle is `j`. Summed over the writing families, this is `WA[k, j]`.
`crates/binary-jolt-verifier/src/claims/ram/read_checking.rs::RamReadCheckingSymbolic::port_output`
(lines 72-89) -/
def portWrite (records : List CommittedRecord) (cycle k : Nat) : Word :=
  (records.filter fun record => record.cycle = cycle).foldl
    (fun sum record => sum ^^^ record.writeAt k) 0

/-- **Protected port writes in aggregate**: at every cycle the summed port increment is zero at
every protected word. The protection check of `memory.read` tests the sum of the write tables of
all writing families at an address point `q` drawn after the bit and cycle points. As a
polynomial identity in `q`, equal nonzero increments at two distinct protected words do not
cancel, though a particular sampled `q` can make them cancel. Increments of two records at one
word and one cycle may cancel, and this property allows it.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::protect`
(lines 321-337) -/
def PortsKeepProtected (isProtected : Nat → Prop) (records : List CommittedRecord) : Prop :=
  ∀ cycle k, isProtected k → portWrite records cycle k = 0

/-- A XOR fold from a start word is the start XOR the fold from zero. -/
private theorem foldl_xor_start {α : Type} (f : α → Word) (start : Word) (xs : List α) :
    xs.foldl (fun sum x => sum ^^^ f x) start =
      start ^^^ xs.foldl (fun sum x => sum ^^^ f x) 0 := by
  induction xs generalizing start with
  | nil => exact (BitVec.xor_zero (x := start)).symm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 ^^^ f x), BitVec.xor_assoc]
    exact congrArg (fun w => start ^^^ (w ^^^ xs.foldl (fun sum x => sum ^^^ f x) 0))
      (BitVec.zero_xor (x := f x)).symm

/-- **The port write of two record lists is the XOR of their port writes.** The write tables of
the families add. -/
theorem portWrite_append (xs ys : List CommittedRecord) (cycle k : Nat) :
    portWrite (xs ++ ys) cycle k = portWrite xs cycle k ^^^ portWrite ys cycle k := by
  unfold portWrite
  rw [List.filter_append, List.foldl_append, foldl_xor_start]

/-- **A cycle that no record names has no port write.** -/
theorem portWrite_eq_zero_of_forall_ne (records : List CommittedRecord) (cycle k : Nat)
    (none : ∀ record ∈ records, record.cycle ≠ cycle) : portWrite records cycle k = 0 := by
  unfold portWrite
  rw [List.filter_eq_nil_iff.mpr fun record mem => by simpa using none record mem]
  rfl

/-- **Protection of two record lists gives protection of their union.** -/
theorem PortsKeepProtected.append {isProtected : Nat → Prop} {xs ys : List CommittedRecord}
    (left : PortsKeepProtected isProtected xs) (right : PortsKeepProtected isProtected ys) :
    PortsKeepProtected isProtected (xs ++ ys) := fun cycle k isProt => by
  rw [portWrite_append, left cycle k isProt, right cycle k isProt]
  exact BitVec.xor_self (x := 0)

end BinaryJoltQed.Piop.Stages
