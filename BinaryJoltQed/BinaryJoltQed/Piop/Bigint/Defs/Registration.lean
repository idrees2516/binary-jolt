import BinaryJoltQed.Piop.Integer.Defs.Catalogue
import BinaryJoltQed.Spec.Full.Defs.Header

/-!
# What the statement registers for Xbigint

The record header declares, per Xbigint class, a capacity and a live count. The capacity is the
number of reserved record slots. The live count is the number of records in use, at most the
capacity. Registration reads only the capacities. The live counts enter later, when the verifier
rebinds each placed class to its live count.

The verifier first checks the capacities against the record domains of the admitted row. It then
registers every class with a positive capacity, in flavour order. Each registered class gets a
record point of $\lceil \log_2 B \rceil$ coordinates for its capacity $B$, a call pointer and a RAM
port family. A class with capacity 4 and no live record stays registered: its point still has two
coordinates, it still pushes two weights, and its live mass is zero. With no Xbigint capacity at
all, nothing is registered.

Rust items and their Lean names:

* `RegisteredHeaderLayout::classes`: `capacitiesOf`, `livesOf`.
* `check_bigint_header`, `validate_bigint_counts`, `validate_live` on the capacities:
  `HeaderAdmits`, `CapacityFits`.
* `bind_bigint_counts`, `bind_shape_counts`, `check_capacity`: `LiveWithin`,
  `RegisteredClass.live`.
* `present_classes`, `place_classes`: `registeredFlavours`, `registration`.
* `ClassShape::append`, `ClassShape::placed`: `RegisteredClass`, its capacity and its port.
* `log_class_records`: `RegisteredClass.logRecords`.
* `registration_phase`: `registrationPointLengths`.
* `class_pushed_count`, `pushed_count`: `pushedCount`, two pushed weights per class.
* The skip test `bigint_records == 0` of `place_classes`: `Skipped`.

## Main definitions

* `capacitiesOf`, `livesOf`: the Xbigint capacities and live counts of the record entries.
* `CapacityFits`, `HeaderAdmits`: the header check of the Xbigint capacities.
* `LiveWithin`: every live count is at most its capacity.
* `RegisteredClass`, `registeredFlavours`, `registration`: the registered classes.
* `RegisteredClass.live`: a registered class rebound to its live count.
* `Skipped`: no class is registered.
* `registrationPointLengths`, `pushedCount`: the draws that the registration fixes.
-/

namespace BinaryJoltQed.Piop.Bigint

open Ext.Bigint (Call)

/-- **The declared capacities of the Xbigint classes**, read from the record entries.

Read it as: flavour `f` gets the capacity of the entry of type `bigint f`, or zero when that
type is absent.
`crates/binary-jolt-verifier/src/proof/execution_header.rs::RegisteredHeaderLayout::classes` -/
def capacitiesOf (entries : Full.Epoch1.RecordEntries) (flavour : Fin 10) : ℕ :=
  entries.capacityOf (.bigint flavour)

/-- **The live counts of the Xbigint classes**, read from the record entries.

Read it as: flavour `f` gets the live count of the entry of type `bigint f`, or zero when that
type is absent.
`crates/binary-jolt-verifier/src/proof/execution_header.rs::RegisteredHeaderLayout::classes` -/
def livesOf (entries : Full.Epoch1.RecordEntries) (flavour : Fin 10) : ℕ :=
  entries.liveCount (.bigint flavour)

/-- **A declared capacity fits its record domain.**

Read it as: the capacity is at most the domain's largest count. A zero capacity needs a domain
that allows an absent class. A positive capacity needs its exponent $\lceil \log_2 B \rceil$ in
the domain's exponent mask.

Why on the capacity: Rust names the function `validate_live`. Its caller passes the capacity
header, since the placement runs on capacities.
`crates/binary-jolt-verifier/src/statement/bigint.rs::validate_live`,
`crates/binary-jolt-verifier/src/statement/bigint/shapes.rs::of_capacity_shape` -/
def CapacityFits (domain : Full.RecordDomain) (capacity : ℕ) : Prop :=
  capacity ≤ domain.maxRealRecords ∧ (capacity = 0 → domain.allowAbsent = true) ∧
    (capacity ≠ 0 → domain.presentLogRows.testBit (Full.clog2 capacity) = true)

/-- **The header check of the Xbigint capacities.**

Read it as: the configuration has Xbigint. Without M, every M capacity is zero. Every Xbigint
capacity fits its class's record domain, and every M capacity fits its own domain. All
capacities together fit in the $2^{\log T}$ cycles.

How to read the arguments: `domain f` and `mDomain o` are the record domains of the admitted
row. `capacities f` is the capacity of Xbigint flavour `f` and `mCapacities o` that of M opcode
`o`.

Why each premise: each conjunct is one rejection of `check_bigint_header`. Rust also rejects a
header that arrives after an integer placement or a registration digest. Lean does not model
that order.
`crates/binary-jolt-verifier/src/statement/bigint.rs::check_bigint_header`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::validate_bigint_counts` -/
def HeaderAdmits (configuration : Bytecode.Configuration) (logT : ℕ)
    (domain : Fin 10 → Full.RecordDomain) (mDomain : Fin 13 → Full.RecordDomain)
    (capacities : Fin 10 → ℕ) (mCapacities : Fin 13 → ℕ) : Prop :=
  configuration.xbigint = true ∧
    (configuration.m = false → ∀ opcode, mCapacities opcode = 0) ∧
    (∀ flavour, CapacityFits (domain flavour) (capacities flavour)) ∧
    (configuration.m = true → ∀ opcode, CapacityFits (mDomain opcode) (mCapacities opcode)) ∧
    ∑ flavour, capacities flavour + ∑ opcode, mCapacities opcode ≤ 2 ^ logT

/-- **Every live count is at most its capacity.**

Read it as: for each flavour, the live count does not exceed the declared capacity. So a class
with a live record has a positive capacity, and it is registered.

Why: the live rebinding rejects a count above its capacity. `RecordEntry::new` makes the same
check when it reads the header.
`crates/binary-jolt-verifier/src/statement/bigint.rs::bind_bigint_counts`,
`crates/binary-jolt-verifier/src/statement/bigint/shapes.rs::bind_shape_counts`,
`crates/binary-jolt-arith/src/family/capacity.rs::check_capacity` -/
def LiveWithin (capacities lives : Fin 10 → ℕ) : Prop :=
  ∀ flavour, lives flavour ≤ capacities flavour

/-- **One registered Xbigint class**: its flavour and its declared capacity.

Read it as: the class of flavour `flavour` reserves `capacity` record slots. The capacity is the
declared one, not the live count. The live count is bound later by `RegisteredClass.live`.
`crates/binary-jolt-verifier/src/statement/bigint.rs::ClassShape::append`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::ClassShape::placed` -/
structure RegisteredClass where
  /-- The flavour index `2 · slot + op` of the class. -/
  flavour : Fin 10
  /-- The number of reserved record slots of the class. -/
  capacity : ℕ
  deriving DecidableEq, Repr

namespace RegisteredClass

variable (c : RegisteredClass)

/-- The Xbigint instruction of the class. -/
def call : Call := Ports.bigintCall c.flavour

/-- **The record exponent of the class**: $\lceil \log_2 B \rceil$ for the capacity $B$, the
length of the class's record point. It does not depend on the live count.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::log_class_records` -/
def logRecords : ℕ := Full.clog2 c.capacity

/-- **The RAM port family of the class.** Every placed class has port tiles.
`crates/binary-jolt-verifier/src/statement/bigint.rs::ClassShape::placed` -/
def port : Ports.PortId := Ports.PortId.ofBigint c.call

/-- **The live count of the class after rebinding**: the live count of its flavour.

Why separate from the capacity: the placement fixes the capacity first. The rebinding then
replaces the placed class's live count, which sets the prefix mass of its membership weights.
`crates/binary-jolt-verifier/src/statement/bigint.rs::bind_bigint_counts`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def live (lives : Fin 10 → ℕ) : ℕ := lives c.flavour

end RegisteredClass

/-- **The flavours that the statement registers**: those with a positive capacity, in flavour
order. A class with capacity but no live record is registered.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::present_classes` -/
def registeredFlavours (capacities : Fin 10 → ℕ) : List (Fin 10) :=
  (List.finRange 10).filter fun flavour => decide (capacities flavour ≠ 0)

/-- **The registered classes**, in flavour order, each with its declared capacity.
`crates/binary-jolt-verifier/src/statement/bigint.rs::place_classes` -/
def registration (capacities : Fin 10 → ℕ) : List RegisteredClass :=
  (registeredFlavours capacities).map fun flavour => ⟨flavour, capacities flavour⟩

/-- **Registration is skipped**: no Xbigint class has a capacity. Rust then places no call
pointer and no class.
`crates/binary-jolt-verifier/src/statement/bigint.rs::place_classes` -/
def Skipped (capacities : Fin 10 → ℕ) : Prop := ∑ flavour, capacities flavour = 0

/-- **The record point lengths that the `BigintRegistration` phase draws**: one point per
registered class, of the class's record exponent.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::registration_phase` -/
def registrationPointLengths (capacities : Fin 10 → ℕ) : List ℕ :=
  (registration capacities).map RegisteredClass.logRecords

/-- **The number of pushed weights of the record phase**: two per registered class, one for the
`Advice` source and one for the `Imm` source.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::pushed_count`,
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::MEMBERSHIP_SOURCES` -/
def pushedCount (capacities : Fin 10 → ℕ) : ℕ := 2 * (registration capacities).length

end BinaryJoltQed.Piop.Bigint
