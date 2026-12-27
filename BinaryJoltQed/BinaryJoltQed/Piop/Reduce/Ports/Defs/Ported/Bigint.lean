import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Keccak

/-!
# The descriptor of an Xbigint class

An Xbigint class is a ported family with one flavour, one of the ten calls `MULMOD` and `INVMOD`
over five moduli. Every port holds one 256-bit integer of four words. `MULMOD` has three ports:
the operands $A$ and $B$, read, and the result $C$, written. `INVMOD` has two ports: the operand
$B$, read, and the result $C$, written. Only the result port has an increment $\Delta_C$.

This file fills the lowering fields of the class's `PortedDescriptor` from the Lean model of the
committed Xbigint records. It differs from a Keccak partition in three ways. The class has one
flavour, which the port plan always activates. Its records commit no flags: the selector is the
public live prefix $[g < \mathrm{live}]$. And every port has four words, so the lane cube has two
bits.

When a class exists. A class exists exactly when the statement's Xbigint header gives it a
positive record count; that count fixes its exponent $e_P = m_c + 1$. Whether the program calls
the flavour does not matter. A key's port plan comes from its configuration, and a configuration
with Xbigint activates all ten flavours. Only the port fixture's plan comes from bytecode.

## Main definitions

* `bigintPortCount`, `bigintWords`, `bigintRoutes`: the ports of a class, their word counts
  $n_\pi$ and their output views.
* `bigintLaneBits`, `bigintRecordBits`: the lane cube and the record cube.
* `bigintSelector`, `bigintRawWord`, `bigintIncrement`: the selector and the committed
  increment columns.
* `bigintReads`: the class's reads.
* `bigintDescriptor`: the descriptor of an Xbigint class.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (BigintPortRecord PortRecord bigintCall laneIncrement)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open Memory.Read.Epoch1 (Endpoint FamilyReads)

variable {O : OracleBundle} {S : Type}

/-- **The number of ports of an Xbigint class**: three for `MULMOD` and two for `INVMOD`.

`crates/binary-jolt-isa/src/ports.rs::PortCall::ports` -/
def bigintPortCount (flavour : Fin 10) : ℕ :=
  (bigintCall flavour).ports.length

/-- **The word count $n_\pi$** of port `π`: four, since every port holds one 256-bit integer.

How to read it. The class has one flavour, so the flavour index `f` ranges over `Fin 1`. The
port plan always activates that flavour.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::new`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::of_configuration`,
`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::class_exponents` -/
def bigintWords (flavour : Fin 10) (_f : Fin 1) (π : Fin (bigintPortCount flavour)) : ℕ :=
  ((bigintCall flavour).ports[(π : ℕ)]'π.isLt).words

/-- **Whether port `π` has an output view**: the port is written. Only the result port $C$ is.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
def bigintRoutes (flavour : Fin 10) (_f : Fin 1) (π : Fin (bigintPortCount flavour)) : Bool :=
  ((bigintCall flavour).ports[(π : ℕ)]'π.isLt).direction.writes

/-- **The number $\nu$ of lane bits**: the largest $\lceil \log_2 n_\pi \rceil$ over the ports.
Every port has four words, so it is two.

`direction.rs::FamilyLowering::lane_bits` -/
def bigintLaneBits (flavour : Fin 10) : ℕ :=
  Finset.univ.sup fun π : Fin (bigintPortCount flavour) => Nat.clog 2 (bigintWords flavour 0 π)

/-- **The number $m_c$ of record bits** of a class with `capacity` records: the bit width of
`capacity - 1`.

`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::capacity_log` -/
def bigintRecordBits (capacity : ℕ) : ℕ :=
  Nat.size (capacity - 1)

/-- **The selector $s$ of the class** on a record row: one on the first `live` rows, and zero on
the rest. It is public. Xbigint records commit no flags.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::TileTable::with_capacity` -/
def bigintSelector {recordBits : ℕ} (live : ℕ) (_f : Fin 1) (record : Vertex recordBits) :
    F128 :=
  if vertexIndex record < live then 1 else 0

/-- **The raw increment word** of port `π` on lane `lane` of a record. It is the record's
increment word on that lane when the port is written and the lane is one of the port's words.
Otherwise it is zero. It does not ask whether the record is live.

`direction.rs::PortLowering::increment_forms` -/
def bigintRawWord (flavour : Fin 10) (record : BigintPortRecord flavour) (π lane : ℕ) :
    Rv64i.Word :=
  match (bigintCall flavour).ports[π]? with
  | some port => laneIncrement port.direction port.words record.increment lane
  | none => 0

/-- **The increment column $\Delta_\pi$** of port `π` on a lane and a record row, at the bit
point. It is the raw increment word of the row, on every row of the committed table.

How to read it. `table` lists the rows that the class commits, from row zero. The first `live`
rows are the live records. The rest are padding rows, and this column keeps their words. Rust
opens the lane-masked word over the whole record cube. The public selector multiplies it as a
separate column, so a padding row adds zero to the cube sum. A row past `table` reads zero.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_reads`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def bigintIncrement {laneBits recordBits : ℕ} (flavour : Fin 10) (p : Fin 6 → F128)
    (table : List (BigintPortRecord flavour)) (π : Fin (bigintPortCount flavour))
    (lane : Vertex laneBits) (record : Vertex recordBits) : F128 :=
  match table[vertexIndex record]? with
  | some row => bitPointValue p (bigintRawWord flavour row π (vertexIndex lane))
  | none => 0

/-- **The reads of an Xbigint class**: its committed records and the RAM endpoints that the
bridge registers for it. -/
def bigintReads (flavour : Fin 10) (records : List (BigintPortRecord flavour))
    (endpoints : List Endpoint) : FamilyReads :=
  ⟨records.map fun record => CommittedRecord.ofPort (.bigint flavour record), endpoints⟩

/-- **The descriptor of an Xbigint class.**

How to read it. `flavour` names the class. `capacity` is the class's admitted record count and
`live` its public count of live records. `records data` are the rows of the class's table that
`data` commits, from row zero: the first `live` are the live records, and the rest pad. `p` is
the bridge's word-bit point and `endpoints statement` the endpoints that the bridge registers,
each with its coefficient. Both are drawn before the port reduction, so they are parameters.
The pushed input weight $\omega_{\rm In}$ sums every endpoint, and the output weight
$\omega_{\rm Out}$ only the `RamPost` endpoints. The geometry gives the remaining fields.

`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::port_family`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortView::includes` -/
def bigintDescriptor (flavour : Fin 10) (capacity live : ℕ)
    (records : O.Data → List (BigintPortRecord flavour)) (p : Fin 6 → F128)
    (endpoints : S → List Endpoint)
    (geometry : PortedGeometry O S (bigintLaneBits flavour) (bigintRecordBits capacity) 1
      (bigintPortCount flavour)) : PortedDescriptor O S :=
  PortedDescriptor.ofGeometry _ _ 1 _ (bigintWords flavour) (bigintRoutes flavour)
    (fun _ => bigintSelector live)
    (fun data => bigintIncrement flavour p (records data))
    (fun statement => pushedWeight (FamilyReads.memoryWeight ⟨[], endpoints statement⟩))
    (fun statement => pushedWeight (FamilyReads.incrementWeight ⟨[], endpoints statement⟩))
    geometry

end BinaryJoltQed.Piop.Reduce.Ports.Ported
