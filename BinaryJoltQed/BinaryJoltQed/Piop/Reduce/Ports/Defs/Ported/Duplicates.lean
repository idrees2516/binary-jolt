import BinaryJoltQed.Piop.PortRam.Write
import Mathlib.Algebra.CharP.Two

/-!
# Same-flag duplicate records of a ported family

A Keccak partition or an Xbigint class commits a table of records, one per call. This file asks
whether the record checks rule out two records with the same flag at the same cycle. The checks
listed below do not. Each of them either holds record by record or sums over records in
characteristic two, so two equal records cancel and change nothing that the checks bind. The
Lean model of the RAM history sums the same way, so it cannot see them either.

## The property

`NoDuplicateCalls flag cycle records` says that no two records share a flag and a cycle. For a
Keccak partition the flag is the flavour that the record's flag pair selects. An Xbigint class has
one flavour, so there the property says at most one record per cycle.

## The Rust checks that bear on it

All paths are under `crates/binary-jolt-verifier/src/`. A check is *weighted* when it multiplies
each record's term by `eq(r, g)` at a drawn point `r` over the record index `g`. A weighted check
holds record by record, so it says nothing about how many records share a cycle. An *unweighted*
check sums each record's term with weight one, so two equal records add zero.

* Keccak `LinkWeights`, `stages/link/keccak_port/link/members.rs::KeccakPortShape::members`,
  `:153-162`. Weighted at `r_link`. With the router's `z_link`
  (`claims/router_cycle/ports.rs::FlagLinkClaims::final_claim`) and `LinkTable`
  (`members.rs::KeccakPortShape::members`, `:172-176`), each record's linked fields equal the
  trace's fields at the record's cycle.
* Keccak `LinkCount`, `members.rs::KeccakPortShape::members`, `:164-170`. Unweighted. Its target
  is `count_P(r_3)` (`stages/link/keccak_port/link.rs::KeccakPortLinkDraw::input_terms`, `:64`).
  So it fixes, at each cycle, the number of records only modulo two.
* Keccak `OneHot` and `GroupFlags`, `members.rs::KeccakPortShape::members`, `:178-207`.
  Weighted, with target zero (`input_terms`). They make each record's cycle pointer and flags
  well formed, and they forbid both flags on one record. They compare no two records.
* The advice coverage equation,
  `stages/router/cycles/ports/coverage.rs::check_port_advice_coverage`, `:15-34`. It adds
  every family's count, `count_P` for Keccak and `count_c` for each Xbigint class, and equates
  the sum with `Advice(r_3)`. A sum is again a count modulo two.
* The Xbigint class count, `bitz/bridge/bigint/link.rs::BigintCycleValues::class_counts`. It is
  `count_c = Σ_g live(g) Φ_{r_3}(g)`, unweighted.
* The Xbigint `LinkWeights`, `stages/reduce/ports/batch/links.rs::PortFamily::link_weights` and
  `stages/reduce/ports/batch/links.rs::PortFamily::plan_link_weights`. Weighted, like Keccak's.
* The port batch, `stages/reduce/ports/batch/members.rs::member_point` and
  `stages/reduce/ports/batch/members.rs::member_target`. `PortBounds` and `PortOneHot` are weighted
  at `τ` with target zero, so they hold record by record. `PortAccess` and `PortWrite` take no
  point: they are unweighted sums whose targets are the RAM read and write shares `RA_P` and `WA_P`.
* The Xbigint registration, `statement/bigint/ports.rs::port_family`. It fixes the class's
  geometry, live count and capacity. It reads no record.

No verifier check under `stages/link/`, `stages/reduce/ports/`, `stages/memory/read/`,
`bitz/bridge/` and `statement/bigint/` compares two committed records. One function there does
reject unordered calls: `KeccakPortShape::records`
(`stages/link/keccak_port/record.rs::KeccakPortShape::records`, `:134-138`). It builds the
records from the calls, and only the prover and tests call it. The verifier never runs it on
committed records.

## The table that passes

Take an honest table and add two copies of one of its records, in two unused live slots. The
copies equal the original in every column: flags, cycle pointer, ports, base words and
increments. Each weighted check holds for each copy, because it holds for the original. Each
unweighted check gains the copy's term twice, which is zero. So every check listed above should
accept. At that cycle the table now holds three records with the same flag, and
`NoDuplicateCalls` fails. This file does not cover the Keccak permutation proof or the Xbigint
arithmetic proof. A copy meets any relation that its original meets record by record.

This paragraph is an argument, not a theorem. The two lemmas below prove only that two equal
records cancel in a fixed sum. Two claims stay open. First, each listed check accepts the table
with the copies whenever it accepts the honest table. Second, the honest table has two unused
live slots; this needs the admitted capacity to exceed the number of calls.

## What the Lean models allow

The Lean RAM history adds port increments by XOR (`Epoch1.portWrite`). Two equal records cancel
there too (`portWrite_append_pair`), as they do in any sum in characteristic two
(`sum_map_append_pair`). So the extra copies change no port write, and the history is that of
the honest table. The straddle protection theorem already works modulo two: it assumes an odd
record count per cycle and equal increments at one cycle, not distinct cycles
(`PortRecord.keepsProtected_of_portsKeepProtected`).

No theorem in `Piop/Ports`, `Piop/Binary`, `Piop/Reduce/Ports` or `Piop/Keccak/Link` assumes
`NoDuplicateCalls` or any other distinctness of the Keccak or Xbigint records. A later theorem
that maps the table one to one onto the trace's calls would need it, and the checks listed here
do not give it.

## Main definitions and results

* `NoDuplicateCalls`: at most one record per flag and cycle.
* `portWrite_append_pair`: two equal records leave every port write unchanged.
* `sum_map_append_pair`: two equal records leave a sum in characteristic two unchanged.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord portWrite)

/-- **No two records share a flag and a cycle.**

How to read it: the list of (flag, cycle) pairs of the records has no repeated entry. `flag` is
the record's flavour within its family, and `cycle` is the cycle its pointer names.

Rust does not enforce this property. The module docstring lists the checks and argues that a
table with duplicates passes them.

Apply it to the active records only. Every padding record is the dead record, so a padded table
repeats one entry by design. -/
def NoDuplicateCalls {R ι : Type} (flag : R → ι) (cycle : R → ℕ) (records : List R) :
    Prop :=
  (records.map fun record => (flag record, cycle record)).Nodup

/-- **Two equal records leave every port write unchanged.** Append two copies of `extra` to a
table. At every cycle and RAM word, the XOR of the records' increments is what it was. So the
RAM history of the Lean model does not see the copies.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_point`
(`member_point`: `PortWrite` takes no point) -/
theorem portWrite_append_pair (records : List CommittedRecord) (extra : CommittedRecord)
    (cycle k : ℕ) :
    portWrite (records ++ [extra, extra]) cycle k = portWrite records cycle k := by
  unfold portWrite
  rw [List.filter_append, List.foldl_append]
  by_cases h : extra.cycle = cycle
  · simp [h, BitVec.xor_assoc]
  · simp [h]

/-- **Two equal records leave a sum in characteristic two unchanged.** This is how an unweighted
Rust check, such as `LinkCount`, `PortAccess` or `PortWrite`, treats two copies of one record.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::KeccakPortShape::members`,
`:164-170` (`LinkCount`) -/
theorem sum_map_append_pair {α M : Type} [Ring M] [CharP M 2] (f : α → M) (records : List α)
    (extra : α) :
    ((records ++ [extra, extra]).map f).sum = (records.map f).sum := by
  simp [CharTwo.add_self_eq_zero]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
