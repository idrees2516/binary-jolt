import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.CornerTable
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.Flags
import BinaryJoltQed.Piop.Straddle.Proofs.ValueCheck.Zippel

/-!
# The Keccak link's group-flags check gives at most one flag per row

`KeccakFlagsExclusive` asks that no row of a Keccak table sets both flags. Rust checks this with
the `GroupFlags` member of the Keccak link. It is a zero-check over the record cube: the summand
is $\rho \cdot \mathrm{eq}(r, x) \cdot Fl_1(x) \cdot Fl_0(x)$ and the claimed sum is zero. Here
$r$ is the link's record point and $\rho$ its prefix coefficient. Both are drawn after the records
are committed. Each flag is a committed bit, so a flag column holds zero or one.

This file states the member's sum and derives `KeccakFlagsExclusive` from a zero sum. A row with
both flags passes only on a bad draw: $\rho = 0$, or a point $r$ where the extension of the flag
product vanishes. At most $|F|^m + |F| \cdot m |F|^{m-1}$ of the $|F|^{m+1}$ draws are bad, a
fraction of at most $(m + 1)/|F|$, where $m$ is the number of record bits.

The sumcheck that reduces the member's claim to its terminal has its own error, which the batch
of the Keccak link counts. This file covers the step from a true zero sum to the premise.

## Main definitions

* `keccakFlagBit`, `keccakFlagProduct`: a flag column, and the product of the two flag columns.
* `keccakGroupFlagsSum`: the sum of the `GroupFlags` member over the record cube.
* `KeccakGroupFlagsMiss`: the bad draw, on which a row with both flags gives a zero sum.

## Main statements

* `keccakFlagsExclusive_of_groupFlags`: a zero sum off the bad draw gives at most one flag per
  row.
* `card_keccakGroupFlagsMiss_le`: the number of bad draws.
* `keccakCorner_flagsExclusive_of_groupFlags`: the same for the committed table of a corner.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (KeccakPortRecord)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords cornerLog)
open BinaryJoltQed.Records.PublicTiles (prefixSum)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

/-- **The flag column $Fl_f$** on row `k` of a table: one when the row sets the flag of flavour
`f`, and zero otherwise. A row past the table holds the dead record, which sets no flag.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::FLAG_BITS` -/
def keccakFlagBit (records : List KeccakPortRecord) (f : Fin 2) (k : ℕ) : F128 :=
  if (keccakRow records k).flags[f] then 1 else 0

/-- **The flag product** $Fl_1 \cdot Fl_0$ on row `k`. It is nonzero exactly on a row that sets
both flags. -/
def keccakFlagProduct (records : List KeccakPortRecord) (k : ℕ) : F128 :=
  keccakFlagBit records 1 k * keccakFlagBit records 0 k

/-- **The sum of the `GroupFlags` member**: $\sum_{x \in \{0,1\}^m} \rho \cdot \mathrm{eq}(r, x)
\cdot Fl_1(x) \cdot Fl_0(x)$ over a record cube of `m` bits. Rust claims that it is zero.

How to read it. `prefixSum r w (2 ^ m)` is $\sum_x \mathrm{eq}(r, x) \, w(x)$, with the bits of
`x` least significant first. `rho` is the link's prefix coefficient and `r` the record point.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::input_terms` -/
def keccakGroupFlagsSum (records : List KeccakPortRecord) (m : ℕ) (rho : F128)
    (r : Fin m → F128) : F128 :=
  rho * prefixSum r (keccakFlagProduct records) (2 ^ m)

/-- **The bad draw of the `GroupFlags` check**: some row inside the cube sets both flags, and
the member's sum is still zero. -/
def KeccakGroupFlagsMiss (records : List KeccakPortRecord) (m : ℕ) (rho : F128)
    (r : Fin m → F128) : Prop :=
  (∃ k < 2 ^ m, keccakFlagProduct records k ≠ 0) ∧ keccakGroupFlagsSum records m rho r = 0

/-- A row that sets both flags has a nonzero flag product. -/
theorem keccakFlagProduct_ne_zero {records : List KeccakPortRecord} {k : ℕ}
    (h0 : (keccakRow records k).flags[(0 : Fin 2)] = true)
    (h1 : (keccakRow records k).flags[(1 : Fin 2)] = true) :
    keccakFlagProduct records k ≠ 0 := by
  simp [keccakFlagProduct, keccakFlagBit, h0, h1]

/-- **A zero `GroupFlags` sum gives at most one flag per row**, unless the draw is bad.

Why each premise is there:
* `fits`: every row of the table lies in the record cube of `m` bits.
* `accepts`: the member's sum is zero, as Rust claims.
* `hit`: the draw is not the bad draw `KeccakGroupFlagsMiss`. -/
theorem keccakFlagsExclusive_of_groupFlags {records : List KeccakPortRecord} {m : ℕ}
    (fits : records.length ≤ 2 ^ m) (rho : F128) (r : Fin m → F128)
    (accepts : keccakGroupFlagsSum records m rho r = 0)
    (hit : ¬KeccakGroupFlagsMiss records m rho r) :
    ∀ record ∈ records, KeccakFlagsExclusive record := by
  intro record hmem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  have hrow : keccakRow records k = records[k] := by
    simp [keccakRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rintro ⟨h0, h1⟩
  rw [← hrow] at h0 h1
  exact hit ⟨⟨k, by omega, keccakFlagProduct_ne_zero h0 h1⟩, accepts⟩

open Classical in
/-- **The bad draws of the `GroupFlags` check are few.** Of the $|F|^{m+1}$ pairs $(\rho, r)$, at
most $|F|^m + |F| \cdot m |F|^{m-1}$ are bad. The first count is $\rho = 0$. The second is a
point where the extension of a nonzero flag product vanishes (Schwartz–Zippel). The fraction is
at most $(m + 1)/|F|$. -/
theorem card_keccakGroupFlagsMiss_le (records : List KeccakPortRecord) (m : ℕ) :
    (Finset.univ.filter fun d : F128 × (Fin m → F128) =>
      KeccakGroupFlagsMiss records m d.1 d.2).card ≤
      Fintype.card F128 ^ m + Fintype.card F128 * (m * Fintype.card F128 ^ (m - 1)) := by
  by_cases hz : ∃ k < 2 ^ m, keccakFlagProduct records k ≠ 0
  · have sub : (Finset.univ.filter fun d : F128 × (Fin m → F128) =>
          KeccakGroupFlagsMiss records m d.1 d.2) ⊆
        ({0} : Finset F128) ×ˢ (Finset.univ : Finset (Fin m → F128)) ∪
          (Finset.univ : Finset F128) ×ˢ (Finset.univ.filter fun x : Fin m → F128 =>
            prefixSum x (keccakFlagProduct records) (2 ^ m) = 0) := by
      intro d hd
      have h0 : d.1 * prefixSum d.2 (keccakFlagProduct records) (2 ^ m) = 0 :=
        (Finset.mem_filter.mp hd).2.2
      rcases mul_eq_zero.mp h0 with h | h
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, Finset.mem_univ _⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_univ, Finset.card_univ]
    refine Nat.add_le_add (le_of_eq (by simp)) (Nat.mul_le_mul_left _ ?_)
    exact BinaryJoltQed.Piop.Straddle.card_prefixSum_zero_le _ hz
  · have empty : (Finset.univ.filter fun d : F128 × (Fin m → F128) =>
        KeccakGroupFlagsMiss records m d.1 d.2) = ∅ :=
      Finset.filter_false_of_mem fun d _ hd => hz hd.1
    rw [empty, Finset.card_empty]
    exact Nat.zero_le _

/-- **A zero `GroupFlags` sum gives at most one flag per row of a corner's table**, unless the
draw is bad. The record cube has `cornerLog keccak c` bits, Rust's record bits of the corner,
and the table fits it by its admitted capacity. -/
theorem keccakCorner_flagsExclusive_of_groupFlags {keccak : KeccakShape} {entries : RecordEntries}
    (g : CornerRecords keccak entries) (c : Fin keccak.partitions.length) (rho : F128)
    (r : Fin (cornerLog keccak c) → F128)
    (accepts : keccakGroupFlagsSum (cornerPortTable g c) (cornerLog keccak c) rho r = 0)
    (hit : ¬KeccakGroupFlagsMiss (cornerPortTable g c) (cornerLog keccak c) rho r) :
    ∀ record ∈ cornerPortTable g c, KeccakFlagsExclusive record :=
  keccakFlagsExclusive_of_groupFlags (cornerPortTable_length_le g c) rho r accepts hit

end BinaryJoltQed.Piop.Reduce.Ports.Ported
