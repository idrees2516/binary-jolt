import BinaryJoltQed.Piop.Keccak.Link.Proofs.CheckpointOpenings
import BinaryJoltQed.Piop.Binary.Proofs.SpanScales

/-!
# A corner's checkpoint claim in Rust's span form

Rust forms each corner's checkpoint claim from `RecordPieces`. The capacity $B$ splits into
spans, one per set bit, widest first. Rust reads the committed checkpoint columns span by span
and scales each span's read by its span scale. Its suffix mass is one plus the sum of the
scales. The Lean claim (`CheckpointClaimsHold`) uses the abstract read
$\sum_{j < B} \mathrm{eq}(\rho, j) \, C(j)$ and the mass past the capacity.

This module proves that the two suffix masses agree and that the two reads agree.

The read agreement rests on the factor law of each rank. Rank $j = o_k + t$ of span $k$, with
start $o_k$ and exponent $\ell_k$, has $\mathrm{eq}(\rho, o_k + t) = \sigma_k \cdot
\mathrm{eq}(\rho_{<\ell_k}, t)$, where $\sigma_k$ is the span scale
(`Binary.cubeWeight_spanRank`). Summed over the spans, it gives
`Binary.sum_cubeWeight_mul_eq_spanSum`.

## Main definitions

* `CornerRecords.spanPoint`: a corner's record point at the length that Rust requires.
* `CornerRecords.spanRead`: Rust's span-by-span read of a corner's checkpoint columns.
* `CheckpointSpanReadsAgree`: the span-by-span read is the abstract read.

## Main statements

* `CornerRecords.suffixMass_eq_verifierSuffixMass`: the suffix mass is Rust's.
* `CornerRecords.checkpointSpanReadsAgree`: the span-by-span read is the abstract read.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)
open Binary (spanScales verifierSuffixMass pointCoordinate)

variable {keccak : KeccakShape} {entries : RecordEntries}

/-- **A corner's record point at the length that Rust requires**: $\lceil \log_2 B \rceil$
coordinates for the admitted capacity $B$. It is `cornerRecordPoint`, whose length is the
corner's exponent; `cornerLog_eq` makes the two lengths equal.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:35`, `RecordPieces::new` -/
def CornerRecords.spanPoint (g : CornerRecords keccak entries) (o : OpeningPoint keccak)
    (c : Fin keccak.partitions.length) :
    Fin (BinaryJoltQed.Full.clog2 (cornerCapacity keccak entries c)) → F128 :=
  fun i => cornerRecordPoint o c (Fin.cast (g.cornerLog_eq c).symm i)

/-- In characteristic two the link's equality factor is the integer library's cube weight, on
a point read through an equality of lengths. -/
theorem eqIndex_eq_cubeWeight {n m : ℕ} (h : n = m) (r : Fin n → F128) (j : ℕ) :
    eqIndex r j = Integer.cubeWeight (fun i : Fin m => r (Fin.cast h.symm i)) j := by
  subst h
  unfold eqIndex Integer.cubeWeight
  simp only [CharTwo.sub_eq_add, Fin.cast_eq_self]

/-- The link's equality factor is the cube weight on the same point. -/
private theorem eqIndex_eq_cubeWeight_self {n : ℕ} (r : Fin n → F128) (j : ℕ) :
    eqIndex r j = Integer.cubeWeight r j :=
  eqIndex_eq_cubeWeight rfl r j

/-- **The suffix mass of a corner is Rust's**: the mass past the admitted capacity equals one
plus the sum of the span scales at the corner's record point.

Read `verifierSuffixMass B ρ` as Rust's `RecordPieces::suffix_mass` for capacity `B` at point
`ρ`. The proof joins `CornerRecords.suffixMass_eq_one_add` with `Binary.sum_spanScales`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:119`,
`RecordPieces::suffix_mass`;
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:362-365`, `Routing::checkpoint_claim` -/
theorem CornerRecords.suffixMass_eq_verifierSuffixMass (g : CornerRecords keccak entries)
    (o : OpeningPoint keccak) (c : Fin keccak.partitions.length) :
    g.suffixMass o c = verifierSuffixMass (cornerCapacity keccak entries c) (g.spanPoint o c) := by
  rw [g.suffixMass_eq_one_add o c, verifierSuffixMass, Binary.sum_spanScales]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ =>
    eqIndex_eq_cubeWeight (g.cornerLog_eq c) _ j)

/-- **Rust's span-by-span read of corner `c`'s checkpoint columns.** For each span `k` of the
admitted capacity, with start $o_k$ and exponent $\ell_k$, it reads the span's records. Each
record $o_k + t$ has weight $\mathrm{eq}(\rho_{<\ell_k}, t)$ on the first $\ell_k$ record
coordinates. The span's read is scaled by its span scale $\sigma_k$.

Read `BinaryJoltQed.Full.capacityRanges B` as the list of span starts and exponents, widest
first. The lane and bit weights are the same as in `CornerRecords.checkpointRead`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim`;
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:125`,
`RecordPieces::append` -/
def CornerRecords.spanRead (g : CornerRecords keccak entries) (o : OpeningPoint keccak)
    (c : Fin keccak.partitions.length) : F128 :=
  let ranges := BinaryJoltQed.Full.capacityRanges (cornerCapacity keccak entries c)
  let scales := spanScales (cornerCapacity keccak entries c) (g.spanPoint o c)
  ∑ k : Fin ranges.length, scales.getD k.val 0 *
    ∑ t ∈ Finset.range (2 ^ ranges[k].2),
      eqIndex (fun i : Fin ranges[k].2 => pointCoordinate (g.spanPoint o c) i.val) t *
        checkpointRowValue o.lane o.bit fun l => (g.records c (ranges[k].1 + t)).s12[l.val]'(by
          omega)

/-- **The span-by-span read is the abstract read**, for every corner and opening point.

Both reads are of the same supplied records `g.records`. With it, `CheckpointClaimsHold` is
Rust's checkpoint claim on those records. The opening stage certifies that claim on the committed
checkpoint columns. That the records are those columns is a separate premise, not proved here.
`CornerRecords.checkpointSpanReadsAgree` proves it.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim` -/
def CheckpointSpanReadsAgree (g : CornerRecords keccak entries) : Prop :=
  ∀ (o : OpeningPoint keccak) (c : Fin keccak.partitions.length),
    g.spanRead o c = g.checkpointRead o c

/-- **Rust's span-by-span read of a corner is the abstract read**, for every corner and opening
point.

How to read it: the proof turns the link's equality factors into cube weights. Then it applies
`Binary.sum_cubeWeight_mul_eq_spanSum` to the corner's record point and the committed rows.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim`;
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:125`,
`RecordPieces::append` -/
theorem CornerRecords.checkpointSpanReadsAgree (g : CornerRecords keccak entries) :
    CheckpointSpanReadsAgree g := by
  intro o c
  unfold CornerRecords.spanRead CornerRecords.checkpointRead
  refine Eq.trans ?_ ((Binary.sum_cubeWeight_mul_eq_spanSum _ (g.spanPoint o c) fun j =>
    checkpointRowValue o.lane o.bit fun l => (g.records c j).s12[l.val]'(by omega)).symm.trans ?_)
  · refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun t _ => ?_)
    exact congrArg (· * _) (eqIndex_eq_cubeWeight_self _ t)
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (· * _) (eqIndex_eq_cubeWeight (g.cornerLog_eq c) (cornerRecordPoint o c) j).symm

end BinaryJoltQed.Piop.Keccak.Link
