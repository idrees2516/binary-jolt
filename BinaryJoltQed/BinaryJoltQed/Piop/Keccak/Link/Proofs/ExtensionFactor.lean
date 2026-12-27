import BinaryJoltQed.Piop.Keccak.Link.Proofs.OutputPoints
import BinaryJoltQed.Spec.Full.Epoch1.Admission

/-!
# Rust's zero-extension factor never fails on a Keccak shape

Rust computes a partition's zero-extension factor as `eq_index(low[records..], 0)`. The slice
fails when `records` exceeds the number of low coordinates. `eq_index` fails when the slice has
more than 64 coordinates. `extensionFactor` has no failure case.

The first failure cannot happen: the joint exponent is at least the partition coordinate plus
the largest local exponent, so `cornerLog_le_low` bounds `records`. The second needs a bound on
the low coordinates. Rust's `KeccakNative::from_local_logs` rejects a local exponent above 32,
and then there are at most 32 low coordinates. `KeccakShape` does not record that bound, so
`rustExtensionFactor_eq` takes it as a premise. A Keccak shape whose local exponents come from
the records of an admitted full shape meets the bound, so `rustExtensionFactor_eq_of_admitted`
needs no bound as a premise.

## Main definitions

* `rustEqIndex`, `rustExtensionFactor`: Rust's computation, with its failures.
* `LocalLogsFit`: Rust's bound on the local exponents.
* `LocalLogsOf`: the local exponents are those of the record capacities.

## Main statements

* `low_le_of_localLogsFit`: under that bound there are at most 32 low coordinates.
* `rustExtensionFactor_eq`: Rust's computation succeeds and equals `extensionFactor`.
* `localLogsFit_of_admitted`, `rustExtensionFactor_eq_of_admitted`: the same on the records of
  an admitted full shape, with no bound as a premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)

/-- **Rust's equality polynomial at a Boolean index.** It fails when the point has more than 64
coordinates, or fewer than 64 and the index does not fit them. Otherwise it is the product, over
coordinates `x` with position `bit`, of `x` when bit `bit` of the index is set and `1 - x`
elsewhere. Rust's machine word has 64 bits.
`crates/binary-jolt-verifier/src/points.rs:97`, `eq_index` -/
def rustEqIndex (point : List F128) (index : ℕ) : Option F128 :=
  if 64 < point.length ∨ (point.length < 64 ∧ 2 ^ point.length ≤ index) then none
  else some (List.ofFn fun bit : Fin point.length =>
    if index.testBit bit then point[bit] else 1 - point[bit]).prod

/-- **Rust's zero-extension factor** of a partition with `records` local coordinates: the
equality polynomial at index zero of the low coordinates from position `records` on. It fails
when `records` exceeds the low coordinates.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:283`, `Routing::factors` -/
def rustExtensionFactor (low : List F128) (records : ℕ) : Option F128 :=
  if records ≤ low.length then rustEqIndex (low.drop records) 0 else none

/-- **Rust's bound on the local record exponents**: each is at most 32. Rust rejects a larger
one when it builds the joint shape.
`crates/binary-jolt-arith/src/keccak.rs:84`, `KeccakNative::from_local_logs` -/
def LocalLogsFit (keccak : KeccakShape) : Prop :=
  ∀ c : Fin keccak.partitions.length, cornerLog keccak c ≤ 32

/-- A list's maximum is at most a common bound of its elements. -/
theorem foldr_max_le {l : List ℕ} {k : ℕ} (h : ∀ x ∈ l, x ≤ k) : l.foldr max 0 ≤ k := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- **Under Rust's bound there are at most 32 low coordinates.** The joint exponent is nine, or
the partition coordinate plus the largest local exponent. -/
theorem low_le_of_localLogsFit (keccak : KeccakShape) (fit : LocalLogsFit keccak) :
    keccak.low ≤ 32 := by
  have h : (keccak.partitions.map (·.2.localLog)).foldr max 0 ≤ 32 := by
    refine foldr_max_le fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, rfl⟩ := List.get_of_mem hp
    exact fit c
  have top : keccak.top.toNat ≤ 1 := by cases keccak.top <;> decide
  unfold KeccakShape.low KeccakShape.instanceLog
  omega

/-- The zero-extension factor as a product over the coordinates from `records` on. -/
theorem extensionFactor_eq_prod {n : ℕ} (low : Fin n → F128) (records : ℕ) (h : records ≤ n) :
    extensionFactor low records =
      ∏ k ∈ Finset.range (n - records),
        (1 + (List.ofFn low).getD (records + k) 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, extensionFactor, Fin.prod_univ_add, ← Fin.prod_univ_eq_prod_range]
  have left : ∀ i : Fin records,
      (if records ≤ (Fin.castAdd m i : ℕ) then 1 + low (Fin.castAdd m i) else 1) = 1 :=
    fun i => by simp [not_le.2 i.isLt]
  simp only [left, Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Fin.natAdd, List.getD_eq_getElem?_getD]

/-- **Rust's zero-extension factor succeeds and equals `extensionFactor`**, under Rust's bound on
the local exponents. `cornerLog_le_low` rules out the failing slice. The bound keeps the slice
within 64 coordinates, and index zero fits any number of them.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:283`, `Routing::factors` -/
theorem rustExtensionFactor_eq (keccak : KeccakShape) (fit : LocalLogsFit keccak)
    (low : Fin keccak.low → F128) (c : Fin keccak.partitions.length) :
    rustExtensionFactor (List.ofFn low) (cornerLog keccak c) =
      some (extensionFactor low (cornerLog keccak c)) := by
  have hr := cornerLog_le_low keccak c
  have hlow := low_le_of_localLogsFit keccak fit
  have fits : cornerLog keccak c ≤ (List.ofFn low).length := by
    rw [List.length_ofFn]
    exact hr
  have short : ¬(64 < ((List.ofFn low).drop (cornerLog keccak c)).length ∨
      (((List.ofFn low).drop (cornerLog keccak c)).length < 64 ∧
        2 ^ ((List.ofFn low).drop (cornerLog keccak c)).length ≤ 0)) := by
    rw [List.length_drop, List.length_ofFn]
    have := Nat.two_pow_pos (keccak.low - cornerLog keccak c)
    omega
  rw [rustExtensionFactor, ite_eq_left_of_eq_true _ _ (eq_true fits), rustEqIndex,
    ite_eq_right_of_eq_false _ _ (eq_false short),
    extensionFactor_eq_prod low _ hr, List.prod_ofFn,
    ← Fin.prod_univ_eq_prod_range (fun k => 1 + (List.ofFn low).getD (cornerLog keccak c + k) 0)]
  congr 1
  refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun k => ?_
  have hk : cornerLog keccak c + k.val < keccak.low := by
    have : k.val < keccak.low - cornerLog keccak c := by simpa using k.isLt
    omega
  simp [CharTwo.sub_eq_add, List.getD_eq_getElem?_getD, hk]

/-! ### On the records of an admitted full shape -/

/-- **The Keccak shape reads its local exponents from the record entries `entries`.** Each
occupied partition has a record entry. Its local exponent is the exponent of that entry's
capacity, the least `k` with capacity at most `2^k`.
`crates/binary-jolt-arith/src/keccak.rs:71`, `KeccakNative::new` -/
def LocalLogsOf (keccak : KeccakShape) (entries : BinaryJoltQed.Full.Epoch1.RecordEntries) :
    Prop :=
  ∀ p ∈ keccak.partitions, ∃ entry, entries.get (.keccak (p.1 == .sponge)) = some entry ∧
    p.2.localLog = BinaryJoltQed.Full.clog2 entry.capacity

/-- **The records of an admitted full shape meet Rust's bound on the local exponents.** Header
admission bounds each capacity below `2^32`, so each local exponent is at most 32.
`crates/binary-jolt-arith/src/keccak.rs:84`, `KeccakNative::from_local_logs` -/
theorem localLogsFit_of_admitted {s : Spec.Full.Epoch1.Shape} (admitted : s.IndexCompatible)
    {keccak : KeccakShape} (hlogs : LocalLogsOf keccak s.records) : LocalLogsFit keccak := by
  intro c
  obtain ⟨entry, hentry, hlog⟩ := hlogs _ (List.get_mem _ _)
  unfold cornerLog
  rw [hlog]
  exact admitted.keccakLocal_le hentry

/-- **Rust's zero-extension factor succeeds and equals `extensionFactor`** on a Keccak shape
built from the records of an admitted full shape. It is `rustExtensionFactor_eq` with the bound
supplied by admission.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:283`, `Routing::factors` -/
theorem rustExtensionFactor_eq_of_admitted {s : Spec.Full.Epoch1.Shape}
    (admitted : s.IndexCompatible) (keccak : KeccakShape) (hlogs : LocalLogsOf keccak s.records)
    (low : Fin keccak.low → F128) (c : Fin keccak.partitions.length) :
    rustExtensionFactor (List.ofFn low) (cornerLog keccak c) =
      some (extensionFactor low (cornerLog keccak c)) :=
  rustExtensionFactor_eq keccak (localLogsFit_of_admitted admitted hlogs) low c

end BinaryJoltQed.Piop.Keccak.Link
