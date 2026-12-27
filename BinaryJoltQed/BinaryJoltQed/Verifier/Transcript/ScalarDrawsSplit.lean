import BinaryJoltQed.Verifier.Transcript.ScalarDraws

/-!
# Scalar draws split one vector draw

Rust draws some challenge groups with one scalar call per coordinate
(`PhaseDraws::point_scalars`, `PhaseDraws::gather_lambdas`), while the Lean exchanges draw each
group as one vector. This file proves that on the Keccak duplex the two readings agree
(`scalarDrawsMatchVector`): `n` scalar calls, each a squeeze of 16 bytes, return the elements,
leave the state and record the draws of one squeeze of `16 n` bytes. The reason is that a
squeeze of `a + b` bytes is a squeeze of `a` bytes, then one of `b` bytes (`Duplex.squeeze_add`):
the squeeze cursor carries over, and the absorb cursor is reset either way.

## Main results

* `Duplex.squeeze_add`: two squeezes in a row are one squeeze of both lengths.
* `decodeFields_append_toArray`: the elements decoded from two squeezes are those of each, in order.
* `scalarDrawsMatchVector`: on the duplex, `n` scalar draws equal one draw of `n` elements.
-/

namespace BinaryJoltQed.Verifier.Transcript
namespace Duplex

/-- **The squeeze loop over `a + b` bytes** is the loop over `a` bytes, then over `b`. -/
theorem squeezeLoop_add (a b : Nat) (lanes : Array UInt64) (pos : Nat) (out : ByteArray) :
    squeezeLoop (a + b) lanes pos out =
      squeezeLoop b (squeezeLoop a lanes pos out).1 (squeezeLoop a lanes pos out).2.1
        (squeezeLoop a lanes pos out).2.2 := by
  induction a generalizing lanes pos out with
  | zero => simp [squeezeLoop]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [squeezeLoop]
    split <;> exact ih _ _ _

/-- **The squeeze loop appends its bytes to the output it starts from.** -/
theorem squeezeLoop_out (n : Nat) (lanes : Array UInt64) (pos : Nat) (out : ByteArray) :
    squeezeLoop n lanes pos out =
      ((squeezeLoop n lanes pos .empty).1, (squeezeLoop n lanes pos .empty).2.1,
        out ++ (squeezeLoop n lanes pos .empty).2.2) := by
  induction n generalizing lanes pos out with
  | zero => simp [squeezeLoop, ByteArray.append_empty]
  | succ n ih =>
    simp only [squeezeLoop]
    split
    · rw [ih _ _ (out.push _), ih _ _ (ByteArray.empty.push _)]
      refine Prod.ext rfl (Prod.ext rfl (ByteArray.ext ?_))
      simp [ByteArray.data_append, ByteArray.data_push]
    · rw [ih _ _ (out.push _), ih _ _ (ByteArray.empty.push _)]
      refine Prod.ext rfl (Prod.ext rfl (ByteArray.ext ?_))
      simp [ByteArray.data_append, ByteArray.data_push]

/-- An empty buffer with a capacity hint is the empty buffer. -/
theorem emptyWithCapacity_eq (n : Nat) : ByteArray.emptyWithCapacity n = .empty :=
  rfl

/-- Two states with the same lanes and cursors are equal. -/
theorem ext_fields {d e : Duplex} (lanes : d.lanes = e.lanes) (absorbed : d.absorbed = e.absorbed)
    (squeezed : d.squeezed = e.squeezed) : d = e := by
  cases d
  cases e
  simp only at lanes absorbed squeezed
  subst lanes absorbed squeezed
  rfl

/-- **Two squeezes in a row are one squeeze of both lengths.** The bytes are those of the first
squeeze, then those of the second, and the final states agree. Both lengths are positive: a
squeeze of no bytes leaves the state as it is.
`crates/binary-jolt-transcript/src/lane.rs::LaneKeccak::squeeze` -/
theorem squeeze_add (d : Duplex) {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    d.squeeze (a + b) =
      ((d.squeeze a).1 ++ ((d.squeeze a).2.squeeze b).1, ((d.squeeze a).2.squeeze b).2) := by
  have hab : a + b ≠ 0 := by omega
  have whole := squeezeLoop_add a b d.lanes d.squeezed ByteArray.empty
  rw [squeezeLoop_out b] at whole
  refine Prod.ext ?_ (ext_fields ?_ ?_ ?_) <;>
    simp only [squeeze, hab, ha, hb, ite_false, emptyWithCapacity_eq, whole]

end Duplex

/-! ### Decoding the bytes of two squeezes -/

/-- A left fold depends only on its step at the list's elements. -/
theorem foldl_congr_mem {α β : Type} {f g : β → α → β} :
    ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h a List.mem_cons_self]
    exact foldl_congr_mem l _ fun x mem => h x (List.mem_cons_of_mem a mem)

/-- A little-endian read depends only on the bytes it reads. -/
theorem readLE_congr {b b' : ByteArray} {off off' len : Nat}
    (h : ∀ i < len, b[off + i]! = b'[off' + i]!) : readLE b off len = readLE b' off' len := by
  unfold readLE
  exact foldl_congr_mem _ _ fun i mem acc => by rw [h i (List.mem_range.1 mem)]

/-- An element decoded from bytes depends only on the bytes it reads. -/
theorem ofLE128_congr {b b' : ByteArray} {off off' : Nat}
    (h : readLE b off 16 = readLE b' off' 16) : ofLE128 b off = ofLE128 b' off' := by
  unfold ofLE128
  rw [h]

/-- A byte of the first part of a concatenation. -/
theorem getElem!_append_left {x y : ByteArray} {k : Nat} (h : k < x.size) :
    (x ++ y)[k]! = x[k]! := by
  have h' : k < (x ++ y).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (x ++ y) k h', getElem!_pos x k h, ByteArray.getElem_append_left h]

/-- A byte of the second part of a concatenation. -/
theorem getElem!_append_right (x y : ByteArray) (k : Nat) : (x ++ y)[x.size + k]! = y[k]! := by
  by_cases h : k < y.size
  · have h' : x.size + k < (x ++ y).size := by rw [ByteArray.size_append]; omega
    rw [getElem!_pos (x ++ y) _ h', getElem!_pos y k h,
      ByteArray.getElem_append_right (Nat.le_add_right _ _)]
    simp
  · have h' : ¬ x.size + k < (x ++ y).size := by rw [ByteArray.size_append]; omega
    rw [getElem!_neg (x ++ y) _ h', getElem!_neg y k h]

/-- **The first element decoded from two parts** is the one decoded from the first part, when the
first part holds one element. -/
theorem decodeFields_append_zero {x y : ByteArray} (hx : x.size = 16) (n : Nat) :
    (decodeFields (x ++ y) (n + 1))[0] = (decodeFields x 1)[0] := by
  simp only [decodeFields, Vector.getElem_ofFn]
  exact ofLE128_congr (readLE_congr fun i lt => getElem!_append_left (by omega))

/-- **A later element decoded from two parts** is the one decoded from the second part. -/
theorem decodeFields_append_succ {x y : ByteArray} (hx : x.size = 16) (n i : Nat) (lt : i < n) :
    (decodeFields (x ++ y) (n + 1))[i + 1] = (decodeFields y n)[i] := by
  simp only [decodeFields, Vector.getElem_ofFn]
  refine ofLE128_congr (readLE_congr fun t _ => ?_)
  rw [show 16 * (i + 1) + t = x.size + (16 * i + t) by omega, getElem!_append_right]


namespace FS

/-- Binding is associative on transcript programs. -/
theorem bind_assoc {ε α β γ : Type} (p : FS ε α) (f : α → FS ε β) (g : β → FS ε γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | pure a => rfl
  | fail e => rfl
  | absorb m k ih => simp only [bind, ih]
  | draw n k ih => simp only [bind, ih]
  | grind bits nonce k ih => simp only [bind, ih]

/-- Binding a returned value runs the continuation on it. -/
@[simp] theorem pure_bind {ε α β : Type} (a : α) (f : α → FS ε β) : (FS.pure a).bind f = f a :=
  rfl

end FS

/-- The elements decoded from two parts are those of the first part, then of the second. -/
theorem decodeFields_append_toArray {x y : ByteArray} (hx : x.size = 16) (n : Nat) :
    (decodeFields (x ++ y) (n + 1)).toArray =
      (decodeFields x 1).toArray ++ (decodeFields y n).toArray := by
  apply Array.ext
  · simp [Nat.add_comm]
  · intro i h₁ h₂
    rw [Array.getElem_append]
    split
    · obtain rfl : i = 0 := by simp at *; omega
      simpa using decodeFields_append_zero hx n
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp at *; omega⟩
      simpa using decodeFields_append_succ hx n j (by simp at h₁; omega)

/-- **A squeeze for `n + 1` elements** is a squeeze for one, then a squeeze for `n`. -/
theorem squeeze_sixteen_succ (d : Duplex) (n : Nat) :
    d.squeeze (16 * (n + 1)) =
      ((d.squeeze 16).1 ++ ((d.squeeze 16).2.squeeze (16 * n)).1,
        ((d.squeeze 16).2.squeeze (16 * n)).2) := by
  by_cases zero : n = 0
  · subst zero
    simp [Duplex.squeeze, ByteArray.append_empty]
  · rw [show 16 * (n + 1) = 16 + 16 * n by omega]
    exact Duplex.squeeze_add d (by omega) (by omega)

/-- A draw that fits squeezes its bytes and decodes them. -/
theorem drawDuplex_of_fits {n : Nat} (d : Duplex) (fits : drawFits n) :
    drawDuplex n d = .ok (decodeFields (d.squeeze (16 * n)).1 n, (d.squeeze (16 * n)).2) := by
  simp [drawDuplex, fits]

/-- The elements decoded from two parts, as a list: the one element of the first part, then the
elements of the second. -/
theorem decodeFields_append_toList {x y : ByteArray} (hx : x.size = 16) (n : Nat) :
    (decodeFields (x ++ y) (n + 1)).toList =
      (decodeFields x 1)[0] :: (decodeFields y n).toList := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  rcases i with _ | j
  · simpa using decodeFields_append_zero hx n
  · simpa using decodeFields_append_succ hx n j (by simp at h₁; omega)

/-- `scalarDrawsMatchVector`, for `FS.bind` written out. -/
theorem runDuplexFrom_scalarDraws_bind {ε β : Type} :
    ∀ (n : ℕ), drawFits n → ∀ (k : List F128 → FS ε β) (d : Duplex) (acc : Array F128),
      ((FS.scalarDraws n).bind k).runDuplexFrom d acc =
        ((drawF n).bind fun v => k v.toList).runDuplexFrom d acc
  | 0, fits, k, d, acc => by
    simp only [FS.scalarDraws, drawF, FS.bind, FS.runDuplexFrom, drawDuplex_of_fits d fits,
      Nat.mul_zero, Duplex.squeeze, ite_true]
    rw [Vector.eq_empty (xs := decodeFields ByteArray.empty 0)]
    rw [Vector.toArray_empty, Array.append_empty]
    rfl
  | n + 1, fits, k, d, acc => by
    have one : drawFits 1 := by unfold drawFits maxChallengeBytes; omega
    have rest : drawFits n := by unfold drawFits at fits ⊢; omega
    have lhs : (FS.scalarDraws (n + 1)).bind k = .draw 1 fun v =>
        ((FS.scalarDraws n).bind fun r => FS.pure (v[0] :: r)).bind k :=
      rfl
    rw [lhs]
    simp only [FS.bind_assoc, FS.pure_bind]
    simp only [FS.runDuplexFrom, drawDuplex_of_fits d one]
    rw [runDuplexFrom_scalarDraws_bind n rest _ _ _]
    simp only [drawF, FS.bind, FS.runDuplexFrom, drawDuplex_of_fits _ rest,
      drawDuplex_of_fits d fits, squeeze_sixteen_succ d n, Nat.mul_one]
    have hx : (d.squeeze 16).1.size = 16 := Duplex.squeeze_size d 16
    rw [decodeFields_append_toArray hx, decodeFields_append_toList hx, Array.append_assoc]

/-- **On the duplex, `n` scalar draws equal one vector draw.** `n` scalar calls on the Keccak
duplex, from any state and after any earlier draws, give the same elements, final state and
record of draws as one draw of `n` elements, so a phase may be read either way. The draw of
`n` elements must fit the transcript's message cap (`drawFits n`): past it the vector draw
fails and the scalar calls do not.
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::squeeze_scalar`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::squeeze` -/
theorem scalarDrawsMatchVector : ScalarDrawsMatchVector :=
  fun n fits k d acc => runDuplexFrom_scalarDraws_bind n fits k d acc

end BinaryJoltQed.Verifier.Transcript
