import BinaryJoltQed.Spec.Proofs.Frontier
import Batteries.Data.String.Lemmas
import Batteries.Tactic.OpenPrivate

/-!
# The reservation of every published level chain

For every bit exponent up to 36, every chain of the published frontier within the row cap has a
reservation bound (`reservationBound`, with the shared layout's census limits) that leaves room
for `frontierProductLimit` prime-field products of the integer equations below the reservation
that one sampler attempt allows, 227,470 units.

The check reads each frontier line once as a list of characters and splits it at the spaces, as
the planner's `String.splitOn` does, so the kernel never decodes the UTF-8 bytes of a line.

## Main results

* `levelChains_of_lines`: a property of every word of every frontier line holds for every chain
  the planner reads.
* `frontierReservation`: the reservation bound with the product allowance stays within 227,470
  units.
-/

namespace BinaryJoltQed.Spec

open Piop.Integer hiding choosePrime
open BitzPlanner (frontier checkedSchedule levelChains)
open private splitWords splitWords_eq from BinaryJoltQed.Spec.Proofs.Frontier

/-- The row exponent of one hexadecimal digit of a frontier word.
`crates/binary-jolt-verifier/src/bitz/plan/schedule/frontier.rs::ROWS` -/
def digitOf (digit : Char) : ℕ :=
  if digit ≤ '9' then digit.toNat - '0'.toNat else digit.toNat - 'a'.toNat + 10

/-- The bounded space splitter returns the words between the spaces of the characters it has not
read, after the word `m` it has started. -/
private theorem splitWords_valid (l m r : List Char) (acc : List String) (fuel : ℕ)
    (enough : r.length < fuel) :
    splitWords (String.ofList (l ++ m ++ r)) ⟨String.utf8Len l⟩
        ⟨String.utf8Len l + String.utf8Len m⟩ acc fuel =
      some (acc.reverse ++ (List.splitOnPPrepend (· == ' ') r m.reverse).map String.ofList) := by
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have position : (⟨String.utf8Len l + String.utf8Len m⟩ : String.Pos.Raw) =
      ⟨String.utf8Len (l ++ m)⟩ := by
    rw [String.utf8Len_append]
  rw [splitWords, position]
  cases r with
  | nil =>
    have atEnd : String.Pos.Raw.atEnd (String.ofList (l ++ m ++ []))
        ⟨String.utf8Len (l ++ m)⟩ = true := (String.atEnd_of_valid (l ++ m) []).mpr rfl
    simp only [atEnd, ↓reduceIte]
    rw [← position, String.extract_of_valid l m []]
    simp
  | cons c r =>
    have notEnd : String.Pos.Raw.atEnd (String.ofList (l ++ m ++ c :: r))
        ⟨String.utf8Len (l ++ m)⟩ = false :=
      Bool.eq_false_iff.mpr fun h =>
        List.cons_ne_nil c r ((String.atEnd_of_valid (l ++ m) (c :: r)).mp h)
    have get : String.Pos.Raw.get (String.ofList (l ++ m ++ c :: r))
        ⟨String.utf8Len (l ++ m)⟩ = c := String.get_of_valid (l ++ m) (c :: r)
    have next : String.Pos.Raw.next (String.ofList (l ++ m ++ c :: r))
        ⟨String.utf8Len (l ++ m)⟩ = ⟨String.utf8Len (l ++ m) + c.utf8Size⟩ :=
      String.next_of_valid (l ++ m) c r
    simp only [notEnd, Bool.false_eq_true, ↓reduceIte]
    rw [get, next, List.splitOnPPrepend_cons_eq_ite]
    split
    · rename_i space
      have isSpace : c = ' ' := beq_iff_eq.mp space
      subst isSpace
      have one : ' '.utf8Size = 1 := by decide
      have before : (String.Pos.Raw.unoffsetBy ⟨String.utf8Len (l ++ m) + ' '.utf8Size⟩ ⟨1⟩) =
          ⟨String.utf8Len l + String.utf8Len m⟩ := by
        simp only [String.Pos.Raw.unoffsetBy, String.utf8Len_append, one, Nat.add_sub_cancel]
      have recurse := splitWords_valid (l ++ m ++ [' ']) [] r (String.ofList m :: acc) fuel
        (by simpa using enough)
      have line : l ++ m ++ [' '] ++ [] ++ r = l ++ m ++ ' ' :: r := by simp
      have start : String.utf8Len (l ++ m ++ [' ']) = String.utf8Len (l ++ m) + ' '.utf8Size := by
        simp only [String.utf8Len_append, String.utf8Len_cons, String.utf8Len_nil, Nat.zero_add]
      rw [line, start, String.utf8Len_nil, Nat.add_zero] at recurse
      rw [before, String.extract_of_valid l m (' ' :: r), recurse]
      simp
    · rename_i other
      have recurse := splitWords_valid l (m ++ [c]) r acc fuel (by simpa using enough)
      simpa [String.utf8Len_append, Nat.add_assoc] using recurse

/-- **Every chain the planner reads comes from a word of a frontier line**: a property that holds
for the chain decoded from every space-separated word of every line of the frontier of $2^n$ bits
holds for every entry of `levelChains n`.
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Levels::chain` -/
theorem levelChains_of_lines {n : ℕ} {P : ExponentSchedule n → Prop}
    (lines : ∀ line ∈ frontier n, ∀ chunk ∈ List.splitOnP (· == ' ') line.toList,
      ∀ chain, checkedSchedule n (chunk.map digitOf) = some chain → P chain)
    {chain : ExponentSchedule n} (member : chain ∈ levelChains n) : P chain := by
  obtain ⟨word, inWords, decoded⟩ := List.mem_filterMap.mp member
  obtain ⟨line, inFrontier, inLine⟩ := List.mem_flatMap.mp inWords
  have split : line.splitOn " " = (List.splitOnP (· == ' ') line.toList).map String.ofList := by
    unfold String.splitOn
    rw [ite_eq_right (by decide +kernel)]
    have valid := splitWords_valid [] [] line.toList [] (line.toList.length + 1)
      (Nat.lt_succ_self _)
    simp only [List.nil_append, String.ofList_toList, String.utf8Len_nil, Nat.add_zero,
      List.reverse_nil, List.splitOnPPrepend_nil_right] at valid
    exact splitWords_eq valid
  rw [split] at inLine
  obtain ⟨chunk, inChunks, rfl⟩ := List.mem_map.mp inLine
  dsimp only at decoded
  rw [String.toList_ofList] at decoded
  exact lines line inFrontier chunk inChunks chain decoded

/-- The prime-field products of the integer equations that a layout of $2^n$ bits may price
while every frontier chain within the row cap still leaves room for one sampler attempt. The
shared layout prices at most 4,000 (`PriceBounds`); a P1 layout can price more. -/
def frontierProductLimit (n : ℕ) : ℕ :=
  if n ≤ 13 then 60000 else if n ≤ 20 then 14500 else if n ≤ 28 then 60000
  else if n ≤ 32 then 41000 else if n = 33 then 28100 else if n = 34 then 27900
  else if n = 35 then 27600 else 27300

/-- The reservation units that `frontierProductLimit n` products add above the 4,000 products
`reservationBound` prices. -/
def productAllowance (n : ℕ) : ℕ := (41 * (frontierProductLimit n - 4000) + 24) / 25

/-- The check of one frontier word at $2^n$ bits. -/
private def chunkWithin (n : ℕ) (chunk : List Char) : Bool :=
  (checkedSchedule n (chunk.map digitOf)).all fun chain =>
    !decide (chain.maxRowLog ≤ rowLogCap n) ||
      decide (reservationBound chain + productAllowance n ≤ 227470)

/-- The check of every word of the frontier at $2^n$ bits. -/
private def linesWithin (n : ℕ) : Bool :=
  (frontier n).all fun line => (List.splitOnP (· == ' ') line.toList).all (chunkWithin n)

private theorem within_low : ∀ n, 1 ≤ n → n < 27 → linesWithin n = true := by
  intro n low hn
  interval_cases n <;>
  · unfold linesWithin
    conv => lhs; arg 1; whnf
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    repeat rw [String.toList_ofList]
    decide +kernel

private theorem within_mid : ∀ n, 27 ≤ n → n < 31 → linesWithin n = true := by
  intro n low hn
  interval_cases n <;>
  · unfold linesWithin
    conv => lhs; arg 1; whnf
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    repeat rw [String.toList_ofList]
    decide +kernel

private theorem within_high : ∀ n, 31 ≤ n → n < 34 → linesWithin n = true := by
  intro n low hn
  interval_cases n <;>
  · unfold linesWithin
    conv => lhs; arg 1; whnf
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    repeat rw [String.toList_ofList]
    decide +kernel

private theorem within_top : ∀ n, 34 ≤ n → n ≤ 36 → linesWithin n = true := by
  intro n low hn
  interval_cases n <;>
  · unfold linesWithin
    conv => lhs; arg 1; whnf
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    repeat rw [String.toList_ofList]
    decide +kernel

/-- **Every published chain within the row cap leaves room for the product allowance**: at
$2^n$ bits with $n \le 36$, the reservation bound of the chain plus the units of
`frontierProductLimit n - 4000` further products is at most 227,470 units. -/
theorem frontierReservation {n : ℕ} (bits : n ≤ 36) {chain : ExponentSchedule n}
    (member : chain ∈ levelChains n) (cap : chain.maxRowLog ≤ rowLogCap n) :
    reservationBound chain + productAllowance n ≤ 227470 := by
  have all : linesWithin n = true := by
    rcases Nat.eq_zero_or_pos n with zero | pos
    · subst zero
      decide +kernel
    rcases Nat.lt_or_ge n 27 with h | h
    · exact within_low n pos h
    rcases Nat.lt_or_ge n 31 with h' | h'
    · exact within_mid n h h'
    rcases Nat.lt_or_ge n 34 with h'' | h''
    · exact within_high n h' h''
    · exact within_top n h'' bits
  refine levelChains_of_lines (P := fun chain => chain.maxRowLog ≤ rowLogCap n →
    reservationBound chain + productAllowance n ≤ 227470) ?_ member cap
  intro line inFrontier chunk inChunks chain decoded
  have lineOk := List.all_eq_true.mp all line inFrontier
  have chunkOk := List.all_eq_true.mp lineOk chunk inChunks
  unfold chunkWithin at chunkOk
  rw [decoded, Option.all_some] at chunkOk
  intro capOk
  simpa [capOk] using chunkOk

end BinaryJoltQed.Spec
