import BinaryJoltQed.Piop.Composition.Full.Interface.GatherDraws
import BinaryJoltQed.Piop.Ledger.Defs.Epoch1.Schedule

/-!
# Single draws in a row are one squeeze, at every length

Rust draws the product read coefficients and the Xbigint gather coefficients one element at a
time. The ledger prices each such run as one vector draw, with one node. This file shows that the
two readings agree at every length, with no bound on the count.

A vector draw `drawF n` is defined for every `n`. But both interpreters refuse it when its bytes
pass `maxChallengeBytes`, that is when `n` passes `2 ^ 20` (`drawDuplex_of_not_fits`). Single
draws never meet that limit, since each one draws one element. So `n` single draws equal one
`drawF n` only when the vector fits one draw (`runDuplexFrom_drawScalars_bind`).

The statement that holds for every `n` names the squeeze instead of the draw instruction. On the
duplex, `n` single draws in a row return the elements decoded from one squeeze of `16 n` bytes,
leave the state of that squeeze and record those elements
(`runDuplexFrom_drawScalars_bind_squeeze`). That is the one vector of `n` elements that the
ledger's one node prices.

The product reads need no such care: each product reads one column, so its vector fits one draw
(`drawFits_productReads`). Nothing in shape admission bounds the Xbigint endpoint count, which the
ledger takes as an input, so the gathers rely on the squeeze statement.

## Main results

* `drawDuplex_of_not_fits`: a vector draw past the limit fails.
* `runDuplexFrom_drawScalars_bind_squeeze`: single draws in a row run as one squeeze.
* `drawFits_productReads`: the product read coefficients fit one draw.
-/

namespace BinaryJoltQed.Verifier.Transcript

/-- **A vector draw past the limit fails.** When `16 n` bytes pass `maxChallengeBytes`, the duplex
refuses the draw of `n` elements. Single draws of one element each never reach this case. -/
theorem drawDuplex_of_not_fits {n : Nat} (d : Duplex) (over : ¬ drawFits n) :
    drawDuplex n d = .error .challengeTooLong := by
  simp [drawDuplex, over]

/-- **Single draws in a row run as one squeeze, at every length.** On every duplex state `d` and
every record `acc` of earlier draws, `n` single draws followed by `k` give the same result, state
and record as one squeeze of `16 n` bytes. The elements are those decoded from that squeeze.

Read the right side as the vector draw of `n` elements without its length check. No premise is
needed: each single draw takes one element, which always fits.
`crates/binary-jolt-verifier/src/bitz/bridge/mod.rs::draw`,
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:350` (`RegisteredBigint::register`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:367` (`RegisteredBigint::register`) -/
theorem runDuplexFrom_drawScalars_bind_squeeze {β : Type} :
    ∀ (n : Nat) (k : (Fin n → F128) → FS String β) (d : Duplex) (acc : Array F128),
      FS.runDuplexFrom ((Piop.Integer.Bridge.drawScalars n).bind k) d acc =
        FS.runDuplexFrom (k fun i => (decodeFields (d.squeeze (16 * n)).1 n)[i])
          (d.squeeze (16 * n)).2 (acc ++ (decodeFields (d.squeeze (16 * n)).1 n).toArray)
  | 0, k, d, acc => by
    have squeeze : d.squeeze (16 * 0) = (ByteArray.empty, d) := by
      simp only [Nat.mul_zero, Duplex.squeeze, ↓reduceIte]
    have empty : (decodeFields ByteArray.empty 0).toArray = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp)
    have none : (fun i : Fin 0 => (decodeFields ByteArray.empty 0)[i]) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [squeeze]
    dsimp only
    rw [empty, Array.append_empty, none]
    rfl
  | n + 1, k, d, acc => by
    have one : drawFits 1 := by unfold drawFits maxChallengeBytes; omega
    have lhs : (Piop.Integer.Bridge.drawScalars (n + 1)).bind k = .draw 1 fun v =>
        ((Piop.Integer.Bridge.drawScalars n).bind fun r => FS.pure (Fin.cons v[0] r)).bind k :=
      rfl
    rw [lhs]
    simp only [FS.bind_assoc, FS.pure_bind]
    simp only [FS.runDuplexFrom, drawDuplex_of_fits d one]
    rw [runDuplexFrom_drawScalars_bind_squeeze n _ _ _, squeeze_sixteen_succ d n, Nat.mul_one]
    have hx : (d.squeeze 16).1.size = 16 := Duplex.squeeze_size d 16
    rw [decodeFields_append_toArray hx, Array.append_assoc]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (decodeFields_append_zero hx n).symm
    · simpa using (decodeFields_append_succ hx n j j.2).symm

/-- **The product read coefficients fit one draw.** Each product reads one column after the cycle
stage, so its vector of read coefficients has one element. So the vector draw and the single
draw agree on it (`runDuplexFrom_drawScalars_bind`), with no further premise.
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::SourceId::reads` -/
theorem drawFits_productReads (dims : Piop.Ledger.Epoch1.ProductShape) : drawFits dims.reads := by
  unfold drawFits maxChallengeBytes Piop.Ledger.Epoch1.ProductShape.reads
  omega

end BinaryJoltQed.Verifier.Transcript
