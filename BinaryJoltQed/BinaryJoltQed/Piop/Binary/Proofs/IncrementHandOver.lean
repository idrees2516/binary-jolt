import BinaryJoltQed.Piop.Binary.Proofs.WriteTerm
import BinaryJoltQed.Piop.Memory.Value.Proofs.PairOutput

/-!
# The value stage hands the high increment to the Xgf128 record reduction

Rust's `memory.value` opens `IncHi` at $(r_{\mathrm{bit}}, r_5)$. The memory stream passes that
value unchanged into the Xgf128 record reduction as the write term's claim $I$
(`memory/stream.rs::verify`, `:149`). This file proves the hand-over `BinaryHost.HighHandOver`
from the value stage's output language, given that wiring.

## Main statements

* `highExtension_eq_highIncrementTable`: the binary view's `highExtension` is the value stage's
  opening of its high increment table.
* `BinaryHost.highHandOver_of_pairOutput`: a true value stage output, wired into the host's
  record input at the host's points, gives `HighHandOver`.

## What is not proved here

The host's record input is the field `BinaryHost.recordInput`, an abstract reader of the join's
output. The full spine reads it from `Spine.BytecodeDraws.gf`. No module yet builds that
record input from the value stage's output. So the three wiring equalities of
`highHandOver_of_pairOutput` stay premises.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Protocol.EvalContext (mleAt)

/-- An extension at a point read through `Fin.cast` is the extension of the reindexed table. -/
private theorem mleAt_castPoint {n m : ℕ} (h : n = m) (r : Fin m → F128)
    (f : Fin (2 ^ n) → F128) :
    mleAt (fun k => r (Fin.cast h k)) f = mleAt r fun j => f (Fin.cast (by rw [h]) j) := by
  subst h
  rfl

/-- **The binary view's high extension is the value stage's opening.** For a value stage
configuration with $2^t$ cycles, $\mathrm{IncHi}(p, r)$ of `highExtension` is the extension at
$r$ of the value stage's `highIncrementTable` at $p$.

How to read it: both sides are $\sum_j \mathrm{eq}(r, j) \sum_b \mathrm{eq}(p, b)\, H(b, j)$.
They agree by definition.
`value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
theorem highExtension_eq_highIncrementTable (vc : Memory.Value.ValueConfig)
    (high : Memory.Value.HighIncrementTable vc) (data : vc.Oracle.Data)
    (p : Fin Integer.Bridge.wordBits → F128) (r : Fin vc.logT → F128) :
    highExtension (high data) p r = mleAt r (Memory.Value.highIncrementTable vc high data p) :=
  rfl

variable {O : OracleBundle} {view : BinaryView O}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}

/-- **A true value stage output gives the hand-over.** Suppose the value stage's output claim
lies in its output language. Suppose its `IncHi` value is the high increment of the host's
record input, and its points are the host's $r_{\mathrm{bit}}$ and $r_5$. Then the host's
record input carries the extension of the value stage's high table.

How to read it: `vc` is the value stage's configuration, with `hT` matching its cycle count to
the view's. The binary table is `high data`, with its cycle index moved across `hT`, as in
`TraceSources.HighAsRust`.

Why each premise is there.
* `hOut`: only a true output carries the true opening (`incHi_of_pairOutputLanguage`).
* `hWire`: Rust passes `inc_hi` of the value stage's claims into the record input unchanged.
* `hBit`, `hPoint`: Rust reads the opening at $r_{\mathrm{bit}}$ and at the value stage's $r_5$,
  the points the record reduction is prepared with.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
theorem BinaryHost.highHandOver_of_pairOutput {drawCount : ℕ}
    (host : BinaryHost view drawCount outerSpec joinSpec bytecodeSpec) (z : host.Joined)
    {vc : Memory.Value.ValueConfig} (hT : vc.logT = view.logT)
    {high : Memory.Value.HighIncrementTable vc}
    {out : Memory.Value.ValueOutput vc × Memory.Value.PairValues} {data : vc.Oracle.Data}
    (hOut : (out, data) ∈ Memory.Value.pairOutputLanguage vc high)
    (hWire : (host.recordInput z).highIncrement = out.2.incHi)
    (hBit : out.1.p = host.bitPoint z)
    (hPoint : out.1.r₅ = fun k => host.writePoint z (Fin.cast hT k)) :
    host.HighHandOver (fun i j => high data i (Fin.cast (by rw [hT]) j)) z := by
  unfold BinaryHost.HighHandOver
  rw [hWire, Memory.Value.incHi_of_pairOutputLanguage hOut, hBit, hPoint]
  exact mleAt_castPoint hT (host.writePoint z) _

end BinaryJoltQed.Piop.Binary
