import BinaryJoltQed.Piop.Memory.Value.Defs.Pair

/-!
# The high increment opening of the pair value stage

With pair writes, `memory.value` ends by sending `IncHi` at $(p, r_5)$, with $p$ the bit point
and $r_5$ the stage's fresh cycle point. Its output language says that this value is the true
opening. This file reads that fact as a closed formula: the opening is the multilinear extension
of the high increment table that the stage's pair identity uses.

Rust opens `inc_hi` at the point $r_{\mathrm{bit}} \mathbin{+\!\!+} r_5$
(`value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points`, `:162`). The next stages
read the value from the stage's output unchanged.

## Main statements

* `incHi_of_pairOutputLanguage`: on the output language the `IncHi` value is
  $\sum_j \mathrm{eq}(r_5, j) \sum_b \mathrm{eq}(p, b)\, H(b, j)$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Value

open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript

/-- **The value stage's `IncHi` output is the extension of its high increment table.** Take an
output claim of the pair batch that lies in its output language. Its `IncHi` value is the
multilinear extension of the table `high` on the attached data, at the bit point $p$ and the
cycle point $r_5$ of the output.

How to read it: `claim.1.1` is the native output, with its points `p` and `r₅`. `claim.1.2` is
the two extra values. `claim.2` is the oracle data. The right side is
$\sum_j \mathrm{eq}(r_5, j) \sum_b \mathrm{eq}(p, b)\, H(b, j)$, written with `mleAt` twice.

Why the premise is there: only true output claims carry the true opening. The round-by-round
certificate of the stage (`pairValue_round_by_round_sound`) puts the output there except after
a bad draw.
`value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
theorem incHi_of_pairOutputLanguage {config : ValueConfig} {high : HighIncrementTable config}
    {claim : (ValueOutput config × PairValues) × config.Oracle.Data}
    (h : claim ∈ pairOutputLanguage config high) :
    claim.1.2.incHi = EvalContext.mleAt claim.1.1.r₅ fun j =>
      EvalContext.mleAt claim.1.1.p fun b => high claim.2 b j := by
  rw [h.2]
  rfl

end BinaryJoltQed.Piop.Memory.Value
