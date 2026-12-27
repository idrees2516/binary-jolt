import BinaryJoltQed.Piop.Integer.Defs.Stage
import BinaryJoltQed.Piop.Stages.Cycles.Defs

/-!
# The public context of the RV64IM integer front

On RV64IM with a reserved M table the verifier runs the integer front right after it reads the
trace commitment and before `spartan.outer`
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:140-149`, which calls
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_prepared_stream`). The front proves the
integer equations of the M records modulo a prime $q$, reduces them to one query on the logical
record bits, and checks that query over $\mathbb{F}_{2^{128}}$ through the exponent forest.

`Rv64imContext` collects what the front needs from admission: the configured layout and its
schedule (`Integer.IntegerStage`), the prime source the planner selects, and the fact that the
source fits every exponent level. `Rv64imContext.PrimePremise` is the condition under which the
fixed-prime branch is sound. `ConfiguredTableAgrees` says that the committed cells, read as field
elements, are the bits of the witness from which the front reads its records, on every committed
sheet and not only on sheet 0.

## Main definitions

* `Rv64imContext`: the integer front of RV64IM with its prime source.
* `Rv64imContext.PrimePremise`: a fixed prime is at least `2 ^ logBound`.
* `committedColumn`: column `c` of sheet `s` among the committed columns.
* `ConfiguredTableAgrees`: the committed cells are the bits of the front's witness.

## Implementation notes

The certificates of the front hold for every sampled source that `fits` admits and for every
fixed source that `fits` admits and that satisfies `Rv64imContext.PrimePremise`: `fits` bounds
the prime from above, and `PrimePremise` bounds a fixed prime from below. The planner's
conditions are sufficient for useful bounds, not necessary, and two links to the planner are
still open.

* **The sampled soundness bound needs the published prime counts.** `prefixErrorBound` charges
  $k/P_{\mathrm{lower}}$ with the lower bound $P_{\mathrm{lower}}$ that the interval stores on its
  prime count. `Composition.sampledSource` takes its interval from `Composition.idealInterval`,
  which stores only $P_{\mathrm{lower}} = 1$. A full-width class has `logBound = 128`, so $k \ge 1$
  and the prime share is at least $1 + 2^{-128}$: the bound says nothing. Rust prices the
  sampled branch with the published floors (`prime_count_floor`,
  `crates/binary-jolt-verifier/src/bitz/plan/prime.rs:293-299`). A useful bound needs the
  interval with the published counts (`PublishedPrimeCountBound`).
* **The sampled completeness error needs an affordable plan.** On the sampled branch `fits`
  checks only the ceiling of the interval. Nothing requires the work meter to come from an
  admitted plan that the sampler can afford: a meter with no allowance and a positive charge for
  the first raw draw aborts with probability one, and then the completeness error
  `primeAbortProbability` is 1. A bound below one needs the planner's affordability hypotheses,
  as in `primeSchedule_abort_le`.
-/

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Piop.Integer

/-- **The integer front of RV64IM with its prime source.** `front` carries the configured layout
of the admitted M records, the exponent schedule, the source classes and the oracle access of the
front to the record bits. The configuration has M and no misaligned access, so it is RV64IM
(`ConfiguredLayout.supported` excludes every other extension). `source` is the prime source the
planner selects: a published Proth prime or a sampled one
(`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource`). The planner chooses it so
that every prime it can give leaves room for the row sums of every exponent level (`fits`);
the verifier checks the same bound, `q < 2^(128 - r_max)`, in
`crates/binary-jolt-verifier/src/bitz/exponent/mod.rs::check_instance`, which it calls after it
reads the terminal partials (`crates/binary-jolt-verifier/src/bitz/front.rs:440-447`). -/
structure Rv64imContext where
  /-- The configured layout, schedule and oracle access of the front. -/
  front : IntegerStage
  /-- The configuration is RV64IM: M without misaligned access. -/
  rv64im : front.plan.configuration.zicclsm = false
  /-- The prime source of the planner. -/
  source : PrimeSource
  /-- Every prime of the source fits every exponent level. -/
  fits : front.levels.AdmitsSource source

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The fixed-prime branch is sound only above the residual bound.** A fixed Proth prime must be
at least `2 ^ logBound`, the bound on every residual of the integer equations over Boolean
records, so that a nonzero residual stays nonzero modulo $q$. Without it the prefix is not sound:
a residual equal to $q$ vanishes modulo $q$. A sampled prime needs nothing here; its error is
charged at the prime draw. The planner picks a fixed prime only when the bound is below
`127 - r_max` (`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource`). -/
def PrimePremise : Prop :=
  ∀ prime hPrime hLarge hFits, ctx.source = .fixed prime hPrime hLarge hFits →
    2 ^ ctx.front.plan.system.logBound ≤ prime

/-- The committed oracles at the start of the front. -/
abbrev Bundle : OracleBundle := ctx.front.bundle

/-- A committed table of the trace length of the front, read from its oracles. -/
abbrev View : Type := SizedTable ctx.front.plan.logT ctx.Bundle

end Rv64imContext

/-- **Column `c` of sheet `s` among the committed columns**: committed column `s * 256 + c`.
The opening point binds the 8 in-sheet column bits first and then the sheet bits
(`openingRounds` in `Piop/Stages/Openings.lean`), as the committed rows of
`crates/binary-jolt-verifier/src/verifier/commitments.rs:22-34` lay out
`log_T + log_committed_sheets` variables. -/
def committedColumn {logT : ℕ} {O : OracleBundle} {sheets : ℕ} (view : SizedTable logT O)
    (same : view.logCommittedSheets = sheets) (sheet : Fin (2 ^ sheets)) (column : Fin 256) :
    Fin (256 * 2 ^ view.logCommittedSheets) :=
  ⟨sheet * 256 + column, by
    have hSheet : (sheet : ℕ) < 2 ^ view.logCommittedSheets := same ▸ sheet.isLt
    have hColumn := column.isLt
    omega⟩

/-- **The committed cells are the bits of the front's witness**, on every committed sheet. The
view has as many committed sheets as the witness geometry, and every cell of sheet `s`, cycle `j`
and column `c`, as a field element, is the bit of the witness at the same place, 0 or 1. The M
advice and pointer cells may lie on growth sheets (`s ≥ 1`), so agreement on sheet 0 alone, as
in `TableAgrees`, does not give the bits that the front reads. Rust commits the cells as bits
(`crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme`). -/
structure ConfiguredTableAgrees (ctx : Rv64imContext) (view : ctx.View) : Prop where
  /-- The view and the witness have the same committed sheets. -/
  sheets : view.logCommittedSheets = ctx.front.plan.geometry.logSheets
  /-- Every committed cell is the witness bit at its sheet, cycle and column. -/
  cells : ∀ d sheet cycle column, view.cells d cycle (committedColumn view sheets sheet column) =
    Protocol.Tables.ofBool (ctx.front.witness d sheet cycle column)

end BinaryJoltQed.Piop.Stages
