import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Refinement.Fetch

/-!
# Retiring through an execute clause

An instruction set whose words Sail does not decode supplies its own execute clause. Its field
`sail` is then `some execute`, and `InstructionSet.RetiresBy` runs Sail's prelude, the clause and
Sail's finish. This file proves two facts that hold for every such clause.

* `InstructionSet.prepare_run`: from a state that agrees with a machine state, Sail's prelude
  sets the retirement flag and the next PC `pc + 4`.
* `InstructionSet.retiresBy_some_unique`: a retiring step through a clause has one next state.

The extension sets Xgf128, Xkeccak and Xbigint use both in their laws.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i (State Window)

noncomputable section

namespace BinaryJoltQed.Full.InstructionSet

variable {K : ℕ}

/-- Sail's prelude before an execute clause. It writes the flag that decides whether `minstret`
counts the step, and the next PC `σ.pc + 4`. The result is Sail's `Step.preludeState`.

The premise `agrees` gives Sail's PC and its machine privilege level. The premise `inc` is
Sail's decision on the flag, which `WholeRun.exists_should_inc` supplies.
`third-party/sail-riscv-lean/LeanRV64D/Step.lean::try_step` -/
theorem prepare_run {w : Window K} {σ : State K} {s : SailState} (agrees : StateAgrees w σ s)
    {inc : Bool} (hinc : should_inc_minstret .Machine s = .ok inc s) :
    prepare s = .ok () (Step.preludeState s inc σ.pc 4) := by
  have pc : (Step.setReg s Register.minstret_increment inc).regs.get? Register.PC = some σ.pc := by
    rw [Step.setReg_get?_ne _ _ (by decide)]
    exact agrees.pc
  simp only [prepare, Spec.prepareRetirement, bind, EStateM.bind,
    readReg_eq_of_get? _ s _ agrees.inv.machine, hinc, Step.writeReg_run,
    readReg_eq_of_get? _ _ _ pc]
  rfl

/-- A retiring step through an execute clause has at most one next state. Suppose the hart
retires the word `bits` along the clause `execute` from `s`, once to `t` and once to `t'`. Then
`t = t'`. Sail's prelude, the clause and Sail's finish are each a function of their input. -/
theorem retiresBy_some_unique {bits : BitVec 32} {s t t' : SailState}
    {execute : SailM ExecutionResult} (first : RetiresBy bits s t (some execute))
    (second : RetiresBy bits s t' (some execute)) : t = t' := by
  obtain ⟨_, prepared, done, prep, run, finish⟩ := first
  obtain ⟨_, prepared', done', prep', run', finish'⟩ := second
  obtain rfl := (EStateM.Result.ok.inj (prep.symm.trans prep')).2
  obtain rfl := (EStateM.Result.ok.inj (run.symm.trans run')).2
  exact (EStateM.Result.ok.inj (finish.symm.trans finish')).2

end BinaryJoltQed.Full.InstructionSet
