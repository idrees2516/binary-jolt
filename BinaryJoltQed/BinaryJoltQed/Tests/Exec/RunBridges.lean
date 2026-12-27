import BinaryJoltQed.Tests.Exec.States
import BinaryJoltQed.Exec.Defs.RunBridges
import BinaryJoltQed.Run.Extract

/-!
# The run bridges on Rust's runs

The fifteen standard runs of `fixtures/runs/`, read as executable inputs with the admitted initial RAM as
in `Tests/Exec/States.lean`. The machine is `Rv64i.step` on the program that `Run.programOf`
decodes from the admitted public rows, from `Run.initialState`, in the window of the admitted
lowest address. One fixture check asserts on each run that Rust's committed bytes, the trace
table of the opening as `write_canonical` writes it
(`crates/binary-jolt-prover/src/commitment/transparent.rs::write_canonical`), are
`Committed.ofTable` of `Run.honestTable` of the machine's run, with every row read through
`honestTable_restart` from the machine state before its cycle. At log_T 6 it also asserts that
before every cycle and after the last, the scan's nonzero registers and RAM words are those of
`Run.extract` of the committed table, and that before every cycle its register 0 is zero.

In detail, for each run:

* Rust's committed bytes, the trace table of the opening as `write_canonical` writes it
  (`crates/binary-jolt-prover/src/commitment/transparent.rs::write_canonical`), are
  `Committed.ofTable` of the honest table of the machine's run: the premise `hc` of
  `Exec.stateBefore_honest` and `Exec.scan_honestTable` holds on every run.
  Entry $(j,c)$ of `Run.honestTable` is `Run.honestRow` at cycle 0 from the state before cycle
  $j$ (`Exec.honestTable_restart`), and `rowFrom` is that row (the `example` below). The states
  come from one `Rv64i.step` per cycle (`Exec.run_succ_bind`), and `flatten` does not change a
  state (the `example` below), so every entry of `Run.honestTable` is checked. Evaluating
  `Run.honestTable` directly reruns the first $j$ cycles for each entry, about 45 s per run at
  log_T 6. `Tests/Exec/States.lean` checks the theorems' conclusions on the same runs: the
  machine's registers and RAM before each of the $T$ cycles, and its final RAM. The registers
  after the last cycle, which `Exec.stateBefore_honest` also states, are compared by no test;
* at log_T 6, before every cycle and after the last, every nonzero register and every RAM word
  of the scan is that of `Run.extract` of Rust's committed table (`Committed.toBits` over
  $\mathbb{F}_{2^{128}}$), the conclusion of `Exec.stateBefore_eq_extract`, and before every
  cycle the scan's register 0 is zero (`Exec.stateBefore_regZero`). `Run.extract` at $j$ is
  `Run.stateAt`, which applies `Run.cycleState` $j$ times; the test applies it once per cycle and
  reads the registers and RAM into arrays after each cycle. It reads the committed table once
  into Boolean rows (`readRows_bitRows`) and applies each cycle as `cycleFast`, which sums the
  fetched fields over the rows the bytecode selector picks (`cycleFast_eq`).
-/

namespace BinaryJoltQed.Tests.Exec.RunBridges

open Lean BinaryJoltQed BinaryJoltQed.Exec BinaryJoltQed.Protocol BinaryJoltQed.Rv64i
open BinaryJoltQed.Tests.Verifier.Fixtures BinaryJoltQed.Tests.Exec.Fetched

/-- The RAM window of the admitted lowest address. Cost: $O(1)$. -/
def window (r : Run) : Window (2 ^ r.adm.logKRam) :=
  Run.windowOf r.adm.logKRam r.adm.lowestAddress.toBitVec r.adm.ramAligned r.adm.ramFits

/-- The program that the admitted public rows list. Cost: $O(1)$ to build; each fetch is one
`Run.programOf` lookup. -/
def program (r : Run) : Program := Run.programOf r.adm.pub r.adm.lowestAddress.toBitVec

/-- The state `σ` with its registers and RAM read into arrays, so that no read walks a chain of
earlier writes. Cost: 32 register reads and `K` RAM reads of `σ`, and $32+K$ words. -/
def flatten {K : Nat} (σ : Rv64i.State K) : Rv64i.State K :=
  let regs := Array.ofFn (n := 32) fun k => σ.regs (BitVec.ofNat 5 k.val)
  let ram := Array.ofFn σ.ram
  { σ with regs := fun k => regs.getD k.toNat 0, ram := fun k => ram.getD k.val 0 }

/-- `flatten` does not change a state. -/
example {K : Nat} (σ : Rv64i.State K) : flatten σ = σ := by
  cases σ
  simp only [flatten, Rv64i.State.mk.injEq, true_and]
  constructor
  · funext k
    simp [Array.getD, k.isLt]
  · funext k
    simp [Array.getD, k.isLt]

/-- The machine's states before each of the $T$ cycles and after the last. Cost: $T$ machine
steps and $T$ calls of `flatten`; it keeps all $T+1$ states, $O(T\cdot 2^a)$ words. -/
def states (r : Run) : Except String (Array (Rv64i.State (2 ^ r.adm.logKRam))) := do
  let mut σ := Run.initialState r.adm.pub
  let mut out := #[]
  for j in List.range (2 ^ r.logT) do
    out := out.push σ
    let some σ' := Rv64i.step (program r) (window r) σ
      | throw s!"{r.name}: the machine stops at cycle {j}"
    σ := flatten σ'
  pure (out.push σ)

/-- `Run.honestRow` from `σ` at cycle 0, as an array: the honest witness is computed once, not
once per column. Cost: one `Run.honestCycle` (one machine step) and 256 columns of
`Run.committedRow`. -/
def rowFrom (r : Run) (σ : Rv64i.State (2 ^ r.adm.logKRam)) : Array Bool :=
  match Run.honestCycle (program r) (window r) (Nat.two_pow_pos _) σ with
  | none => Array.replicate 256 false
  | some (_, _, parts) =>
    Array.ofFn (Run.committedRow r.adm.widths ((σ.pc - r.adm.pub.pcBase).toNat / 4) parts)

/-- `rowFrom` is `Run.honestRow` at cycle 0. -/
example (r : Run) (σ : Rv64i.State (2 ^ r.adm.logKRam)) (c : Fin 256) :
    (rowFrom r σ).getD c.val false =
      Run.honestRow r.adm.widths r.adm.pub.pcBase (program r) (window r) σ 0 c := by
  simp only [rowFrom, Run.honestRow, Rv64i.run]
  rcases Run.honestCycle (program r) (window r) (Nat.two_pow_pos _) σ with _ | ⟨_, _, parts⟩
  · simp only [Array.getD, Array.size_replicate, c.isLt, dite_true, Array.getInternal_eq_getElem,
      Array.getElem_replicate]
  · simp only [Array.getD, Array.size_ofFn, c.isLt, dite_true, Array.getInternal_eq_getElem,
      Array.getElem_ofFn]

/-- The committed bytes are `Committed.ofTable` of the honest table, read by `rowFrom` from the
machine's states. Cost: $T$ calls of `rowFrom`, the encoder's $256T$ reads, and $256T$ bit
comparisons with Rust's bytes; the rows take $256T$ Booleans. -/
def checkRoundTrip (r : Run) (ss : Array (Rv64i.State (2 ^ r.adm.logKRam))) :
    Except String Unit := do
  let T := 2 ^ r.logT
  let rows := Array.ofFn fun j : Fin T => rowFrom r (ss.getD j.val (Run.initialState r.adm.pub))
  let bytes := (Committed.ofTable (T := T) fun j c => Run.readRows rows j.val c.val).words
  unless bytes.size = r.trace.size do
    throw s!"{r.name}: the honest table has {bytes.size} bytes, Rust's {r.trace.size}"
  for j in List.range T do
    for y in List.range 256 do
      unless (bytes.get! (32 * j + y / 8)).toNat.testBit (y % 8) = rawBit r j y do
        throw s!"{r.name}: column {y} of cycle {j} differs from Rust's committed table"

/-- The committed table as Boolean rows, read once: entry `(j, y)` is `Committed.bit`. -/
def bitRows (c : Committed) (T : Nat) : Array (Array Bool) :=
  Array.ofFn fun j : Fin T => Array.ofFn fun y : Fin 256 => c.bit j.val y.val

/-- `bitRows` is the Boolean table `Run.boolOf` of `Committed.toBits` over
$\mathbb{F}_{2^{128}}$. -/
theorem readRows_bitRows (c : Committed) (logT : Nat) :
    (fun (j : Fin (2 ^ logT)) (y : Fin 256) => Run.readRows (bitRows c (2 ^ logT)) j.val y.val) =
      Run.boolOf (c.toBits (R := Verifier.Transcript.F128) logT) := by
  funext j y
  simp only [Run.readRows, Array.getD, bitRows, Array.size_ofFn, j.isLt, ↓reduceDIte,
    Array.getInternal_eq_getElem, Array.getElem_ofFn, y.isLt, Run.boolOf, Committed.toBits]
  have h (b : Bool) : b = decide ((Tables.ofBool b : Verifier.Transcript.F128) = 1) := by
    cases b
    · simp only [Tables.ofBool, Bool.false_eq_true, ↓reduceIte, zero_ne_one, decide_false]
    · simp only [Tables.ofBool, ↓reduceIte, decide_true]
  exact h _

/-! ## One cycle of `Run.cycleState` over the support of the bytecode selector

`Run.cycleState` reads each fetched field as $\sum_k\mathrm{BcRa}[k,j]f(k)$ over the bytecode
rows. `cycleFast` sums over the rows with $\mathrm{BcRa}[k,j]\neq0$ only, listed once per cycle;
`cycleFast_eq` states that it is `Run.cycleState`. -/

section Cycle

open BinaryJoltQed.Protocol.Tables (PublicRows logKBytecode)

variable {T : Nat} (widths : Layout.ChunkWidths)
  (pub : PublicRows (Protocol.Tables.logKRam widths) (logKBytecode widths))

/-- `Protocol.laneRow` with `F f` for each fetched value. -/
def laneRowWith (F : (Fin (2 ^ logKBytecode widths) → ZMod 2) → ZMod 2) :
    Bytecode.BytecodeRow :=
  { exit := false, mode := none, tag := none
    variant := (selected fun q => F fun k => Tables.ofBool (pub.variant k q)).bind
      fun q => Bytecode.Configuration.rv64i.variants[q.val]?
    pc := wordOf fun i => F fun k => Tables.wordBit (pub.pc k) i
    imm := wordOf fun i => F fun k => Tables.wordBit (pub.imm k) i
    fallThroughPc := wordOf fun i => F fun k => Tables.wordBit (pub.ft k) i
    pcPlusImm := wordOf fun i => F fun k => Tables.wordBit (pub.pcImm k) i
    rs1 := registerName fun u => F fun k => Tables.ofBool (pub.rs1Ra k u)
    rs2 := registerName fun u => F fun k => Tables.ofBool (pub.rs2Ra k u)
    rd := registerName fun u => F fun k => Tables.ofBool (pub.rdWa k u) }

/-- The `NextPC` word of cycle `j`, with `G f` for each fetched value of the next cycle. -/
def nextPcWith (j : Fin T) (G : (Fin (2 ^ logKBytecode widths) → ZMod 2) → ZMod 2) : Word :=
  wordOf fun i =>
    if j.val + 1 < T then G fun k => Tables.wordBit (pub.pc k) i else Tables.wordBit pub.final i

/-- $\sum_{k\in S}c_k f(k)$. -/
def sumOn {n : Nat} (S : Finset (Fin n)) (c f : Fin n → ZMod 2) : ZMod 2 := ∑ k ∈ S, c k * f k

theorem sumOn_eq {n : Nat} (c : Fin n → ZMod 2) :
    sumOn (Finset.univ.filter fun k => c k ≠ 0) c = fun f => ∑ k, c k * f k := by
  funext f
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  rw [Finset.mem_filter, not_and, not_not] at hk
  rw [hk (Finset.mem_univ k), zero_mul]

/-- $\mathrm{BcRa}[k,j]$ at the bytecode rows `k`. -/
def bcRaAt (B : Fin T → Fin 256 → Bool) (j : Fin T) (k : Fin (2 ^ logKBytecode widths)) :
    ZMod 2 :=
  Tables.bcRa widths (boolTable B) k j

/-- The rows with $\mathrm{BcRa}[k,j]\neq0$. -/
def support (B : Fin T → Fin 256 → Bool) (j : Fin T) : Finset (Fin (2 ^ logKBytecode widths)) :=
  Finset.univ.filter fun k => bcRaAt widths B j k ≠ 0

/-- The cycle after `j`, and `j` at the last cycle. -/
def nextCycle (j : Fin T) : Fin T := if h : j.val + 1 < T then ⟨j.val + 1, h⟩ else j

/-- `Run.cycleState` through the supports of the bytecode selectors of `j` and the next cycle,
each listed once. -/
def cycleFast (B : Fin T → Fin 256 → Bool) (j : Fin T)
    (σ : Rv64i.State (2 ^ Protocol.Tables.logKRam widths)) :
    Rv64i.State (2 ^ Protocol.Tables.logKRam widths) :=
  let S := support widths B j
  let S' := support widths B (nextCycle j)
  let row := laneRowWith widths pub (sumOn S (bcRaAt widths B j))
  let parts := laneParts B widths j
  let nextPc := nextPcWith widths pub j (sumOn S' (bcRaAt widths B (nextCycle j)))
  Run.postTotal σ row (Run.stateBase σ row parts nextPc) parts

theorem cycleFast_eq (B : Fin T → Fin 256 → Bool) (j : Fin T)
    (σ : Rv64i.State (2 ^ Protocol.Tables.logKRam widths)) :
    cycleFast widths pub B j σ = Run.cycleState widths B pub j σ := by
  have hrow : laneRowWith widths pub (sumOn (support widths B j) (bcRaAt widths B j)) =
      laneRow B widths pub j := by
    rw [support, sumOn_eq]
    rfl
  have hnext : nextPcWith widths pub j
      (sumOn (support widths B (nextCycle j)) (bcRaAt widths B (nextCycle j))) =
      wordOf fun i => Tables.nextPC widths (boolTable B) pub i j := by
    rw [support, sumOn_eq, nextPcWith]
    congr 1
    funext i
    unfold Tables.nextPC nextCycle
    split_ifs with h
    · rfl
    · rfl
  rw [cycleFast, Run.cycleState, hrow, hnext]

end Cycle

/-- Before every cycle and after the last, the scan's nonzero registers and RAM words are those
of `Run.extract` of the committed table, and before every cycle its register 0 is zero. Cost:
`States.inputs` materializes the $2^a$ words of the admitted initial RAM, then $T$ scan steps,
$T$ applications of `Run.cycleState` as `cycleFast` with `flatten` (about 4 ms each in the
interpreter at log_T 6), and $(T+1)(32+2^a)$ word comparisons. -/
def checkExtract (r : Run) : Except String Unit := do
  let inp := States.inputs r
  let rows := bitRows inp.committed (2 ^ r.logT)
  let B : Fin (2 ^ r.logT) → Fin 256 → Bool := fun j y => Run.readRows rows j.val y.val
  let mut σ := Run.initialState r.adm.pub
  let mut st := Exec.initialState inp
  for j in List.range (2 ^ r.logT + 1) do
    for k in List.range 32 do
      unless k = 0 ∨ st.regs[k]!.toBitVec = σ.read (BitVec.ofNat 5 k) do
        throw s!"{r.name}: register {k} before cycle {j} differs from Run.extract"
    for k in List.finRange (2 ^ r.adm.logKRam) do
      unless st.ram[k.val]!.toBitVec = σ.ram k do
        throw s!"{r.name}: RAM word {k} before cycle {j} differs from Run.extract"
    if h : j < 2 ^ r.logT then
      unless st.regs[0]! = 0 do
        throw s!"{r.name}: register 0 before cycle {j} is not zero"
      σ := flatten (cycleFast r.adm.widths r.adm.pub B ⟨j, h⟩ σ)
      st := (step inp st j).2

/-- All checks on every run, with the cases checked. Cost: `runs` first loads the fixtures,
parsing the JSON files once and, per run, decoding the proof header and running admission
(`Fetched.loadRun`); this is test setup, outside the verifier path. Then per run, `states` and
`checkRoundTrip`, and `checkExtract` at log_T 6. -/
def check : Except String Unit := do
  let mut checked := []
  for r in ← runs do
    checkRoundTrip r (← states r)
    if r.logT = 6 then checkExtract r
    checked := checked ++ [(r.name.splitOn " " |>.head!, r.logT)]
  checkCases "run bridges" checked

-- keep: (c) Rust's committed bytes are the encoded honest table of the machine's run, and on
-- them the scan's states are those of `Run.extract`
#eval fixtureCheck check

end BinaryJoltQed.Tests.Exec.RunBridges
