import BinaryJoltQed.Piop.Memory.Read.Defs.Tables

/-!
# The register history with pair writes

A pair write stores a 128-bit value in two registers: the low half in the destination and the
high half in its partner. The register state before a cycle must count both halves of every
earlier write. Without pair writes it is `Tables.regVal`. With them, each earlier pair write
also adds its high increment to the partner of its destination.

Both the read batch and the value batch use this history. The value batch states it as a
register identity, whose reflected term is the high part here.

## Main definitions

* `partnerRegister`: the register whose index differs in the lowest bit.
* `HighIncrements`: the high increment table of a witness.
* `pairRegisterState`: the register state before each cycle, with the high halves.
* `stateRegisterReads`, `stateRegistersValue`: the three register reads and the opened register
  value over a register state.

## Main statements

* `pairRegisterState_zero`: with zero high increments it is `Tables.regVal`.
* `pairRegisterState_single_write`: one earlier high write changes the partner's later state.
* `stateRegisterReads_regVal`, `stateRegistersValue_regVal`: over `Tables.regVal` they are the
  native reads and the native register value.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript

/-- **The partner of a register**: the register whose index differs in the lowest bit. -/
def partnerRegister (register : Fin 32) : Fin 32 :=
  if register.val % 2 = 0 then register + 1 else register - 1

/-- **The high increment table of a witness over $2^t$ cycles**: for a bit and a cycle, that
bit of the high increment of the cycle. A pair write of the GF(2^128) link stores it in the
partner of the destination. It is zero on every other cycle. The table is a parameter because
the link's tables are not modeled yet. The read batch and the value batch share it.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic` -/
abbrev HighIncrements (logT : ℕ) : Type :=
  Fin 64 → Fin (2 ^ logT) → F128

/-- **The register state before each cycle, with pair writes**:
$\mathrm{RegVal}(k, i, j) + \sum_{\ell < j} \mathrm{RdWa}(\bar k, \ell)\,\mathrm{IncHi}(i, \ell)$,
where $\bar k$ is the partner of $k$. The first term counts the low halves and ordinary writes
(`Tables.regVal`). The second counts the high halves that earlier pair writes stored in $k$.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic` -/
def pairRegisterState (config : ReadConfig) (bits : ReadBits config)
    (high : HighIncrements config.logT) (register : Fin 32) (bit : Fin 64)
    (cycle : Fin (2 ^ config.logT)) : F128 :=
  Tables.regVal config.widths (readFieldTable bits) config.pub register bit cycle +
    ∑ earlier : Fin (2 ^ config.logT), (if earlier < cycle then 1 else 0) *
      Tables.rdWa config.widths (readFieldTable bits) config.pub (partnerRegister register)
        earlier * high bit earlier

/-- **Without high increments the history is the native one**, `Tables.regVal`. This is the
history of a configuration without register pairs. -/
theorem pairRegisterState_zero (config : ReadConfig) (bits : ReadBits config) :
    pairRegisterState config bits (fun _ _ => 0) =
      Tables.regVal config.widths (readFieldTable bits) config.pub := by
  funext register bit cycle
  simp [pairRegisterState]

/-- **One earlier high write changes the partner's later state by its increment.** Suppose the
only write whose destination is the partner of `register` happens at cycle `earlier`, before
`cycle`. Then the state of `register` before `cycle` is the native state plus the high increment
of that write. -/
theorem pairRegisterState_single_write (config : ReadConfig) (bits : ReadBits config)
    (high : HighIncrements config.logT) (register : Fin 32) (bit : Fin 64)
    (earlier cycle : Fin (2 ^ config.logT)) (before : earlier < cycle)
    (only : ∀ l, Tables.rdWa config.widths (readFieldTable bits) config.pub
      (partnerRegister register) l = if l = earlier then 1 else 0) :
    pairRegisterState config bits high register bit cycle =
      Tables.regVal config.widths (readFieldTable bits) config.pub register bit cycle +
        high bit earlier := by
  simp only [pairRegisterState, only]
  rw [Finset.sum_eq_single earlier (fun l _ hl => by simp [hl]) (by simp)]
  simp [before]

/-- **The three register reads at $(p, r_3)$ over a register state** `state`, in the order
rs1, rs2, rd: the extensions of $\sum_k \mathrm{Sel}(k, j)\,\mathrm{state}(k, i, j)$ for the
selectors `Rs1Ra`, `Rs2Ra` and `RdWa`. These are the values that the cycle router claims as
`Rs1Value`, `Rs2Value` and `RdPreValue`. With register pairs the state is `pairRegisterState`.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
def stateRegisterReads (config : ReadConfig) (bits : ReadBits config)
    (state : Fin 32 → Fin 64 → Fin (2 ^ config.logT) → F128) (p : Fin 6 → F128)
    (r₃ : Fin config.logT → F128) : Fin 3 → F128 :=
  let table := readFieldTable bits
  ![twoPartValue p r₃ fun bit cycle => ∑ register,
      Tables.rs1Ra config.widths table config.pub register cycle * state register bit cycle,
    twoPartValue p r₃ fun bit cycle => ∑ register,
      Tables.rs2Ra config.widths table config.pub register cycle * state register bit cycle,
    twoPartValue p r₃ fun bit cycle => ∑ register,
      Tables.rdWa config.widths table config.pub register cycle * state register bit cycle]

/-- **Over the native state the register reads are `Tables.rs1`, `Tables.rs2` and
`Tables.rdPre`**, the reads of the configuration without register pairs. -/
theorem stateRegisterReads_regVal (config : ReadConfig) (bits : ReadBits config)
    (p : Fin 6 → F128) (r₃ : Fin config.logT → F128) :
    stateRegisterReads config bits (Tables.regVal config.widths (readFieldTable bits) config.pub)
        p r₃ =
      ![twoPartValue p r₃ (Tables.rs1 config.widths (readFieldTable bits) config.pub),
        twoPartValue p r₃ (Tables.rs2 config.widths (readFieldTable bits) config.pub),
        twoPartValue p r₃ (Tables.rdPre config.widths (readFieldTable bits) config.pub)] := rfl

/-- **The opened register value over a register state**: the extension of `state` at
$(a_{\rm reg}, p, r_4)$, with $a_{\rm reg}$ the top five coordinates of $a_{\rm ram}$. The
prover sends it as `registersVal`. With register pairs the state is `pairRegisterState`, and the
value evaluation adds the reflected high term to the same opening.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs::RegistersValEvaluationSymbolic` -/
def stateRegistersValue {config : ReadConfig}
    (state : Fin 32 → Fin 64 → Fin (2 ^ config.logT) → F128) (p : Fin 6 → F128)
    (aRam : Fin config.logKRam → F128) (r₄ : Fin config.logT → F128) : F128 :=
  threePartValue (registerPoint aRam) p r₄ state

/-- **Over the native state the register value is the one of `trueValues`.** -/
theorem stateRegistersValue_regVal (config : ReadConfig) (bits : ReadBits config)
    (p : Fin 6 → F128) (γp : F128) (aRam : Fin config.logKRam → F128)
    (r₄ : Fin config.logT → F128) :
    stateRegistersValue (Tables.regVal config.widths (readFieldTable bits) config.pub) p aRam r₄ =
      (trueValues config bits p γp aRam r₄).registersVal := rfl

-- keep: (b) a pair write to x2:x3 that sets bit 0 of x3 changes the next read of x3, which
-- the native history alone misses.
example (config : ReadConfig) (bits : ReadBits config) (high : HighIncrements config.logT)
    (earlier cycle : Fin (2 ^ config.logT)) (before : earlier < cycle)
    (only : ∀ l, Tables.rdWa config.widths (readFieldTable bits) config.pub 2 l =
      if l = earlier then 1 else 0)
    (toggles : high 0 earlier = 1) :
    pairRegisterState config bits high 3 0 cycle =
      Tables.regVal config.widths (readFieldTable bits) config.pub 3 0 cycle + 1 := by
  rw [pairRegisterState_single_write config bits high 3 0 earlier cycle before
    (by rw [show partnerRegister 3 = 2 from by decide]; exact only), toggles]

end BinaryJoltQed.Piop.Memory.Read
