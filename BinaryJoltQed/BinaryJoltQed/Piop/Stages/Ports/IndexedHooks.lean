import BinaryJoltQed.Piop.Stages.Ports.Read

/-!
# Port hooks indexed by the port input and the bit point

The read-address table `RA_P` of a port family is not a function of the committed data alone.
Rust binds the port weights at points drawn before `memory.read`, among them the bit point
(`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs:199-201` binds the trace
weight at `r_bit`), and the port input fixes the rest. Indexing `RA_P` by the port input alone
is not enough: for one load record that reads bit 0 of word 0 at cycle 0, the pushed weight is
`eq(r_bit, 0)`, so the access sum is `1` at the bit point `0` and `0` at the bit point
`(1, 0, 0, 0, 0, 0)`, for the same port input, word and cycle.

`IndexedPortHooks` therefore indexes each `RA_P` by the port input `r` and the bit point `p`.
At a fixed `(r, p)` it gives the hooks `PortMemoryHooks` that `memory.read` with ports reads
(`IndexedPortHooks.toMemoryHooks`). The accessor and writer counts do not depend on `(r, p)`, so
neither do the draws nor the shape of the message, the number and types of the sent values. The
honest sent values do depend on `(r, p)`: they are the openings at the hooks `H.atInput x`.
`ReadPortsIndexedInput` is the input of `memory.read`
with the port input beside it, and `IndexedInputHolds` its input claims at the hooks of its own
`(r, p)`.

`memoryReadPortsIndexedStage` is `memory.read` with these hooks. At each input `x` its batch is
`readPortsBatch` at the hooks `H.atInput x = H.toMemoryHooks x.ports x.base.p`, so the verifier
does exactly what it does in `memoryReadPortsStage`; only the claims change, since the true
`port_ra` are now the openings of `RA_P(r, p)` at the input's own `(r, p)`. The output carries
`r` beside the output of `memory.read` with ports (`ReadPortsIndexedOutput`), so that its claims
can name these tables. Hooks that ignore `(r, p)` give the claims of `memoryReadPortsStage`
(`memoryReadPortsIndexedStage_pre_indexed`).

## Main definitions

* `IndexedPortHooks`, `IndexedPortHooks.toMemoryHooks`, `PortMemoryHooks.indexed`: the hooks
  indexed by `(r, p)`, their value at one `(r, p)`, and hooks that ignore `(r, p)`.
* `ReadPortsIndexedInput`, `IndexedInputHolds`: the input with the port input, and its claims.
* `ReadPortsIndexedOutput`, `IndexedPortHooks.atInput`, `readPortsDrawnInput`: the output with the
  port input, the hooks of one input, and the input of `readPortsBatch` at those hooks.
* `readPortsIndexedBatch`, `readPortsIndexedMirror`, `readPortsIndexedDraw`,
  `memoryReadPortsIndexedStage`: the batch, its mirror side family, the draw and the stage.

## Main statements

* `memoryReadPortsIndexedStage_pre`, `memoryReadPortsIndexedStage_post`: the claims are those of
  `memoryReadPortsStage` at the hooks of the input and of the output.
* `memoryReadPortsIndexedStage_errBound`: the error is that of `memoryReadPortsStage`.
* `memoryReadPortsIndexedStage_cert` (`Ports/ReadCert.lean`): the stage is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **Port hooks indexed by the port input and the bit point**: the accessors and writers as in
`PortMemoryHooks`, with the read-address table of each accessor a function of the port input `r`
and the bit point `p`. -/
structure IndexedPortHooks (PortIn : Type) (O : OracleBundle) (a t : ℕ) where
  /-- The number of accessors, the families that read their old words virtually. -/
  accessors : ℕ
  /-- The number of writers. -/
  writers : ℕ
  /-- The read-address table of each accessor at the port input `r` and the bit point `p`. -/
  portRa : PortIn → (Fin 6 → F128) → Fin accessors → O.Data → Fin (2 ^ a) → Fin (2 ^ t) → F128
  /-- The write table of each writer. -/
  portWa : Fin writers → O.Data → Fin (2 ^ a) → Fin 64 → Fin (2 ^ t) → F128

variable {PortIn : Type} {O : OracleBundle} {a t : ℕ}

/-- **The hooks at one port input and bit point**, the hooks that `memory.read` with ports reads
when its input carries `r` and `p`. -/
def IndexedPortHooks.toMemoryHooks (H : IndexedPortHooks PortIn O a t) (r : PortIn)
    (p : Fin 6 → F128) : PortMemoryHooks O a t :=
  ⟨H.accessors, H.writers, H.portRa r p, H.portWa⟩

/-- **Hooks that ignore the port input and the bit point.** -/
def PortMemoryHooks.indexed (H : PortMemoryHooks O a t) (PortIn : Type) :
    IndexedPortHooks PortIn O a t :=
  ⟨H.accessors, H.writers, fun _ _ => H.portRa, H.portWa⟩

/-- **Some family reads virtually**: there is an accessor, at every `(r, p)`. -/
def IndexedPortHooks.readsVirtually (H : IndexedPortHooks PortIn O a t) : Bool :=
  decide (H.accessors ≠ 0)

/-- Hooks that ignore `(r, p)` are the original hooks at every `(r, p)`. -/
theorem PortMemoryHooks.toMemoryHooks_indexed (H : PortMemoryHooks O a t) (r : PortIn)
    (p : Fin 6 → F128) : (H.indexed PortIn).toMemoryHooks r p = H :=
  rfl

/-- Whether a family reads virtually does not depend on `(r, p)`. -/
theorem IndexedPortHooks.readsVirtually_toMemoryHooks (H : IndexedPortHooks PortIn O a t)
    (r : PortIn) (p : Fin 6 → F128) : (H.toMemoryHooks r p).readsVirtually = H.readsVirtually :=
  rfl

variable (mem : MemoryView) in
/-- **The input of `memory.read` with ports and the port input**: the input claims
`ReadPortsInput` and the port input `r` at which the read-address tables are bound. -/
structure ReadPortsIndexedInput (PortIn : Type) (virtual : Bool) extends
    ReadPortsInput mem virtual where
  /-- The port input. -/
  ports : PortIn

variable {mem : MemoryView}

/-- **The input claims at the input's own port input and bit point**: `PortInputHolds` for the
hooks at `(x.ports, x.base.p)`. -/
def IndexedInputHolds (H : IndexedPortHooks PortIn O mem.logKRam mem.logT)
    (hasStore : Bool) (x : ReadPortsIndexedInput mem PortIn H.readsVirtually)
    (bits : mem.BitTable) (d : O.Data) : Prop :=
  PortInputHolds (H.toMemoryHooks x.ports x.base.p) hasStore x.toReadPortsInput bits d

/-! ## `memory.read` with indexed hooks -/

variable (mem) in
/-- **The output claims of `memory.read` with indexed hooks**: those of `memory.read` with ports
and the port input `r` of the stage's input, at which the true `port_ra` are the openings of the
read-address tables. -/
structure ReadPortsIndexedOutput (PortIn : Type) (hasStore : Bool) (accessors writers : ℕ)
    extends ReadPortsOutput mem hasStore accessors writers where
  /-- The port input of the stage's input. -/
  ports : PortIn

section Stage

variable (H : IndexedPortHooks PortIn O mem.logKRam mem.logT) (hasStore : Bool)
  (bitsOf : O.Data → mem.BitTable)

/-- **The hooks of one input**: `H` at the input's port input and bit point `(x.ports, x.base.p)`.
-/
abbrev IndexedPortHooks.atInput (x : ReadPortsIndexedInput mem PortIn H.readsVirtually) :
    PortMemoryHooks O mem.logKRam mem.logT :=
  H.toMemoryHooks x.ports x.base.p

/-- **The claims after the draws at the hooks of the input**: the input without its port input,
with the draws. -/
def readPortsDrawnInput (x : WithValue (ReadPortsIndexedInput mem PortIn H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore)) :
    WithValue (ReadPortsInput mem (H.atInput x.claims).readsVirtually)
      (ReadPortsDraws mem (H.atInput x.claims).readsVirtually hasStore) :=
  ⟨x.claims.toReadPortsInput, x.value⟩

/-- **The memory read batch with indexed hooks**: at each input `x` it is `readPortsBatch` at the
hooks `H.atInput x` of that input, so the RAM member reads the port reads
`γ_mem Σ_P RA_P(r, p)[k, j] · RamVal⁺_{γ_p}[k, p, j]` at the input's port input `r` and bit point
`p`, with the protected state `readPortProtected` as in `readVirtualFactors`. The rounds, the
degrees, the windows and the type of the sent values do not depend on `(r, p)`; the honest sent
values do. The output carries `r`, so that the output claims name the tables at which `port_ra`
is true. -/
def readPortsIndexedBatch :
    Batch O (WithValue (ReadPortsIndexedInput mem PortIn H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore))
      (ReadPortsIndexedOutput mem PortIn hasStore H.accessors (cond hasStore H.writers 0)) where
  Member := ReadMember
  rounds := mem.logKRam + mem.logT
  window := ReadMember.window mem
  degree _ := 3
  degree_pos _ := by omega
  deferred := none
  Points := ReadPoint mem
  SentOut := ReadPortsValues H.accessors (cond hasStore H.writers 0)
  points _ r :=
    ⟨fun i => r (Fin.castAdd mem.logT i), fun i => r (Fin.natAdd mem.logKRam i)⟩
  claim x m :=
    (readPortsBatch (H.atInput x.claims) hasStore bitsOf).claim (readPortsDrawnInput H hasStore x) m
  term x point v m := (readPortsBatch (H.atInput x.claims) hasStore bitsOf).term
    (readPortsDrawnInput H hasStore x) point v m
  makeOutput x point β v residual :=
    ⟨(readPortsBatch (H.atInput x.claims) hasStore bitsOf).makeOutput
      (readPortsDrawnInput H hasStore x) point β v residual, x.claims.ports⟩
  summand x d m := (readPortsBatch (H.atInput x.claims) hasStore bitsOf).summand
    (readPortsDrawnInput H hasStore x) d m
  honestSent x point d := (readPortsBatch (H.atInput x.claims) hasStore bitsOf).honestSent
    (readPortsDrawnInput H hasStore x) point d
  Pre x d := (readPortsBatch (H.atInput x.claims) hasStore bitsOf).Pre
    (readPortsDrawnInput H hasStore x) d
  Post y d := (readPortsBatch (H.toMemoryHooks y.ports y.openings.p) hasStore bitsOf).Post
    y.toReadPortsOutput d

/-- **The mirror claim as a side family of the indexed batch**, as `readPortsMirror`. -/
def readPortsIndexedMirror :
    (readPortsIndexedBatch H hasStore bitsOf).Side {c // c ∈ ramMirrorChunks mem} where
  poly x d := ramMirrorPoly mem x.claims.base.r₃ (bitsOf d)
  degree_le x d := (readPortsMirror (H.atInput x.claims) hasStore bitsOf).degree_le
    (readPortsDrawnInput H hasStore x) d
  post y d := RamMirrorPending mem y.r₃ y.openings.aRam (bitsOf d)
  post_iff x d := (readPortsMirror (H.atInput x.claims) hasStore bitsOf).post_iff
    (readPortsDrawnInput H hasStore x) d

/-- **The joint draw of `(τ, γ, q, γ_p, γ_mem)` with indexed hooks**, from the input claims at
the input's own hooks (`IndexedInputHolds`) to the claims after the draws at those hooks. -/
def readPortsIndexedDraw : Stage O (ReadPortsIndexedInput mem PortIn H.readsVirtually)
    (WithValue (ReadPortsIndexedInput mem PortIn H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore)) :=
  drawStage (ReadPortsDraws mem H.readsVirtually hasStore)
    (fun x d => IndexedInputHolds H hasStore x (bitsOf d) d ∧
      RamMirrorRestricted mem x.base.r₃ (bitsOf d))
    (fun x d => PortSumsHold (H.atInput x.claims) hasStore (readPortsDrawnInput H hasStore x)
        (bitsOf d) d ∧ RamMirrorRestricted mem x.claims.base.r₃ (bitsOf d))
    ((mem.logKRam + hasStore.toNat : ℕ) / Fintype.card F128)

/-- **`memory.read` with indexed hooks**: the joint draw, then the indexed batch with the mirror
side family. The verifier does what it does in `memoryReadPortsStage`; only the claims name the
read-address tables at the input's port input and bit point. -/
def memoryReadPortsIndexedStage : Stage O (ReadPortsIndexedInput mem PortIn H.readsVirtually)
    (ReadPortsIndexedOutput mem PortIn hasStore H.accessors (cond hasStore H.writers 0)) :=
  (readPortsIndexedDraw H hasStore bitsOf).seq
    ((readPortsIndexedBatch H hasStore bitsOf).stageWithSide
      (readPortsIndexedMirror H hasStore bitsOf)) id

/-- **The input claims**: those of `memory.read` with ports at the input's own hooks. -/
theorem memoryReadPortsIndexedStage_pre (x : ReadPortsIndexedInput mem PortIn H.readsVirtually)
    (d : O.Data) :
    (memoryReadPortsIndexedStage H hasStore bitsOf).Pre x d ↔
      (memoryReadPortsStage (H.atInput x) hasStore bitsOf).Pre x.toReadPortsInput d :=
  Iff.rfl

/-- **The output claims**: those of `memory.read` with ports at the hooks of the output's port
input and bit point. -/
theorem memoryReadPortsIndexedStage_post
    (y : ReadPortsIndexedOutput mem PortIn hasStore H.accessors (cond hasStore H.writers 0))
    (d : O.Data) :
    (memoryReadPortsIndexedStage H hasStore bitsOf).Post y d ↔
      (memoryReadPortsStage (H.toMemoryHooks y.ports y.openings.p) hasStore bitsOf).Post
        y.toReadPortsOutput d :=
  Iff.rfl

/-- **The error of `memory.read` with indexed hooks** is that of `memory.read` with ports. -/
theorem memoryReadPortsIndexedStage_errBound (r : PortIn) (p : Fin 6 → F128) :
    (memoryReadPortsIndexedStage H hasStore bitsOf).errBound =
      (memoryReadPortsStage (H.toMemoryHooks r p) hasStore bitsOf).errBound :=
  rfl

/-- **Hooks that ignore the port input give `memory.read` with ports**: the input and output
claims are those of `memoryReadPortsStage` at the original hooks. -/
theorem memoryReadPortsIndexedStage_pre_indexed (G : PortMemoryHooks O mem.logKRam mem.logT)
    (x : ReadPortsIndexedInput mem PortIn (G.indexed PortIn).readsVirtually) (d : O.Data) :
    (memoryReadPortsIndexedStage (G.indexed PortIn) hasStore bitsOf).Pre x d ↔
      (memoryReadPortsStage G hasStore bitsOf).Pre x.toReadPortsInput d :=
  Iff.rfl

end Stage

end BinaryJoltQed.Piop.Stages
