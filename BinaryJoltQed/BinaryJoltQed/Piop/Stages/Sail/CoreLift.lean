import BinaryJoltQed.Piop.Stages.Sail.Entries
import BinaryJoltQed.Run.Sound.Sound
import BinaryJoltQed.Run.Sail.Protected
import BinaryJoltQed.Machine.Run.Proofs.Traces

/-!
# From the input claims of the plain RV64I PIOP to an admissible Sail run

A bit table that satisfies the input claims of the plain RV64I PIOP (`Rv64iPre`) is the trace of
a Sail run. The input claims give the ideal constraint entries (`rv64iPre_constraintEquations`),
so the trace that the extractor reads from the table is a machine run of the program that the
public rows list, ending at the declared final PC. The protection claim makes this run keep every
protected RAM word. When the protected words cover the code and a Sail state represents the
initial machine state, the machine run lifts to an admissible Sail run of at most `2^logT` steps
from that state, which halts at the declared final PC.

The statements here mention only the admitted context of the stage layer, so the public and the
committed-program stages share them. The facts about the program and the start that the lift
takes as premises come from the instance (`Piop/Stages/Sail/InstanceLink.lean`).

## Main statements

* `runKeeps_of_protectedStoresKeep`: the protection claim makes the extracted run keep every
  protected word.
* `sailRun_of_retires`: state `j` of a sequence of retiring Sail states from `s₀` is the result of
  `j` iterations of the Sail loop from `s₀`.
* `rv64iPre_admissibleSailRun`: the input claims give an admissible Sail run that halts at the
  declared final PC.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol (ProtectedStoresKeep ProtectedWord boolTable wordOf)
open BinaryJoltQed.Protocol.Layout (ChunkWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam logKBytecode)
open BinaryJoltQed.Rv64i (CodeWord Program Represents RunKeeps Word)
open BinaryJoltQed.Run (SoundPremises extract initialState windowOf)
open BinaryJoltQed.Machine.Run (AdmissibleSailRun SailPcIs SailRetires)

/-- The RAM history of the committed table is the image of the history on its Boolean rows: the
lane constraints make the committed entries read back to those rows. -/
private theorem ramAt_boolTable {F : Type} [Field F] [CharP F 2] [DecidableEq F]
    {logT : ℕ} {widths : ChunkWidths} {bits : Fin (2 ^ logT) → Fin 256 → F}
    {pub : PublicRows (logKRam widths) (logKBytecode widths)} {lo : Word}
    {panic : Bool} {prog : Program} (hs : SoundPremises widths bits pub lo panic prog)
    (k : Fin (2 ^ logKRam widths)) (i : Fin 64) (n : ℕ) :
    Protocol.Tables.bitHom (Run.Sound.ramAt widths (boolTable (Run.boolOf bits)) pub k i n) =
      Run.Sound.ramAt widths bits pub k i n := by
  obtain ⟨_, _, hc⟩ := hs.constraints
  obtain ⟨B, hB, -⟩ := hc.spartanOuter.laneRows
  have he : bits = fun j c => (Protocol.Tables.ofBool (B j c) : F) :=
    funext fun j => funext (hB j)
  rw [he, Run.Sound.boolOf_embed, Protocol.Tables.embed_eq_mapTable]
  simp only [Run.Sound.ramAt, Protocol.Tables.initialRam, map_add, map_sum, map_mul,
    Protocol.Tables.map_indicator, Protocol.Tables.map_wordBit, Protocol.Tables.ramRa_map,
    Protocol.Tables.store_map, Protocol.Tables.incTable_map]

/-- **The protection claim keeps the protected words.** Under the premises of the extractor,
if every store to a protected RAM word has increment zero (`ProtectedStoresKeep`), then every
step of the run from the initial machine state within the `2^logT` cycles keeps every protected
word: the RAM history of a protected word is constant along the extracted trace, which is that
run.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem runKeeps_of_protectedStoresKeep {F : Type} [Field F] [CharP F 2] [DecidableEq F]
    {logT : ℕ} {widths : ChunkWidths} {bits : Fin (2 ^ logT) → Fin 256 → F}
    {pub : PublicRows (logKRam widths) (logKBytecode widths)} {lo : Word} {panic : Bool}
    {prog : Program} (ha : lo.toNat % 8 = 0) (hf : lo.toNat + 8 * 2 ^ logKRam widths ≤ 2 ^ 64)
    {ws : List (ℕ × ℕ)} (hs : SoundPremises widths bits pub lo panic prog)
    (keep : ProtectedStoresKeep widths bits pub ws) :
    RunKeeps prog (windowOf _ lo ha hf) (2 ^ logT) (initialState pub) (ProtectedWord ws) := by
  have ht := Run.Sound.extract_sound F logT widths bits pub lo panic prog ha hf hs
  obtain ⟨_, _, hc⟩ := hs.constraints
  have hist := (Run.protectedStoresKeep_iff ws hc.routerCycles.ramAccess).mp keep
  have inv := Run.Sound.inv_stateAt (w := windowOf _ lo ha hf) (Run.Sound.boolPremises_of_sound hs)
  intro m hm u v before step k hk
  let j : Fin (2 ^ logT) := ⟨m, hm⟩
  have reached := Run.Sail.run_prefix ht j.castSucc
  rw [ht.initial] at reached
  obtain rfl := Option.some.inj (reached.symm.trans before)
  obtain rfl := Option.some.inj ((ht.steps j).symm.trans step)
  simp only [extract, Fin.val_succ, Fin.val_castSucc]
  rw [(inv (j.val + 1) j.isLt).ram k, (inv _ j.isLt.le).ram k]
  refine congrArg wordOf (funext fun i => Run.Sound.bitHom_injective (F := F) ?_)
  rw [ramAt_boolTable hs, ramAt_boolTable hs]
  exact hist j k hk i

/-- **Retiring states follow the Sail loop.** If a sequence of Sail states starts at `s₀` and each
state retires one instruction to the next, as in an admissible Sail run, then state `j` is the
result of `j` iterations of the Sail loop from `s₀`. -/
theorem sailRun_of_retires {n : ℕ} {s : Fin (n + 1) → SailState} {s₀ : SailState}
    (start : s 0 = s₀) (steps : ∀ m : Fin n, SailRetires (s m.castSucc) (s m.succ))
    (j : Fin (n + 1)) : WholeRun.sailRun j.val s₀ = .ok () (s j) := by
  induction j using Fin.induction with
  | zero => rw [start]; rfl
  | succ j ih => exact Run.Sail.sailRun_snoc _ _ _ _ _ ih (steps j).1

variable {admitted : Verifier.Admitted} {O : OracleBundle} {bitsOf : O.Data → BitTable admitted}
  {d : O.Data}

/-- **The input claims give an admissible Sail run.** Let a bit table satisfy the input claims
of the plain RV64I PIOP, and let the program be aligned, list no M instruction and list every
valid public row. If every RAM word of the window that holds a code byte is protected, and the
Sail state `s₀` represents the initial machine state, then there are `n ≤ 2^logT` and Sail
states `s 0 = s₀, …, s n` that form an admissible Sail run over the admitted window, public
rows, panic bit and protected words. State `s j` is the result of `j` iterations of the Sail loop
from `s₀`, and the last state is at the declared final PC.

Why it matters: this is the run a public or committed-program relation asks for, from the claims
the stage layer reduces the verifier's checks to. The code and start premises are facts about
the admitted program that the instance supplies.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem rv64iPre_admissibleSailRun {prog : Program} {image : ℕ → Option (BitVec 8)}
    {s₀ : SailState} (pre : Rv64iPre admitted bitsOf d) (aligned : prog.Aligned)
    (admits : prog.Admits false)
    (lists : Run.ListsProgram prog admitted.lowestAddress.toBitVec admitted.pub)
    (cover : ∀ k, CodeWord prog admitted.window k → ProtectedWord admitted.protectedWords k)
    (rep₀ : Represents prog image admitted.window (initialState admitted.pub) s₀) :
    ∃ n, n ≤ 2 ^ admitted.logT ∧ ∃ s : Fin (n + 1) → SailState, s 0 = s₀ ∧
      AdmissibleSailRun prog image admitted.window admitted.pub admitted.statement.panic
        (ProtectedWord admitted.protectedWords) n s ∧
      (∀ j : Fin (n + 1), WholeRun.sailRun j.val s₀ = .ok () (s j)) ∧
      SailPcIs (s (Fin.last n)) admitted.finalPc.toBitVec := by
  have hs : SoundPremises admitted.widths (fieldTable (bitsOf d)) admitted.pub
      admitted.lowestAddress.toBitVec admitted.statement.panic prog :=
    { dims := admitted.dims
      encoded := admitted.encoded
      aligned := aligned
      admits := admits
      lists := lists
      constraints := ⟨fun _ => 0, _, rv64iPre_constraintEquations pre _⟩ }
  obtain ⟨trace, final⟩ :=
    Run.Sound.extract_sound_final_pc admitted.ramAligned admitted.ramFits hs
  have kept := runKeeps_of_protectedStoresKeep admitted.ramAligned admitted.ramFits hs pre.2.2.2.1
  rw [← trace.initial] at rep₀
  obtain ⟨n, hn, s, start, run, -, -⟩ :=
    Machine.Run.lift_trace trace (Nat.two_pow_pos _) final cover kept rep₀
  exact ⟨n, hn, s, start, run, sailRun_of_retires start run.steps, run.halts.1⟩

end BinaryJoltQed.Piop.Stages
