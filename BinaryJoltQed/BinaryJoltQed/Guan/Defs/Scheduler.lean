/-!
# The Guan IVC compiler's interval scheduler, in core Lean

 the segments,
the two merge policies, the settle functions, and the push run.

The Rust scheduler (`crates/binary-jolt-guan/src/scheduler.rs`) is the
implementation; this file is its executable model, and
`Guan/Proofs/Scheduler.lean` proves the laws the crate's documents
claim as identities: the eager frontier is the binary expansion of the
push count, the coverage and merge-count laws hold under both policies,
the eager fold tree is balanced, and the deferred frontier holds its
cap with the skewed height the deferred folds give.

The model keeps the frontier TOP-FIRST — the list's head is the newest
segment — because both settle functions recurse from the top. The
Rust scheduler keeps the same list with the newest at the end; the two
views are reverses of each other, and every law here is stated in the
top-first view.
-/

set_option autoImplicit false

namespace BinaryJoltQed.Guan.Defs.Scheduler

/-! ### Segments and policies -/

/-- One interval segment of the chain: the half-open step range
`[start, stop)` it covers and its height. An eager segment of height `h`
spans `2^h` steps; a deferred parent is skewed and does not. -/
structure Seg where
  /-- The segment's first step. -/
  start : Nat
  /-- One past the segment's last step. -/
  stop : Nat
  /-- The segment's height: leaves are zero, folds add one. -/
  height : Nat

/-- The merge policy of the interval scheduler — the Bentley–Saxe
retention-versus-depth trade. -/
inductive Policy where
  /-- Fold the moment two adjacent open segments share a height: the
  frontier is the binary expansion of the push count and the fold tree
  is balanced. -/
  | eager : Policy
  /-- Fold only when the frontier would exceed `cap` segments: the two
  top segments fold, the skewed parent staying on the stack. -/
  | deferred : (cap : Nat) → Policy

/-- The two top segments' parent: the skewed rule
`max(left, right) + 1` — the balanced rule when the children share a
height, the deferred and flush rule otherwise. -/
def parentSeg (top : Seg) (below : Seg) : Seg :=
  ⟨below.start, top.stop, max top.height below.height + 1⟩

/-! ### The settle functions -/

/-- One performed fold: the earlier segment, the later segment, and the
parent they folded into. -/
structure Event where
  /-- The earlier (left) segment consumed. -/
  left : Seg
  /-- The later (right) segment consumed. -/
  right : Seg
  /-- The parent produced. -/
  parent : Seg

/-- The eager settle, with the fold events it emits: the pushed segment
folds while it shares a height with the segment below it — the
binary-counter carry. The stack is top-first. -/
def eagerSettle : Seg → List Seg → List Seg × List Event
  | seg, [] => ([seg], [])
  | seg, below :: rest =>
      if seg.height = below.height then
        let parent := ⟨below.start, seg.stop, seg.height + 1⟩
        let (stack, events) := eagerSettle parent rest
        (stack, ⟨below, seg, parent⟩ :: events)
      else (seg :: below :: rest, [])
termination_by _ stack => stack.length

/-- The deferred settle, with the fold events it emits: the two top
segments fold only while the frontier exceeds its cap. -/
def deferredSettle (cap : Nat) : List Seg → List Seg × List Event
  | [] => ([], [])
  | [top] => ([top], [])
  | top :: below :: rest =>
      if (top :: below :: rest).length > cap then
        let parent := parentSeg top below
        let (stack, events) := deferredSettle cap (parent :: rest)
        (stack, ⟨below, top, parent⟩ :: events)
      else (top :: below :: rest, [])
termination_by stack => stack.length

/-- Push one unit interval at step `next` under the policy, collecting
the frontier and the fold events. -/
def settle (policy : Policy) (next : Nat) (stack : List Seg) :
    List Seg × List Event :=
  let leaf : Seg := ⟨next, next + 1, 0⟩
  match policy with
  | Policy.eager => eagerSettle leaf stack
  | Policy.deferred cap => deferredSettle cap (leaf :: stack)

/-- The run of `n` unit pushes from step zero: the standing frontier
and the fold events in emission order. -/
def runInstr : Policy → Nat → List Seg × List Event
  | _, 0 => ([], [])
  | policy, n + 1 =>
      let (stack, events) := runInstr policy n
      let (stack', newEvents) := settle policy n stack
      (stack', events ++ newEvents)

/-- The frontier after `n` unit pushes — top-first. -/
def run (policy : Policy) (n : Nat) : List Seg := (runInstr policy n).1

/-- The folds performed over `n` unit pushes, in emission order. -/
def foldsOf (policy : Policy) (n : Nat) : List Event :=
  (runInstr policy n).2

/-- The number of folds performed over `n` unit pushes. -/
def mergeCount (policy : Policy) (n : Nat) : Nat :=
  (foldsOf policy n).length

/-! ### Measures over a frontier -/

/-- The steps a frontier covers: the segments' lengths' sum. -/
def totalLen : List Seg → Nat
  | [] => 0
  | s :: rest => (s.stop - s.start) + totalLen rest

/-- The frontier's heights, top-first. -/
def heights (stack : List Seg) : List Nat := stack.map Seg.height

/-- The tallest height on a frontier. -/
def maxHeight (stack : List Seg) : Nat :=
  stack.foldl (fun acc seg => max acc seg.height) 0

/-! ### The binary expansion of the push count -/

/-- The binary-counter carry: insert a bit into an ascending list of
distinct bits, folding while the bit is already there. The insertion
always lands at or below the list's least bit — a leaf inserts zero,
a carry inserts one above the level it consumed — so the two branches
cover it: equal bits carry up, a lower bit prepends. -/
def bump (b : Nat) : List Nat → List Nat
  | [] => [b]
  | h :: rest =>
      if b = h then bump (b + 1) rest
      else b :: h :: rest
termination_by list => list.length

/-- The positions of `n`'s set bits, ascending — the binary
representation characterized by being strictly ascending with
`Σ 2^b = n`, the unique such list. -/
def setBitsAsc : Nat → List Nat
  | 0 => []
  | n + 1 => bump 0 (setBitsAsc n)

end BinaryJoltQed.Guan.Defs.Scheduler
