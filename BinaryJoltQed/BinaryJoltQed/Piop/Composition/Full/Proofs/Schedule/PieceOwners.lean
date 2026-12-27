import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PieceLanguages

/-!
# The body's languages, one part per owner

`PieceLanguages.Linked` asks that the output language of each piece be the input language of
the next. The pieces come from different owners: the host supplies the host stages, and each
add-on supplies its exchanges. This file splits the languages into one part per owner, so that
each owner states its own linking fact.

A piece's language is the conjunction of every owner's part (`PieceLanguages.conj`). If every
owner's part is linked, the whole is linked (`PieceLanguages.conj_linked`). An add-on's part is
linked when what its exchange leaves in the value passed on is what its next exchange reads,
and the pieces between them pass that claim on unchanged (`AddonLinked`).

An owner with nothing to claim takes a constant part, which is always linked
(`PieceLanguages.const_linked`). That is the case of an add-on that the configuration disables:
its exchanges are skipped and leave the value as it was.

## Main definitions

* `PieceOwner`, `BodyPiece.owner`: who supplies a piece.
* `PieceLanguages.conj`: the conjunction of the owners' parts.
* `PieceLanguages.const`: the same language before and after every piece.
* `AddonLinked`: an add-on's linking fact.

## Main results

* `PieceLanguages.conj_linked`: linked parts give linked languages.
* `PieceLanguages.const_linked`: a constant part is linked.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

/-- **Who supplies a piece of the body.** The host supplies a stage piece. The add-on `a`
supplies the pieces that call its exchanges. -/
inductive PieceOwner where
  /-- The host, or the image or advice package, at a stage it runs. -/
  | host
  /-- The add-on `a`, at a call of one of its exchanges. -/
  | addon (a : Addon)

/-- **The owner of a piece.** A stage piece is the host's, and a call is its add-on's.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def BodyPiece.owner : BodyPiece → PieceOwner
  | .stage _ => .host
  | .call a _ _ => .addon a

namespace PieceLanguages

variable {σ : Type}

/-- **The languages as one part per owner.** A value is in a piece's input language when it is
in every owner's part of it, and likewise for the output language. -/
def conj (parts : PieceOwner → PieceLanguages σ) : PieceLanguages σ where
  input n x := ∀ o, (parts o).input n x
  output n x := ∀ o, (parts o).output n x

/-- **Linked parts give linked languages.** If each owner's part is linked, the conjunction is
linked. Each owner can then prove its own part from its own relations. -/
theorem conj_linked (parts : PieceOwner → PieceLanguages σ) (link : ∀ o, (parts o).Linked) :
    (conj parts).Linked := by
  intro n h
  funext x
  exact propext (forall_congr' fun o => by rw [link o n h])

/-- **The same language before and after every piece.** This is the part of an owner that
claims nothing that changes, for example an add-on that the configuration disables. -/
def const (P : σ → Prop) : PieceLanguages σ where
  input _ := P
  output _ := P

/-- **A constant part is linked.** -/
theorem const_linked (P : σ → Prop) : (const P).Linked :=
  fun _ _ => rfl

end PieceLanguages

/-- **The linking fact of one add-on.** The add-on's part of the languages is linked: after each
piece, the add-on's claim is the one the next piece starts from.

How to read it with the pieces' owners. After a call of the add-on's exchange, the claim is what
that exchange leaves in the value passed on. Before its next call, the claim is what that next
exchange reads. The pieces of other owners in between must keep the add-on's claim. So this is a
fact about the add-on's relations, not about any one certificate.

No add-on has an `ExtensionProof` yet, so this fact is proved for none. For a disabled add-on,
the constant part `PieceLanguages.const` satisfies it (`PieceLanguages.const_linked`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def AddonLinked {σ : Type} (parts : PieceOwner → PieceLanguages σ) (a : Addon) : Prop :=
  (parts (.addon a)).Linked

/-- **The body's languages are linked when the host's part and each add-on's part are.** -/
theorem PieceLanguages.conj_linked_of_addons {σ : Type} (parts : PieceOwner → PieceLanguages σ)
    (host : (parts .host).Linked) (addons : ∀ a, AddonLinked parts a) :
    (PieceLanguages.conj parts).Linked :=
  PieceLanguages.conj_linked parts fun
    | .host => host
    | .addon a => addons a

end BinaryJoltQed.Piop.Composition.Full.Schedule
