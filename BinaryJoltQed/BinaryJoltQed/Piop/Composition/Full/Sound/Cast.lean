import BinaryJoltQed.Piop.Composition.Full.Sound.Transport

/-!
# Knowledge soundness along an equality of protocol specs

Two protocol specs can be equal as a theorem and not by definition. The full verifier at a
plain shape runs on the wire of its stage table, and that wire is today's wire only once the
stage table is evaluated at the shape. A verifier on one wire and a verifier on the other then
agree only up to `HEq`. This file moves round-by-round knowledge soundness across such an
equality.

Nothing here fixes a protocol. Along `p = p'`, the verifier, the type of the output witness, the
output relation and the challenge draw move as `HEq`. The errors move as an inequality between
nodes that are `HEq`: a challenge node of `p` and the same node read in `p'`. The input relation
does not mention the transcript, so it stays as it is.

A caller states the error comparison node by node. The challenge nodes on a path of `p` are those
on the same path read in `p'` (`mem_challengeNodesOn_of_heq`), so a bound that the caller proves
for the nodes on the paths of each side transfers in the same way.

## Main results

* `knowledgeSound_cast`: along `p = p'`, for an explicit draw.
* `knowledgeSound_transport_cast`: `knowledgeSound_transport` and `knowledgeSound_cast` in one
  step, along a map of inputs and an equality of specs.
* `knowledgeSound_cast_uniform`: along `p = p'`, for the uniform draws of `p` and `p'`.
* `le_of_heq_errors`: errors that are `HEq` meet the error premise.
* `mem_challengeNodesOn_of_heq`, `sum_challengeNodesOn_of_heq`: the challenge nodes on a path,
  and the sum of the errors over them, on each side.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Transport

open Interactive Interaction PFunctor FreeM
open scoped ENNReal

variable {p p' : OracleProtocolSpec} {I J StmtOut : Type} {In In' Out : OracleBundle}

/-- **Errors that are `HEq` meet the error premise of a cast.** If `ε` on `p` and `ε'` on `p'`
are `HEq` along `p = p'`, the error of a node is at most the error of the same node read in
`p'`. -/
theorem le_of_heq_errors (h : p = p') {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    {ε' : ChallengeNode oracleRoles p' → ℝ≥0∞} (hε : HEq ε ε') :
    ∀ c c', HEq c c' → ε c ≤ ε' c' := by
  subst h
  cases hε
  intro c c' hc
  cases hc
  exact le_rfl

/-- **The challenge nodes on a path are the same on both sides.** Along `p = p'`, a node on the
path `path` of `p` is, read in `p'`, a node on the same path read in `p'`. -/
theorem mem_challengeNodesOn_of_heq (h : p = p') {path : Path p} {path' : Path p'}
    (hpath : HEq path path') {c : ChallengeNode oracleRoles p} {c' : ChallengeNode oracleRoles p'}
    (hc : HEq c c') (mem : c ∈ challengeNodesOn oracleRoles p path) :
    c' ∈ challengeNodesOn oracleRoles p' path' := by
  subst h
  cases hpath
  cases hc
  exact mem

/-- **The errors on a path sum to the same value on both sides.** Along `p = p'`, errors that
are `HEq` sum to the same value over the challenge nodes of a path and of the same path read in
`p'`. -/
theorem sum_challengeNodesOn_of_heq (h : p = p') {path : Path p} {path' : Path p'}
    (hpath : HEq path path') {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    {ε' : ChallengeNode oracleRoles p' → ℝ≥0∞} (hε : HEq ε ε') :
    ∑ c ∈ challengeNodesOn oracleRoles p path, ε c =
      ∑ c ∈ challengeNodesOn oracleRoles p' path', ε' c := by
  subst h
  cases hpath
  cases hε
  rfl

/-- **Knowledge soundness along a map of inputs and an equality of specs.** This is
`knowledgeSound_transport` for a verifier `V'` whose protocol spec `p'` equals the spec `p` of
`V` only as a theorem. Let `V'` decide on the input `x` and a transcript of `p'` as `V` decides
on `g x` and the same transcript read in `p`. If `V` is round-by-round knowledge sound from
`relIn` to `relOut` with the draw `draw` at the node errors `ε`, then `V'` is sound from `relIn'`
to `relOut'` with the draw `draw'` at the node errors `ε'`, given:
* `hW`, `hdraw`: the output witness types and the draws agree along `p = p'`;
* `hin`: a witness for `relIn` at `g x` is a witness for `relIn'` at `x`;
* `hout`: an output valid for `relOut'` is valid for `relOut` at the same transcript and witness;
* `hε`: the error of a node of `p` is at most the error of that node read in `p'`.

The full verifier runs today's checks on a wire that equals today's wire as a theorem
(`crates/binary-jolt-verifier/src/verifier.rs::verify_body`). -/
theorem knowledgeSound_transport_cast (h : p = p') {WitIn : J × In.Data → Type}
    {W : J × In.Data → OracleTranscript p → Type} {W' : I × In'.Data → OracleTranscript p' → Type}
    {V : OracleVerifier p J StmtOut In Out} {V' : OracleVerifier p' I StmtOut In' Out}
    (g : I × In'.Data → J × In.Data)
    (decides : ∀ x tr tr', HEq tr tr' → V'.decisionOn x tr' = V.decisionOn (g x) tr)
    (hW : HEq (fun x => W (g x)) W')
    {relIn : (x : J × In.Data) → WitIn x → Prop}
    {relOut : (x : J × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop}
    {relIn' : (x : I × In'.Data) → WitIn (g x) → Prop}
    {relOut' : (x : I × In'.Data) → (tr : OracleTranscript p') →
      OracleVerifier.Output StmtOut Out → W' x tr → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {draw' : QueryImpl (challengeSpec oracleRoles p') ProbComp} (hdraw : HEq draw draw')
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞} {ε' : ChallengeNode oracleRoles p' → ℝ≥0∞}
    (sound : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε)
    (hin : ∀ x w, relIn (g x) w → relIn' x w)
    (hout : ∀ x tr tr', HEq tr tr' → ∀ o w w', HEq w w' →
      relOut' x tr' o w' → relOut (g x) tr o w)
    (hε : ∀ c c', HEq c c' → ε c ≤ ε' c') :
    V'.rbrKnowledgeSoundnessUsing (WitIn := fun x => WitIn (g x)) relIn' relOut' draw' ε' := by
  subst h
  cases hW
  cases hdraw
  exact knowledgeSound_transport g (fun x tr => decides x tr tr HEq.rfl) sound hin
    (fun x tr o w valid => hout x tr tr HEq.rfl o w w HEq.rfl valid) fun c => hε c c HEq.rfl

/-- **Knowledge soundness along an equality of specs.** Let `V` run on the protocol spec `p` and
`V'` on `p'`, with `p = p'` as a theorem and `V`, `V'` equal along it (`hV`). If `V` is
round-by-round knowledge sound from `relIn` to `relOut` with the draw `draw` at the node errors
`ε`, then `V'` is sound from `relIn` to the same output relation read in `p'`, with the same draw
read in `p'`, at any node errors `ε'` that dominate `ε` node by node.

The conclusion has the form of the premise of `knowledgeSound_transport`, so a cast and a
transport compose in either order.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem knowledgeSound_cast (h : p = p') {WitIn : I × In.Data → Type}
    {W : I × In.Data → OracleTranscript p → Type} {W' : I × In.Data → OracleTranscript p' → Type}
    {V : OracleVerifier p I StmtOut In Out} {V' : OracleVerifier p' I StmtOut In Out}
    (hV : HEq V V') (hW : HEq W W') {relIn : (x : I × In.Data) → WitIn x → Prop}
    {relOut : (x : I × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop}
    {relOut' : (x : I × In.Data) → (tr : OracleTranscript p') →
      OracleVerifier.Output StmtOut Out → W' x tr → Prop} (hOut : HEq relOut relOut')
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {draw' : QueryImpl (challengeSpec oracleRoles p') ProbComp} (hdraw : HEq draw draw')
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞} {ε' : ChallengeNode oracleRoles p' → ℝ≥0∞}
    (hε : ∀ c c', HEq c c' → ε c ≤ ε' c')
    (sound : V.rbrKnowledgeSoundnessUsing relIn relOut draw ε) :
    V'.rbrKnowledgeSoundnessUsing relIn relOut' draw' ε' := by
  subst h
  cases hV
  cases hW
  cases hOut
  cases hdraw
  exact knowledgeSound_transport id (fun _ _ => rfl) sound (fun _ _ => id) (fun _ _ _ _ => id)
    fun c => hε c c HEq.rfl

/-- **Knowledge soundness along an equality of specs, with uniform challenges.** This is
`knowledgeSound_cast` for the uniform draws of `p` and `p'`. The two draws agree when the
evidence of uniform challenges on each side agrees along `p = p'` (`hu`). The evidence is data,
a sampler for each challenge type, so two evidences for equal specs need not agree, and `hu` is
a premise.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem knowledgeSound_cast_uniform (h : p = p') [u : Choreo.HasUniformChallenges p]
    [u' : Choreo.HasUniformChallenges p'] (hu : HEq u u') {WitIn : I × In.Data → Type}
    {W : I × In.Data → OracleTranscript p → Type} {W' : I × In.Data → OracleTranscript p' → Type}
    {V : OracleVerifier p I StmtOut In Out} {V' : OracleVerifier p' I StmtOut In Out}
    (hV : HEq V V') (hW : HEq W W') {relIn : (x : I × In.Data) → WitIn x → Prop}
    {relOut : (x : I × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output StmtOut Out → W x tr → Prop}
    {relOut' : (x : I × In.Data) → (tr : OracleTranscript p') →
      OracleVerifier.Output StmtOut Out → W' x tr → Prop} (hOut : HEq relOut relOut')
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞} {ε' : ChallengeNode oracleRoles p' → ℝ≥0∞}
    (hε : ∀ c c', HEq c c' → ε c ≤ ε' c')
    (sound : V.rbrKnowledgeSoundness relIn relOut ε) :
    V'.rbrKnowledgeSoundness relIn relOut' ε' := by
  refine knowledgeSound_cast h hV hW hOut ?_ hε sound
  subst h
  cases hu
  rfl

end BinaryJoltQed.Piop.Composition.Full.Transport
