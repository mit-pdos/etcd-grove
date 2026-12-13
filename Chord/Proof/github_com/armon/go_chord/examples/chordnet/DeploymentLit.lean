/- Lean-first (no Rocq counterpart).

**The deployment's literal evaluates** (`deploymentLit d`, `TopLevelDefs.lean`): to a Go value
holding `d` (`deployRepr`, persistent), without panicking. As paxos's (`Paxos/.../DeploymentLit.lean`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.DeployDefs
public import Proof.SliceLit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace chord_dist

open github_com.armon.go_chord.examples

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : chordnet.Assumptions]

/-- See the file header. -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : chordnet.Deployment, deployRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun a => Val #a)
    (fun m v => iprop(⌜v = id m⌝)) (fun m Ψ => by
      iintro H
      wp_pures
      iapply H
      ipureintro; rfl) d.nodes)
  iintro %nsl %nvs Hn Hnvs
  ihave %Hnvs := bigSepL2_eq_map id d.nodes nvs $$ Hnvs
  rw [List.map_id] at Hnvs
  subst Hnvs
  imod (ownSlice_persist _ _ _) $$ Hn with Hn
  wp_pures
  iapply HΦ
  iunfold deployRepr
  iframe

end lit

end chord_dist

end Perennial
