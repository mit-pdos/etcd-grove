/- Lean-first (no Rocq counterpart).

# vr: the deployment's composite literal evaluates

`deploymentLit d` (the statement file), the Go composite literal every machine's program evaluates,
evaluates without panicking to a value `v` with `deployRepr v d` (`DeployRepr.lean`). As hraft's
`DeploymentLit.lean`, over the slice literals of expressions of `Proof/SliceLit.lean`.
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeployRepr
public import Proof.SliceLit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace craq_dist

open github_com.despreston.go_craq.examples

section exprs
variable [GooseExts] [GoGlobalContext]

/-- A chain machine's struct literal (`deploymentLit`'s element of `Nodes`). -/
abbrev nodeLitE (m : NodeAddrs) : Expr :=
  App (Val (GoInstruction (CompositeLiteral craqnet.NodeAddrs.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"RPC")) (ElementExpression go.string (Val #m.rpc)),
     KeyedElement (some (KeyField go!"Conf")) (ElementExpression go.string (Val #m.conf))])

/-- A client's struct literal (`deploymentLit`'s element of `Clients`). -/
abbrev cliLitE (m : ClientAddrs) : Expr :=
  App (Val (GoInstruction (CompositeLiteral craqnet.ClientAddrs.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"Serve")) (ElementExpression go.string (Val #m.serve)),
     KeyedElement (some (KeyField go!"Conf")) (ElementExpression go.string (Val #m.conf))])

end exprs

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : craqnet.Assumptions]

theorem wp_nodeLitE {s : Stuckness} {E : CoPset} (m : NodeAddrs) (Ψ : val → IProp GF) :
    iprop(∀ v : craqnet.NodeAddrs, ⌜v = m.val⌝ -∗ Ψ #v) ⊢ WP (nodeLitE m) @ s; E {{ Ψ }} := by
  iintro H
  unfold nodeLitE
  wp_pures
  iapply H
  ipureintro; rfl

theorem wp_cliLitE {s : Stuckness} {E : CoPset} (m : ClientAddrs) (Ψ : val → IProp GF) :
    iprop(∀ v : craqnet.ClientAddrs, ⌜v = m.val⌝ -∗ Ψ #v) ⊢ WP (cliLitE m) @ s; E {{ Ψ }} := by
  iintro H
  unfold cliLitE
  wp_pures
  iapply H
  ipureintro; rfl

/-- **The deployment's literal evaluates**: `deploymentLit d` evaluates, without panicking, to a Go
value holding `d` (`deployRepr`, persistent). -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : craqnet.Deployment, deployRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType craqnet.NodeAddrs.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := craqnet.NodeAddrs) (t := craqnet.NodeAddrs.ty) nodeLitE
    (fun m v => iprop(⌜v = m.val⌝)) (fun m Ψ => wp_nodeLitE m Ψ) d.nodes)
  iintro %msl %mvs Hm Hmvs
  ihave %Hmvs := bigSepL2_eq_map NodeAddrs.val d.nodes mvs $$ Hmvs
  subst Hmvs
  imod (ownSlice_persist _ _ _) $$ Hm with Hm
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType craqnet.ClientAddrs.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := craqnet.ClientAddrs) (t := craqnet.ClientAddrs.ty) cliLitE
    (fun m v => iprop(⌜v = m.val⌝)) (fun m Ψ => wp_cliLitE m Ψ) d.clients)
  iintro %csl %cvs Hc Hcvs
  ihave %Hcvs := bigSepL2_eq_map ClientAddrs.val d.clients cvs $$ Hcvs
  subst Hcvs
  imod (ownSlice_persist _ _ _) $$ Hc with Hc
  wp_pures
  iapply HΦ
  iunfold deployRepr
  isplitr
  · ipureintro; rfl
  iframe

end lit

end craq_dist

end Perennial
