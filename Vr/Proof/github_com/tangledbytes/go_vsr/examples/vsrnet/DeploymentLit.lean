/- Lean-first (no Rocq counterpart).

# vr: the deployment's composite literal evaluates

`deploymentLit d` (the statement file), the Go composite literal every machine's program evaluates,
evaluates without panicking to a value `v` with `deployRepr v d` (`DeployRepr.lean`). As hraft's
`DeploymentLit.lean`, over the slice literals of expressions of `Proof/SliceLit.lean`.
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployRepr
public import Proof.SliceLit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace vr_dist

open github_com.tangledbytes.go_vsr.examples

section exprs
variable [GooseExts] [GoGlobalContext]

/-- A server's struct literal (`deploymentLit`'s element of `Servers`). -/
abbrev srvLitE (m : ServerAddrs) : Expr :=
  App (Val (GoInstruction (CompositeLiteral vsrnet.ServerAddrs.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"VSR")) (ElementExpression go.string (Val #m.vsr)),
     KeyedElement (some (KeyField go!"Conf")) (ElementExpression go.string (Val #m.conf))])

/-- A client's struct literal (`deploymentLit`'s element of `Clients`). -/
abbrev cliLitE (m : ClientAddrs) : Expr :=
  App (Val (GoInstruction (CompositeLiteral vsrnet.ClientAddrs.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"Serve")) (ElementExpression go.string (Val #m.serve)),
     KeyedElement (some (KeyField go!"Conf")) (ElementExpression go.string (Val #m.conf)),
     KeyedElement (some (KeyField go!"VSR")) (ElementExpression go.string (Val #m.vsr))])

end exprs

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : vsrnet.Assumptions]

theorem wp_srvLitE {s : Stuckness} {E : CoPset} (m : ServerAddrs) (Ψ : val → IProp GF) :
    iprop(∀ v : vsrnet.ServerAddrs, ⌜v = m.val⌝ -∗ Ψ #v) ⊢ WP (srvLitE m) @ s; E {{ Ψ }} := by
  iintro H
  unfold srvLitE
  wp_pures
  iapply H
  ipureintro; rfl

theorem wp_cliLitE {s : Stuckness} {E : CoPset} (m : ClientAddrs) (Ψ : val → IProp GF) :
    iprop(∀ v : vsrnet.ClientAddrs, ⌜v = m.val⌝ -∗ Ψ #v) ⊢ WP (cliLitE m) @ s; E {{ Ψ }} := by
  iintro H
  unfold cliLitE
  wp_pures
  iapply H
  ipureintro; rfl

/-- **The deployment's literal evaluates**: `deploymentLit d` evaluates, without panicking, to a Go
value holding `d` (`deployRepr`, persistent). -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : vsrnet.Deployment, deployRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType vsrnet.ServerAddrs.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := vsrnet.ServerAddrs) (t := vsrnet.ServerAddrs.ty) srvLitE
    (fun m v => iprop(⌜v = m.val⌝)) (fun m Ψ => wp_srvLitE m Ψ) d.servers)
  iintro %msl %mvs Hm Hmvs
  ihave %Hmvs := bigSepL2_eq_map ServerAddrs.val d.servers mvs $$ Hmvs
  subst Hmvs
  imod (ownSlice_persist _ _ _) $$ Hm with Hm
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType vsrnet.ClientAddrs.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := vsrnet.ClientAddrs) (t := vsrnet.ClientAddrs.ty) cliLitE
    (fun m v => iprop(⌜v = m.val⌝)) (fun m Ψ => wp_cliLitE m Ψ) d.clients)
  iintro %csl %cvs Hc Hcvs
  ihave %Hcvs := bigSepL2_eq_map ClientAddrs.val d.clients cvs $$ Hcvs
  subst Hcvs
  imod (ownSlice_persist _ _ _) $$ Hc with Hc
  wp_pures
  iapply HΦ
  iunfold deployRepr
  iframe

end lit

end vr_dist

end Perennial
