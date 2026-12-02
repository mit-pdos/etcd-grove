/- Lean-first (no Rocq counterpart).

# paxos: the deployment's composite literal evaluates

`deploymentLit d` (the statement file), the Go composite literal every machine's program evaluates,
evaluates without panicking to a value `v` with `deployRepr v d` (`DeployRepr.lean`). As hraft's
`DeploymentLit.lean`, over the slice literals of expressions of `Proof/SliceLit.lean`.
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeployRepr
public import Proof.SliceLit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace paxos_dist

open github_com.xiang90.paxos.examples

section exprs
variable [GooseExts] [GoGlobalContext]

/-- An address literal (`deploymentLit`'s element of `Acceptors` and `Learners`). -/
abbrev strLitE (a : GoString) : Expr := Val #a

/-- A client's struct literal (`deploymentLit`'s element of `Clients`). -/
abbrev cliLitE (m : ClientAddrs) : Expr :=
  App (Val (GoInstruction (CompositeLiteral paxosnet.ClientAddrs.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"Paxos")) (ElementExpression go.string (Val #m.paxos)),
     KeyedElement (some (KeyField go!"Serve")) (ElementExpression go.string (Val #m.serve))])

end exprs

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : paxosnet.Assumptions]

theorem wp_strLitE {s : Stuckness} {E : CoPset} (a : GoString) (Ψ : val → IProp GF) :
    iprop(∀ v : GoString, ⌜v = id a⌝ -∗ Ψ #v) ⊢ WP (strLitE a) @ s; E {{ Ψ }} := by
  iintro H
  unfold strLitE
  wp_pures
  iapply H
  ipureintro; rfl

theorem wp_cliLitE {s : Stuckness} {E : CoPset} (m : ClientAddrs) (Ψ : val → IProp GF) :
    iprop(∀ v : paxosnet.ClientAddrs, ⌜v = m.val⌝ -∗ Ψ #v) ⊢ WP (cliLitE m) @ s; E {{ Ψ }} := by
  iintro H
  unfold cliLitE
  wp_pures
  iapply H
  ipureintro; rfl

/-- **The deployment's literal evaluates**: `deploymentLit d` evaluates, without panicking, to a Go
value holding `d` (`deployRepr`, persistent). -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : paxosnet.Deployment, deployRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) strLitE
    (fun m v => iprop(⌜v = id m⌝)) (fun m Ψ => wp_strLitE m Ψ) d.acceptors)
  iintro %asl %avs Ha Havs
  ihave %Havs := bigSepL2_eq_map id d.acceptors avs $$ Havs
  rw [List.map_id] at Havs
  subst Havs
  imod (ownSlice_persist _ _ _) $$ Ha with Ha
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) strLitE
    (fun m v => iprop(⌜v = id m⌝)) (fun m Ψ => wp_strLitE m Ψ) d.learners)
  iintro %lsl %lvs Hl Hlvs
  ihave %Hlvs := bigSepL2_eq_map id d.learners lvs $$ Hlvs
  rw [List.map_id] at Hlvs
  subst Hlvs
  imod (ownSlice_persist _ _ _) $$ Hl with Hl
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType paxosnet.ClientAddrs.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := paxosnet.ClientAddrs) (t := paxosnet.ClientAddrs.ty) cliLitE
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

end paxos_dist

end Perennial
