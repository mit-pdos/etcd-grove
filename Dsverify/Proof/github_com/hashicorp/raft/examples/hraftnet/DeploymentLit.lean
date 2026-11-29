/- Lean-first (no Rocq counterpart).

# The hraft kit: the deployment's composite literal evaluates

`deploymentLit d` (`TopLevelDefs.lean`), the Go composite literal every machine's program evaluates
(notes/dsv-hraft.md, "The deployment"), evaluates without panicking to a value `v` with
`deployRepr v d` (`DeployDefs.lean`). As etcd/dist's `DeploymentLit.lean`, over the slice literals of
expressions of `Proof/SliceLit.lean`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.DeployDefs
public import Proof.SliceLit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace hraft_dist

open github_com.hashicorp.raft.examples

section exprs
variable [GooseExts] [GoGlobalContext]

/-- A member's struct literal (`deploymentLit`'s element of `Servers`). -/
abbrev memberLitE (m : Member) : Expr :=
  App (Val (GoInstruction (CompositeLiteral hraftnet.Member.ty))) (LiteralValue
    [KeyedElement (some (KeyField go!"RPC")) (ElementExpression go.string (Val #m.rpc)),
     KeyedElement (some (KeyField go!"Conf")) (ElementExpression go.string (Val #m.conf))])

end exprs

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : hraftnet.Assumptions]

/-- A member's struct literal evaluates to its Go value. -/
theorem wp_memberLitE {s : Stuckness} {E : CoPset} (m : Member) (Ψ : val → IProp GF) :
    iprop(∀ v : hraftnet.Member, ⌜v = m.val⌝ -∗ Ψ #v) ⊢ WP (memberLitE m) @ s; E {{ Ψ }} := by
  iintro H
  unfold memberLitE
  wp_pures
  iapply H
  ipureintro; rfl

/-- **The deployment's literal evaluates**: `deploymentLit d` evaluates, without panicking, to a Go
value holding `d` (`deployRepr`, persistent). -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : hraftnet.Deployment, deployRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  -- `Servers`
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType hraftnet.Member.ty))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := hraftnet.Member) (t := hraftnet.Member.ty) memberLitE
    (fun m v => iprop(⌜v = m.val⌝)) (fun m Ψ => wp_memberLitE m Ψ) d.servers)
  iintro %msl %mvs Hm Hmvs
  ihave %Hmvs := bigSepL2_eq_map Member.val d.servers mvs $$ Hmvs
  subst Hmvs
  imod (ownSlice_persist _ _ _) $$ Hm with Hm
  wp_pures
  -- `Clients`
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun a => Val #a)
    (fun a v => iprop(⌜v = id a⌝)) (fun a Ψ' => by iintro H'; wp_pures; iapply H'; ipureintro; rfl)
    d.clients)
  iintro %csl %cvs Hc Hcvs
  ihave %Hcvs := bigSepL2_eq_map id d.clients cvs $$ Hcvs
  rw [List.map_id] at Hcvs
  subst Hcvs
  imod (ownSlice_persist _ _ _) $$ Hc with Hc
  wp_pures
  iapply HΦ
  iunfold deployRepr
  iframe

end lit

end hraft_dist

end Perennial
