/- Lean-first (no Rocq counterpart).

# epaxos: the deployment's composite literal evaluates

`deploymentLit d` (the statement file), the Go composite literal every machine's program evaluates,
evaluates without panicking to a value `v` with `deployRepr v d` (`DeployRepr.lean`). As vr's
`DeploymentLit.lean`, over the slice literals of expressions of `Proof/SliceLit.lean`.
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.DeployRepr
public import Proof.SliceLit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace epaxos_dist

open github_com.imdea_software.swiftpaxos_epaxos.examples

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : epaxosnet.Assumptions]

theorem wp_strLitE {s : Stuckness} {E : CoPset} (a : GoString) (Ψ : val → IProp GF) :
    iprop(∀ v : GoString, ⌜v = id a⌝ -∗ Ψ #v) ⊢ WP (Val #a) @ s; E {{ Ψ }} := by
  iintro H
  wp_pures
  iapply H
  ipureintro; rfl

/-- **The deployment's literal evaluates**: `deploymentLit d` evaluates, without panicking, to a Go
value holding `d` (`deployRepr`, persistent). -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : epaxosnet.Deployment, deployRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun a : GoString => Val #a)
    (fun a v => iprop(⌜v = id a⌝)) (fun a Ψ => wp_strLitE a Ψ) d.replicas)
  iintro %rsl %rvs Hr Hrvs
  ihave %Hrvs := bigSepL2_eq_map id d.replicas rvs $$ Hrvs
  rw [List.map_id] at Hrvs
  subst Hrvs
  imod (ownSlice_persist _ _ _) $$ Hr with Hr
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun a : GoString => Val #a)
    (fun a v => iprop(⌜v = id a⌝)) (fun a Ψ => wp_strLitE a Ψ) d.clients)
  iintro %csl %cvs Hc Hcvs
  ihave %Hcvs := bigSepL2_eq_map id d.clients cvs $$ Hcvs
  rw [List.map_id] at Hcvs
  subst Hcvs
  imod (ownSlice_persist _ _ _) $$ Hc with Hc
  wp_pures
  iapply HΦ
  iunfold deployRepr
  iframe
  ipureintro
  rfl

end lit

end epaxos_dist

end Perennial
