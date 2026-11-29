/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the deployment's composite literal evaluates

`deploymentLit d` (`TopLevelDefs.lean`), the Go composite literal every k8s machine's boot program
evaluates, evaluates without panicking to a value `v` with `deploymentRepr v d` (`DeploymentDefs.lean`):
the cluster's literal by etcd-dist's `wp_deploymentLit`, the address slices as etcd-dist's `Nodes`
elements (`wp_nodesLitE`). K12 step S3.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentLit

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s

section lit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : dist.Assumptions]

/-- **The deployment's literal evaluates**: `deploymentLit d` evaluates, without panicking, to a Go
value holding `d` (`deploymentRepr`, persistent). -/
theorem wp_deploymentLit {s : Stuckness} {E : CoPset} (d : Deployment) (Φ : val → IProp GF) :
    iprop(∀ v : dist.Deployment, deploymentRepr v d -∗ Φ #v) ⊢
      WP (deploymentLit d) @ s; E {{ Φ }} := by
  iintro HΦ
  simp only [deploymentLit]
  wp_pures
  wp_bind (etcd_dist.deploymentLit d.cluster)
  iapply (etcd_dist.wp_deploymentLit d.cluster)
  iintro %cv #Hc
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun n => Val #n)
    (fun n v => iprop(⌜v = id n⌝)) (fun n Ψ' => by iintro H'; wp_pures; iapply H'; ipureintro; rfl) d.storeAddrs)
  iintro %ssl %vs Hs Hvs
  ihave %Hvs := bigSepL2_eq_map id d.storeAddrs vs $$ Hvs
  rw [List.map_id] at Hvs
  subst Hvs
  imod (ownSlice_persist _ _ _) $$ Hs with Hs
  wp_pures
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.string))))
    (Val (LiteralValueV _)))
  iapply (wp_sliceLit_exprs (V := GoString) (t := go.string) (fun n => Val #n)
    (fun n v => iprop(⌜v = id n⌝)) (fun n Ψ' => by iintro H'; wp_pures; iapply H'; ipureintro; rfl) d.compAddrs)
  iintro %csl %vs Hcs Hvs
  ihave %Hvs := bigSepL2_eq_map id d.compAddrs vs $$ Hvs
  rw [List.map_id] at Hvs
  subst Hvs
  imod (ownSlice_persist _ _ _) $$ Hcs with Hcs
  wp_pures
  iapply HΦ
  iunfold deploymentRepr
  simp only [Workload.val]
  iframe
  iexact Hc

end lit

end k8s_dist
end EtcdGrove
end Perennial
