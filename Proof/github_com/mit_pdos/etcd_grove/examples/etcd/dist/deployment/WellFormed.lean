/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/WellFormed.lean`: the cluster's check, then
the discovery service's. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.clusterWellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.DiscoveryOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

theorem WellFormed.wp_proof
    (wp_cluster : etcd_dist.clusterWellFormed.spec (GF := GF) (hG := hG))
    (wp_disc : etcd_dist.DiscoveryOk.spec (GF := GF) (hG := hG)) :
    etcd_dist.WellFormed.spec (GF := GF) (hG := hG) := by
  intro v d hfips
  wp_start as #Hd
  wp_auto
  wp_apply (wp_cluster v d hfips) $$ [] as %err %Herr
  · iframe #
  cases err with
  | ok ei =>
    repeat' (first
      | wp_if_destruct
      | wp_auto)
    iapply HΦ
    ipureintro; intro h; cases h
  | nil =>
    repeat' (first
      | wp_if_destruct
      | wp_auto)
    wp_apply (wp_disc v d hfips) $$ [] as %err2 %Herr2
    · iframe #
    (try wp_auto)
    iapply HΦ
    ipureintro; intro h
    exact ⟨Herr rfl, Herr2 h⟩

end proof

end etcd_dist
end EtcdGrove
end Perennial
