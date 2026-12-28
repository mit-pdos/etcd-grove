/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/Deployment__DiscoveryService.lean`: the
literal's members are `d`'s discovery members, its other slices nil. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment__DiscoveryService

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

theorem Deployment.DiscoveryService.wp_proof :
    etcd_dist.Deployment.DiscoveryService.spec (GF := GF) (hG := hG) := by
  intro v d
  wp_start as #Hd
  wp_auto
  ihave ⟨#Hds, %hdt⟩ := deploymentRepr_discovery v d $$ Hd
  iapply HΦ
  iunfold deploymentRepr
  simp only [etcd_dist.Deployment.discoveryService, List.map_nil]
  isplitr
  · iexact Hds
  isplitr
  · ipureintro; exact hdt
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  iexists []
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iapply ownSlice_nil
  ipureintro; first | trivial | rfl

end proof

end etcd_dist
end EtcdGrove
end Perennial
