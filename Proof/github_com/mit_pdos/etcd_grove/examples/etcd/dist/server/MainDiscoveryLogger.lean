/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/MainDiscoveryLogger.lean`, over `MainDeploymentLogger`'s spec at
the discovery service's cluster. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDiscoveryLogger
public import Spec.go_uber_org.zap.NewNop
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDiscoveryRun

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem MainDiscoveryLogger.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_DS : Deployment.DiscoveryService.spec (GF := GF) (hG := hG))
    (wp_MainDeploymentLogger : MainDeploymentLogger.spec (GF := GF) (hG := hG)) :
    MainDiscoveryLogger.spec (GF := GF) (hG := hG) := by
  intro CS π TB RB v d i m lg ps ctxs boot lm g σ0 Hm Hfips Hmux Hbf Hbgo Hrun HLv Hrf Hdbo Hms
  have h := MainDiscoveryLogger.wp_proofRunR (GF := GF) (hG := hG) wp_WellFormed wp_DS
      iprop(⌜EtcdVerifyOff (GF := GF)⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir m.name) ∗
        (⌜d.discoveryService.WellFormed⌝ -∗ ∃ c : ClusterNames, authExpiryCap false c.γk ∗
          memberShareD (G := hG.goose_globalGS) c lm d.discoveryService ps ctxs boot i))
      g σ0 v d i lg Hfips
      (fun v' _ => by
        iintro %Φ ⟨Hpk, Hz, Ht, Hd, Ho, Hv, H⟩ HΦ
        iapply (wp_MainDeploymentLogger v' d.discoveryService i m lg ps ctxs boot lm g σ0 Hm rfl Hfips Hmux Hbf Hbgo Hrun HLv Hrf Hdbo Hms) $$ [Hpk Hz Ht Hd Ho Hv H] HΦ
        iframe
        iExactEq H; rfl)
  wp_start_folded as ⟨#Hzlg, Htok, #Hrepr, #Hvoff, Hown, Hwa, Hshare⟩
  wp_apply h $$ [Htok Hown Hwa Hshare]
  · iframe; iframe #
  iapply HΦ; itrivial

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
