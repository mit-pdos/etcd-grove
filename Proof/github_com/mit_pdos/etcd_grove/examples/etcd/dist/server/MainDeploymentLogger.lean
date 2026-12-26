/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/MainDeploymentLogger.lean` (N5).
Lean-first (no Rocq counterpart).

`MainDeploymentLogger(d, i, lg)`: `deployment.WellFormed(d)` first (`WellFormed.spec`: `nil` only for a well-formed
deployment); on its error, or `i` out of range, it returns. Else the deployment is well formed (at most `typed.maxMembers` members,
so `i` fits), member `i`'s share applies, and it runs `ConfigOf(d, i)` by `MainLogger` or by `EtcdMain`. The second is a named hypothesis, not proved
(`EtcdMain.atShare.law`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ConfigOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentRun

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

theorem MainDeploymentLogger.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_ConfigOf : ConfigOf.spec (GF := GF) (hG := hG))
    (wp_MainLogger : MainLogger.spec (GF := GF) (hG := hG))
    (wp_EtcdMain : EtcdMain.atShare.law (GF := GF) (hG := hG)) :
    MainDeploymentLogger.spec (GF := GF) (hG := hG) := by
  intro CS π TB RB v d i m lg ps ctxs boot lm g σ0 Hm Hfips Hmux Hbf Hbgo Hrun HLv Hbuq Hrf Hdbo Hms
  wp_start_folded as ⟨#Hzlg, Htok, #Hrepr, #Hvoff, Hown, Hwa, Hshare⟩
  -- `MainDeploymentLogger.wp_proofRunR` at the start's share
  wp_apply (MainDeploymentLogger.wp_proofRunR wp_WellFormed wp_ConfigOf
      iprop(⌜EtcdVerifyOff⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir m.name) ∗
        ∃ c : ClusterNames, authExpiryCap d.cfg.auth c.γk ∗ memberShareD (G := hG.goose_globalGS) c lm d ps ctxs boot i)
      g σ0 v d i m lg Hm Hfips
      (fun cv Hd => by
        iintro %Φ ⟨Hpk, Hz, Ht, Hc, Ho, Hv, H⟩ HΦ
        iapply (wp_MainLogger cv lg d i m ps ctxs boot lm Hd Hm Hfips Hmux Hbf Hbgo Hrun HLv Hbuq Hrf Hdbo Hms) $$ [Hpk Hz Ht Hc Ho Hv H] HΦ
        iframe)
      (fun cv Hd => wp_EtcdMain cv d i m ps ctxs boot lm g σ0 Hd Hm Hfips Hmux Hbf Hbgo Hrun HLv Hbuq Hrf
        Hdbo Hms)) $$ [Htok Hown Hwa Hshare]
  · iframe; iframe #
    iintro %Hd
    iapply Hshare $$ %Hd
  iapply HΦ; itrivial

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
