/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/MainDeployment.lean` (N5).
Lean-first (no Rocq counterpart).

`MainDeployment(d, i)`: `MainDeploymentLogger(d, i, zap.NewNop())`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeployment
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentX
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLoggerX
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger
public import Spec.go_uber_org.zap.NewNop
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

theorem MainDeployment.wp_proof
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_MainDeploymentLogger : MainDeploymentLogger.spec (GF := GF) (hG := hG)) :
    MainDeployment.spec (GF := GF) (hG := hG) := by
  intro CS π TB RB v d i m ps ctxs boot lm Hm Hauth Hfips Hmux Hbf Hbgo Hrun HLv Hbuq Hrf Hdbo Hms
  wp_start_folded as ⟨Htok, #Hrepr, #Hvoff, Hwa, Hshare⟩
  -- `MainDeployment.wp_runR` at the start's resources
  wp_apply (MainDeployment.wp_runR wp_NewNop
      iprop(⌜EtcdVerifyOff⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir m.name) ∗
        (⌜d.WellFormed⌝ -∗ ∃ c : ClusterNames, memberShareD (G := hG.goose_globalGS) c lm d ps ctxs boot i))
      v d i
      (fun lg => wp_MainDeploymentLogger v d i m lg ps ctxs boot lm Hm Hauth Hfips Hmux Hbf Hbgo Hrun HLv Hbuq Hrf
        Hdbo Hms)) $$ [Htok Hwa Hshare]
  · iframe; iframe #
  iapply HΦ; itrivial


variable [ExtSemantics clockExt] in
/-- **`MainDeployment.wp_proof` at a no-expiry condition `NX` and cap `cap`** (`MainDeployment.specX`). -/
theorem MainDeployment.wp_proofX
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_MainDeploymentLogger : MainDeploymentLogger.specX (GF := GF) (hG := hG)) :
    MainDeployment.specX (GF := GF) (hG := hG) := by
  intro NX cap CS π TB RB v d i m ps ctxs boot lm Hm Hauth HNX Hfips Hmux Hbf Hbgo Hrun HLv Hbuq Hrf Hdbo Hms
  wp_start_folded as ⟨Htok, #Hrepr, #Hvoff, Hwa, Hshare⟩
  -- `MainDeployment.wp_runR` at the start's resources
  wp_apply (MainDeployment.wp_runR wp_NewNop
      iprop(⌜EtcdVerifyOff⌝ ∗ memberAreasFresh (GF := GF) (memberDataDir m.name) ∗
        (⌜d.WellFormed⌝ -∗ ∃ c : ClusterNames, memberShareD (G := hG.goose_globalGS) c lm d ps ctxs boot i cap))
      v d i
      (fun lg => @wp_MainDeploymentLogger NX cap _ _ _ _ v d i m lg ps ctxs boot lm Hm Hauth HNX Hfips Hmux Hbf Hbgo Hrun HLv Hbuq Hrf
        Hdbo Hms)) $$ [Htok Hwa Hshare]
  · iframe; iframe #
  iapply HΦ; itrivial

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end
