/-
Proof of `newClient.spec`: `zap.NewNop()`, then `etcdstart.NewClients`.
Lean-first (no Rocq counterpart); #50 N9b (`notes/etcd-dist-n9b.md`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.go_uber_org.zap.NewNop
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The wrapper forwards the whole result of `NewClients` unchanged. -/
private theorem newClient.wp_proofAt
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (eps : GoSlice) (addrs : List GoString) (Q : Loc → GoInterface → IProp GF)
    (wp_NewClients : ∀ lg : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗ tracingOff ∗
          levelTok 0 ∗ (zapLoggerOk lg ∗ eps ↦*□ addrs) }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NewClients))
          (Val #eps)) (Val #lg))
      {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ Q cl err }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
        levelTok 0 ∗ eps ↦*□ addrs }}
      (App (Val (@! client.newClient)) (Val #eps))
    {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗ Q cl err }} := by
  wp_start as ⟨Hlt, #Heps⟩
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_NewNop as %lg #Hlg
  (try wp_auto)
  -- (#102) nobody stores to grpc's `EnableTracing` any more: the package's fact
  ihave #Htracing : tracingOff (GF := GF) $$ []
  · iapply _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.tracingOff_of_init
    iPkgInit
  wp_apply (wp_NewClients lg) $$ [$Hlt] as %cl %err ⟨Hlt, Hres⟩
  · iframe #
  (try wp_auto)
  iapply HΦ
  iframe Hlt Hres

theorem newClient.wp_proof
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.spec (GF := GF) (hG := hG)) :
    newClient.spec (GF := GF) (hG := hG) := by
  intro eps addrs V Htb Hpl
  exact newClient.wp_proofAt wp_NewNop eps addrs _ (fun lg => wp_NewClients eps addrs lg V Htb Hpl)

theorem newClient.wp_proofMaint
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.maintSpec (GF := GF) (hG := hG)) :
    newClient.maintSpec (GF := GF) (hG := hG) := by
  intro eps ep V Htb Hpl Hp
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Htb⟩
  exact newClient.wp_proofAt wp_NewNop eps [ep] _ (fun lg => wp_NewClients eps ep lg V Hpl Hp)

theorem newClient.wp_proofRemote
    (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG))
    (wp_NewClients : etcdstart.NewClients.remoteSpec (GF := GF) (hG := hG)) :
    newClient.remoteSpec (GF := GF) (hG := hG) := by
  intro eps addrs V Htb Hpl
  exact newClient.wp_proofAt wp_NewNop eps addrs _ (fun lg => wp_NewClients eps addrs lg V Htb Hpl)

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
