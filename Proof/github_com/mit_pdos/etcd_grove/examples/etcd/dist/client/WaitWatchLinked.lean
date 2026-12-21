/- The same final-Get guarantee for a contender using the distributed watcher. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WaitWatch
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Net concurrency client

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem wp_waitDeletes_queue (γ : KMNames) :
    waitDeletes.specAt (GF := GF) (hG := hG) (EM := etcdModelOfKV γ) (queueClient γ) := by
  letI : EtcdModel GF := etcdModelOfKV γ
  exact waitDeletes.wp_proof_at (queueClient γ) (queueClient_kv γ)
    concurrency.v3.wp_WithLastCreate concurrency.v3.wp_WithMaxCreateRev
    (waitDelete_retry (waitDelete.wp_proof_onWatch concurrency.v3.wp_WithRev
      concurrency.v3.WatchResponse.wp_Err) γ)

end Perennial.EtcdGrove.etcd_dist_client

#print axioms Perennial.EtcdGrove.etcd_dist_client.wp_waitDeletes_queue
