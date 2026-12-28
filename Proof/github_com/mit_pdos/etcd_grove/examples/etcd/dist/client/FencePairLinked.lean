/- Link the Locks handoff check with the distributed transaction and mutex proofs. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.fencePair__check
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.CallDistLinked
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceTxnLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Net concurrency

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
variable [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem fencePair.wp_check : fencePair.check.spec (GF := GF) (hG := hG) :=
  fencePair.check.wp_proof (GF := GF) (hG := hG) sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    (etcd_txnlin.client_Txn_dist_law_holds client.v3.kv.wp_Txn)
    client.v3.wp_OpGet wp_fence_If wp_fence_Then wp_fence_Commit

end Perennial.EtcdGrove.etcd_dist_client

#print axioms Perennial.EtcdGrove.etcd_dist_client.fencePair.wp_check
