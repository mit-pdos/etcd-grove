/- Link the two checks with the concurrency client methods. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.FencePairLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.contend
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Link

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
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem wp_contend : contend.spec (GF := GF) (hG := hG) :=
  contend.wp_proof (GF := GF) (hG := hG)
    (by intro em; exact wp_NewMutex) (by intro em; exact Mutex.wp_Lock)
    (by intro em; exact Mutex.wp_Key) (by intro em; exact Mutex.wp_IsOwner)
    (by intro em; exact Mutex.wp_Unlock) (by intro em; exact Session.wp_Client)
    (by intro em; exact wp_NewElection) (by intro em; exact Election.wp_Campaign)
    (by intro em; exact Election.wp_Key) (by intro em; exact Election.wp_Rev)
    (by intro em; exact Election.wp_Resign) (by intro em; exact v3.wp_CreateRevision)
    (by intro em; exact v3.wp_Compare) fencePair.wp_check

end Perennial.EtcdGrove.etcd_dist_client

#print axioms Perennial.EtcdGrove.etcd_dist_client.wp_contend
