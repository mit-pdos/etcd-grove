/-
Lean-first (no Rocq counterpart).

The four `kubernetes.Client` calls over a client of one KV (`Client.*.specKv`, `KvDefs.lean`; k8s-dist
K8-24), linked: the optimistic calls closed (their callees are the package's `Link.lean`'s and the
client's `txn.Commit.spec`), `Get` and `List` over GAP-1's hypothesis `kvGetFuture.law` (the dist
`K`'s construction takes it, until GAP-1's packet decides how it is provided).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Link
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Client__GetKv
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Client__ListKv
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticPutKv
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Client__OptimisticDeleteKv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI go_etcd_io.etcd.client.v3.kubernetes

section links_hasLC
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.kubernetes.Assumptions]

theorem Client.wp_GetKv (h_get : kvGetFuture.law (GF := GF) (hG := hG)) :
    EtcdGrove.kubernetes.Client.Get.specKv (GF := GF) (hG := hG) :=
  EtcdGrove.kubernetes.Client.Get.wp_proofKv v3.wp_WithRev v3.wp_WithLimit h_get

theorem Client.wp_ListKv (h_get : kvGetFuture.law (GF := GF) (hG := hG)) :
    EtcdGrove.kubernetes.Client.List.specKv (GF := GF) (hG := hG) :=
  EtcdGrove.kubernetes.Client.List.wp_proofKv v3.wp_WithRev v3.wp_WithLimit v3.wp_WithRange
    v3.wp_GetPrefixRangeEnd h_get

theorem Client.wp_OptimisticDeleteKv :
    EtcdGrove.kubernetes.Client.OptimisticDelete.specKv (GF := GF) (hG := hG) :=
  EtcdGrove.kubernetes.Client.OptimisticDelete.wp_proofKv v3.wp_OpDelete v3.wp_OpGet v3.wp_ModRevision
    v3.wp_Compare wp_kvFromTxnResponse client.v3.kv.wp_Txn client.v3.txn.wp_If client.v3.txn.wp_Then
    client.v3.txn.wp_Else client.v3.txn.wp_Commit

theorem Client.wp_OptimisticPutKv :
    EtcdGrove.kubernetes.Client.OptimisticPut.specKv (GF := GF) (hG := hG) :=
  EtcdGrove.kubernetes.Client.OptimisticPut.wp_proofKv v3.wp_WithLease v3.wp_OpPut v3.wp_OpGet
    v3.wp_ModRevision v3.wp_Compare wp_kvFromTxnResponse client.v3.kv.wp_Txn client.v3.txn.wp_If
    client.v3.txn.wp_Then client.v3.txn.wp_Else client.v3.txn.wp_Commit

end links_hasLC

end kubernetes
end EtcdGrove
end Perennial
