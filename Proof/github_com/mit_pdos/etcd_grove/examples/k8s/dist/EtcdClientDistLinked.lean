/-
Lean-first (no Rocq counterpart).

# The dist client's laws over the linked specs (K8-26)

`distEtcd_laws_law_holds`: `distEtcd_laws` (`EtcdClientDist.lean`) with the client's linked specs, over
GAP-1's `kvGetFuture.law` (a hypothesis until GAP-1's future half lands; `notes/k8s-dist-k8-scope.md`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EtcdClientDist
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.KvLinked
public import Proof.go_etcd_io.etcd.client.v3.kv__GetO
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProofMode Net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem distEtcd_laws_law_holds : distEtcd_laws.law (GF := GF) (hG := hG) := by
  intro h_get _ _ eps V Γ
  exact distEtcd_laws (fun {_} => kubernetes.Client.wp_GetKv h_get)
    (fun {_} => kubernetes.Client.wp_ListKv h_get)
    (fun {_} => kubernetes.Client.wp_OptimisticPutKv)
    (fun {_} => kubernetes.Client.wp_OptimisticDeleteKv)
    (EtcdGrove.kv.Get.wp_proofO client.v3.wp_NewOp client.v3.kv.wp_Do client.v3.wp_ContextError)
    client.v3.Client.wp_Endpoints client.v3.kv.wp_Txn
    client.v3.txn.wp_If client.v3.txn.wp_Then client.v3.txn.wp_Else client.v3.txn.wp_Commit eps V Γ

end linked

end k8s
end EtcdGrove
end Perennial
