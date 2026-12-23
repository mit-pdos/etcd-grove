/-
Lean-first (no Rocq counterpart).

# The dist client's laws over the linked specs (K8-26)

`distEtcd_laws_law_holds`: `distEtcd_laws` (`EtcdClientDist.lean`) with the client's linked specs (the
`kubernetes` calls' one specs `Client.wp_*V`, K8-61), GAP-1's `kvGetFuture.law` among them
(`kvGetFuture_law_holds`, K8-51, here since K8-61: `kvGetFuture.law_of_specG` at the client's linked
`kv.Get.specG`; `notes/k8s-dist-k8-scope.md`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EtcdClientDist
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Link
public import Proof.go_etcd_io.etcd.client.v3.LinkMembers
public import Proof.go_etcd_io.etcd.client.v3.kv__Get
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kubernetes

open Iris Iris.BI

section gap1
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- GAP-1's `kvGetFuture.law`, from the client's linked `kv.Get.specG` (K8-51; from `KvLinked.lean`,
K8-61). -/
theorem kvGetFuture_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : kvGetFuture.law (GF := GF) (hG := hG) :=
  kvGetFuture.law_of_specG client.v3.kv.wp_GetG

end gap1

end kubernetes

namespace k8s

open Iris Iris.BI Iris.ProofMode Net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem distEtcd_laws_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : distEtcd_laws.law (GF := GF) (hG := hG) := by
  intro _ _ eps V Γ
  exact distEtcd_laws (fun {_} => kubernetes.Client.wp_GetV)
    (fun {_} => kubernetes.Client.wp_ListV)
    (fun {_} => kubernetes.Client.wp_OptimisticPutV)
    (fun {_} => kubernetes.Client.wp_OptimisticDeleteV)
    kubernetes.kvGetFuture_law_holds
    (EtcdGrove.kv.Get.wp_proofO client.v3.wp_NewOp client.v3.kv.wp_Do client.v3.wp_ContextError)
    client.v3.Client.wp_Endpoints client.v3.kv.wp_Txn
    client.v3.txn.wp_If client.v3.txn.wp_Then client.v3.txn.wp_Else client.v3.txn.wp_Commit eps V Γ

end linked

end k8s
end EtcdGrove
end Perennial
