/-
Lean-first (no Rocq counterpart).

# The kube workload of `examples/etcd/dist/client`, linked

`RunKube.wp_proof` and its functions' at their callees' linked results: the Kubernetes client's (`kubernetes/Link.lean`),
the clientv3 transaction's and get's (`client/v3/Link.lean`). No axiom of its own.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeValue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeRefused
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeTally__record
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.kubeCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunKube
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.EtcdClientDistLinked
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__GetModRevision
public import Proof.go_uber_org.zap.NewNop
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Perennial.Proof.context.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.sync.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Proof.strconv.Itoa

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net
open etcd_dist

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- **kube's `kubeValue`, linked.** -/
theorem wp_kubeValue : kubeValue.spec (GF := GF) (hG := hG) := kubeValue.wp_proof strconv.wp_Atoi

/-- **kube's step, linked.** -/
theorem wp_kubeStep [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    kubeStep.spec (GF := GF) (hG := hG) :=
  kubeStep.wp_proof wp_kubeValue kubeRefused.wp_proof
    (kubeTally.record.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock)
    (kubeAt.wp_proof wp_kubeValue kubernetes.kvGetFuture_law_holds kubernetes.Client.wp_GetV)
    (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64) mvccpb.KeyValue.GetModRevision.wp_proof
    EtcdGrove.strconv.Itoa.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    kubernetes.kvGetFuture_law_holds kubernetes.Client.wp_GetV kubernetes.Client.wp_OptimisticPutV
    kubernetes.Client.wp_OptimisticDeleteV client.v3.kv.wp_Txn client.v3.txn.wp_If client.v3.txn.wp_Then
    client.v3.txn.wp_Else client.v3.txn.wp_Commit

/-- **kube's check, linked.** -/
theorem wp_kubeCheck [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    kubeCheck.spec (GF := GF) (hG := hG) :=
  kubeCheck.wp_proof wp_kubeValue mirrorOf.wp_proof (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64)
    context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny kubernetes.kvGetFuture_law_holds
    kubernetes.Client.wp_ListV kubernetes.Client.wp_CountV kubernetes.Client.wp_GetV

/-- **kube's orchestrator, linked.** -/
theorem wp_RunKube [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    RunKube.spec (GF := GF) (hG := hG) :=
  RunKube.wp_proof Rotate.wp_proof wp_kubeStep wp_kubeCheck ended.wp_proof kubernetes.wp_New
    zap.NewNop.wp_proof EtcdGrove.etcdstart.grpc.wp_WithNoProxy client.v3.Client.wp_Close EtcdGrove.strconv.Itoa.wp_proof

end linked

end etcd_dist_client
end EtcdGrove
end Perennial
