/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the orchestrator's and the client machine's entry points, linked (K12 S8, K12b-34,
`notes/k8s-dist-k12-scope.md`)

`wp_Orchestrator : Orchestrator.spec cO` (`Orchestrator`, `MainDeployment`, `MainReady`, K12a S4's proofs, over
`dist`'s `WellFormed`, etcd-dist's `Deployment.Endpoints`, `AwaitCluster` over its callees' linked proofs, and the
linked arms `wp_RunStore` (`RunStoreLinked`) and `wp_RunCompactor` (`NodeLinked`)), and `wp_NodeDeployment :
NodeDeployment.spec sN cN` (`NodeDeployment`, `NodeMain` over `wp_StoreNode`/`wp_CompactorNode`, `NodeLinked`), each at
the shares `cO`, `sN`, `cN` that `k8s_startG` produces. No hypothesis.
-/
module

public import Proof.io.fs.FileMode__String
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunStoreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.MainReady
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.MainDeployment
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Orchestrator
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeMain
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeDeployment
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Deployment__Node
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.WellFormed
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.AddrCount
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.NodeCount
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.storeClients
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitCluster
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.context.WithTimeoutBackground
public import Proof.fmt.ErrorfStrs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Net

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [NaInvG GF]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
variable [k8s3_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [ks_sem : k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [dist_client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [ctx_sem : _root_.Perennial.context.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [perclient_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions]

/-- `dist.WellFormed`, linked. -/
theorem wp_WellFormedK : WellFormed.spec (GF := GF) (hG := hG) :=
  WellFormed.wp_proof etcd_dist.wp_WellFormed etcd_dist.wp_AddrOk
    (AddrCount.wp_proof storeClients.wp_proof NodeCount.wp_proof)
    (_root_.Perennial.EtcdGrove.fmt.ErrorfStrs.wp_proof fs.FileMode.String.wp_proof)

/-- etcd-dist's `AwaitCluster`, linked. -/
theorem wp_AwaitCluster [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : etcd_dist_client.AwaitCluster.spec (GF := GF) (hG := hG) :=
  etcd_dist_client.AwaitCluster.wp_proof
    (etcd_dist_client.newClient.wp_proof zap.NewNop.wp_proof etcdstart.wp_NewClients)
    context.WithTimeoutBackground.wp_proof context.ErrAny.wp_proof client.v3.kv.wp_Get
    client.v3.Client.wp_Close time.Sleep.wp_proof

/-- **An orchestrator machine's entry point, linked** (at its share `cO`). -/
theorem wp_Orchestrator [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : Orchestrator.spec (GF := GF) (hG := hG) (cO (hG := hG)) :=
  Orchestrator.wp_proof _
    (MainDeployment.wp_proof _ wp_WellFormedK etcd_dist.Deployment.wp_Endpoints ended.wp_proof
      (MainReady.wp_proof _ (AddrCount.wp_proof storeClients.wp_proof NodeCount.wp_proof)
        storeClients.wp_proof ended.wp_proof wp_AwaitCluster wp_RunStore wp_RunCompactor))

/-- **A client machine's entry point, linked** (at its shares `sN`, `cN`). -/
theorem wp_NodeDeployment [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : NodeDeployment.spec (GF := GF) (hG := hG) (sN (hG := hG)) (cN (hG := hG)) :=
  NodeDeployment.wp_proof _ _ wp_WellFormedK etcd_dist.Deployment.wp_Endpoints
    (k8s_dist.Deployment.Node.wp_proof NodeCount.wp_proof)
    (NodeMain.wp_proof _ _ NodeCount.wp_proof (AddrCount.wp_proof storeClients.wp_proof NodeCount.wp_proof)
      wp_StoreNode wp_CompactorNode)

end linked

end k8s_dist
end EtcdGrove
end Perennial
