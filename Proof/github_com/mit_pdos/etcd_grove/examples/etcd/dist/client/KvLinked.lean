/-
# `etcd/dist/client`: the kv dispatch, linked (N7-kv, M1; namespaced since etcd-grove#100)

The orchestrator machine's and the client machine's entry points (`clientProg`, `nodeProg`) of a `kv`-only
deployment, their callees' proofs linked:
- `wp_OrchestratorKv`: at `kvOrchRunPre` (the orchestrator's share at the namespaced store `kvSysNs`), over
  `RunKV` with `Orch` linked at any far-side state (`kvremote.wp_OrchS`, `wp_OrchNs`), the raw read of the
  cluster outside the namespace (`outsideNamespace`, `countRange`), `checked`, `ended`;
- `wp_NodeDeploymentKv`: at `kvNodePreNsL kvAll` (a client machine's share at the namespaced store), over the
  linked `NodeNS` (`kvremote.wp_NodeNS`); the plain `Node` arm is unreachable in a kv-only deployment (its
  precondition `False`).
The deployment's functions are `deployment`'s `Link`. No axiom and no `sorry` of its own.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainReady
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MainDeployment
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Orchestrator
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NodeMain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NodeDeployment
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsOrch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.countRange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.outsideNamespace
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Link
public import Proof.go_etcd_io.etcd.client.v3.WithRange
public import Proof.go_etcd_io.etcd.client.v3.WithCountOnly

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [NaInvG GF]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions] [_root_.Perennial.sort.Assumptions]
  [_root_.Perennial.crypto.sha1.Assumptions] [encoding.binary.Assumptions]

/-- **`Orch` at the namespaced store**, for some KV names (`kvOrchNsPre`), from `Orch` at any far-side state. -/
theorem wp_OrchNs [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [π : NetProtoGS] [ρ : RemoteGS] :
    Orch.specWith (GF := GF) (hG := hG) (kvOrchNsPre (GF := GF) (ρ := ρ)) := by
  intro nodes ns ops
  iintro %Φ ⟨#Hpkg, #Hn, Hpre⟩ HΦ
  iunfold kvOrchNsPre at Hpre
  icases Hpre with ⟨%γk, %γr, Hpre⟩
  iapply (EtcdGrove.kvremote.wp_OrchS (ρ := ρ) (kvSysNs (Gg := hG.goose_globalGS) γk γr gstOfNs)
      (fun st => inferInstance) nodes ns ops (W64 0)) $$ [Hpre] HΦ
  iframe #
  iframe

/-- **`RunKV`, linked**, at the orchestrator's share under the namespace. -/
theorem wp_RunKVNs [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [π : NetProtoGS] [ρ : RemoteGS] :
    RunKV.spec (GF := GF) (hG := hG) (kvOrchRunPre (GF := GF) (ρ := ρ)) :=
  RunKV.wp_proof _ _ (kvOrchRunPre_split (GF := GF) (ρ := ρ)) wp_OrchNs
    (outsideNamespace.wp_proof wp_newClientDist
      (countRange.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
        EtcdGrove.WithRange.wp_proof EtcdGrove.WithCountOnly.wp_proof EtcdGrove.client.v3.kv.wp_Get)
      client.v3.Client.wp_Close)
    checked.wp_proof ended.wp_proof

/-- **Workload `j`'s orchestrator machine of a `kv`-only deployment** (`Orchestrator.specKv` at
`kvOrchRunPre`). -/
theorem wp_OrchestratorKv [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [π : NetProtoGS] [ρ : RemoteGS] :
    Orchestrator.specKv (GF := GF) (hG := hG) (kvOrchRunPre (GF := GF) (ρ := ρ)) :=
  Orchestrator.wp_proofKv _
    (MainDeployment.wp_proofKv _ wp_WellFormed Deployment.wp_Endpoints Deployment.wp_HealthEndpoints Deployment.wp_Stops
      (MainReady.wp_proofKv _ wp_NodeCount wp_RunKVNs))

/-- `Node` from `False`: a kv-only deployment's client machines are `NodeNS` (`NodeMain`'s plain `Node` arm is
the cache workload's). -/
theorem wp_NodeFalse : Node.specWith (GF := GF) (hG := hG) (fun _ _ _ => iprop(False)) := by
  intro c addr eps epsL
  wp_start as ⟨-, %Hf⟩
  exact Hf.elim

/-- **The `n`-th client machine of a `kv`-only deployment** (`NodeDeployment.specKv` at `kvNodePreNsL kvAll`),
from `NodeNS`'s triple there. -/
theorem wp_NodeDeploymentKv [π : NetProtoGS] [ρ : RemoteGS]
    (hNodeNS : NodeNS.specWith (GF := GF) (hG := hG) (kvNodePreNsL (GF := GF) (ρ := ρ) kvAll)) :
    NodeDeployment.specKv (GF := GF) (hG := hG) (kvNodePreNsL (GF := GF) (ρ := ρ) kvAll) :=
  NodeDeployment.wp_proofKv _ wp_WellFormed Deployment.wp_Endpoints Deployment.wp_Node
    (NodeMain.wp_proofKv _ _ wp_NodeCount Rotate.wp_proof wp_NodeFalse hNodeNS)

end links

end etcd_dist
end EtcdGrove
end Perennial
