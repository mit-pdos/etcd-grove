/- Ordinary machines used by the existing boot lemmas, specialized to the direct launch of a
deployment without a discovery service. -/
module
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness

@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

def etcd_robust.direct : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hdisc : d.discovery = [])
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Henv : EtcdEnv d)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption (servers d σs) (clients d σc ++ nodeMachines d σn) g
      (threads := etcdThreads) (bound := etcdSteps)
def etcd_robust_nocrash.direct : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hdisc : d.discovery = [])
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Henv : EtcdEnv d)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption [] (machines d σs σc σn) g (threads := etcdThreads)
      (bound := etcdSteps)

/-- The environment premises do not depend on the deployment. -/
theorem EtcdEnv.withoutDiscovery {d : Deployment} (h : EtcdEnv d) : EtcdEnv d.withoutDiscovery :=
  ⟨h.repliesFit, h.disk, h.leasePeers, trivial⟩

end etcd_dist
end EtcdGrove
end Perennial

end
