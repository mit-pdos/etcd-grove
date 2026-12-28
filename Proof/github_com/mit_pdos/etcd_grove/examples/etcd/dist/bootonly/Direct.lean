/- The boot-only statement at a deployment that has no discovery service (`etcd_bootonly_robust.direct`), and the statement from it: its
members run `d.withoutDiscovery`. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DirectStatements

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Robustness go_etcd_io.raft.v3
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- `etcd_bootonly_robust.spec` at the deployments with no discovery service. -/
def etcd_bootonly_robust.direct : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (_Hdisc : d.discovery = []) (boot : List LogEntry) (_Hbf : BootFacts d boot) (_Henv : EtcdEnv d)
    (σs : List state) (g : GlobalState)
    (_Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (_HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (_Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (_Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off"),
    RobustWithAssumption etcdEnvAssumption (bootServers d σs) [] g (threads := etcdThreads) (bound := etcdSteps)

theorem etcd_bootonly_robust_of_direct (h : etcd_bootonly_robust.direct) : etcd_bootonly_robust.spec := by
  intro _ _ _ _ _ d boot Hbf Henv
  exact h d.withoutDiscovery rfl boot Hbf Henv.withoutDiscovery

end Perennial.EtcdGrove.etcd_dist
end
