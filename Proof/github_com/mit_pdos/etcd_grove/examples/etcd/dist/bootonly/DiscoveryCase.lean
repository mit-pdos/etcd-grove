/- The boot-only statement split by the deployment's discovery service (Lean-first): the case with one is open. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.TopLevelRobustness

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Robustness go_etcd_io.raft.v3
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- `etcd_bootonly_robust.spec` at the deployments that satisfy `C`. -/
def etcd_bootonly_robust.specWhere (C : Deployment → Prop) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (_HC : C d) (boot : List LogEntry) (_Hbf : BootFacts d boot) (_Henv : EtcdEnv d)
    (σs : List state) (g : GlobalState)
    (_Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (_HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (_Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (_Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off"),
    RobustWithAssumption etcdEnvAssumption (bootServers d σs) [] g (threads := etcdThreads) (bound := etcdSteps)

theorem etcd_bootonly_robust_of_cases (h : etcd_bootonly_robust.specWhere (fun d => d.discovery = []))
    (h' : etcd_bootonly_robust.specWhere (fun d => d.discovery ≠ [])) : etcd_bootonly_robust.spec := by
  intro _ _ _ _ _ d
  by_cases Hdisc : d.discovery = []
  · exact h d Hdisc
  · exact h' d Hdisc

end Perennial.EtcdGrove.etcd_dist
end
