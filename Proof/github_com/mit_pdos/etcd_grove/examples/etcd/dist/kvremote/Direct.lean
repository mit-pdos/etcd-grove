/- M1's statement at a deployment that has no discovery service (`etcd_kv_safe_nocrash.direct`), and M1 from it: M1's machines run
`d.withoutDiscovery`. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DirectStatements

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Robustness go_etcd_io.raft.v3
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- `etcd_kv_safe_nocrash.spec` at the deployments with no discovery service. -/
def etcd_kv_safe_nocrash.direct : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (_Hscope : KvOnly d ∧ d.cfg.auth = false) (_Hdisc : d.discovery = [])
    (boot : List LogEntry) (_Hbf : BootFacts d boot) (_Henv : EtcdEnv d)
    (σs σc σn : List state) (g : GlobalState)
    (_Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (_Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (_Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (_HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (_Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (_Hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off")
    (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption [] (machines d σs σc σn) g (threads := etcdThreads) (bound := etcdSteps)

theorem etcd_kv_safe_nocrash_of_direct (h : etcd_kv_safe_nocrash.direct) : etcd_kv_safe_nocrash.spec := by
  intro _ _ _ _ _ d Hscope boot Hbf Henv
  exact h d.withoutDiscovery Hscope rfl boot Hbf Henv.withoutDiscovery

end Perennial.EtcdGrove.etcd_dist
end
