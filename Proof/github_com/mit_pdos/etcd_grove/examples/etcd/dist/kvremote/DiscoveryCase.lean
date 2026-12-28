/- M1's statement split by the deployment's discovery service (Lean-first): the deployments without one, which the direct launch
covers, and the open case `etcd_kv_safe_nocrash.discoveryCase`. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.TopLevelRobustness

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Robustness go_etcd_io.raft.v3
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- `etcd_kv_safe_nocrash.spec` at the deployments that satisfy `C`. -/
def etcd_kv_safe_nocrash.specWhere (C : Deployment → Prop) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (_Hscope : KvOnly d ∧ d.cfg.auth = false) (_HC : C d)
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

/-- **OPEN, not proved: M1 at a deployment with a discovery service.** M1's statement runs the members of any deployment of its scope and
no discovery service, so a deployment that names one has members whose discovery never succeeds. The case is
`etcd_robust.discoveryCase`'s (`crash/m1/Results.lean`) with no such machine; or the statement's scope excludes it. -/
def etcd_kv_safe_nocrash.discoveryCase : Prop := etcd_kv_safe_nocrash.specWhere (fun d => d.discovery ≠ [])

theorem etcd_kv_safe_nocrash_of_cases (h : etcd_kv_safe_nocrash.specWhere (fun d => d.discovery = []))
    (h' : etcd_kv_safe_nocrash.discoveryCase) : etcd_kv_safe_nocrash.spec := by
  intro _ _ _ _ _ d Hscope
  by_cases Hdisc : d.discovery = []
  · exact h d Hscope Hdisc
  · exact h' d Hscope Hdisc

end Perennial.EtcdGrove.etcd_dist
end
