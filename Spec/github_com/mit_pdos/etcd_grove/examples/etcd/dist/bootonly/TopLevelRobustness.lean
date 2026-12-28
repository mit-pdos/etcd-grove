/- Lean-first (no Rocq counterpart).

# `etcd/dist/bootonly`: the boot-only crash statement (#92 M3)

The skeleton of `etcd_robust` that exercises exactly the member-disk facade (`Facade.lean`, `NewServerFacade.lean`):
every member of a deployment runs `server.MainBootOnly` (`bootOnlyProg`: the member's checks, then etcd's `NewServer`,
then it returns) on a machine **that may crash at any step and restart** with the same program, from the files the
Linux file extension's crash relation keeps (a first start, or a restart from the WAL), and no other machine runs.
**In every execution** of Perennial's distributed semantics that etcd's environment assumptions cover
(`etcdEnvAssumption`, as `etcd_robust.spec`'s) of fewer than `etcdSteps` steps along which every machine keeps fewer
than `etcdThreads` live threads, no thread is stuck or has an unrecovered panic. The goroutines `NewServer` starts
(raft's node, ...) stay after `MainBootOnly` returns; one blocked on a channel is not stuck (a channel operation's
model retries).

**The deployment is not an assumption.** `MainBootOnly` checks it first, in Go, and returns at once if a check fails:
`deployment.WellFormed`, as every program of `etcd_robust`, then the class of deployments the boot-only proof covers
(`server.bootOnlyClass`, theorem A's: auth off, no workload that grants leases, no auto-compactor). `TestMainBootOnly`
(`examples/etcd/dist/dist_test.go`) shows that well-formed deployments of the class pass both checks and reach
`NewServer` at every member, and that the others return before it.

**A discovery service of `d` is not run, and not used** (2026-12-28): the members run `d.withoutDiscovery`, given their cluster
(`--initial-cluster`), as in k8s_dist.

Its premises are `etcd_robust.spec`'s for the members: the deployment's bootstrap log `BootFacts`, `EtcdEnv`, the
members' start states and the initial-state assumptions on their environment.

Its proof is `etcd_bootonly_robust_of_laws` (`Proof/.../dist/bootonly/BootOnlyRobust.lean`), from theorem A's open
laws but `Serve` (`Robust.BootOnlyOpenLaws`), a hypothesis, with no `sorry`. The statement is closed when that
hypothesis is discharged and the proof file becomes `TopLevelRobustness.lean`, with
`theorem etcd_bootonly_robust : etcd_bootonly_robust.spec`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.BootOnlyDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **`etcd_bootonly_robust`** (see the file header): every deployment whose members run the boot-only program on
machines that may crash and restart is robust, in every execution etcd's environment assumptions cover. -/
def etcd_bootonly_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    -- the deployment (checked by the program, not an assumption)
    (d : Deployment)
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Henv : EtcdEnv d)
    (σs : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on every member
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: on every member, the environment does not set `GRPC_BINARY_LOG_FILTER`
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- the run's `fips140` GODEBUG setting unset or off
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off"),
    RobustWithAssumption etcdEnvAssumption (bootServers d.withoutDiscovery σs) [] g
      (threads := etcdThreads) (bound := etcdSteps)

end etcd_dist
end EtcdGrove
end Perennial

end
