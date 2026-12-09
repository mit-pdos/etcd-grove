/- Lean-first (no Rocq counterpart).

# `etcd/dist/bootonly`: the boot-only crash statement (#92 M3)

**PROTOTYPE (issue #92, M3; branch `robust-scaffold-m3/2026-12-09`, not for landing).** The skeleton of `etcd_robust`
that exercises exactly the member-disk facade (`Facade.lean`, `NewServerFacade.lean`): every member of a deployment
runs `server.MainBootOnly` (`bootOnlyProg`: the member's checks, then etcd's `NewServer`, then it returns) on a
machine **that may crash at any step and restart** with the same program, from the files the Linux file extension's
crash relation keeps (a first start, or a restart from the WAL), and no other machine runs. **In every execution**
of Perennial's distributed semantics that etcd's environment assumptions cover (`etcdEnvAssumption`, as
`etcd_robust.spec`'s) of fewer than `etcdSteps` steps along which every machine keeps fewer than `etcdThreads` live
threads, no thread is stuck or has an unrecovered panic. The goroutines `NewServer` starts (raft's node, ...) stay
after `MainBootOnly` returns; one blocked on a channel is not stuck (a channel operation's model retries).

Its premises are `etcd_robust.spec`'s for the members (the deployment's bootstrap log `BootFacts`, `EtcdEnv`, the
members' start states and environment) and theorem A's class: a well-formed deployment with auth off, no lease mode and
no compaction retention (`Hd`, `Hcls`, as `etcdBootCOff_R`'s).

**Not proved unconditionally.** Its proof (`Proof/.../dist/bootonly/BootOnlyRobust.lean`,
`etcd_bootonly_robust_of_laws`) assumes theorem A's open laws but `Serve` (`Robust.BootOnlyOpenLaws`: `hF0e`, `hR`,
`hNSF`, `hNSC`, `hCrashC`, `hBK`). It also rests on the facade realization's `sorry` (`I_slot_newServer`,
`SCAFFOLD.md`). Read this statement as closed only once that proof file is renamed `TopLevelRobustness.lean` with
`theorem etcd_bootonly_robust : etcd_bootonly_robust.spec`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.TopLevelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **`etcd_bootonly_robust`** (see the file header): every deployment of theorem A's class whose members run the
boot-only program on machines that may crash and restart is robust, in every execution etcd's environment
assumptions cover. -/
def etcd_bootonly_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment)
    -- theorem A's class: a well-formed deployment, auth off, no lease mode, no compaction retention
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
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
    RobustWithAssumption etcdEnvAssumption (bootServers d σs) [] g
      (threads := etcdThreads) (bound := etcdSteps)

end etcd_dist
end EtcdGrove
end Perennial

end
