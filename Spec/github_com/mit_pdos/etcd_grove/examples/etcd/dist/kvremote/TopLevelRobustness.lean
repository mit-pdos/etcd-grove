/- Lean-first (no Rocq counterpart).

# `etcd/dist/kvremote`: M1, `etcd_kv_safe_nocrash`, stated

**`etcd_kv_safe_nocrash.spec` is `etcd_robust_nocrash.spec` (`etcd_safe_nocrash`,
`Spec/.../etcd/dist/TopLevelRobustness.lean`) with one more assumption, the scope `Hscope : KvOnly d ∧
d.cfg.auth = false`.** Its binders, assumptions and conclusion are the full statement's, in the same
order, written with the same definitions (`TopLevelDefs.lean`: `BootFacts`, `EtcdEnv`, `ServerStart`,
`ClientStart`, `machines`, `etcdThreads`, `etcdSteps`). `etcd_kv_safe_nocrash_of_full`
(`Proof/.../dist/kvremote/TopLevelRobustness.lean`) proves that the full statement implies this one, so
the two cannot drift apart. It is the weaker variant, so it has the longer name.

**For every deployment of the scope**: `k ≥ 1` members, each running `examples/etcd/dist/server` on a
machine of its own, and per workload (all of kind `kv`) an orchestrator machine (`client.Orchestrator`:
`kvremote.Orch`, porcupine's check of txnlin's model) and its client machines (`client.NodeDeployment`:
`kvremote.Node`, each a clientv3 client of the members' client addresses). No machine crashes. **In every
execution** of Perennial's distributed semantics over `etcdNetExts` (each extension's own semantics,
`etcdNetExtsReal`) with fewer than `etcdSteps` steps, along which every machine keeps fewer than
`etcdThreads` live threads and every step satisfies etcd's environment assumptions (`etcdEnvAssumption`,
the full statement's: among them, no file reaches ext4's 16 TiB limit, so the covered executions exclude a
WAL or bbolt file reaching it), **no thread of any machine is stuck
or has an unrecovered panic**. The orchestrator panics if its linearizability check fails, so the check
never fails.

**The scope** (`Hscope`) is decidable and is over the Go deployment value:
- `KvOnly d` (`Proof/.../dist/client/KvDefs.lean`): every workload has kind `kv`
  (`deployment.KV`, kind `0`): `∀ w ∈ d.workloads, w.kind = W64 0`;
- `d.cfg.auth = false`: the members run with auth off (`deployment.ServerCfg.Auth`). The kv calls rest
  on etcd's table's KV entries (`etcdSvc`) and `Serve_dist`, which are for members with auth off.

**A discovery service of `d` is not run, and not used** (2026-12-28): the machines run `d.withoutDiscovery`, whose members are given
their cluster (`--initial-cluster`), as in k8s_dist. The deployments with a discovery service are the full statement's.

No other assumption is added (the launch condition `Hmux`, `GODEBUG`'s `httpmuxgo121` not `1`, is the full
statement's, #85 S4, as its other initial-state assumptions). The deployment is still checked by the programs, not by an assumption: a
malformed deployment of the scope is covered too, with every machine returning after its check.
Its environment's closed-world assumptions are the full statement's, the netlink and no-signals ones included (**Netlink replies come from
the kernel**, `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TopLevelRobustness.lean`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Robustness go_etcd_io.raft.v3

attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **`etcd_kv_safe_nocrash`** (M1; see the file header): `etcd_robust_nocrash.spec` at the deployments
whose workloads are all `kv` and whose members run with auth off. -/
def etcd_kv_safe_nocrash.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment)
    -- M1's scope (the only assumption beyond `etcd_robust_nocrash.spec`'s)
    (Hscope : KvOnly d ∧ d.cfg.auth = false)
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Henv : EtcdEnv d)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    -- initial-state assumption: `ETCD_VERIFY` unset or empty on every member (its value enables no check)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    -- the run's `fips140` GODEBUG setting unset or off (raft's `crypto/rand` initializer; `crypto/sha1`, which
    -- the programs' check of the deployment computes the member ids with, panics in `fips140=only`)
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    -- initial-state assumption of the launch: `GODEBUG` does not set `httpmuxgo121=1` (#85 S4, 7436961410,
    -- the line approved in 7401319480; net/http's `init` reads it once: under `1` its `ServeMux` routes by Go
    -- 1.21's rules and redirects with `301`, which the models of the members' peer mux do not describe;
    -- `net.http.godebugHttpmuxgo121`, the setting's opaque text)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    RobustWithAssumption etcdEnvAssumption [] (machines d.withoutDiscovery σs σc σn) g (threads := etcdThreads)
      (bound := etcdSteps)

end etcd_dist
end EtcdGrove
end Perennial

end
