/-
**hashicorp raft against Antithesis's TLA⁺ model, checked live** (mit-pdos/etcd-grove#68, stage H2;
notes/hraft-antithesis-plan.md): `hraft_antithesis_robust_nocrash`, Antithesis's hashicorp-raft
harness (`antithesishq/hashicorp-raft-formalized` at `abcc6e4`, `antithesis-fm/`, vendored in
`third_party/hashicorp-raft-formalized/`) verified as etcd's (`raft_antithesis_robust_durable`), over
our verified hashicorp raft's multi-machine deployment (`hraft_nocrash_robust`), **over every
deployment** `d` (`hraft_ant.Deployment`, Go's `antithesis.Deployment`: the cluster, hraftnet's
deployment of server and client machines' addresses, the collector machine's address, and the run's
pre-vote setting), passed to every machine's program as a Go value (`hraft_ant.deploymentLit d`, below).
Every program first checks `d` (Go's `antithesis.WellFormed`: hraftnet's check of the cluster, 2 to 255
servers, 1 to 256 clients, every address valid and distinct from the others, the collector's too) and
returns at once if the check fails, so the statement assumes nothing of `d`. The bounds: 255 servers
and 256 clients are the code's (hraftnet's); at least 2 servers is what the proof uses
(`HashicorpRaft.tla`'s header says "three or more fixed voters"; one server is a follow-up). The machines (`hraft_ant.machines d σ`), none of which crashes:

* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `antithesis.Server(d, i)`), raft
  server `i + 1`: our hashicorp raft fork (`examples/dsverify/hraft`, `notes/dsv-hraft.md`) over in-memory
  log and stable stores, **bootstrapped with every server as a voter** (through the stores themselves,
  before raft starts, unreported: the first report is the `boot`, what the stores then hold, the model's
  `Init`), pre-vote as `d` says, `RestoreCommittedLogs` off, over hraftnet's net/rpc transport, with the
  hraftnet's list as its state machine and hraftnet's API service (the clients' appends and reads). Every
  step raft makes at the interfaces it is given is **reported to the collector** (package
  `examples/antithesis/tracer`, the port of Antithesis's `server/wrap.go`, `W`) as one of
  `RaftBinding.tla`'s events, typed (`check.Event`), and acknowledged before raft goes on (resent until
  acknowledged): each write of its stable store (`stable.set`, before the write), each write of its log
  store (`log.store`, `log.delete`), each role change (raft's observer, `role`), each RPC it sends and
  what came of it (`rpc.send`, `rpc.return`, `rpc.fail`), each request handed to it and its reply
  (`rpc.recv`, `rpc.reply`: the transport hands raft one request at a time, heartbeats included, and
  reports the reply before it leaves), and each command applied to its state machine (`fsm.apply`).
* the collector's machine (`σ (1 + m + n)`, `n` the number of servers, `antithesis.Collector(d)`): the
  report service (`examples/antithesis/collector`) takes every server's reports into one stream, a
  node's in sequence (a resent report is acknowledged and dropped), and runs on each, as it is taken,
  `check.Checker.Next`: the Go transcription of Antithesis's `HashicorpRaft.tla` + `RaftBinding.tla`
  with TLC's semantics (#68 H1: proved against its Lean transcription, `check.Run.spec`), at the run's
  constants (`antithesis.CheckConfig(d)`: `Server` the servers' names `raft1..raftn`, `Nil = ""`,
  `PreVote` as `d` says, `Snapshots = TRUE`, as every configuration of Antithesis's `spec/`); **it panics
  if the checker reaches a verdict** (REJECTED: no successor takes the report; VIOLATED: the state
  breaks `ElectionSafety`, `OneVotePerTerm` or `Safe`). The stream stops (every later report is refused,
  and the servers wait) at the checker's bounds (`check`'s `Stream.Bounded`: a number of magnitude `2 ^ 61`,
  or the reports' weight, their entries plus two each, reaching `2 ^ 61`), which no run comes near.
* the orchestrator (`σ 0`, `antithesis.Orch(d)`): an admin goroutine that forever asks a random server,
  or the leader one names, for a leadership transfer (to the server raft picks, or to a random one),
  then hraftnet's `remote.Check` of the clients' operations (`hraft_nocrash_robust`'s: porcupine over the
  list of appends; it panics if porcupine rejects the history);
* client `c`'s machine (`σ (1 + c)`, `antithesis.Client(d, c)`): hraftnet's client (`hraftnet.Client`).

In every execution of fewer than `hraftStepBound` (`2 ^ 62`) steps along which every machine keeps
fewer than `hraftThreadBound` (`2 ^ 28`) live threads, no thread of any machine is stuck and none has a
top-level panic (`Robust`). Since the collector panics unless the checker accepts every report, **every
stream the deployment can produce is accepted by `check`**, under every fault the net extension allows
(connections cut at any read or write, any delay: messages lost, delayed, duplicated by the retries,
reordered; the collector's connections too); and, as in `hraft_nocrash_robust`, porcupine accepts every
history. That an accepted stream is a behaviour of `HashicorpRaft.tla` rests on `check` transcribing
`RaftBinding.tla` faithfully (the differential tests against TLC: 560 fixtures, and the harness's
streams, `notes/hraft-antithesis-plan.md` H0/H1) and on Antithesis's own claim that each binding step
is a sequence of `HashicorpRaft` steps.

**Scope** (stage H2; the plain name `hraft_antithesis_robust` is kept for the model's whole scope):
- **no crashes** (no machine is in `Robust`'s crashing list): stage H3 (`hraft_antithesis_robust_durable`,
  servers over `examples/hraftnet/disk` that crash and restart, the model's `Restart` and the binding's
  undo);
- **no snapshots**, enforced by the program: the servers' snapshot store makes none
  (`tracer.NoSnapshots`: `Create` refuses, `List` is empty), their transport neither sends nor accepts a
  snapshot request, raft's snapshot threshold is never reached, and the orchestrator asks for none
  (`tracer.ScopeSnapshots`): stage H4 (the model's `TakeSnapshot`, `CompactLog`, `InstallSnapshot`);
- **no pipelined replication**, our choice for this stage, enforced by the program: the servers'
  transport offers raft no pipeline (`tracer.ScopePipeline`), so a leader's replicator sends each
  AppendEntries with a call of its own (raft's documented fallback); W wraps the pipeline;
- outside the model, not our choice (`HashicorpRaft.tla`, spec/README "Not covered"): membership changes
  and non-voters, the heartbeat fast path (heartbeats go through raft's main loop here),
  `RestoreCommittedLogs`; and, as every theorem of hraftnet, graceful `Shutdown` (no program calls it;
  notes/hraft-antithesis-plan.md, question 1).

**Assumptions, Antithesis's** (the project lead's principle for #68, 2026-11-30: we make the assumptions
Antithesis's model and harness make, and the plain-named theorem covers what they cover): **each store
call is one atomic durable write**, in particular each `StoreLogs` (one `log.store` report, one model
action; spec/README "Storage": BoltDB's transactions). A torn `StoreLogs` (a prefix of one batch durable)
is outside their model and so outside ours; in this stage, whose servers never crash and keep their
stores in memory, it does not arise.

**The raft verified** is our fork with Antithesis's five patches R1-R5 (`antithesis-fm/patches/` at
`abcc6e4`) applied in their form (the project lead's decision, #68 Q3; notes/hraft-antithesis-plan.md, H2b),
except patch R4 (c), the log kept or discarded at a snapshot's install: there the fork keeps its own rule,
a strict fix of theirs (it also rescans the log for a configuration newer than the snapshot's,
`issues/hraft-installsnapshot-drops-newer-configuration`), identical on everything their model observes,
since their model has no membership changes (the lead's decision). Their `setLastLog(0, 0)` after a
discard is a difference we did not take: the fork sets the last log entry to the snapshot's. Through
`getLastIndex`/`getLastEntry` (the larger of the log's and the snapshot's last entry) the two agree;
whether a reader of the raw `getLastLog` (`appendEntries`' conflict range, a later leader's replicator,
`compactLogs`) makes any report differ is not determined. Patch R4 (d) is ours, the same requests acked
(theirs adds `<= snapIdx` to our `<= lastApplied`, and `snapIdx <= lastApplied` always). In this stage no
snapshot is taken or installed, so neither difference arises. The traced state machine is a plain
`raft.FSM`, neither a `BatchingFSM` nor a `ConfigurationStore` (hraftnet's store is both; the wrapper hides
them), as Antithesis's wrapper `W` does: raft then applies one command entry at a time and never hands the
state machine a configuration entry.

**The machines' initial state**: nothing beyond what `Robust` requires. The deployment is checked by the programs (above); the configuration (each
server's raft options) is chosen by the programs and validated in Go (`raft.ValidateConfig`; an invalid
one returns). `Robust` itself requires every machine to be a fresh Go process and the machines and the
network to start in their extensions' initial states (no listener, no connection). The classes are the
translations' package assumptions (`antithesis.Assumptions`, which includes `hraftnet.Assumptions`,
`check.Assumptions` and raft's); the extension is the net extension (`netExts`),
closed world (only the deployment's machines use the network).

**Bounds**: `hraft_nocrash_robust`'s, the proof's (raft's terms and indexes below `2 ^ 62`; raft's
goroutine helper and `RWMutex`es split each thread token in four). The checker's own bound is the
collector's, enforced by the program (above), not an assumption.

**How it differs from `hraft_nocrash_robust`**: one more machine (the collector); the servers'
program is `antithesis.Server` (every server bootstrapped, so no first-configuration handshake; no
snapshots; raft's interfaces traced; slower timers, 300 ms heartbeat and election timeouts and lease,
50 ms commit timeout, to keep a run's stream within TLC's reach for the differential tests); the admin
only transfers leadership (no membership change: the model's voter set is fixed; no snapshot); the
clients and porcupine's check are hraftnet's. What is added to the claim is the check of every step
against Antithesis's model.

**Trusted besides** (as `hraft_nocrash_robust`'s): the Goose translation of the fork, the workload and the
traced deployment with its checker (`Hraft/Code/github_com/hashicorp/`), the net/rpc model and its
codecs generated from `examples/hraftnet/rpc.toml` and `examples/antithesis/rpc.toml`
(`models/net/rpc/rpcgen.py`), Net's interim axioms; the axioms the proof rests on are listed in
`etc/tcb-collections/hraft-antithesis-nocrash.txt`.

This file holds everything the theorem is stated in beyond the translated Go, the framework and
`hraft_nocrash_robust`'s statement file (whose deployment, `hraft_dist.Deployment` with its
`deploymentLit`, is the cluster, and whose bounds are this theorem's), in reading order: the deployment
(`hraft_ant.Deployment`, Go's `antithesis.Deployment` field by field), the deployment as a Go value
(`deploymentLit`), the machines and their programs (`machines`), and the statement
(`hraft_antithesis_robust_nocrash.spec`).
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.TopLevelRobustness
public import Hraft.GeneratedProof.github_com.hashicorp.raft.examples.antithesis

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace hraft_ant

/-! ## The deployment, as the programs receive it -/

/-- Go's `antithesis.Deployment`: the cluster (hraftnet's deployment, `hraft_dist.Deployment`: the
server machines' addresses, `cluster.servers[i]` raft server `i + 1`'s, and the client machines'), the
collector machine's net/rpc address, and the run's pre-vote setting (every server's
`PreVoteDisabled = !preVote`, and the checker's constant `PreVote`). Which deployments the programs run
is Go's `antithesis.WellFormed`: hraftnet's (`hraftnet.WellFormed`: at most 255 servers, 1 to 256
clients, every address valid and distinct), at least 2 servers (`MinServers`: what the proof uses;
`HashicorpRaft.tla`'s header says "three or more fixed voters"), and the collector's address valid and distinct
from the cluster's; on any other deployment every machine's program returns at once. -/
structure Deployment where
  cluster : hraft_dist.Deployment
  collector : GoString
  preVote : Bool

/-! ## The machines, none of which crashes -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.hashicorp.raft.examples in
/-- **The deployment as a Go value**: the composite literal
`antithesis.Deployment{Cluster: hraftnet.Deployment{…}, Collector: …, PreVote: …}`, field for field
`d` (`Cluster` as hraftnet's `hraft_dist.deploymentLit`). -/
def deploymentLit (d : Deployment) : Expr :=
  let fld (n : GoString) (t : go.GoType) (e : Expr) := KeyedElement (some (KeyField n)) (ElementExpression t e)
  App (Val (GoInstruction (CompositeLiteral antithesis.Deployment.ty))) (LiteralValue
    [fld go!"Cluster" hraftnet.Deployment.ty (hraft_dist.deploymentLit d.cluster),
     fld go!"Collector" go.string (Val #d.collector),
     fld go!"PreVote" go.bool (Val #d.preVote)])

variable [GoSemanticsFunctions]

open github_com.hashicorp.raft.examples in
/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `antithesis`'s initialization, then its entry point on the deployment as a Go value
(`m` the number of clients, `n` the number of servers):

* the orchestrator (`σ 0`): `antithesis.Orch(d)` (`WellFormed(d)`, then: the restricted admin, which
  forever asks a random server, or the leader one names, for a leadership transfer, to the server raft
  picks or to a random one; and `remote.Check` of the clients' operations, a number drawn at random
  from 1 to `MaxOps` each, against hraftnet's list model: `hraftnet.RemoteCheck`);
* client `c`'s machine (`σ (1 + c)`, `c < m`): `antithesis.Client(d, c)` (`WellFormed(d)`, then
  hraftnet's client, `hraftnet.Client(d.Cluster, c)`);
* server `i`'s machine (`σ (1 + m + i)`, `i < n`, raft server `i + 1`): `antithesis.Server(d, i)`
  (`WellFormed(d)` and `i < len(d.Cluster.Servers)`, then raft over in-memory stores, bootstrapped with
  every server a voter, no snapshot store, its stores, state machine, transport and role traced to the
  collector at `d.Collector`);
* the collector's machine (`σ (1 + m + n)`): `antithesis.Collector(d)` (`WellFormed(d)`, then the
  report service at `d.Collector`, which runs `check.Checker.Next` on every report it takes and panics
  on a verdict). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (antithesis.initialize' #() ;; (@! antithesis.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.cluster.clients.length).map (fun (c : Nat) =>
      (antithesis.initialize' #() ;; (@! antithesis.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (List.range d.cluster.servers.length).map (fun (i : Nat) =>
      (antithesis.initialize' #() ;; (@! antithesis.Server) (deploymentLit d) #(W64 i),
        σ (1 + d.cluster.clients.length + i))) ++
     [(antithesis.initialize' #() ;; (@! antithesis.Collector) (deploymentLit d),
       σ (1 + d.cluster.clients.length + d.cluster.servers.length))])

end programs

end hraft_ant

/-! ## The statement -/

namespace github_com.hashicorp.raft.examples.antithesis

section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- See the file header. -/
def hraft_antithesis_robust_nocrash.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [antithesis_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]
    (d : hraft_ant.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (hraft_ant.machines d σ) g
      github_com.hashicorp.raft.examples.hraftnet.hraftThreadBound
      github_com.hashicorp.raft.examples.hraftnet.hraftStepBound

end nocrash

end github_com.hashicorp.raft.examples.antithesis
end Perennial
