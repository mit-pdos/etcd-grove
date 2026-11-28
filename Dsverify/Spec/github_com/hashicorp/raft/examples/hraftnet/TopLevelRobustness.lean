/-
**The hraft kit, closed** (hashicorp/raft v1.8.0's verification fork on examples/lib/remote;
notes/dsv-hraft.md), **over every deployment** `d` (`hraft_dist.Deployment`, Go's
`hraftnet.Deployment`: the server machines' addresses and the client machines'), passed to every
machine's program as a Go value (`deploymentLit d`, `TopLevelDefs.lean`). Every program first checks
`d` (Go's `hraftnet.WellFormed`: 1 to 255 servers, 1 to 8 clients, every address valid and distinct
from the others; the bounds are the code's: the first configuration's size travels in one byte, and
an element names its client in its top byte with the list's length bound for at most 8 clients) and
returns at once if the check fails, so the statements take no premise on `d`: on a malformed
deployment every machine stops after its check. The machines (`hraft_dist.machines d σ`, from the
local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `hraftnet.Orch(d)`): picks the first configuration's size n0 (1 to the
  number of servers, as voters) at random and sends it to the servers; runs an admin goroutine that
  forever asks a random server for a random membership change of a random server (AddVoter,
  AddNonvoter, DemoteVoter, RemoveServer), a leadership transfer (to any server, or to the one raft
  picks) or a snapshot; then `remote.Check` of the clients' operations, a number drawn at random
  from 1 to `MaxOps` (`2 ^ 20`) each, against a list of appends with pending appends (porcupine over
  `kit.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `hraftnet.Client(d, c)`), each `remote.ServeClient` at its
  address: an operation is an append of a fresh element through the log (`Raft.Apply`), or a read of
  the whole list through the log, after a `Barrier`, or with `VerifyLeader` after a barrier of the
  server's term, each tried at the servers in turn;
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `hraftnet.Server(d, i)`), raft
  server `i + 1`: hashicorp/raft (`NewRaft`, bootstrapped with servers 1..n0 as voters, the others
  empty) over the kit's net/rpc transport (`examples/hraftnet/rpctransport`: heartbeats on the fast
  path, pipelined replication, snapshots sent in the request), in-memory log and stable stores and
  the snapshot store `examples/snapstore`, with a state machine that keeps the list of the elements
  appended (its snapshots carry the list) and an API service (`examples/hraftnet/service`), all on
  one net/rpc server at its address.

**What porcupine is asked to accept.** Each append's element is fresh: 8 bytes, the client in the
top byte and the client's count of its appends below (`newGen`), so no two appends carry the same
element. A read's answer is the state machine's list, every element in the order applied. The
model (`Model()`) accepts a history only if its operations can be put in one order, consistent
with real time (an operation that returned before another was called comes first), in which every
append of known outcome adds its element once, at the end of the list, and every read returns
exactly the list built so far; an append whose outcome is unknown (its answer was lost or it
failed after it may have been appended) may add its element once, at any point after its call, or
never. So a read that shows an element twice (a command applied twice) is rejected, and so is
any history in which an append is lost, or reordered, or a read is stale, beyond what such an order
explains. With up to seven clients every read within the workload's bound can be checked:
`remote`'s frames hold up to `2 ^ 26` bytes, and the longest list, `7 * 2 ^ 20` elements, is `56`
MiB; with eight, a read whose answer does not fit a frame gets no answer. A read that gets no answer
is unknown and constrains nothing.

In every execution of fewer than `hraftStepBound` (`2 ^ 62`) steps along which every machine keeps
fewer than `hraftThreadBound` (`2 ^ 28`) live threads, no thread of any machine is stuck and none
has a top-level panic (`Robust`). Since the orchestrator panics unless porcupine accepts the
history, this says porcupine accepts every history, under every fault the net extension allows
(connections cut at any read or write, any delay); the servers' own panics (raft's, and the state
machine's on a snapshot it did not write) are excluded too.

**The bounds** are the proof's. Steps: raft's terms and indexes stay below `2 ^ 62`, where its
arithmetic on them cannot wrap (`hraftStepBound`; within remote's `2 ^ 63`). Threads: raft's
goroutine helper and its `RWMutex`es split each thread token in four (`hraftThreadBound`; within
net/rpc's server's `2 ^ 31`, its `WaitGroup`'s `int32` counter, and net/http's first
initialization's `2 ^ 30`, which net/rpc imports).

**Premises**: none. The deployment is checked by the programs (above); the configuration (the first
configuration's size, each server's raft options) is chosen by the programs and validated in Go
(`raft.ValidateConfig`; an invalid one returns). `Robust` itself requires every machine to be a fresh
Go process and the machines and the network to start in their extensions' initial states (no
listener, no connection). The classes are the translations' package assumptions
(`hraftnet.Assumptions`, `rserver.Assumptions`, `go.BasicIntoValInj`); the extension is the net
extension (`netExts`), closed world (only the deployment's machines use the network). Trusted
besides: the Goose translation of the fork and the kit (`Dsverify/Code/github_com/hashicorp/`), the
net/rpc model and its codec generated from `examples/hraftnet/rpc.toml` (`models/net/rpc/rpcgen.py`),
Net's interim axioms; the axioms the proof rests on are listed in `etc/tcb-collections/dsv-hraft.txt`.

**At the kit's old deployment** (`hraft_nocrash_robust_kit`, `hraft_robust_kit`): the corollaries
instantiate `d` at `kitDeployment` (Go's `KitDeployment()`: six servers at `10.77.k.1`, five clients,
the addresses the statements were stated at before the deployment value, 2026-11-28) and spell out
its twelve machines, in the order and at the local states the statements had then.

## `hraft_robust`: servers that crash and restart (stated 2026-11-28, R0; proved 2026-11-28, R6/R7;
over every deployment since 2026-11-28)

**What it says.** The same deployment, but the server machines may crash at any step and restart
with their program: server `i`'s runs `rserver.ServerR(d, i, "/var/lib/hraft")`
(`hraft_dist.rserverProg`), which keeps raft's log store, stable store and commit index in one file
and its latest snapshot in another (package `examples/hraftnet/disk`, over `examples/lib/durable`
translated with its bodies: each change of a store is one atomic, durable rewrite of its file), marks
its first start done with a file written last (the first configuration's size, acknowledged to the
orchestrator only once written), and on a restart reads its stores back, restores raft from them (the
latest snapshot; at random, `RestoreCommittedLogs`: the committed entries after it too) with a fresh
state machine. The orchestrator and the clients run the same programs, on machines that never crash.
In every execution of fewer than `hraftStepBound` steps along which every machine keeps fewer than
`hraftThreadBound` live threads (each machine's generation since its last restart), no thread of any
machine is stuck and none has a top-level panic: porcupine accepts every history, across any crashes
and restarts of any number of servers, at once or not, and every network fault. A client's operation
at a server that crashes before answering is unknown, as one whose answer is lost.

**The premise.** On every server's machine (`σ (1 + m + i)`, `i` below the number of servers),
`/var/lib/hraft` is a root of its file system with nothing in it (kvraft_robust's premise, its
wording). `Robust` itself requires every machine to be a fresh Go process and the machines and the
network to start in their extensions' initial states (no listener, no connection; the files as on
disk).

**The extensions are fixed**: the net extension and the Linux file extension (`kvraftExts`), and
nothing else. Their trusted semantics assume an environment, stated here in prose:
- the file extension's (`GooseLang/Ext/Fs/Impl.lean`, its header): one server per file system,
  nothing else touches its tree, and a killed process's file system is synced before it restarts
  (configuration C: Linux 7.0, ext4 with its defaults, `notes/axiom-review/fs-config/`);
- the net extension's closed world: no process outside the deployment listens at or dials the
  deployment's addresses.

**Trusted besides** (as `hraft_nocrash_robust`'s): the Goose translations of the fork, the kit and
`examples/lib/durable` (`Dsverify/Code/github_com/{hashicorp,mit_pdos}/`), the standard library's
models (`os` over the file extension among them), the net/rpc model and its codec, and the
package-assumption instances the statement takes (`hraftnet.Assumptions`, `rserver.Assumptions`,
`go.BasicIntoValInj`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.TopLevelDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.TopLevelCrashDefs

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace github_com.hashicorp.raft.examples.hraftnet

open hraft_dist (machines crashServers stableMachines kitDeployment orchProg clientProg serverProg
  rserverProg)

section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def hraft_nocrash_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    [go.BasicIntoValInj]
    (d : hraft_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (machines d σ) g hraftThreadBound hraftStepBound

/-- **`hraft_nocrash_robust` at the kit's old deployment** (see the file header): its twelve
machines, as the statement had them before the deployment value (the orchestrator at `σ 0`, clients
0..4 at `σ 1`..`σ 5`, servers 1..6 at `σ 6`..`σ 11`), each now running its program over
`kitDeployment`; with no premise (the statement then took `DistDeploy hraftKitAddrs`). -/
def hraft_nocrash_robust_kit.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    [go.BasicIntoValInj]
    (σ : Nat → state) (g : GlobalState),
    Robustness.Robust []
      [(orchProg kitDeployment, σ 0),
       (clientProg kitDeployment 0, σ 1), (clientProg kitDeployment 1, σ 2),
       (clientProg kitDeployment 2, σ 3), (clientProg kitDeployment 3, σ 4),
       (clientProg kitDeployment 4, σ 5),
       (serverProg kitDeployment 0, σ 6), (serverProg kitDeployment 1, σ 7),
       (serverProg kitDeployment 2, σ 8), (serverProg kitDeployment 3, σ 9),
       (serverProg kitDeployment 4, σ 10), (serverProg kitDeployment 5, σ 11)]
      g hraftThreadBound hraftStepBound

end nocrash

section crash
open NetFs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs

/-- **hraft with servers that crash and restart** (see the file header, `hraft_robust`). -/
def hraft_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    [rserver_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
    [go.BasicIntoValInj]
    (d : hraft_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    (∀ i, i < d.servers.length →
      hraftDataDir ∈ (fsOf (σ (1 + d.clients.length + i))).fs.roots.map (·.1) ∧  -- an empty root
      ∀ c, (fsOf (σ (1 + d.clients.length + i))).lookup (joinPath hraftDataDir [c]) = none) →
    Robustness.Robust (crashServers d σ) (stableMachines d σ) g hraftThreadBound hraftStepBound

/-- **`hraft_robust` at the kit's old deployment** (see the file header): its six restartable
servers at `σ 6`..`σ 11` and its six machines that never crash at `σ 0`..`σ 5`, as the statement
had them before the deployment value, each now running its program over `kitDeployment`; the
premise the statement had then. -/
def hraft_robust_kit.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    [rserver_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
    [go.BasicIntoValInj]
    (σ : Nat → state) (g : GlobalState),
    (∀ j, 6 ≤ j → j < 12 →
      hraftDataDir ∈ (fsOf (σ j)).fs.roots.map (·.1) ∧       -- the data directory is an empty root
      ∀ c, (fsOf (σ j)).lookup (joinPath hraftDataDir [c]) = none) →
    Robustness.Robust
      [(rserverProg kitDeployment 0, σ 6), (rserverProg kitDeployment 1, σ 7),
       (rserverProg kitDeployment 2, σ 8), (rserverProg kitDeployment 3, σ 9),
       (rserverProg kitDeployment 4, σ 10), (rserverProg kitDeployment 5, σ 11)]
      [(orchProg kitDeployment, σ 0),
       (clientProg kitDeployment 0, σ 1), (clientProg kitDeployment 1, σ 2),
       (clientProg kitDeployment 2, σ 3), (clientProg kitDeployment 3, σ 4),
       (clientProg kitDeployment 4, σ 5)]
      g hraftThreadBound hraftStepBound

end crash

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
