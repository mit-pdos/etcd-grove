/-
**hashicorp raft over Go's net, closed** (dsverify-lab's verification fork of hashicorp/raft v1.8.0
and our self-checking workload on examples/lib/remote, `examples/dsverify/hraft`;
notes/hraft-plain-plan.md, notes/dsv-hraft.md), **over every deployment** `d` (`hraft_dist.Deployment`, Go's
`hraftnet.Deployment`: the server machines' addresses and the client machines'), passed to every
machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d` (Go's
`hraftnet.WellFormed`: 1 to 255 servers, 1 to 256 clients, every address valid and distinct from the
others; the bounds are the code's: the first configuration's size travels in one byte, and an
operation's id names its client in its top byte) and returns at once if the check fails, so the statements assume nothing of `d`: on a malformed
deployment every machine stops after its check. The machines (`hraft_dist.machines d σ`, from the
local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `hraftnet.Orch(d)`): picks the first configuration's size n0 (1 to the
  number of servers, as voters) at random and sends it to the servers; runs an admin goroutine that
  forever asks a random server for a random membership change of a random server (AddVoter,
  AddNonvoter, DemoteVoter, RemoveServer), a leadership transfer (to any server, or to the one raft
  picks) or a snapshot; then `remote.Check` of the clients' operations, a number drawn at random
  from 1 to `MaxOps` (`2 ^ 20`) each, against a list of appends with pending appends (porcupine over
  `hraftnet.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `hraftnet.Client(d, c)`), each `remote.ServeClient` at its
  address: an operation is an append of a fresh element through the log (`Raft.Apply`), or a read of
  the whole list through the log, after a `Barrier`, or with `VerifyLeader` after a barrier of the
  server's term, each tried at the servers in turn;
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `hraftnet.Server(d, i)`), raft
  server `i + 1`: hashicorp/raft (`NewRaft`, bootstrapped with servers 1..n0 as voters, the others
  empty) over the workload's net/rpc transport (`examples/hraftnet/rpctransport`: heartbeats on the fast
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
explains. A read whose answer does not fit one of `remote`'s frames (up to `2 ^ 26` bytes: a list of
more than `2 ^ 23` elements, which eight or more clients' appends can reach) gets no answer. A read that
gets no answer is unknown and constrains nothing.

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

**The machines' initial state**: nothing beyond what `Robust` requires. The deployment is checked by the programs (above); the configuration (the first
configuration's size, each server's raft options) is chosen by the programs and validated in Go
(`raft.ValidateConfig`; an invalid one returns). `Robust` itself requires every machine to be a fresh
Go process and the machines and the network to start in their extensions' initial states (no
listener, no connection). The class is the translation's package assumption (`hraftnet.Assumptions`);
the extension is the net extension (`netExts`), closed world (only the deployment's machines use the
network). Trusted besides: the Goose translation of the fork and the workload
(`Hraft/Code/github_com/hashicorp/`), the net/rpc model and its codec generated from
`examples/hraftnet/rpc.toml` (`models/net/rpc/rpcgen.py`), Net's interim axioms; the axioms the proof
rests on are listed in `etc/tcb-collections/hraft.txt`.

## `hraft_robust`: servers that crash and restart (stated 2026-11-28, R0; proved 2026-11-28, R6/R7;
over every deployment since 2026-11-28)

**What it says.** The same deployment, but the server machines may crash at any step and restart
with their program: server `i`'s runs `rserver.ServerR(d, i, "/var/lib/hraft")`
(`hraft_dist.crashServers`), which keeps raft's log store, stable store and commit index in one file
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

**The servers' initial state.** Every server's machine (`σ (1 + m + i)`, `i` below the number of
servers) starts with an empty data directory: `/var/lib/hraft` is a root of its file system (the file
extension's local state, `extLocal Fs.fsExt (σ k).world`) with nothing in it, as kvraft_robust's
machines do. `Robust` itself requires every machine to be a fresh Go process and the machines and the
network to start in their extensions' initial states (no listener, no connection; the files as on
disk).

**The extensions are fixed**: the net extension and the Linux file extension (`kvraftExts`), and
nothing else. Their trusted semantics assume an environment, stated here in prose:
- the file extension's (`GooseLang/Ext/Fs/Impl.lean`, its header): one server per file system,
  nothing else touches its tree, and a killed process's file system is synced before it restarts
  (the stock-ext4 configuration: Linux 7.0, ext4 with its defaults, `notes/axiom-review/fs-config/`);
- the net extension's closed world: no process outside the deployment listens at or dials the
  deployment's addresses.

**Trusted besides** (as `hraft_nocrash_robust`'s): the Goose translations of the fork, the workload and
`examples/lib/durable` (`Hraft/Code/github_com/{hashicorp,mit_pdos}/`), the standard library's
models (`os` over the file extension among them), the net/rpc model and its codec, and the
package-assumption instances the statement takes (`hraftnet.Assumptions`, `rserver.Assumptions`).

This file holds everything the theorems are stated in beyond the translated Go and the framework, in
reading order: the deployment (`hraft_dist.Deployment`, Go's `hraftnet.Deployment` field by field), the
deployment as a Go value (`deploymentLit`), the machines and their programs (`machines`), the bounds
(`hraftStepBound`, `hraftThreadBound`), the crash deployment's machines (`crashServers`,
`stableMachines`), and the statements (`hraft_nocrash_robust.spec`, `hraft_robust.spec`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import GooseLang.Ext.NetFs.Adequacy
public import Hraft.GeneratedProof.github_com.hashicorp.raft.examples.hraftnet
public import Hraft.GeneratedProof.github_com.hashicorp.raft.examples.hraftnet.rserver
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace hraft_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `hraftnet.Member`: a server machine's net/rpc address (raft's RPCs and the API) and its
configuration listener's address. -/
structure Member where
  rpc : GoString
  conf : GoString

/-- Go's `hraftnet.Deployment`: the server machines (`servers[i]` is raft server `i + 1`'s) and the
client machines' addresses (`clients[c]` is client `c`'s). Which deployments the programs run is
Go's `hraftnet.WellFormed`: 1 to `MaxServers` (255) servers, 1 to `MaxClients` (256) clients, every
address valid (`Net.addrOk`) and distinct from the others; on any other deployment every machine's
program returns at once. -/
structure Deployment where
  servers : List Member
  clients : List GoString

/-! ## The machines, none of which crashes -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.hashicorp.raft.examples in
/-- **The deployment as a Go value**: the composite literal
`hraftnet.Deployment{Servers: []hraftnet.Member{{RPC: …, Conf: …}, …}, Clients: []string{…}}`,
field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) := KeyedElement (some (KeyField n)) (ElementExpression t e)
  let memberE (m : Member) := KeyedElement none (ElementExpression hraftnet.Member.ty
    (lit hraftnet.Member.ty [fld go!"RPC" go.string (Val #m.rpc), fld go!"Conf" go.string (Val #m.conf)]))
  lit hraftnet.Deployment.ty
    [fld go!"Servers" (go.GoType.SliceType hraftnet.Member.ty)
       (lit (go.GoType.SliceType hraftnet.Member.ty) (d.servers.map memberE)),
     fld go!"Clients" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string)
         (d.clients.map (fun a => KeyedElement none (ElementExpression go.string (Val #a)))))]

variable [GoSemanticsFunctions]

open github_com.hashicorp.raft.examples in
/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `hraftnet`'s initialization, then its entry point on the deployment as a Go value:

* the orchestrator (`σ 0`): `hraftnet.Orch(d)` (`WellFormed(d)`, then: the first configuration's size
  drawn and sent, the admin, `remote.Check` of the clients' operations);
* client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`): `hraftnet.Client(d, c)` (`WellFormed(d)`
  and `c < len(d.Clients)`, then `remote.ServeClient` at `d.Clients[c]`);
* server `i`'s machine (`σ (1 + d.clients.length + i)`, `i < d.servers.length`, raft server `i + 1`):
  `hraftnet.Server(d, i)` (`WellFormed(d)` and `i < len(d.Servers)`, then raft over in-memory stores,
  at `d.Servers[i]`'s addresses). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (hraftnet.initialize' #() ;; (@! hraftnet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (hraftnet.initialize' #() ;; (@! hraftnet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (List.range d.servers.length).map (fun (i : Nat) =>
      (hraftnet.initialize' #() ;; (@! hraftnet.Server) (deploymentLit d) #(W64 i),
        σ (1 + d.clients.length + i))))

end programs

end hraft_dist

/-! ## The bounds (the proof's) -/

namespace github_com.hashicorp.raft.examples.hraftnet

/-- The step bound: the proof's (dsverify-lab hraft-4's receipt bound, `ReceiptBoundLe (2 ^ 62)`:
terms and indexes stay below `2 ^ 62`). -/
def hraftStepBound : Nat := 2 ^ 62

/-- The thread bound: the proof's (dsverify-lab hraft-4's D15: `goFunc`'s `WaitGroup` and the
`RWMutex` reader pools split into quarter thread tokens); below net/rpc's server's `2 ^ 31` and
net/http's first initialization's `2 ^ 30`. -/
def hraftThreadBound : Nat := 2 ^ 28

end github_com.hashicorp.raft.examples.hraftnet

/-! ## The crash deployment (`hraft_robust`) -/

namespace hraft_dist

section programs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.hashicorp.raft.examples in
/-- **The machines that crash**: server `i`'s restartable machine, from the local state
`σ (1 + d.clients.length + i)` (`i < d.servers.length`; `machines`' numbering), raft server `i + 1`:
`rserver`'s initialization, then `rserver.ServerR(d, i, "/var/lib/hraft")` (`hraftnet.WellFormed(d)`
and `i < len(d.Servers)`, then raft over stores kept in the data directory, at `d.Servers[i]`'s
addresses): the same expression at the first start and after every crash. -/
def crashServers (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (List.range d.servers.length).map (fun (i : Nat) =>
    (hraftnet.rserver.initialize' #() ;;
      (@! hraftnet.rserver.ServerR) (deploymentLit d) #(W64 i) #go!"/var/lib/hraft",
      σ (1 + d.clients.length + i)))

open github_com.hashicorp.raft.examples in
/-- **The machines that never crash**: the orchestrator (`σ 0`) and client `c`'s machine
(`σ (1 + c)`, `c < d.clients.length`), `machines`' programs. -/
def stableMachines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (hraftnet.initialize' #() ;; (@! hraftnet.Orch) (deploymentLit d), σ 0) ::
    (List.range d.clients.length).map (fun (c : Nat) =>
      (hraftnet.initialize' #() ;; (@! hraftnet.Client) (deploymentLit d) #(W64 c), σ (1 + c)))

end programs

end hraft_dist

/-! ## The statements -/

namespace github_com.hashicorp.raft.examples.hraftnet

section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- See the file header. -/
def hraft_nocrash_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    (d : hraft_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (hraft_dist.machines d σ) g hraftThreadBound hraftStepBound

end nocrash

section crash
open NetFs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs

/-- **hraft with servers that crash and restart** (see the file header, `hraft_robust`): from every
server's machine's initial state with an empty data directory, `/var/lib/hraft` a root of its file
system with nothing in it. -/
def hraft_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    [rserver_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
    (d : hraft_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    (∀ i, i < d.servers.length →
      go!"/var/lib/hraft" ∈
        (extLocal Fs.fsExt (σ (1 + d.clients.length + i)).world).fs.roots.map (·.1) ∧
      ∀ c, (extLocal Fs.fsExt (σ (1 + d.clients.length + i)).world).lookup
        (joinPath go!"/var/lib/hraft" [c]) = none) →
    Robustness.Robust (hraft_dist.crashServers d σ) (hraft_dist.stableMachines d σ) g
      hraftThreadBound hraftStepBound

end crash

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
