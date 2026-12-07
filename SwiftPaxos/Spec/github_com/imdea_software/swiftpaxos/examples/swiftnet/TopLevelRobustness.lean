/- Lean-first (no Rocq counterpart).

**swiftpaxos: a key-value store replicated by SwiftPaxos over Go's net** (dsverify-lab's fork of
imdea-software/swiftpaxos, run swift-n2nofast-1, and our driver, `examples/dsverify/swiftpaxos`),
**over every deployment** `d` (`swiftpaxos_dist.Deployment`, Go's `swiftnet.Deployment`: the
master's machine's SwiftPaxos and configuration addresses, each replica machine's SwiftPaxos and
configuration addresses, each client machine's serve, configuration and start addresses), passed
to every machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d`
(Go's `swiftnet.WellFormed`: 1 to 34 replicas, 1 to 130 clients; every address valid, and each
replica's net/rpc address, its port plus 1000, too; all of them distinct; and the master's and each
replica's port the port of no other address) and returns at once if the check fails, so the
statement assumes nothing of `d`: on a malformed deployment every machine stops after its check.
The bounds: at most 34 replicas, the code's own limit (a leader's fast quorums, the `N / 2 + 1`
replicas containing it, number `C(N - 1, N / 2)`, at most `C(33, 17) < 2 ^ 31` for `N ≤ 34`, so the
code's int32 counts of them do not wrap; at 35 replicas, `C(34, 17) > 2 ^ 31`, they do; a replica
enumerates every majority quorum at its start, in time and memory about `2 ^ N`); the new leader's gob-encoded `MSync` carries every client's
commands and must stay under encoding/gob's message limit (`2 ^ 33` bytes; its axioms bound the
value's size measure below `2 ^ 33 - 2 ^ 12`), which 130 clients of at most 1000 operations each
meet and 131 may not (a worst-case entry measures 65656 bytes: `43 + 65656 · 130000 < 2 ^ 33 - 2 ^ 12
< 43 + 65656 · 131000`); the master dials each replica's net/rpc server at its port plus 1000; the master and the
replicas listen at their port on every local address, which the net extension lets take every
address with that port. The machines (`swiftpaxos_dist.machines d σ`, from the local states `σ k`),
none of which crashes:

* the orchestrator (`σ 0`, `swiftnet.Orch(d)`): chooses the configuration (the number of replicas,
  the number of replica machines; at random, fast reads on or off, the replicas' pool level and
  descriptor routines) and one or two leader changes, each made by a random client machine at a
  random replica after 1 to 7 of its client's operations returned; sends the configuration to the
  master, every replica and every client machine (each its own leader changes), each until it
  acknowledges it, then a start message to every client machine, each until it acknowledges it;
  then `remote.Check` of the clients' operations, a number drawn at random from 1 to `K` (8) each,
  against the key-value map with pending puts (porcupine over `swiftnet.go`'s `Model()`, run to
  completion; below);
* client `c`'s machine (`σ (1 + c)`, `swiftnet.Client(d, c)`): waits for the configuration and the
  start message, starts its leader changes (each asks the replica to become the leader, the
  replica's `BeTheLeader` over net/rpc, as SwiftPaxos's master does when it suspects the leader),
  then `remote.ServeClient` at its serve address, an operation a put (`BufferClient.Write`) or a
  get (`BufferClient.Read`) through its SwiftPaxos client (ID `c + 1`), which connects to the
  master and the replicas at its first operation;
* the master's machine (`σ (1 + m)`, `m` the number of clients, `swiftnet.Master(d)`): waits for
  the configuration, then runs SwiftPaxos's master for the replicas (`master.Run`: net/rpc over
  HTTP at its port);
* replica `i`'s machine (`σ (2 + m + i)`, `swiftnet.Replica(d, i)`): waits for the configuration,
  registers with the master until the master has every replica, makes its SwiftPaxos replica
  (`swift.New`) and serves its net/rpc methods over HTTP at its port plus 1000.

The start message narrows the runs: a client machine connects only once every server has
acknowledged its configuration.

**What porcupine is asked to accept.** An operation is a put of a value at one of two keys, or a get
of a key; client `c`'s `j`-th operation, if a put, puts `"v<c>-<j>"` (`c` and `j` in decimal), so no
two puts put the same value and a get's value names the one put it can come from. The model (`Model()`) accepts a
history only if its operations can be put in one order, consistent with real time (an operation
that returned before another was called comes first), in which every answered put sets its key to
its value, every answered get returns its key's value at its point (`""` if none), and every put of
unknown outcome takes effect once, at some point after its call, or never. An operation whose client
cannot connect, past 1000 operations of its client, or with a value of `2 ^ 16` bytes or more, is
unknown; a get of unknown outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps along which every machine keeps
fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); the servers' and
clients' own panics are excluded too.

**The bounds** are the proof's. Steps: remote's clock (`remoteStepBound`). Threads: net/rpc's server
and net/http's first initialization (`rpcThreadBound`, above).

**The machines' initial state.** Every machine's process is launched with GODEBUG's
`fips140` setting unset or `off` (`crypto.fips140.godebugFips140`, the setting in effect, is `""` or
`"off"`). Go reads the setting once, in `crypto/internal/fips140`'s initializer (which every machine
runs: google/uuid imports `crypto/rand`); any other value panics there (an unknown one, or, in this
`purego` build, `on`, `only` and `debug`) or turns on FIPS 140-3 mode, which the models do not
describe. Nothing else is assumed: the deployment is checked by the programs (above); the configuration is
chosen by the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine
to be a fresh Go process and the machines and the network to start in their extensions' initial
states (no listener, no connection). The class is the translation's package assumption
(`swiftnet.Assumptions`); the extensions are the net extension, closed world (only the deployment's
machines use the network), SHA-256 with its no-collision filter, and reflect (`netShaExts`). Trusted
besides: the Goose translation of the fork and the driver (and of google/uuid v1.3.1), gods' model
(`models/gods`), the net/rpc and net/http models with the codec generated from
`examples/swiftnet/rpc.toml` (`models/net/rpc/rpcgen.py`); the axioms the proof rests on are listed in
`etc/tcb-collections/swiftpaxos.txt` (encoding/gob's eight, os/signal's `Notify` with the
environment claim that nobody sends SIGUSR1 to the deployment's processes, Net's interim net/http and
context axioms).

This file holds everything the theorem is stated in beyond the translated Go and the framework: the
deployment (`swiftpaxos_dist.Deployment`, Go's `swiftnet.Deployment` field by field), the deployment
as a Go value (`deploymentLit`), the machines and their programs (`machines`), and the statement.
-/
module

public import SwiftPaxos.GeneratedProof.github_com.imdea_software.swiftpaxos.examples.swiftnet
public import GooseLang.Ext.Net.ShaExts
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section
noncomputable section
set_option linter.iris.style.nameCheck false

namespace Perennial
open Iris Iris.BI Net Dsv

namespace swiftpaxos_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `swiftnet.ServerAddrs`: a server machine's SwiftPaxos address (the master's net/rpc
server's, or a replica's peer and client listener's: both listen at its port on every local
address) and its configuration listener's. -/
structure ServerAddrs where
  addr : GoString
  conf : GoString

/-- Go's `swiftnet.ClientAddrs`: a client machine's serve address (the orchestrator's calls), its
configuration listener's and its start listener's. -/
structure ClientAddrs where
  serve : GoString
  conf : GoString
  start : GoString

/-- Go's `swiftnet.Deployment`: the master's machine, the replicas' machines (`replicas[i]` runs
replica `i`), the client machines (`clients[c]` is client `c`'s, SwiftPaxos client ID `c + 1`).
Which deployments the programs run is Go's `swiftnet.WellFormed`; on any other every machine's
program returns at once. -/
structure Deployment where
  master : ServerAddrs
  replicas : List ServerAddrs
  clients : List ClientAddrs

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.imdea_software.swiftpaxos.examples in
/-- **The deployment as a Go value**: the composite literal
`swiftnet.Deployment{Master: swiftnet.ServerAddrs{Addr: …, Conf: …},
Replicas: []swiftnet.ServerAddrs{{Addr: …, Conf: …}, …},
Clients: []swiftnet.ClientAddrs{{Serve: …, Conf: …, Start: …}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let srv (s : ServerAddrs) := lit swiftnet.ServerAddrs.ty
    [fld go!"Addr" go.string (Val #s.addr), fld go!"Conf" go.string (Val #s.conf)]
  let srvE (s : ServerAddrs) := KeyedElement none (ElementExpression swiftnet.ServerAddrs.ty (srv s))
  let cliE (c : ClientAddrs) := KeyedElement none (ElementExpression swiftnet.ClientAddrs.ty
    (lit swiftnet.ClientAddrs.ty [fld go!"Serve" go.string (Val #c.serve),
      fld go!"Conf" go.string (Val #c.conf), fld go!"Start" go.string (Val #c.start)]))
  lit swiftnet.Deployment.ty
    [fld go!"Master" swiftnet.ServerAddrs.ty (srv d.master),
     fld go!"Replicas" (go.GoType.SliceType swiftnet.ServerAddrs.ty)
       (lit (go.GoType.SliceType swiftnet.ServerAddrs.ty) (d.replicas.map srvE)),
     fld go!"Clients" (go.GoType.SliceType swiftnet.ClientAddrs.ty)
       (lit (go.GoType.SliceType swiftnet.ClientAddrs.ty) (d.clients.map cliE))]

variable [GoSemanticsFunctions]

open github_com.imdea_software.swiftpaxos.examples in
/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `swiftnet`'s initialization, then its entry point on the deployment as a Go value: the
orchestrator (`σ 0`), client `c`'s machine (`σ (1 + c)`), the master's (`σ (1 + m)`, `m` the
number of clients), replica `i`'s (`σ (2 + m + i)`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (swiftnet.initialize' #() ;; (@! swiftnet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (swiftnet.initialize' #() ;; (@! swiftnet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (swiftnet.initialize' #() ;; (@! swiftnet.Master) (deploymentLit d),
        σ (1 + d.clients.length)) ::
     (List.range d.replicas.length).map (fun (i : Nat) =>
      (swiftnet.initialize' #() ;; (@! swiftnet.Replica) (deploymentLit d) #(W64 i),
        σ (2 + d.clients.length + i))))

end programs
end swiftpaxos_dist

/-! ## The statement -/

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has netShaExts_hasClock

/-- See the file header. -/
def swiftpaxos_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [swiftnet_sem : github_com.imdea_software.swiftpaxos.examples.swiftnet.Assumptions]
    (d : swiftpaxos_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    Robustness.Robust [] (swiftpaxos_dist.machines d σ) g rpcThreadBound remoteStepBound

end github_com.imdea_software.swiftpaxos.examples.swiftnet
end Perennial
