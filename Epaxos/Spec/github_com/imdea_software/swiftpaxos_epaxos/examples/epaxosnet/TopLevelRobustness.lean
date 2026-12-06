/- Lean-first (no Rocq counterpart).

**epaxos: a key-value store with scans replicated by EPaxos over Go's net** (dsverify-lab's fork of
imdea-software/swiftpaxos, run epaxos-e1nogs-1, and our driver, `examples/dsverify/epaxos`),
**over every deployment** `d` (`epaxos_dist.Deployment`, Go's `epaxosnet.Deployment`: the master's
machine's address, each replica machine's address, each client machine's serve address), passed to
every machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d`
(Go's `epaxosnet.WellFormed`: an odd number N of replicas from 5 to 7, 1 to 2^31 - 1 clients; every
address valid, and each
replica's net/rpc address, its port plus 1000, too; all of them distinct; and the master's port the
port of no other address) and returns at once if the check fails, so the statement assumes nothing
of `d`: on a malformed deployment every machine stops after its check. The bounds: the proof of the
EPaxos replica is for N = 2F + 1 replicas tolerating F = 2 or 3 failures, N = 5 or 7 (one code path; the
code runs every odd N up to 2^31 - 1, the proof's range for now). N must be odd: EPaxos's fast quorum
(2F replicas, the leader and `2F - 1` replies) is a quorum of N = 2F + 1, and for an even N two fast
quorums need not intersect, so two conflicting commands can both commit on the fast path and execute in
different orders (`issues/epaxos-even-replicas-disjoint-fast-quorums.md`: at N = 4); a client's commands carry its
index as an `int32` client id; the master dials each replica's net/rpc server at its port plus 1000;
the master listens at its port on every local address, which the net extension lets take every
address with that port. The machines (`epaxos_dist.machines d σ`, from the local states `σ k`), none
of which crashes:

* the orchestrator (`σ 0`, `epaxosnet.Orch(d)`): `remote.Check` of the clients' operations, a number
  drawn at random from 1 to `Ops` (2) each, against the key-value store with scans and pending puts
  (porcupine over `model.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `epaxosnet.Client(d, c)`): `remote.ServeClient` at its address,
  an operation one SwiftPaxos command (`PUT`, `GET` or `SCAN`, client id `c`) on a connection of its
  own to the replica at `d.replicas[c mod N]`, its reply read from that connection; the first
  operation waits for the replicas' start-up;
* the master's machine (`σ (1 + m)`, `m` the number of clients, `epaxosnet.Master(d)`): SwiftPaxos's
  master for the N replicas (`master.Run`: net/rpc over HTTP at its port, on every local
  address): it takes the replicas' registrations, dials their net/rpc servers and pings them;
* replica `i`'s machine (`σ (2 + m + i)`, `epaxosnet.Replica(d, i)`): registers its address with the
  master until the master has every replica, makes its EPaxos replica (`epaxos.New`, F = (N - 1) / 2 failures,
  with the id and the node list the master returns) and serves its net/rpc methods over HTTP at its
  port plus 1000.

**What porcupine is asked to accept.** An operation is a put of a value at one of two keys, a get of
a key, or a scan of a key and the next; values are `"v<c mod 10><d>"` (not distinct between clients).
The model (`Model()`) accepts a history only if its operations can be put in one order, consistent
with real time (an operation that returned before another was called comes first), in which every
answered put sets its key to its value, every answered get returns its key's value at its point
(`""` if none), every answered scan returns the values of its keys present, in key order,
concatenated, and every put of unknown outcome takes effect once, at some point after its call, or
never. An operation whose connection or reply fails, or that is never answered within the
orchestrator's attempt, is unknown; a get or scan of unknown outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps along which every machine keeps
fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); the servers' and
clients' own panics are excluded too.

**The bounds** are the proof's. Steps: remote's clock (`remoteStepBound`). Threads: net/rpc's server
and net/http's first initialization (`rpcThreadBound`, above).

**The machines' initial state**: nothing beyond what `Robust` requires. The deployment is checked by the programs (above). `Robust` itself requires every
machine to be a fresh Go process and the machines and the network to start in their extensions'
initial states (no listener, no connection). The class is the translation's package assumption
(`epaxosnet.Assumptions`); the extensions are the net extension, closed world (only the deployment's
machines use the network), and reflect (`netExts`). gods' treemap, which `state` keeps its store in,
is not assumed: its specs are proved of gods' own code. Trusted besides: the Goose translation of
the fork and the driver, gods' model (`models/gods`), the net/rpc and net/http models with the codec
generated from `examples/epaxosnet/rpc.toml` (`models/net/rpc/rpcgen.py`), the encoding/json model;
the axioms the proof rests on are listed in `etc/tcb-collections/epaxos.txt` (`context.WithCancel`'s
and `context.WithValue`'s, Net's interim net/http initializer axioms).

This file holds everything the theorem is stated in beyond the translated Go and the framework: the
deployment (`epaxos_dist.Deployment`, Go's `epaxosnet.Deployment` field by field), the deployment as
a Go value (`deploymentLit`), the machines and their programs (`machines`), and the statement.
-/
module

public import Epaxos.GeneratedProof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
public import GooseLang.Ext.Net.Adequacy
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section
noncomputable section
set_option linter.iris.style.nameCheck false

namespace Perennial
open Iris Iris.BI Net

namespace epaxos_dist

/-- Go's `epaxosnet.Deployment`: the master's machine's address (SwiftPaxos's master listens at its
port on every local address), the replicas' machines' addresses (`replicas[i]` runs replica `i` of
the deployment; EPaxos's own replica ids are the master's registration order; its net/rpc server
listens at its port plus 1000), the client machines' serve addresses (`clients[c]` is client `c`'s,
client id `c`). Which deployments the programs run is Go's `epaxosnet.WellFormed`; on any other
every machine's program returns at once. -/
structure Deployment where
  master : GoString
  replicas : List GoString
  clients : List GoString

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.imdea_software.swiftpaxos_epaxos.examples in
/-- **The deployment as a Go value**: the composite literal
`epaxosnet.Deployment{Master: …, Replicas: []string{…}, Clients: []string{…}}`, field for field
`d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let strE (a : GoString) := KeyedElement none (ElementExpression go.string (Val #a))
  lit epaxosnet.Deployment.ty
    [fld go!"Master" go.string (Val #d.master),
     fld go!"Replicas" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.replicas.map strE)),
     fld go!"Clients" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.clients.map strE))]

variable [GoSemanticsFunctions]

open github_com.imdea_software.swiftpaxos_epaxos.examples in
/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `epaxosnet`'s initialization, then its entry point on the deployment as a Go value: the
orchestrator (`σ 0`), client `c`'s machine (`σ (1 + c)`), the master's (`σ (1 + m)`, `m` the
number of clients), replica `i`'s (`σ (2 + m + i)`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (epaxosnet.initialize' #() ;; (@! epaxosnet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (epaxosnet.initialize' #() ;; (@! epaxosnet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (epaxosnet.initialize' #() ;; (@! epaxosnet.Master) (deploymentLit d),
        σ (1 + d.clients.length)) ::
     (List.range d.replicas.length).map (fun (i : Nat) =>
      (epaxosnet.initialize' #() ;; (@! epaxosnet.Replica) (deploymentLit d) #(W64 i),
        σ (2 + d.clients.length + i))))

end programs
end epaxos_dist

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- See the file header. -/
def epaxos_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [epaxosnet_sem : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Assumptions]
    (d : epaxos_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (epaxos_dist.machines d σ) g rpcThreadBound remoteStepBound

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
end Perennial
