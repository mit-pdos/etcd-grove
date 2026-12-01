/- Lean-first (no Rocq counterpart).

**rabia: a key-value store replicated by Rabia's randomized consensus over Go's net** (dsverify-lab's
fork of Rabia and our driver, `examples/dsverify/rabia`), **over every deployment** `d`
(`rabia_dist.Deployment`, Go's `rabianet.Deployment`: each server machine's proxy, network and
configuration addresses, each client machine's serve and configuration addresses), passed to every
machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d` (Go's
`rabianet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 27` clients, every address valid and distinct from
the others) and returns at once if the check fails, so the statement takes no premise on `d`: on a
malformed deployment every machine stops after its check. The bounds are the code's: the configuration
carries its number of servers in one byte; a proxy numbers all its clients' requests' batches with one `uint32`
(`ProSeq`), and each client makes at most 16 requests (8 operations, a get retried up to 3 times;
the proof counts 24 per client, up to 3 attempts for each of the 8 operations), so `24 * nC ≤ 2 ^ 32`;
each proxy's `WaitGroup` counts two routines per client in Go's `int32` counter. The machines
(`rabia_dist.machines d σ`, from the local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `rabianet.Orch(d)`): chooses a configuration (the number of servers `N`, all
  of `d`'s servers; at random, the number of faulty servers tolerated `F`, `2F < N`, the proxies'
  batch size and batch timeout and the length of a ledger slot's per-phase arrays) and sends it to every
  client machine and every server, each until it acknowledges it; then `remote.Check` of the clients'
  operations, a number drawn at random from 1 to `K` (8) each, against the key-value map with pending
  puts (porcupine over `rabianet.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `rabianet.Client(d, c)`): waits for the configuration, configures
  Rabia, connects its Rabia client endpoint (client id `c`) to the proxy of server `c mod N`, then
  `remote.ServeClient` at its serve address, an operation one request on that endpoint, waited for
  until its reply or a timeout;
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `rabianet.Server(d, i)`): waits for
  the configuration, configures Rabia, then runs Rabia server `i` (its proxy and network layer at its
  addresses, every server's network address a peer) forever. Every server runs Rabia.

**What porcupine is asked to accept.** Client `c`'s `j`-th operation is a put (`j` even) of the value
`"v<c>-<j>"` at one of two keys, or a get (`j` odd) of the key its put before wrote; so two puts never
write the same value. Both are client commands Rabia orders through its consensus and its proxies
execute on their in-memory stores; a get is answered with the key's value. An operation that gets no
reply within its wait is unknown. The model (`Model()`) accepts a history only if its operations can be
put in one order, consistent with real time (an operation that returned before another was called comes
first), in which every answered put sets its key to its value, every answered get returns its key's
value at its point (nothing if it has none), and every put of unknown outcome takes effect once, at some
point after its call, or never. So a get that returns a value no put of its key wrote, a value
overwritten before the get was called, or nothing after an answered put of its key, is rejected. A get
of unknown outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `threads` live threads, for every `threads`, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless porcupine
accepts the history, this says porcupine accepts every history, under every fault the net extension
allows (connections cut at any read or write, any delay, a dial refused); Rabia's and the driver's own
panics (a reply without one result, an index out of range) are excluded too.

**The bounds.** Deployment: the code's (above). Steps: the proof's; remote's clock hands out one receipt
per step and its counters must not wrap (`remoteStepBound`, `Net/Proof/.../examples/lib/remote/
Bounds.lean`). Threads: none.

**Premises**: none. The deployment is checked by the programs (above); the configuration is chosen by
the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to be a
fresh Go process and the machines and the network to start in their extensions' initial states (no
listener, no connection). The class is the translation's package assumption (`rabianet.Assumptions`);
the extension is the net extension (`netExts`), closed world (only the deployment's machines use the
network). Trusted besides: the Goose translation of the fork and the driver (`Rabia/Code/rabia/`), of
zerolog (with its bodies) and of gogo `proto`/`gogoproto` (names only), and the named axioms listed in
`etc/tcb-collections/rabia.txt`: gogo's two initializers and three `Register*` calls, the five zerolog
`Event` methods, `runtime.initFuncsOk`, `os.signal.Notify` on SIGINT/SIGTERM (an environment claim:
nobody sends those signals to the deployment's processes) [, and go-redis's initializer with its
environment claim: §7 Q1].

This file holds everything the theorem is stated in beyond the translated Go and the framework, in
reading order: the deployment (`rabia_dist.Deployment`, Go's `rabianet.Deployment` field by field), the
deployment as a Go value (`deploymentLit`), the machines and their programs (`machines`), and the
statement (`rabia_robust.spec`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Rabia.GeneratedProof.rabia.examples.rabianet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement
public import Proof.github_com.go_redis.redis.v8.Init
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace rabia_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `rabianet.ServerAddrs`: a server machine's Rabia proxy address (where clients connect), its
network layer's (where the servers connect to one another) and its configuration listener's. -/
structure ServerAddrs where
  proxy : GoString
  net : GoString
  conf : GoString

/-- Go's `rabianet.ClientAddrs`: a client machine's serve address (the orchestrator's calls) and its
configuration listener's. -/
structure ClientAddrs where
  serve : GoString
  conf : GoString

/-- Go's `rabianet.Deployment`: the server machines (`servers[i]` runs Rabia server `i`) and the client
machines (`clients[c]` is client `c`'s, Rabia client id `c`). Which deployments the programs run is
Go's `rabianet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 27` clients, every address valid
(`Net.addrOk`) and distinct from the others; on any other deployment every machine's program returns
at once. -/
structure Deployment where
  servers : List ServerAddrs
  clients : List ClientAddrs

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

/-- **The deployment as a Go value**: the composite literal
`rabianet.Deployment{Servers: []rabianet.ServerAddrs{{Proxy: …, Net: …, Conf: …}, …},
Clients: []rabianet.ClientAddrs{{Serve: …, Conf: …}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let srvE (s : ServerAddrs) := KeyedElement none (ElementExpression rabia.examples.rabianet.ServerAddrs.ty
    (lit rabia.examples.rabianet.ServerAddrs.ty [fld go!"Proxy" go.string (Val #s.proxy),
      fld go!"Net" go.string (Val #s.net), fld go!"Conf" go.string (Val #s.conf)]))
  let cliE (c : ClientAddrs) := KeyedElement none (ElementExpression rabia.examples.rabianet.ClientAddrs.ty
    (lit rabia.examples.rabianet.ClientAddrs.ty [fld go!"Serve" go.string (Val #c.serve),
      fld go!"Conf" go.string (Val #c.conf)]))
  lit rabia.examples.rabianet.Deployment.ty
    [fld go!"Servers" (go.GoType.SliceType rabia.examples.rabianet.ServerAddrs.ty)
       (lit (go.GoType.SliceType rabia.examples.rabianet.ServerAddrs.ty) (d.servers.map srvE)),
     fld go!"Clients" (go.GoType.SliceType rabia.examples.rabianet.ClientAddrs.ty)
       (lit (go.GoType.SliceType rabia.examples.rabianet.ClientAddrs.ty) (d.clients.map cliE))]

variable [GoSemanticsFunctions]

/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `rabianet`'s initialization, then its entry point on the deployment as a Go value:

* the orchestrator (`σ 0`): `rabianet.Orch(d)` (`WellFormed(d)`, then: the configuration chosen and
  sent, `remote.Check` of the clients' operations);
* client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`): `rabianet.Client(d, c)` (`WellFormed(d)`
  and `c < len(d.Clients)`, then its Rabia endpoint and `remote.ServeClient` at its serve address);
* server `i`'s machine (`σ (1 + d.clients.length + i)`, `i < d.servers.length`):
  `rabianet.Server(d, i)` (`WellFormed(d)` and `i < len(d.Servers)`, then Rabia server `i`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (rabia.examples.rabianet.initialize' #() ;; (@! rabia.examples.rabianet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (rabia.examples.rabianet.initialize' #() ;;
        (@! rabia.examples.rabianet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (List.range d.servers.length).map (fun (i : Nat) =>
      (rabia.examples.rabianet.initialize' #() ;;
        (@! rabia.examples.rabianet.Server) (deploymentLit d) #(W64 i), σ (1 + d.clients.length + i))))

end programs

end rabia_dist

/-! ## The statement -/

namespace rabia.examples.rabianet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def rabia_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [rabianet_sem : rabia.examples.rabianet.Assumptions]
    (d : rabia_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads : Nat),
    Robustness.Robust [] (rabia_dist.machines d σ) g threads remoteStepBound

/-- **Temporary**: `rabia_robust.spec` from go-redis's initializer's hypothesis (the class
`github_com.go_redis.redis.v8.InitHyp`, at every machine's heap, `remoteGF` the deployment's ghost
state), the form the proof has while go-redis's initializer is undecided (notes/rabia-plain-plan.md §7
Q1: go-redis imports `crypto/tls`, whose `init` panics under `GODEBUG=fips140=bogus`). It exists until
that is decided, and goes then (with its theorem `rabia_robust_of`) for `rabia_robust.spec` alone. -/
def rabia_robust_of.spec : Prop :=
  (∀ [GoGlobalContext] [HeapGS .hasLC github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.remoteGF]
      [go.Semantics],
    github_com.go_redis.redis.v8.InitHyp github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.remoteGF) →
  rabia_robust.spec

end rabia.examples.rabianet
end Perennial
