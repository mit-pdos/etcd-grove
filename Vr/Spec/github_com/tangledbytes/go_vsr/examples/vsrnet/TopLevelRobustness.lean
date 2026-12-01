/- Lean-first (no Rocq counterpart).

**vr: a key-value store replicated by go-vsr (Viewstamped Replication) over Go's net** (dsverify-lab's
fork of tangledbytes/go-vsr and our driver, `examples/dsverify/vr`), **over every deployment** `d`
(`vr_dist.Deployment`, Go's `vsrnet.Deployment`: each server machine's go-vsr and configuration
addresses, each client machine's serve, configuration and go-vsr addresses), passed to every machine's
program as a Go value (`deploymentLit d`, below). Every program first checks `d` (Go's
`vsrnet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 13` clients, every address valid and distinct from
the others, and the servers' go-vsr addresses increasing in go-vsr's member order) and returns at once
if the check fails, so the statement takes no premise on `d`: on a malformed deployment every machine
stops after its check. The bounds: the configuration carries its number of replicas in one byte; the
proof bounds every message by the number of clients; go-vsr's replicas and clients sort their members
with `ipv4port.Less`, which orders different IPs by their first two bytes only, and a replica's ID is
its address's place in that order. The machines (`vr_dist.machines d σ`, from the local states `σ k`),
none of which crashes:

* the orchestrator (`σ 0`, `vsrnet.Orch(d)`): chooses a configuration (the replicas' heartbeat and the
  clients' request timeouts, at random; the number of replicas, the number of servers) and sends it to
  every client machine and every server, each until it acknowledges it; then `remote.Check` of the
  clients' operations, a number drawn at random from 1 to `Ops` (8) each, against the key-value map
  with pending puts (porcupine over `vsrnet.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `vsrnet.Client(d, c)`): waits for the configuration, makes its
  go-vsr client (ID `c + 1`, every server's go-vsr address a member), then `remote.ServeClient` at its
  serve address, an operation one request through that client, polled until its reply or a bound on
  the polls;
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `vsrnet.Server(d, i)`): waits for
  the configuration, then runs go-vsr replica `i` (every server's go-vsr address a member) serving the
  key-value store `vsrkv`, its event loop forever. Every server is a replica.

**What porcupine is asked to accept.** An operation is a put of a value at one of two keys, or a get
of a key; a put's value names its client (`"v<c>-<r>"`), so two clients never put the same value. A
put is the replicated operation `SET k v`, a get `GET k`, both through go-vsr's log; the store answers
a get with the key's value. An operation that gets no reply within its polls, or whose request could
not be sent, is unknown, and so is every later operation of its client (go-vsr's client keeps the
request pending). The model (`Model()`) accepts a history only if its operations can be put in one
order, consistent with real time (an operation that returned before another was called comes first),
in which every answered put sets its key to its value, every answered get returns its key's value at
its point (nothing if it has none), and every put of unknown outcome takes effect once, at some point
after its call, or never. So a get that returns a value no put of its key wrote, a value overwritten
before the get was called, or nothing after an answered put of its key, is rejected. A get of unknown
outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `threads` live threads, for every `threads`, no thread of any machine is stuck and none has
a top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); the replicas' and
clients' own panics (go-vsr's assertions, an index out of range) are excluded too.

**The bounds** are the proof's. Steps: remote's clock hands out one receipt per step and its counters
must not wrap (`remoteStepBound`, `Net/Proof/.../examples/lib/remote/Bounds.lean`). Threads: none.

**Premises**: none. The deployment is checked by the programs (above); the configuration is chosen by
the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to be
a fresh Go process and the machines and the network to start in their extensions' initial states (no
listener, no connection). The class is the translation's package assumption (`vsrnet.Assumptions`);
the extension is the net extension (`netExts`), closed world (only the deployment's machines use the
network). Trusted besides: the Goose translation of the fork and the driver
(`Vr/Code/github_com/tangledbytes/`), the `encoding/json` model (`models/encoding/json`) with the codec
generated from `examples/vsrnet/json.toml` (`models/json/jsongen.py`), the `log/slog` model (translated
with its bodies); the axioms the proof rests on are listed in `etc/tcb-collections/vr.txt` (none).

This file holds everything the theorem is stated in beyond the translated Go and the framework, in
reading order: the deployment (`vr_dist.Deployment`, Go's `vsrnet.Deployment` field by field), the
deployment as a Go value (`deploymentLit`), the three programs (`orchProg`, `clientProg`,
`serverProg`), the machines (`machines`), and the statement (`vr_robust.spec`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Vr.GeneratedProof.github_com.tangledbytes.go_vsr.examples.vsrnet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace vr_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `vsrnet.ServerAddrs`: a server machine's go-vsr address (its replica's) and its
configuration listener's. -/
structure ServerAddrs where
  vsr : GoString
  conf : GoString

/-- Go's `vsrnet.ClientAddrs`: a client machine's serve address (the orchestrator's calls), its
configuration listener's, and its go-vsr client's own (parsed by go-vsr, never listened on). -/
structure ClientAddrs where
  serve : GoString
  conf : GoString
  vsr : GoString

/-- Go's `vsrnet.Deployment`: the server machines (`servers[i]` runs replica `i`) and the client
machines (`clients[c]` is client `c`'s, go-vsr client ID `c + 1`). Which deployments the programs
run is Go's `vsrnet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 13` clients, every address valid
(`Net.addrOk`) and distinct from the others, the servers' go-vsr addresses increasing in go-vsr's
member order; on any other deployment every machine's program returns at once. -/
structure Deployment where
  servers : List ServerAddrs
  clients : List ClientAddrs

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.tangledbytes.go_vsr.examples in
/-- **The deployment as a Go value**: the composite literal
`vsrnet.Deployment{Servers: []vsrnet.ServerAddrs{{VSR: …, Conf: …}, …},
Clients: []vsrnet.ClientAddrs{{Serve: …, Conf: …, VSR: …}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let srvE (s : ServerAddrs) := KeyedElement none (ElementExpression vsrnet.ServerAddrs.ty
    (lit vsrnet.ServerAddrs.ty [fld go!"VSR" go.string (Val #s.vsr), fld go!"Conf" go.string (Val #s.conf)]))
  let cliE (c : ClientAddrs) := KeyedElement none (ElementExpression vsrnet.ClientAddrs.ty
    (lit vsrnet.ClientAddrs.ty [fld go!"Serve" go.string (Val #c.serve),
      fld go!"Conf" go.string (Val #c.conf), fld go!"VSR" go.string (Val #c.vsr)]))
  lit vsrnet.Deployment.ty
    [fld go!"Servers" (go.GoType.SliceType vsrnet.ServerAddrs.ty)
       (lit (go.GoType.SliceType vsrnet.ServerAddrs.ty) (d.servers.map srvE)),
     fld go!"Clients" (go.GoType.SliceType vsrnet.ClientAddrs.ty)
       (lit (go.GoType.SliceType vsrnet.ClientAddrs.ty) (d.clients.map cliE))]

variable [GoSemanticsFunctions]

open github_com.tangledbytes.go_vsr.examples in
/-- **The orchestrator's machine's program**: `vsrnet`'s initialization, then `vsrnet.Orch(d)`
(`WellFormed(d)`, then: the configuration chosen and sent, `remote.Check` of the clients'
operations). -/
def orchProg (d : Deployment) : Expr :=
  vsrnet.initialize' #() ;;
  App (Val (@! vsrnet.Orch)) (deploymentLit d)

open github_com.tangledbytes.go_vsr.examples in
/-- **Client `c`'s machine's program**: `vsrnet`'s initialization, then `vsrnet.Client(d, c)`
(`WellFormed(d)` and `c < len(d.Clients)`, then its go-vsr client and `remote.ServeClient` at its
serve address). -/
def clientProg (d : Deployment) (c : Nat) : Expr :=
  vsrnet.initialize' #() ;;
  App (App (Val (@! vsrnet.Client)) (deploymentLit d)) (Val #(W64 c))

open github_com.tangledbytes.go_vsr.examples in
/-- **Server `i`'s machine's program**: `vsrnet`'s initialization, then `vsrnet.Server(d, i)`
(`WellFormed(d)` and `i < len(d.Servers)`, then go-vsr replica `i`). -/
def serverProg (d : Deployment) (i : Nat) : Expr :=
  vsrnet.initialize' #() ;;
  App (App (Val (@! vsrnet.Server)) (deploymentLit d)) (Val #(W64 i))

/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`: the
orchestrator (`σ 0`), client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`), server `i`'s
machine (`σ (1 + d.clients.length + i)`, `i < d.servers.length`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (orchProg d, σ 0) ::
    ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
     (List.range d.servers.length).map (fun i => (serverProg d i, σ (1 + d.clients.length + i))))

end programs

end vr_dist

/-! ## The statement -/

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def vr_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [vsrnet_sem : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
    (d : vr_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads : Nat),
    Robustness.Robust [] (vr_dist.machines d σ) g threads remoteStepBound

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
