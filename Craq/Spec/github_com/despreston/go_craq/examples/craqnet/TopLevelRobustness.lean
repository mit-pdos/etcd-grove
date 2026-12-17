/- Lean-first (no Rocq counterpart).

**craq: a key-value store replicated by go-craq's chain replication over net/rpc over HTTP over
Go's net** (dsverify-lab's craq-bump-1 fork of despreston/go-craq and our driver,
`examples/dsverify/craq`), **over every deployment** `d` (`craq_dist.Deployment`, Go's
`craqnet.Deployment`: the coordinator machine's net/rpc address, each chain machine's net/rpc and
configuration addresses, each client machine's serve and configuration addresses), passed to every
machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d` (Go's
`craqnet.WellFormed`: 1 to `MaxNodes` = 255 chain nodes, 1 to `MaxClients` = `2 ^ 30` clients,
every address valid and distinct from the others) and returns at once if the check fails, so the
statement assumes nothing of `d`: on a malformed deployment every machine stops after its check.
The bounds: on the chain nodes, the code's (the configuration message carries the number of chain
nodes, and each removal its node's index, in one byte); on the clients, `MaxClients` = `2 ^ 30`,
the proof's, remote's checker's (`remote.Check`'s spec takes fewer than `2 ^ 31` client addresses,
and their number times the operations per client below `2 ^ 60`). The machines
(`craq_dist.machines d σ`, from the local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `craqnet.Orch(d)`): chooses a configuration (the chain is every chain
  machine; at random, how many of its last nodes join only after the clients have started, 0 to 2
  and fewer than the chain's length, and whether every client reads at that early tail or each at a
  node of its own) and one or two removals (each: a client machine, a chain node, and after how many
  of that client's operations), and sends it to every client machine (each its own removals) and
  every chain machine, each until it acknowledges it; then `remote.Check` of the clients' operations,
  a number drawn at random from 1 to `K` (6) each, against the key-value map with pending puts
  (porcupine over `craqnet.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `craqnet.Client(d, c)`): waits for the configuration, starts
  its removals (each, once enough of its operations have ended, the coordinator's `RemoveNode` of the
  node over net/rpc, as the coordinator's ping loop calls it when a ping fails), then
  `remote.ServeClient` at its serve address, an operation a put (the coordinator's `Write`) or a get
  (a chain node's `Read`), each over net/rpc on a connection of its own;
* the coordinator's machine (`σ (1 + m)`, `m` the number of clients, `craqnet.Coordinator(d)`):
  go-craq's coordinator, its net/rpc methods served over HTTP at its address
  (`http.ListenAndServe`), and its ping loop;
* chain machine `i`'s (`σ (2 + m + i)`, `craqnet.Node(d, i)`): waits for the configuration, then runs
  chain node `i` over the in-memory store, its net/rpc methods served over HTTP at its address, and
  after a delay announces itself to the coordinator (`AddNode`), which appends it to the chain.

**What porcupine is asked to accept.** An operation is a put of a value at one of two keys, or a get
of a key; client `c`'s `j`-th operation, if a put, puts `"v<c>-<j>"` (`c` and `j` in decimal), so no
two puts put the same value and a get's value names the one put it can come from. The model
(`Model()`) accepts a history only if its operations can be put in one order, consistent with real
time (an operation that returned before another was called comes first), in which every answered put
sets its key to its value, every answered get returns its key's value at its point (not found if it
has none), and every put of unknown outcome takes effect once, at some point after its call, or
never. A put whose call fails, and a get no attempt of which is answered, are unknown; a get of
unknown outcome constrains nothing. So a get that returns a value no put of its key wrote, a value
overwritten before the get was called, or nothing after an answered put of its key, is rejected.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps along which every machine keeps
fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); go-craq's and
the driver's own panics are excluded too.

**The bounds.** Deployment: at most `MaxNodes` = 255 chain nodes (the code's) and at most
`MaxClients` = `2 ^ 30` clients (the proof's, remote's checker's), both checked by `WellFormed`
(above). Steps: the proof's; remote's clock hands out one receipt per step and its counters must
not wrap (`remoteStepBound`). Threads: net/rpc's server and net/http's first initialization
(`rpcThreadBound`, above).

**The machines' initial state**: nothing beyond what `Robust` requires. The deployment is checked by the programs (above); the configuration is chosen by
the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to be
a fresh Go process and the machines and the network to start in their extensions' initial states (no
listener, no connection). The class is the translation's package assumption (`craqnet.Assumptions`);
the extension is the net extension (`netExts`), closed world (only the deployment's machines use the
network). Trusted besides: the Goose translation of the fork and the driver
(`Craq/Code/github_com/despreston/`), the net/rpc and net/http models (`Net/`) with the codec generated
from `examples/craqnet/rpc.toml` (`models/net/rpc/rpcgen.py`), and the named axioms listed in
`etc/tcb-collections/craq.txt`: craq's three of Go's `log` (`log.Default`, `*Logger`'s `Printf` and
`Println` on the operands craq logs, `Craq/LogAx.lean`). (Net's `net.http.wp_initialize'` and
`net.http.wp_init_first`, interim axioms until 2026-12-16, are proved, #61.) `http.ListenAndServe` is Net's, proved (`net.http.ListenAndServe.spec_rpc`).

This file holds everything the theorem is stated in beyond the translated Go and the framework, in
reading order: the deployment (`craq_dist.Deployment`, Go's `craqnet.Deployment` field by field), the
deployment as a Go value (`deploymentLit`), the machines and their programs (`machines`), and the
statement (`craq_robust.spec`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Craq.GeneratedProof.github_com.despreston.go_craq.examples.craqnet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace craq_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `craqnet.NodeAddrs`: a chain machine's net/rpc address (where its node serves net/rpc over
HTTP, and the address it announces to the coordinator) and its configuration listener's. -/
structure NodeAddrs where
  rpc : GoString
  conf : GoString

/-- Go's `craqnet.ClientAddrs`: a client machine's serve address (the orchestrator's calls) and its
configuration listener's. -/
structure ClientAddrs where
  serve : GoString
  conf : GoString

/-- Go's `craqnet.Deployment`: the coordinator machine's net/rpc address, the chain machines
(`nodes[i]` runs chain node `i`) and the client machines (`clients[c]` is client `c`'s). Which
deployments the programs run is Go's `craqnet.WellFormed`: 1 to `MaxNodes` = 255 nodes, 1 to
`MaxClients` = `2 ^ 30` clients, every address valid (`Net.addrOk`) and distinct from the others; on
any other deployment every machine's program returns at once. -/
structure Deployment where
  coordinator : GoString
  nodes : List NodeAddrs
  clients : List ClientAddrs

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

open github_com.despreston.go_craq.examples in
/-- **The deployment as a Go value**: the composite literal
`craqnet.Deployment{Coordinator: …, Nodes: []craqnet.NodeAddrs{{RPC: …, Conf: …}, …},
Clients: []craqnet.ClientAddrs{{Serve: …, Conf: …}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let nodeE (s : NodeAddrs) := KeyedElement none (ElementExpression craqnet.NodeAddrs.ty
    (lit craqnet.NodeAddrs.ty [fld go!"RPC" go.string (Val #s.rpc), fld go!"Conf" go.string (Val #s.conf)]))
  let cliE (c : ClientAddrs) := KeyedElement none (ElementExpression craqnet.ClientAddrs.ty
    (lit craqnet.ClientAddrs.ty [fld go!"Serve" go.string (Val #c.serve),
      fld go!"Conf" go.string (Val #c.conf)]))
  lit craqnet.Deployment.ty
    [fld go!"Coordinator" go.string (Val #d.coordinator),
     fld go!"Nodes" (go.GoType.SliceType craqnet.NodeAddrs.ty)
       (lit (go.GoType.SliceType craqnet.NodeAddrs.ty) (d.nodes.map nodeE)),
     fld go!"Clients" (go.GoType.SliceType craqnet.ClientAddrs.ty)
       (lit (go.GoType.SliceType craqnet.ClientAddrs.ty) (d.clients.map cliE))]

variable [GoSemanticsFunctions]

open github_com.despreston.go_craq.examples in
/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `craqnet`'s initialization, then its entry point on the deployment as a Go value: the
orchestrator (`σ 0`), client `c`'s machine (`σ (1 + c)`), the coordinator's (`σ (1 + m)`, `m` the
number of clients), chain machine `i`'s (`σ (2 + m + i)`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (craqnet.initialize' #() ;; (@! craqnet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (craqnet.initialize' #() ;; (@! craqnet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (craqnet.initialize' #() ;; (@! craqnet.Coordinator) (deploymentLit d),
        σ (1 + d.clients.length)) ::
     (List.range d.nodes.length).map (fun (i : Nat) =>
      (craqnet.initialize' #() ;; (@! craqnet.Node) (deploymentLit d) #(W64 i),
        σ (2 + d.clients.length + i))))

end programs
end craq_dist

/-! ## The statement -/

namespace github_com.despreston.go_craq.examples.craqnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

/-- See the file header. -/
def craq_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [craqnet_sem : github_com.despreston.go_craq.examples.craqnet.Assumptions]
    (d : craq_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (craq_dist.machines d σ) g rpcThreadBound remoteStepBound

end github_com.despreston.go_craq.examples.craqnet
end Perennial
