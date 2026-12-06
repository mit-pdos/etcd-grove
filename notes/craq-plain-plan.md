# craq as a plain top-level example (2026-12-01; etcd-grove#76)

Branch `craq-plain-h6/2026-12-01` (helper h6 of track i76), off `craq-plain/2026-12-01` `a3ba002767`.
Phase 1 of converting the craq kit to vr's form (`notes/vr-plain-plan.md`, its template; the plans of
swiftpaxos and rabia, `origin/swiftpaxos-plain/2026-12-01:notes/swiftpaxos-plain-plan.md`,
`origin/rabia-plain/2026-12-01:notes/rabia-plain-plan.md`, its models): this plan and the Go driver
change. No Lean file is touched; phase 1 lands nothing (the translation in the tree is still the kit's
until phase 2 regenerates it: `etc/goose.py --check` fails on this branch, as on vr's after its phase 1).

Today: the kit `etc/dsv/craq.py`; the kitgen-generated statement
`Dsverify/Spec/github_com/despreston/go_craq/examples/craqnet/TopLevelRobustness.lean`
(`craq_remote_robust`: 12 `cmd.*.Assumptions` binders, `go.BasicIntoValInj`, the premise
`∀ G L, letI := heapAt G L; ∀ π, RpcHttpServe remoteGF`, one fixed deployment `craqKitAddrs`
under `DistDeploy`, `Robust … rpcThreadBound remoteStepBound`); the Lean under
`Dsverify/{Code,GeneratedProof,Proof,Spec}/github_com/despreston/` (198 files: go-craq's protocol proof
`Proof/…/go_craq/Craq/`, 25k lines; the kit's `examples/craqnet/`, 7.8k lines, plus 48 generated `cmd`
files); the Go in `examples/dsverify/craq` (the fork's packages, unchanged, and our driver
`examples/craqnet`); history in `notes/dsv-craq.md` (log axioms: `notes/dsv-fix6.md`); trust base
`etc/tcb-collections/dsv-craq.txt` (craq's three log axioms `LogDefault`, `LoggerPrintf`,
`LoggerPrintln` over the opaque `StdLogger`, `Craq/LogAx.lean`; Net's interim
`net.http.wp_initialize'`, `net.http.wp_init_first`). Those axioms stay named axioms (the round's
decision: the conversion is about form).

Decisions already made for the round (#76, not reopened here): names `craq_robust`, `craq_dist`, goose
project `craq`, collection `craq.txt`, part `Craq/`; no corollary at the old deployment; no
`go.BasicIntoValInj` binder; N = the number of chain machines (every chain machine runs a node); common
homes for anything shared; existing trust-boundary axioms stay named axioms; **no statement premise of
any kind**: craq's `RpcHttpServe` premise needs a decision (§7, Q1).

## 1. The deployment's bounds (from the Go)

The system: go-craq's coordinator (`coordinator.New`, its net/rpc server over HTTP, its ping loop), N
chain nodes (`node.New` over the in-memory store `store/kv`, each its net/rpc server over HTTP, each
announcing itself to the coordinator, `Node.Start` → `AddNode`), clients (a put is the coordinator's
`Write`, a get a chain node's `Read`, over `transport/netrpc`). What it and the driver need of the
addresses, and so what `WellFormed` checks (`examples/dsverify/craq/examples/craqnet/deployment.go`):

| check | why | where |
|---|---|---|
| 1 to `MaxNodes` = 255 chain nodes | **the code's**: the configuration message carries N (`len(d.Nodes)`) in one byte, and each removal its node's index in one byte (`craqnet.go`, `Conf.encode`, `decode`). go-craq itself has no bound (the coordinator's `replicas` is a slice, `coordinator.go:33`); nor has the proof: the protocol is stated over any chain (`Craq/Iface.lean:52-60`, `Cfg.chain : List GoString`, `craqCtx`: `chain.Nodup`, `cAddr ∉ chain`, `"" ∉ chain`, `∀ b ∈ chain, b.length < 256`; `craq_alloc.spec`, `Craq/Protocol.lean:251`, over any `Nodup` list) | `deployment.go`, `MaxNodes` |
| at least 1 node | the code: `choose` draws `Late` below `min(3, N)` and `plan` a removal's node below `N` (`rnd(0)` divides by zero); go-craq runs a chain of one (head and tail; the coordinator never removes the last node, `coordinator.go` `RemoveNode`, `errLastNode`): `TestDeployment` runs it | `craqnet.go:124-143` (`choose`, `plan`) |
| at least 1 client, at most `MaxClients` = `2 ^ 30` (the proof's; added in phase 2, see Q2) | the code: `plan` draws each removal's client below the number of clients (`rnd(nc)`). No upper bound in the code (client `c` is its index in `d.Clients`; remote's clients are a slice; `readAt` is `c mod N`) nor in the proof (remote's `mapCtx_alloc` takes any `Nodup` address list; nothing per client is bounded); so none is checked (vr's `MaxClients` was its proof's message bound, rabia's its code's `uint32` ids; craq has neither) | `craqnet.go:140` |
| every address `AddrOk` (the net extension's `addrOk`: canonical `a.b.c.d:p`, first octet 1-223, port outside Linux's ephemeral range) | go-craq parses no address (`rpc.DialHTTP` and `http.ListenAndServe` take the strings; node addresses are compared as strings, `coordinator.go` `findReplicaIndex`, `node.go:287,308`); the check is the network model's (`DistDeploy`'s `∀ a ∈ addrs, addrOk a` today): it tells configured addresses from accepted connections' ephemeral sources. It also gives the protocol's `"" ∉ chain` (go-craq's "no neighbour" is `""`, `node.go:290,311,433,512`) and `b.length < 256` (an `addrOk` address has at most 21 bytes; `Craq/WireLen.lean`'s frame bounds) | hraftnet's/vsrnet's `AddrOk` and `decimal`, copied byte for byte (`deployment.go:78-123`) |
| every address distinct from the others | one listener per address: the coordinator's and each node's `http.ListenAndServe`, each chain and client machine's configuration listener (`awaitConf`), each client's `remote.ServeClient`; the coordinator identifies a node by its address string (`findReplicaIndex`, `RemoveNode(address)`), so two nodes at one address would be one; the protocol needs `chain.Nodup` and `cAddr ∉ chain` (`craqCtx`) | `deployment.go:61-76` |

No order check (vr's `InOrder`): go-craq sorts nothing; the chain's order is the coordinator's order of
`AddNode` calls. No wildcard listener (swiftpaxos's `portAlone`): every listener is at its own address
(`http.ListenAndServe(addr, nil)`, `net.Listen("tcp", addr)`), so the bridge gets no `las`.

Configuration (chosen by the orchestrator, checked by each machine's `decode`): `N = len(d.Nodes)`
(the round's decision; today 3, 4 or 5 of five chain machines, the others idle); `Late` (how many of the
last nodes join only after the clients started) at random in `0..min(2, N-1)` (today 0-2 with `N ≥ 3`;
**`Late < N` is new**: it keeps one node joining early, and the tail-read index `N-1-Late` a node's);
`ReadTail` at random as today. A removal's `Node` is now a node's index in `d.Nodes` (was the server
machine id `2..N+1`); its client is drawn below the number of clients (was `NC` = 5). Per client: 1 to
`K` = 6 operations (`Orch` draws it), as today. Values: `Gen` unchanged (`"v<c mod 10><d>"`, not
distinct between clients; the model does not need them distinct: porcupine searches every order, a
pending put is matched by key and value, swiftpaxos's choice). Keys `"k0"`, `"k1"` (the proof's
`keyOk`: at most 2 bytes), values shorter than 256 bytes (`kvOk`): unchanged.

## 2. The Go change (done)

`examples/dsverify/craq/examples/craqnet/` (our driver; go-craq's `coordinator`, `node`, `store`,
`transport` unchanged):

- `deployment.go` (new): `NodeAddrs{RPC, Conf}`, `ClientAddrs{Serve, Conf}`, `Deployment{Coordinator,
  Nodes, Clients}` (the coordinator needs no configuration, so it has one address; the old unused
  `ConfAddrs()[NC]` is gone), `MaxNodes` (255), `Deployment.Addrs()`, `WellFormed`, `AddrOk` and
  `decimal` (vsrnet's, itself hraftnet's, copied byte for byte so that their proofs are reused),
  `ExampleDeployment()` (the old fixed addresses, `127.0.0.1:75xx`, less the coordinator's unused
  configuration address).
- `craqnet.go` (was `kit.go`): a package header in vsrnet's style (the machines, the removals, the
  workload, exactly what porcupine accepts); four entry points, each first `WellFormed(d)` (and an
  index check) and returning at once if it fails: `Orch(d)`, `Client(d, c)`, `Coordinator(d)`,
  `Node(d, i)` (0-based; was `Server(id)`, `id` 1 the coordinator, `2..6` the chain machines).
  `choose(n)` (`N = n`, `Late` below `min(3, n)`), `plan(conf, nc)`, `decode(b, n)` (accepts exactly
  what `choose(n)`/`plan` can send: `N = n`, `Late ≤ MaxLate`, `Late < N`, a removal's node `< N`),
  `configure(d, conf, rs)` (to every client machine, then every chain machine), `awaitConf(addr, n,
  ch)`, `Sys.d`, `newSys(d, c)`, `remove` (the coordinator at `d.Coordinator`, the node at
  `d.Nodes[r.Node].RPC`), `readAt` an index (`N-1-Late` or `c mod N`), `op` over `s.d`, `joinMs(i,
  conf)` by index, `runNode(d, i, conf)`, `serveAddrs(d)`, `digits` (vsrnet's, for the log lines of
  `N` and node indices above 9); `MaxLate` (2) named. Gone: `NC`, `MaxChain`, `ServerAddrs()`,
  `ClientAddrs()`, `ConfAddrs()`, `Server(id)`, and the idle chain machines (a chain machine idles only
  after its server stops, as before). The model, the codec and `Gen` are unchanged.
- `cmd/` (the twelve per-machine mains) deleted: the programs are the entry points applied to the
  deployment's Go value, as vr's and hraft's.
- `craqnet_test.go` (was `kit_test.go`): `TestWellFormed` (random deployments of 1 to 255 nodes and 1 to
  300 clients, the corners with 2000 clients, `ExampleDeployment`; each kind of malformed one refused:
  sizes 0 and 256, the empty deployment, repeated addresses within and across roles (the coordinator's
  included), an ephemeral port, no port, a host name, a leading zero, port 0, port 65536, a wildcard
  coordinator, the empty address, an octet above 255, class E), `TestBadDeployment` (every program
  returns at once on a malformed deployment, the empty one, or an index that is no machine's),
  `TestDeployment` (non-vacuity: `CRAQNET_RUNS` runs, default 8, `CRAQNET_PAR` at once, default 4; run
  `i` a random well-formed deployment of `1 + i % 7` nodes and 1-6 clients on loopback addresses
  (127.0.0.0/8, no namespace needed), the coordinator and each node a process of its own running
  `Coordinator(d)`/`Node(d, i)` (net/rpc's `DefaultServer` and `DefaultServeMux` are a process's), the
  clients `Client(d, c)` in the run's process, then `Orch`'s steps with `remote.Run` in place of
  `remote.Check`: porcupine must accept every history, every run must answer some operation (no machine
  stuck at its start), and over the runs gets must find values, removals must be asked for, and chains
  of 1, 2 and more than 2 nodes, late joins and both read modes must run), `TestConfCodec` (per `n` in
  1..255: every `choose(n)`/`plan` message crosses the wire, a machine of `n+1` nodes refuses it), and
  the old `TestControlPhantom`, `TestModel`, and `rpc_gen_test.go`'s `TestRPCCodecAgainstGob`, `TestRPCReceivers` (unchanged).
- `rpc.toml`: its comment only ("the craq driver", `craqnet.go`); `rpcgen.py --check` passes.

Results (go1.27.3, `GOTOOLCHAIN` as `etc/goose.py` pins): `go build ./...`, `go vet ./examples/craqnet/`
clean, `gofmt` clean on the driver; `go test ./...` passes (the module; `craqnet` 5.5 s).
`CRAQNET_RUNS=48 CRAQNET_PAR=6`: 48 runs in 18 s, porcupine `Ok` in every one, 959 operations answered,
328 gets found a value, 14 removals asked for, `N = 1` in 7 runs, `N = 2` in 7, `N > 2` in 34 (up to
7), `Late > 0` in 23, tail reads in 27, apportioned in 21, 30 distinct (nodes, clients) shapes. (The
model build, `-tags netmodel` over a `models/goroot.py` GOROOT, was not run.)

`etc/goose.py --check --project dsv-craq`, with `etc/dsv/craq.py`'s package list without the twelve
`./examples/craqnet/cmd/*` entries (`packages=["./transport", "./transport/netrpc", "./store",
"./store/kv", "./node", "./coordinator", "./examples/craqnet"]`; a local edit, not committed: phase 2's)
translates the new package without error and reports the expected 26 differing files (`Code` and
`GeneratedProof` of `examples/craqnet` and of the twelve removed commands).

## 3. The statement (draft)

Name `craq_robust` (`craq_remote_robust` retires), definitions in `craq_dist`. Its form is vr's and
swiftpaxos's: every deployment, no premise, the machines from `craq_dist.machines d σ`, the structures,
`deploymentLit`, the programs and `machines` in the statement file. It differs from vr's in **the
thread bound, fixed** at `rpcThreadBound` (`2 ^ 30`, `Net/Proof/.../examples/lib/remote/Bounds.lean`),
as today and as swiftpaxos's: the coordinator and the nodes run net/rpc's server under net/http's
server; Net's `Server.ServeHTTP.spec`/`ServeCodec.spec` need the machine's `threadBound ≤ 2 ^ 31` (the
server's `sync.WaitGroup` counter is an `int32`) and net/http's first initialization
(`net.http.wp_init_first`) `≤ 2 ^ 30` (the reader-slot pools of `DefaultServeMux`'s `RWMutex`). The
extension is `netExts` (no hashing). One assumption class, `craqnet.Assumptions`.

`Craq/Spec/github_com/despreston/go_craq/examples/craqnet/TopLevelRobustness.lean`, draft:

```lean
/- Lean-first (no Rocq counterpart).

**craq: a key-value store replicated by go-craq's chain replication over net/rpc over HTTP over
Go's net** (dsverify-lab's craq-bump-1 fork of despreston/go-craq and our driver,
`examples/dsverify/craq`), **over every deployment** `d` (`craq_dist.Deployment`, Go's
`craqnet.Deployment`: the coordinator machine's net/rpc address, each chain machine's net/rpc and
configuration addresses, each client machine's serve and configuration addresses), passed to every
machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d` (Go's
`craqnet.WellFormed`: 1 to 255 chain nodes, at least one client, every address valid and distinct
from the others) and returns at once if the check fails, so the statement takes no premise on `d`:
on a malformed deployment every machine stops after its check. The bounds are the code's: the
configuration message carries the number of chain nodes, and each removal its node's index, in one
byte. The machines (`craq_dist.machines d σ`, from the local states `σ k`), none of which crashes:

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
of a key; a put's value is `"v"` and two digits (not distinct between clients). The model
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

**The bounds.** Deployment: the code's (above). Steps: the proof's; remote's clock hands out one
receipt per step and its counters must not wrap (`remoteStepBound`). Threads: net/rpc's server and
net/http's first initialization (`rpcThreadBound`, above).

**Premises**: none. The deployment is checked by the programs (above); the configuration is chosen by
the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to be
a fresh Go process and the machines and the network to start in their extensions' initial states (no
listener, no connection). The class is the translation's package assumption (`craqnet.Assumptions`);
the extension is the net extension (`netExts`), closed world (only the deployment's machines use the
network). Trusted besides: the Goose translation of the fork and the driver
(`Craq/Code/github_com/despreston/`), the net/rpc and net/http models (`Net/`) with the codec generated
from `examples/craqnet/rpc.toml` (`models/net/rpc/rpcgen.py`), and the named axioms listed in
`etc/tcb-collections/craq.txt`: craq's three of Go's `log` (`log.Default`, `*Logger`'s `Printf` and
`Println` on the operands craq logs, `Craq/LogAx.lean`), Net's interim `net.http.wp_initialize'` and
`net.http.wp_init_first` [, and `http.ListenAndServe`'s per Q1].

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
deployments the programs run is Go's `craqnet.WellFormed`: 1 to 255 nodes, at least one client,
every address valid (`Net.addrOk`) and distinct from the others; on any other deployment every
machine's program returns at once. -/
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

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def craq_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [craqnet_sem : github_com.despreston.go_craq.examples.craqnet.Assumptions]
    (d : craq_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (craq_dist.machines d σ) g rpcThreadBound remoteStepBound

end github_com.despreston.go_craq.examples.craqnet
end Perennial
```

(The machine order is today's: the orchestrator, the clients, then the servers, the coordinator
first. `craqnet.initialize'` runs net/rpc's and net/http's first initialization on the machine, as each
command's did; the orchestrator's boot, today its command's generated initializer spec, becomes the same
first-run boot as the others'.)

## 4. What each kit concept becomes, file by file

| today | becomes |
|---|---|
| `etc/dsv/craq.py` `GOOSE` | an ordinary `Project(name="craq", root="Craq", local="examples/dsverify/craq", …)` in `etc/goose.py`'s `PROJECTS` (vr's), packages without `cmd/` (§2); `lean_roots`: `github.com/despreston/go-craq=Craq`, the rest as today (remote and `net`, `vendor`, httpguts, `go/token` `=Net`; porcupine and the main tree's `=`); `owned`: `github_com/despreston`; `std_models` `net/rpc`, `net/http` unchanged |
| `etc/dsv/craq.py` `PKGS`/`PROGRAMS`/`MAIN`/`MAIN_GEN`/`HYP_INITS`/`special(g)` | a `Part(name='craq', root='Craq', …)` in `etc/gen-init.py`'s `PLAIN_PARTS`: `pkgs` without the twelve `cmd.*`; `programs={'github_com.despreston.go_craq.examples.craqnet': 'Proof/…/examples/craqnet/PkgTable.lean'}`; `main=['bufio','path','internal.bytealg','net.url','crypto.tls']`, `main_gen=['bufio']` (today's, net/http's closure); no `hyp_inits`; `special=craq_special` (today's `_CRAQ_ERRS` `errors.New` facts, moved unchanged). Net's `net/rpc`/`net/http` initializers stay `Net/`'s (`NET_AXIOM_INITS`), registered by Net's `Net/Proof/runtime/PkgInitNet.lean` (today craq's `InitLinked` files import `Dsverify/Proof/runtime/PkgInitDsv.lean` for them) |
| `etc/dsv/craq.py` `KITGEN` | gone. Its keys: the statement is hand-written (§3); `boot` → `etc/gen-driver-boottable.py`'s entry (below); `challenge_allow`, `allowed_axioms`, `prompt`, `proof_roots`: §6. craq's `rpc.toml` codec is checked by **no gate today** (`KITGEN` has no `codecs` key, unlike hraft's and swiftpaxos's): phase 2 adds `rpcgen.py --check` of it to `etc/gates.sh` (a list beside `jsoninputs`, shared with swiftpaxos's and hraft's once they leave kitgen) |
| `Spec/.../craqnet/TopLevelRobustness.lean` (kitgen's) | `Craq/Spec/…/examples/craqnet/TopLevelRobustness.lean`, hand-written (§3) |
| `Proof/.../craqnet/TopLevelDefs.lean` (`boot`, `system`, `craqKitAddrs`), `Addrs.lean` (`serverAddrs`, `clientAddrs`, `confAddrs`: kitgen's literals) | gone: the definitions in the statement file; the proof-side abbreviations (`orchProg`, `clientProg`, `coordProg`, `nodeProg`, `machines_eq` by `rfl`) in `ProgsLinked.lean`; the address lists become functions of `d` (`Deployment.addrs`, `chainAddrs d = d.nodes.map (·.rpc)`, `confAddrs d`, `serveAddrs d`) in a defs module `Deployment.lean` (vr's `DeployDefs.lean`/`DeployFns.lean`), the proofs take them from a class (`CraqCfg`: `cfgD : Deployment`, `cfgWF : cfgD.WF`, vr's `VsrWire.Cfg`) |
| `TopLevelWitness.lean` (`premise_sat%` (renamed 2026-12-05: `assumption_sat%`) of `DistDeploy craqKitAddrs`) | gone (no premise; vr kept a trivial one, rabia drops it: follow whichever the lead settles for the round) |
| `BootTable.lean` (kitgen's, 713), `BootCmdsLinked.lean` (kitgen's, 500), `Mains.lean` (403), `cmd/<n>/{Base,Init,PkgTable,InitLinked}.lean` (48 generated files, 6.2k lines) | `BootTable.lean` from `etc/gen-driver-boottable.py` (a `DRIVERS` entry: root `Craq`, program `craqnet`, owned `craqnet`, `transport.netrpc`, `net.rpc`, `net.http`, as kitgen's `boot.owned`); one boot of `craqnet`'s program, `BootLinked.lean` (169 today, `boot_craqnet`, `boot_netrpc`, kept) plus `ProgsLinked.lean` (`wp_orchProg`, `wp_clientProg`, `wp_coordProg`, `wp_nodeProg` and their `_bad` variants); `Proof/.../craqnet/PkgTable.lean` generated by gen-init |
| `Code`/`GeneratedProof` `.../craqnet/cmd/*` (24, goose's) | gone with the regeneration |
| `Kit.lean`, `KitDefs.lean`, `KitProof.lean`, `KitSpecs.lean` | renamed by content: `ClientSpec.lean` (`kvR`, the far side's store), `CodecDefs.lean`/`CodecProof.lean` (`wp_flag`, `wp_encStr`, `wp_decStr`; `Codec.wp_proof`, `Gen.wp_proof`; `wp_ServerAddrs`/`wp_ClientAddrs`/`wp_ConfAddrs` go, `wp_digits` is new, vr's), `Specs.lean` (the entry points' specs, `awaitConf`/`configure`); new `Deployment.lean`, `WellFormed.lean`, `AddrOk.lean`, `decimal.lean`, `Deployment__Addrs.lean`, `DeploymentLit.lean`, `DeployRepr.lean` (vr's, adapted) |
| `Dsverify/{Code,GeneratedProof,Proof,Spec}/github_com/despreston/` (198 files) | `Craq/{Code,GeneratedProof,Proof,Spec}/github_com/despreston/` (`git mv`, modules `Craq.*`; the protocol proof's own folder keeps its name, so `Craq.Proof.github_com.despreston.go_craq.Craq.Protocol`, …) |
| `Craq/HttpRpc.lean`'s `RpcHttpServe` (the statement's premise) | per Q1: gone (Net proves `ListenAndServe`), or a named axiom; `httpRpcAddr`, `muxOwner`, `defaultSrvFresh` stay (craq's vocabulary over Net's) |
| `Craq/LogAx.lean` (three axioms, `StdLogger`) | unchanged, in the part (names `Perennial.github_com.despreston.go_craq.Log*.wp_proof` unchanged, so `etc/tcb-baseline.txt` keeps its lines) |
| Lean names: `craqKitAddrs`, `serverAddrs`, `clientAddrs`, `confAddrs`, `cfgKit`, "the craq kit" in docstrings; the links' namespace `EtcdGrove.dsvcraq` | `d.addrs`, the class's functions; "craq"/"the driver"; `EtcdGrove.craq` |
| `notes/dsv-craq.md` | stays as history; its header points here; `etc/dsv/README.md` (lines 73-97: craq's premise and log axioms) drops craq from the kit lists |
| `etc/tcb-collections/dsv-craq.txt` | `craq.txt`, roots `^Craq/Proof/github_com/despreston/`; the axiom lines unchanged (± Q1) |
| `etc/iris-premise-baseline.txt:9` (craq's anonymous `RpcHttpServe` premise) | the line goes |
| `etc/exit-allow.txt:9` (`node/node.go`'s `log.Fatalf`) | unchanged (go-craq's code, unchanged) |

### What craq shares with the other Dsverify examples, and where it must go

From the import lines of craq's 198 files (every module they import outside
`github_com/despreston/`) and `etc/importers.py` over them (no module outside craq's tree imports any
of them):

| piece | craq uses | other users | home |
|---|---|---|---|
| `Dsverify/Proof/Bounds.lean` (`remoteStepBound`, `rpcThreadBound`) | the statement and the top level | swiftpaxos, epaxos, paxos, gryff, rabia, quepaxa | `Net/Proof/.../examples/lib/remote/Bounds.lean` (exists, vr's; same names): re-point |
| `Dsverify/Proof/math/rand/IntnPos.lean` (`wp_Intn_pos`) | `ClientProof`, `ServerProof` (`Orch`'s and `joinMs`'s `rand.Intn`) | epaxos, paxos, gryff, rabia, quepaxa, swiftpaxos | the main tree's `Proof/math/rand/IntnPos.lean` (exists, vr's): re-point. craq uses none of the other math/rand files (its `rand.Intn` is Perennial's, through `Perennial.Proof.math.rand.Link`) |
| **epaxos's deployment bridge** `robust_of_distProtoLisRBT` (`Dsverify/Proof/.../swiftpaxos_epaxos/examples/epaxosnet/Bridge.lean`, 234 lines: `robust_of_distBootLisRB`, `robust_of_distProtoLisRB`, `DistBootWpGT`, `nodeWp_of_distBootGT`, `robust_of_distBootLisRBT`, `robust_of_distProtoLisRBT`, `DistBootWpGTT`, `nodeWp_of_distBootGTT`, `robust_of_distBootLisRBTT`, `robust_of_distProtoLisRBTT`) | the top level (`…LisRBT` today, with `las = []`; `…LisRBTT` after Q1(a), below) | epaxos, gryff, hraft's `hraftnet` and `antithesis` (`…RBTT`); swiftpaxos has its own `_sha` copy | **`Net/Statement/DistBridgeLis.lean`**, beside `Net/Statement/DistBridge.lean`: the file imports only `Net.Statement.DistBridge` and is proved from Net's lemmas only (its own header: "Net could offer it"), so it moves verbatim, its namespace `Net` (as `DistBridge.lean`'s `robust_of_distProtoRB`). Then craq's part imports Net, not epaxos's tree. One shared step (the first of craq, epaxos, gryff, hraft to convert moves it; the others re-point one import line and one qualified name each: 6 files today). Its `Robust` statement is the extension-generic `Net/Statement/` one, so it is a base-tier module, importable from linking modules |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` (the part's `ExternalInit` registrations) | `transport/netrpc/InitLinked.lean`, `examples/craqnet/InitLinked.lean`, for Net's `net/rpc`, `net/http` | every kit | nothing to move: Net's `Net/Proof/runtime/PkgInitNet.lean` registers them (as Net's `rpcdriver`); gen-init's part machinery emits the import |
| `Proof/runtime/PkgInitFirst.lean`, `Proof/runtime/PkgInitExt`, `Proof/net/Init`, porcupine's and remote's `Init`, lintest, `txnwork.PendModel`, Net's `net`, `net/rpc`, `net/http`, remote, `Net.Statement.DistBridge` | | | already common homes: unchanged |
| `AddrOk`/`decimal` proofs | the driver (new) | vr, hraft (copies), rabia, swiftpaxos (planned copies) | a copy of vr's in the part (rabia's Q6: one shared Go package and proof is a separate item) |

So `Craq/` holds the fork's and the driver's translation and craq's own proofs, and imports the main
tree (`IntnPos`, `PkgInitFirst`, porcupine, lintest), Net (remote, `net`, net/rpc, net/http, `Bounds`,
`DistBridge`, `DistBridgeLis`) and Perennial. No copy of `Dsverify/`; nothing of craq goes elsewhere
(craq has no translated library of its own besides go-craq).

## 5. The Lean proof work (phase 2) and its size

**The protocol proof needs no change.** `Craq/` (go-craq's coordinator, node, store, netrpc
bindings, the codec, the protocol's ghost state: ~150 files, 25k lines) is already stated over any
chain (`Cfg.chain`, `craqCtx`, `craq_alloc.spec` over any `Nodup` list) and any coordinator address;
`git grep -w` of the fixed deployment's names and literals (`serverAddrs`, `clientAddrs`, `confAddrs`,
`craqKitAddrs`, `NC`, `MaxChain`, `ServerAddrs`, `ClientAddrs`, `ConfAddrs`, `127.0.0.1`) finds none
there. They are all in the driver's proofs, `examples/craqnet/`: **184 lines in 13 files**
(`TopLevelRobustness.lean` 54, `ClientProof.lean` 25, `ServerProof.lean` 20, `KitSpecs.lean` 20,
`Addrs.lean` 16 (goes), `Mains.lean` 13 (goes), `KitDefs.lean` 12, `ConfProof.lean` 12, `Conf.lean` 4,
`TopLevelDefs.lean` 3 (goes), the statement 2, `TopLevelWitness.lean` 2 (goes), `Kit.lean` 1), and 126
lines of those files' non-generated proofs use `decide`, `List.range`, or the literal bounds (`confOk`'s
`3 ≤ N ≤ 5`, `remOk`'s nodes `2..N+1`, `planOk`'s clients `< 5`, `Conf.lean:58-72`).

| piece | today | phase 2 | estimate |
|---|---|---|---|
| part move (`Dsverify.*` → `Craq.*`, 198 files), the bridge's move to `Net/Statement/DistBridgeLis.lean`, the re-pointed imports (`Bounds`, `IntnPos`, `PkgInitDsv`) | `Dsverify/` | `Craq/`, Net, main tree | mechanical (a script, vr's); the whole craq tree rebuilt once |
| `Conf.lean` (`confOk`, `remOk`, `planOk`) | `3 ≤ N ≤ 5`, `Late ≤ 2`, node `2..N+1`, client `< 5` | `N = n` (the deployment's), `Late ≤ 2`, `Late < N`, node `< N`, client `< nc` | 50 changed |
| `ConfProof.lean` (1169: `encode`, `decode`, `configure`, `awaitConf`, `sendConf`) | `decode`'s literal checks, `configure`'s loops over `NC` and `2..N+1` through `ConfAddrs()` | `decode(b, n)`, `configure(d, …)`'s two loops over `d`'s slices (vr's `Configure`), `awaitConf(addr, n, ch)` | 250-400 changed |
| `ClientProof.lean` (709: `Sys.end`, `readAt`, `remove`, `op`, `newSys`, `Client`, `Orch`) | `ServerAddrs()[…]`, `ConfAddrs()[c]`, `readAt`'s machine ids | `s.d`'s fields (`Sys.d`), `readAt` an index, `WellFormed` first and the index check, `choose(n)`, `plan(conf, nc)`, `serveAddrs(d)` | 200-350 changed |
| `ServerProof.lean` (562: `Server`, `runNode`, `Register`) | `Server(id)`'s three branches over `ServerAddrs()` | `Coordinator(d)`, `Node(d, i)`, `runNode(d, i, conf)`, `joinMs(i, conf)` by index; the idle branch only after `runNode` returns | 150-300 changed |
| `KitDefs`/`KitSpecs`/`Kit` (`cfgKit`, `wp_ServerAddrs`, …, `wp_digit`) | over the literal lists | over `CraqCfg`; `wp_digits` (vr's) | 100-200 changed |
| driver: `WellFormed`, `AddrOk`, `decimal`, `Deployment.Addrs`, `serveAddrs`, `deploymentLit`, `DeployRepr` | none | vr's `WellFormed.lean` (less `InOrder`), `AddrOk.lean` (317), `decimal.lean` (145), `Deployment__Addrs.lean` (263), `DeploymentLit.lean`, `DeployRepr.lean` adapted; plus the facts the protocol's start needs from `AddrOk` (`go!"" ∉`, `length < 256`) | 900-1200 (mostly adapted copies) |
| start and top level: `TopLevelRobustness.lean` (615), `BootLinked.lean` (169), `ProgsLinked.lean` (new) | twelve literal machines, `craq_alloc … serverAddrs.tail (by decide)`, `mapCtx_alloc … clientAddrs 18 (by decide)`, `robust_of_distProtoLisRBT craqKitAddrs []` under `DistDeploy` and the `RpcHttpServe` premise | vr's: `by_cases hD : d.WF`; well formed: the bridge at `d.addrs` (`Nodup` and `addrOk` from `WF`), `craq_alloc` at `chainAddrs d`, `craq_rpc_alloc` at the coordinator and the chain, remote's map at `serveAddrs d`, `confProto` at the configuration addresses, four machine kinds over `List.range`; malformed: the bridge at no address, every machine's `wp_*Prog_bad` | 600-900 |
| `http.ListenAndServe` (Q1 (a)) | the premise `RpcHttpServe` | Net: `net.http.ListenAndServe.spec_rpc` (`Net/Spec/net/http/ListenAndServe.lean`) proved over `Server.ListenAndServe`'s code (`shuttingDown` on a fresh server, the `addr == ""` branch, Net's `net.Listen`, then `Server.Serve` as `Serve.spec_rpc` proves it); it takes the calling goroutine's `threadTok` (as `Serve.spec_rpc`), so craq's top level moves to `…LisRBTT` (the main thread's token, as hraft's and gryff's) | 150-300 (Net) + 50 (craq) |

Total: about 2.5-3.7k lines new or changed (of which 1-1.5k new proof, mostly vr's adapted driver
proofs), plus the mechanical move; deleted about 8k lines (`Addrs`, `TopLevelDefs`, `TopLevelWitness`,
`Mains`, `BootCmdsLinked`, kitgen's `BootTable` (regenerated), the 48 generated `cmd` files, and the 24
translated ones). Smaller than vr's and swiftpaxos's because the protocol proof is already
deployment-generic. Order: Q1 and the shared bridge first, then the part move (no logic change), then
the configuration and the driver's `WellFormed`, the entry points, the start and the top level.

**What `DistDeploy craqKitAddrs` gave, and where it comes from now** (vr's answer): its four fields
are `addrs.Nodup`, `∀ a ∈ addrs, addrOk a`, the network's initial global state and each machine's
initial local state. `Robust` gives the last two (`extsInitGlobal g`, `∀ m, extsInitLocal m.2 g`); a
well-formed `d` the first two (`WellFormed`'s distinctness and `AddrOk`), and with them what the
protocol's start needs of the chain (`chain.Nodup`, `cAddr ∉ chain`, `"" ∉ chain`, `b.length < 256`).

## 6. Kitgen, the gates and the other kits

Who imports craq's Lean: nobody (`python3 etc/importers.py` over its 198 files lists only them;
`git grep` of `go_craq` outside craq's tree finds only `etc/` and notes). So the conversion touches no
other example's proof, but for the bridge's move (§4: epaxos, gryff, hraft re-point one import and one
name each).

- `etc/goose.py`'s `dsv_kits()` and `etc/gen-init.py`'s kit parts: with `etc/dsv/craq.py` gone, craq
  is not loaded; its `Project` and `PLAIN_PARTS` entry take its place.
- `etc/dsv/kitgen.py --check` (in `etc/gates.sh`): iterates the kit files with `KITGEN`; craq is no
  longer among them. Its generated files (the statement, `TopLevelDefs`, `Addrs`, `BootTable`,
  `BootCmdsLinked`) are deleted or replaced in the same commit. On this branch (phase 1) `kitgen
  --check --no-codecs craq` still passes (craq's `KITGEN` writes no Go mains, `go_mains=False`);
  `goose --check` fails on the 26 translation files until phase 2 regenerates them.
- `etc/gen-driver-boottable.py`: a `DRIVERS` entry for craq (root `Craq`; `--check` already in the
  gates).
- `etc/gates.sh`: add craq's `rpc.toml` to an explicit `rpcgen.py --check` list (today unchecked);
  `gen-init --check`, `tier-check`, `exit-check` (reads the programs of a statement file holding an
  `initialize'`: the new one names `craqnet.Orch`/`Client`/`Coordinator`/`Node`, whose code has no
  exit), `goose --check`, `tcb-report --check` read craq through the ordinary entries.
- **A craq challenge export**: craq is a challenge kit today (its `KITGEN` has `challenge_allow`,
  `allowed_axioms` (#47's allowlist: Net's two net/http init axioms), `prompt`; dsverify sandbox runs
  used it, 2026-11-30). vr-plain-plan's §6 options apply unchanged ((a) none, (b) a kit file with only
  the export's keys, (c) the export taking a plain example, (d) export from a commit before the
  change); and kitgen's `kit_files()` must learn the plain parts' roots so that another kit's export
  does not ship `Craq/` (vr-plain-plan §6). zeldovich-coordinator decides.

## 7. Risks and open questions

**Q1 (for the lead; not decided here). `RpcHttpServe`, the statement's last premise.** Today's
statement takes `∀ G L, letI := heapAt G L; ∀ π, RpcHttpServe remoteGF` (`Craq/HttpRpc.lean`): that
`http.ListenAndServe(a, nil)` serves `a`'s connections with `DefaultServeMux` (over Net's `muxRpc`).
Everything else of net/rpc over HTTP is Net's and proved (`rpc.HandleHTTP`, `rpc.RegisterName`,
`rpc.DialHTTP`, net/http's first initialization but Net's interim axioms); Net proves
`http.Serve(l, nil)` on a listener (`net.http.Serve.spec_rpc`, `Net/Spec/net/http/Serve.lean`, proved
in `Net/Proof/net/http/Serve.lean`), not `ListenAndServe`. The coordinator and every node call
`http.ListenAndServe(addr, nil)` on their main thread (`craqnet.go`, `Coordinator`, `runNode`). Options:

- **(a) Net proves `http.ListenAndServe` (recommended).** `ListenAndServe(addr, h)` is
  `(&Server{Addr: addr, Handler: h}).ListenAndServe()`: `shuttingDown()` (an atomic load, false on a
  fresh server), `addr == ""` → `":http"`, `net.Listen("tcp", addr)` (Net's `Listen` spec; its error
  returned), then `srv.Serve(ln)`, which `Serve.spec_rpc` already proves for the server `http.Serve`
  makes (`&Server{Handler: h}`; `Serve` does not read `Addr`: to check against Net's
  `Server__Serve.lean`). A general net/http spec (`ListenAndServe.spec_rpc`, and an HTTP-handler
  variant beside `Serve.spec`), Net's own library (this repository's, not Perennial), no trust added:
  `RpcHttpServe` goes, the statement has no premise. Cost: 150-300 lines in Net; craq's
  `ServerProof` then applies it with the main thread's `threadTok`, so the top level uses the bridge
  with that token (`…LisRBTT`).
- **(b) A named interim axiom in Net** (`net.http.ListenAndServe.spec_rpc` as Net's other interim
  net/http axioms, `wp_initialize'`/`wp_init_first`), retired by (a) later. No proof work; one more
  axiom in the trust base, needing an `axiom` review (it composes `net.Listen` and `Serve`, both
  specified, so a review should be short).
- **(c) The driver calls `net.Listen` and `http.Serve(l, nil)`** in place of `ListenAndServe`. Excluded
  by the round's rule (a driver changes only to take the deployment, never to ease a proof): go-craq's
  `cmd/node` and `cmd/coordinator`, which the driver's `Coordinator`/`runNode` reproduce, call
  `ListenAndServe`.

**Q2. No client bound** (superseded 2026-12-01, phase 2: remote's `Check.spec` takes fewer than
`2 ^ 31` client addresses and `len * ops < 2 ^ 60`, so the lead chose `MaxClients = 1 << 30` in
`WellFormed`, the proof's bound, remote's checker's; §8). `WellFormed` checks at least one client and no maximum (neither the code nor
the proof needs one, §1). vr bounded its clients (its proof's message bound), rabia by its code's
`uint32` ids; craq has neither. If phase 2 finds a hidden need (a `W64 c` round trip, an `int(c)` in
remote's `ServeClient` call, both fine below `2 ^ 63`, which a Go slice's length is), the bound would be
the proof's and stated as such.

**Q3. `Late < N`.** With `N = len(d.Nodes)` now 1 or 2 possible, `choose` draws `Late` below
`min(3, N)` (was `rnd(3)` with `N ≥ 3`), so at least one node joins early and the tail read index
`N-1-Late` is a node's; `decode` checks it. Today's runs (`N ≥ 3`) are all still drawn.

**Q4. `Gen` kept.** Its values `"v<c mod 10><d>"` are not distinct between clients (vr and rabia made
theirs `"v<c>-<r>"`); the model does not need distinct values (swiftpaxos keeps its non-distinct ones),
and the driver changes only to take the deployment, so `Gen`, the model and the codec are unchanged.
Keep, or align with vr's for uniformity (proof cost: `Gen.wp_proof` and `wp_digits`, small)?

**Q5. `TopLevelWitness.lean`**: vr kept a trivial one, rabia's plan drops it (#76 rule 6). craq follows
the round's choice.

**Q6. `AddrOk`/`decimal` copies** (rabia's Q6): craq's would be another copy of the Go and its proof.

Risks:
- **Q1** decides whether the statement can be premise-free in phase 2; (a) is new Net proof work on
  net/http's server (the `Server` struct's fields `Serve` reads; `shuttingDown`'s atomic).
- The configuration's proofs (`ConfProof.lean`, 1169 lines) are the bulk of the change: `decode`'s
  checks and `configure`'s loops are over constants today; `confOk`'s `3 ≤ N` may hide `decide`s on
  `N ∈ {3, 4, 5}` (`etc/importers.py --uses confOk`, `--uses remOk` lists them before phase 2 starts).
- The removals now name node indices: `remove`'s `d.Nodes[r.Node].RPC` needs `r.Node < len(d.Nodes)`
  from `decode` (`remOk`), where today `ServerAddrs()[r.Node-1]` read a literal list.
- The branch is not landable until phase 2 regenerates the translation (`goose --check`) and retires the
  kit (`kitgen --check`); phase 1 lands nothing.

No bug found in go-craq or the driver by this phase (the deployment test passes every run; nothing
reaches `issues/` or `nonissues/`). One observation, not a bug of the verified deployment: go-craq's
coordinator accepts `AddNode` and `RemoveNode` of any address from any caller (no authentication);
the deployment's closed world makes only its nodes and clients call them.

## 8. Phase 2

### Step A: the part move (done 2026-12-01, helper h27 of i76)

Branch `craq-plain-a/2026-12-01`. `lake build Craq` on the VM: 3237 jobs, no error.

- **Moved**: `Dsverify/{Code,GeneratedProof,Proof,Spec}/github_com/despreston/` to `Craq/` (modules
  `Craq.*`; the protocol proof's folder keeps its name). No shared piece needed a common home: craq
  imported nothing of `Dsverify/` but its registrations module (`PkgInitDsv`, now the part's own,
  generated) and the old statement's (gone).
- **Plumbing**: `etc/goose.py`'s project `craq` (was `dsv-craq`; packages without the twelve
  `cmd/*`), translation regenerated (26 files: `examples/craqnet` and the commands' gone);
  `etc/dsv/craq.py` deleted; gen-init's `PLAIN_PARTS` entry `craq` (`craq_special`: the
  `errors.New` facts, unchanged), so `Craq/Proof/.../craqnet/PkgTable.lean` and
  `Craq/Proof/runtime/PkgInitDsv.lean`; `etc/gen-driver-boottable.py`'s `craq` (`BootTable.lean`:
  `BootG`, was kitgen's `KitG`); lakefile `lean_lib Craq` (a default target);
  `etc/tcb-collections/craq.txt` (was `dsv-craq.txt`, same axiom lines); the `RpcHttpServe` line of
  `etc/iris-premise-baseline.txt` gone; `etc/dsv/README.md`; CLAUDE.md's Layout bullet. Kitgen's
  export leaves `Craq/` out (it reads `PLAIN_PARTS`); `kitgen --check` passes (7 kits), `gen-init
  --check`, `gen-driver-boottable --check`, `tier-check --check` pass.
- **Deleted**: the kit's statement (`craq_remote_robust`, `Spec/.../craqnet/TopLevelRobustness.lean`)
  and its proof, `TopLevelDefs`, `TopLevelWitness`, `Addrs`, `Mains`, `BootCmdsLinked`, the twelve
  commands' generated files and translations; `KitDefs`' `wp_ServerAddrs`/`wp_ClientAddrs`/`wp_ConfAddrs`.
- **Set aside** (`old/craq-driver/`, its README says why): `KitSpecs`, `ConfProof`, `ClientProof`,
  `ServerProof`, `BootLinked`, `Link`. The protocol proof (`Craq/`), `KitDefs`, `KitProof` (`Gen`,
  `Codec`), `Kit`, `Model*`, `Conf` build unchanged.
- `etc/tcb-baseline.txt` keeps craq's three log axioms (no root reaches them until the top level is
  back: `tcb-report --check` differs on this branch meanwhile).

### B1 and the driver proofs (2026-12-01, helper h27 of i76; same branch)

- **The statement** `Craq/Spec/.../craqnet/TopLevelRobustness.lean`: §3's draft as written, its header's
  `[, and http.ListenAndServe's per Q1]` replaced by "`http.ListenAndServe` is Net's, proved"
  (Q1 (a), decided). Compiles.
- **The deployment** (`Craq/Proof/.../craqnet/`): `DeployDefs.lean` (`Deployment.chain`, `cfgAddrs`
  (clients' then nodes', `configure`'s order), `serveAddrs`, `addrs` (Go's `Addrs()`), `nn`, `nc`,
  `maxNodes`, **`Deployment.WF`** (decidable), the `*_sub`/`*_nodup`/`coord_not_chain` facts, and the
  class **`craq_dist.DeployCfg`** (`cfgD`, `cfgWF`), vr's `VsrWire.Cfg`); `DeployRepr.lean`
  (`deployRepr v D`: `⌜v.Coordinator' = D.coordinator⌝` and the two slices read-only);
  `DeploymentLit.lean` (`wp_deploymentLit`). Specs and proofs of `AddrOk`, `decimal` (vr's, copied),
  `Deployment.Addrs` (the coordinator's slice literal, then four range loops), `WellFormed`
  (`RET #(decide D.WF)`).
- **The driver proofs, over the deployment** (each `wp_proof` takes its callees' specs):
  `Conf.lean` (`confOk n`: `N = n`, `Late ≤ 2`, `Late < N`, `ReadTail ≤ 1`; `remOk`: node `< N`;
  `planOk nc`: client `< nc`); `ConfProof.lean` (`wp_choose n`, `wp_plan n conf nc`, `wp_decode b n`,
  `wp_configure` over `deployRepr` and `D.cfgAddrs`, `wp_awaitConf a n`, `msgOk n`, `wp_digits`
  in `KitDefs`); `KitSpecs.lean` (`cfgOf cfg`: the coordinator and chain are the deployment's;
  `awaitConf.spec`, `configure.spec`; `rpcBootRes` now with net/http's `httpSrvEnv`, which
  `ListenAndServe` needs; `BootLinked` keeps it from `wp_init_first_http`); the entry points' specs
  `Craq/Spec/.../craqnet/{Orch,Client,Coordinator,Node}.lean` (`.spec` over `DeployCfg` and
  `deployRepr v cfgD`, `.specBad` on a malformed `d` or an index that is no machine's; the servers'
  take the machine's `threadTok` and the boot resources unpacked, `rpcEnv` with its receipt bound);
  `EntryBad.lean` (the four `wp_proofBad`, from `WellFormed.spec`); `ServerProof.lean`
  (`Coordinator.wp_proof`, `wp_runNode`, `Node.wp_proof`, over Net's
  `net.http.ListenAndServe.spec_rpc` at `defaultRPCPath`: `RpcHttpServe` is no longer used);
  `ClientProof.lean` (`sysOk s dv conf` holds `s.d`'s value and its `deployRepr`; `readAt` an index
  `< N`; `op`, `remove` load `s.d.Coordinator` and `s.d.Nodes[k].RPC`; `newSys(d, c)`;
  `Client.wp_proof`). All build; no `sorry`, no axiom.
- `etc/gates.sh`: `rpcgen --check` of craq's `rpc.toml` (passes).

**Stopped on: `Orch.wp_proof` needs a client bound (a decision for the lead).** remote's `Check.spec`
(`Net/Spec/.../remote/Check.lean`) takes `sint.Z addrs.len < 2 ^ 31` and `len * ops < 2 ^ 60` of the
serve-address slice; the orchestrator passes `serveAddrs(d)`, one per client, and `WellFormed` checks no
maximum (§1, Q2: "no upper bound in the code nor in the proof" -- the proof does have one, remote's).
So the statement over every deployment cannot be proved as drafted: a deployment of `2 ^ 31` clients
passes `WellFormed` and `Orch`'s call of `Check` has no spec. Options: (a) `MaxClients` in the driver's
`WellFormed` (rabia did, `2 ^ 27`; vr `2 ^ 13`), `2 ^ 31 - 1` or a round number below, and `WF`/the
statement's header say so (a Go change to the driver, so the lead's call); (b) a `Check` spec without
the bound (remote's proof; not looked at). Q2 is reopened by this.

**Left**: `Orch.wp_proof` (the old proof, `git show a6365591ab:Craq/Proof/.../craqnet/ClientProof.lean`,
plus `serveAddrs(d)`'s loop, `choose(n)`/`plan(conf, nc)`/`configure(d, …)` as now specified, once the
bound is settled); `Link.lean` (set aside in `old/craq-driver/`, to redo over the new proofs and Net's
`ListenAndServe.wp_rpc`); `ProgsLinked.lean` (the four programs' WPs, `_bad` variants; `rpcEnv` from
`rpcBootRes` and the receipt bound); `TopLevelRobustness.lean` (`craq_robust`, over
`robust_of_distProtoLisRBTT` with `las = []`, swiftpaxos's form: `DistDeploy` from `Robust`'s initial
states and `WF`; `craq_alloc` at `cfgD.chain`, the net/rpc world at the coordinator and chain,
`mapCtx_alloc` at `serveAddrs`, `confProto` at `cfgAddrs`); `#print axioms` and
`etc/tcb-report.py --collection etc/tcb-collections/craq.txt --check` (expected: craq's three log
axioms, Net's two net/http init ones); the craq challenge export (§6; `etc/challenges/craq.toml`, not
written: the lead's).

### The client bound, Orch, the links and `craq_robust` (2026-12-01, helper h27; same branch)

- **The lead's option (a)**: `MaxClients = 1 << 30` in the driver's `WellFormed` (`deployment.go`; `m :=
  uint64(len(d.Clients))`, `m < 1 || MaxClients < m`), the proof's bound, remote's checker's (`Check.spec`:
  fewer than `2 ^ 31` addresses, `len * ops < 2 ^ 60`); `TestWellFormed`'s doc (more than `MaxClients`
  clients is not tried: 32 GiB; the size is checked first); translation regenerated; `Deployment.WF`'s
  `nc_le` (`maxClients`); the statement's header (its bounds sentences and `Deployment`'s doc);
  `WellFormed.wp_proof`. `go vet`, `go test ./examples/craqnet/` pass.
- `Orch.wp_proof` (`ClientProof.lean`, with `wp_serveAddrs`); `deployRepr_lens` moved to `DeployRepr.lean`.
- `Link.lean` (namespace `EtcdGrove.craq`, was `dsvcraq`): `wp_WellFormed`, `wp_Coordinator`, `wp_Node`,
  `wp_Client`, `wp_Orch` and the four `_bad`, over Net's `net.http.ListenAndServe.wp_rpc`.
- `ProgsLinked.lean`: `orchProg`/`clientProg`/`coordProg`/`nodeProg`, `machines_eq` (`rfl`),
  `machines_getElem?`, the shares (`orchShare`, `clientShare` (persistent, one for all clients),
  `coordShare`, `nodeShare cfg a`), `craqPs`, `craqPs_split`, the eight program WPs (from the empty
  package state and the machine's thread token).
- `TopLevelRobustness.lean`: **`craq_robust` proved** over `Net.robust_of_distProtoLisRBTT` (`las = []`;
  on a well-formed `d`, `DistDeploy d.addrs` from `WF` and `Robust`'s initial states; on a malformed
  one, at no address). `lake build` (all default targets) green; no `sorry`.
- **Axioms** (`#print axioms craq_robust`): Lean's three; craq's `LogDefault`, `LoggerPrintf`,
  `LoggerPrintln`; Net's `net.http.wp_init_first`, `net.http.wp_initialize'`; and **two more than
  `dsv-craq.txt` had, `context.WithCancel.wp_proofValBg` and `context.WithValue.wp_proofPtr`**: Net's
  proved `http.ListenAndServe` (`ListenAndServe.wp_rpc`, over `Serve.wp_rpc`) rests on these two
  interim context axioms, which the retired `RpcHttpServe` premise used to hide. They are existing
  axioms of `etc/tcb-baseline.txt` (rpcdriver's, epaxos's, gryff's, swiftpaxos's collections list them),
  so the global `tcb-report --check` passes unchanged (355 axioms, 0 sorries); `tcb-report --collection
  etc/tcb-collections/craq.txt --check` FAILS on exactly these two ("NEW in the trust base"). on the lead's decision
  `craq.txt` gained the two lines (`--check --update` on the VM; its header says why): they were hidden
  behind the retired `RpcHttpServe` premise and are existing axioms, no new axiom.

### Review fixes (Upamanyu, 2026-12-01; helper h43 of i76, branch `craq-plain-v/2026-12-01`)

- **Point 1, distinct values**: `Gen(c, j)` puts `"v<c>-<j>"` (was `"v"` and two digits, `c mod 10` and a
  random one, shared between clients); `gens(nc)` is remote's generator, client `c`'s `j` from its own
  `atomic.AddUint64` counter (swiftpaxos's, rabia's). `Model()` unchanged (it never assumed distinct
  values). Translation regenerated; `Init`/`InitLinked`/`PkgTable`/`BootTable` regenerated (`craqnet`
  imports `sync/atomic`), `BootLinked` runs its initializer before `sync`'s. Proof: `Kit`'s `Gen.spec`
  became `gens.spec`; `KitDefs`'s `wp_digits` now bounds its string (at most 20 characters, so values of
  at most 42 bytes, below `inOk`'s 256); `KitProof`'s `wp_Gen` and `gens.wp_proof` (the counters' slice
  in an invariant); `Orch.wp_proof` takes `wp_gens`; `Link` passes it. Statement header: "What porcupine
  is asked to accept" says the values are distinct. Go: `TestGens` checks the values; `TestDeployment`
  (8 runs: 132 operations answered, 58 gets found a value; 32 runs: 674 answered, 242 found) passes.
- **Point 2, the client bound**: the header names `MaxNodes` = 255 and `MaxClients` = `2 ^ 30` (the
  proof's, remote's `Check.spec`: fewer than `2 ^ 31` serve addresses), both checked by `WellFormed`, in
  its opening paragraph, its bounds paragraph and `Deployment`'s doc.
