# quepaxa as a plain top-level example, on the standard gRPC specs (2026-12-01; etcd-grove#76, #47)

Branch `quepaxa-plain-h38/2026-12-01` (helper h38 of #76's lead), off `origin/lean` `166b9fdfab`.
Template: vr (`notes/vr-plain-plan.md`, landed: `Vr/`, `examples/dsverify/vr/examples/vsrnet/`); models
read beside it: `origin/swiftpaxos-plain/2026-12-01:notes/swiftpaxos-plain-plan.md`,
`origin/rabia-plain/2026-12-01:notes/rabia-plain-plan.md`.

This plan combines two pieces of work on quepaxa:

* **the conversion to vr's form** (#76): no kit, a hand-written statement `quepaxa_robust` whose
  trusted definitions live in the statement file, the deployment a Go value checked in Go
  (`WellFormed`), one Lean part `QuePaxa/`;
* **option (d), the port onto the main tree's standard gRPC specs** (Nickolai's decision,
  zeldovich-coordinator on #76, comment 7323517525; the plan `/shared/tmp/quepaxa-grpc/PLAN.md`,
  "PLAN" below): the statement premises `∀ qv : QpVocab`, `GrpcHyp`, `GrpcWorldHyp`, `MapHyp` and
  grpc's `InitHyp` go; every assumption that is not proved is a **named axiom** (§9), each needing
  Upamanyu's approval.

## State (2026-12-01): phase 1 done (plan and driver Go); nothing Lean changed

Phase 1 changes only the driver, `examples/dsverify/quepaxa/examples/quepaxanet/` (§2); QuePaxa's own
packages (`common`, `configuration`, `proto`, `proto/client`, `replica/src`) are unchanged. No Lean file is
touched, so the branch is **not landable** as is: `etc/goose.py --check` fails (the translation of
`quepaxanet` and of the deleted `cmd/`) until the conversion regenerates it, as on vr's branch after its
phase 1.

**Found** (§1, §7 Q9; since fixed in the fork, `MinServers` 1): **QuePaxa's replica panics with 1 or 2 replicas** (leader mode 2 executes its
epoch summary as a key-value command; `kvStore.go:107` slices out of range). `TestDeployment` hit it
in every run of 1 or 2 servers. `WellFormed` therefore requires at least 3 servers. A bug of the
system under test (CLAUDE.md, "Issues in the verified code"): to be filed by the lead (not filed here).

Decisions cited, not reopened (#76 round, the lead's PHASE1-BRIEF): names `quepaxa_robust`,
`quepaxa_dist`, goose project `quepaxa`, collection `quepaxa.txt`, part `QuePaxa/` (vr's choices); no
corollary at the old deployment; no `go.BasicIntoValInj` binder; N = the number of servers (every
server a replica, vr's Q6); common homes for anything shared (gods, os/signal, encoding/gob names,
math/rand lemmas, io/ioutil, `ConnRead`, `Bounds`, `netShaExts` are moving to the main tree / `Net/` on
swiftpaxos's branch: assumed there); existing trust-boundary axioms stay named axioms; no statement
premise of any kind. From the option (d) decision: message registrations with Go tests against
protobuf-go, a `grpc.Dial` axiom, `WithInsecure` proved, `sync.Map` named axioms, `Serve`'s wildcard
(PLAN Q2); PLAN's Q3–Q7 open, their proposed defaults taken here and flagged (§7); the message-size
question (PLAN Q1, R1) **is being investigated by another helper and is open here** (§7 Q1).

## 1. The deployment's bounds (from the Go)

What QuePaxa and the driver support, and so what `WellFormed` checks
(`examples/dsverify/quepaxa/examples/quepaxanet/deployment.go`):

| check | why | where |
|---|---|---|
| at least `MinServers` = 3 servers (1 since the fork's fix, Q9) | **the code's, a bug** (fixed in the fork, 2026-12-01, Q9): in leader mode 2 (the driver's `LeaderMode`) a proxy proposes, at each epoch's first slot once `epoch >= 2N`, the leader summary `"Epoch" + "r1,...,rN"` as a batch (`replica/src/proxymabhandler.go:211-238`), and executes every decided batch as key-value commands (`proxysmrhandler.go:97`, `executeClientBatches` → `kvStore.go:89-121`, `residentExecute`), which slices the key `cmd[1:1+keyLen]` (`kvStore.go:107`): out of range on `"Epoch1"` (6 bytes, N = 1) and `"Epoch1,2"` (8 bytes, N = 2), with `keyLen` = 8. Found by `TestDeployment` (every run of 1 or 2 servers: `panic: runtime error: slice bounds out of range [:9] with length 6`, resp. `8`, from `Proxy.handleProposeResponse`). With 3 or more replicas the summary has at least 10 bytes and executes as a read of the key `"poch1,2,"` (nobody writes it), answered to sender `-1`, that is nobody (`sendClientResponse` skips it): harmless. §7 Q9 | `deployment.go`, `MinServers` |
| at most `MaxServers` = 255 servers | **the driver's**: the configuration carries its number of replicas `N` in one byte (`Conf.encode`), as vr's. QuePaxa's own bounds are wider: replica names `1..N` go through `uint16` in the proxy's handshake (`proxynetwork.go:115`) | `deployment.go`, `MaxServers` |
| at least 1 client | the orchestrator's `remote.Check` and `Gens(nc)` need a client (`i := c % nc`) | `WellFormed` |
| `len(Servers) * len(Clients) * K < MaxSlots` = 10^6 (`K` = 20 requests per client) | **the code's, through the proof's slot bound**: a proxy keeps one timer per slot in a slice of 10^6 entries (`replica/src/proxy.go:164`, "assumes that number of instances do not exceed 1000000"), indexed by the slot it proposes for (`proxyclienthandler.go:39-48`, `:147`): a slot at or past 10^6 panics. The code bounds its slots by nothing; the proof bounds them by the workload's tickets, one per replica, client and request (`Dsverify/Proof/raxos/Ghost.lean:142-147`, `tickets`; `Cons/Lemmas.lean:40` `spent_le600`, `Cons/Laws.lean:445-457`: every slot in `[1, #tickets]`), today `5 * 6 * 20 = 600`. So the deployment bound is the product, checked in a form that cannot wrap (`m <= (MaxSlots-1)/(n*K)`): 3 servers take up to 16666 clients, 255 servers up to 196. It also keeps every client's name `ClientName + c` (≤ 21 + 49998) within the two bytes of QuePaxa's handshake (`proxynetwork.go:64`, `quepaxanet.go:255`) | `deployment.go`, `MaxSlots` |
| every address `AddrOk` (net extension's `addrOk`: canonical `a.b.c.d:p`, first octet 1-223, port outside Linux's ephemeral range) | the net extension's `Listen`/`Dial` take only canonical valid addresses (D20); QuePaxa rebuilds every address it dials from the configuration as `IP + ":" + port` (`server.go:115` the recorders', `proxy.go:192` the clients'), and the driver splits the deployment's addresses into those fields (`config`): on a canonical address the string comes back; `grpc.Dial`'s target is such a string, which begins with a digit, so grpc resolves it through `passthrough` to itself (PLAN §1c's `dialDefaultPassthrough`) | hraftnet's `AddrOk` and `decimal`, copied (as vr, swiftpaxos) |
| every address distinct from the others | one listener per address (the client machines' QuePaxa, configuration and serve listeners, the servers' configuration listeners); the proxies' and recorders' addresses are dialed only (they listen at wildcards, below), kept distinct so that each address has one protocol in the proof | `WellFormed` |
| each server's recorder on its proxy's host (`host(Recorder) = host(Proxy)`) | QuePaxa's configuration has one IP per replica (`configuration.ReplicaInstance{IP, PROXYPORT, RECORDERPORT}`, `configuration/config.go:15-20`): the proposers dial the recorder at `IP + ":" + RECORDERPORT` (`server.go:115`) | `WellFormed` |
| each server's proxy port and recorder port the port of no other address of `d` (`portAlone`, swiftpaxos's) | QuePaxa listens at the wildcards `"0.0.0.0:" + PROXYPORT` (`proxy.go:205`) and `"0.0.0.0:" + RECORDERPORT` (`recorder.go:69`), hard-coded, QuePaxa's own code. In the net extension a wildcard listener takes **every** valid address with its port, on any machine (D21, `GooseLang/Ext/Net/Impl.lean:199-206`, `Ghost.lean:239-241`, `lisToks`), so its listening right needs the tokens of every address at that port. On one Linux host the rule is Linux's too (a wildcard and a specific address cannot both listen at one port); on several hosts it is a model bound, stricter than Linux (swiftpaxos's §7 Q2, below §7 Q2b) | `deployment.go`, `portAlone` |

Per client: at most `K` = 20 requests (the driver's budget in `Op`, unchanged), 1 to `K` operations
(`Orch` draws the number). Values: `Gen(c, j)`'s put values are now `"v<c>-<j>"` (both in decimal),
distinct between clients for every `c` (they were `"v<c%10><j>"`, distinct for `c < 10` only); the
model needs them distinct (a get that sees a pending put identifies it by its value, `model.go`).

## 2. The Go change (done)

`examples/dsverify/quepaxa/examples/quepaxanet/` (the driver; QuePaxa's packages unchanged):

- `deployment.go` (new): `ServerAddrs{Proxy, Recorder, Conf}`, `ClientAddrs{Client, Conf, Serve}`,
  `Deployment{Servers, Clients}`, `MinServers` (3), `MaxServers` (255), `MaxSlots` (10^6),
  `host`/`port`/`portAlone` (swiftnet's, copied), `Deployment.Addrs()`, `WellFormed`, `AddrOk` and
  `decimal` (hraftnet's, copied so that their proofs are reused), `ExampleDeployment()` (the old fixed
  addresses: proxies 7607..7611, recorders 7627..7631, configuration 7647..7651 and 7641..7646, the
  clients' QuePaxa 7601..7606 and serve 7661..7666; less the orchestrator's and the unused ones).
- `quepaxanet.go` (was `kit.go`): a package header in vr's style (the machines, the workload, exactly
  what porcupine accepts); `Orch(d)`, `Client(d, c)`, `Server(d, i)` (0-based; server `i` runs QuePaxa
  replica `i+1`, whose name QuePaxa needs to be in `1..N`), each first `WellFormed(d)` and an index
  check, returning at once if either fails; `choose(ns)` sets `N = ns` (was 3 or 5 of five server
  machines) and `decode(b, ns)` accepts only it; `Configure(d, conf)` (was `New`/`send`; every client,
  then every server), `awaitConf(addr, ns, ch)`, `newClient(d, c, checks)`, `config(d)`,
  `runReplica(d, conf, i)`, `runClient(d, c, checks)`, `serveAddrs(d)`, `Gens(nc)` (counters indexed
  `c mod nc`), `Sys.nc` for `Op`'s stagger, `attemptMs(nc)`, `Gen`'s values as above. Gone: `NC`,
  `MaxReplicas`, `AttemptMs`, `Addrs()`, `RecAddrs()`, `CfgAddrs()`, `ClientAddrs()`, `New`, `send`,
  `NewClient`, `serve`, `orch`, `clientNode`, and the idle server branch (every server is a replica).
  The protocol (configuration, then the clients' and replicas' start, the client's connections) is
  unchanged; `registerProto` (a no-op) kept.
- `cmd/` (the twelve per-machine mains) deleted: the programs are the entry points applied to the
  deployment's Go value, as vr's.
- `quepaxanet_test.go` (was `kit_test.go`): `TestWellFormed` (random deployments of every size within
  the bounds, the four corners `(3, 1)`, `(255, 1)`, `(3, 16666)`, `(255, 196)`, `ExampleDeployment`;
  each kind of malformed one refused: too few or too many servers, no client, one client too many for
  the slot bound, repeated addresses within and across roles, a recorder off its proxy's host, a
  proxy's or recorder's port used by another address (on another host too), two proxies at one port,
  an ephemeral port, no port, a host name, a leading zero, port 0, a wildcard address; and accepted:
  servers in any order, two servers on one host, two non-wildcard addresses sharing a port on
  different hosts), `TestBadDeployment` (every program returns at once on a malformed deployment, on
  one over the slot bound, or on an index that is no machine's), `TestDeployment` (non-vacuity:
  `QPNET_RUNS` runs, default 6, `QPNET_PAR` at once, each of a random well-formed deployment of 3 to
  7 servers and 1 to 5 clients on random loopback hosts `127.a.b.c` (the wildcard ports free on
  `0.0.0.0` and used by no other run), every machine a process of its own running `Server(d, i)` /
  `Client(d, c)` (the client machines with the stress test's checks unless `QPNET_CHECKS=0`), and
  `Orch`'s steps with `remote.Run` in place of `remote.Check`: porcupine must accept every history, no
  machine may end, operations must be answered, gets must find values, deployments of 3 servers and of
  more must run; `QPNET_CONF` fixes the configuration), and the old `TestControlPhantom`, `TestGen`
  (distinct values up to client 49998), `TestCodec`, `TestModel`, `TestConfig` (`config(d)` against
  `d`; `choose`/`decode` for `ns` of 3, 4, 5, 255).

Results (go1.27.3, `GOTOOLCHAIN`): `go build ./...`, `go vet ./examples/quepaxanet/` clean;
`go test ./...` passes (the driver's tests, TestDeployment at its default 6 runs, 35 s; and the lab's
findings in `replica/src`); `go vet ./replica/src/` reports five `copylocks` in the lab's
`finding_*_test.go` (copies of `client.ClientBatch`, protobuf's `MessageState`), QuePaxa's tests,
untouched and predating this change. `QPNET_RUNS=15 QPNET_PAR=5` (80 s): 15 runs, porcupine `Ok` in
every one, no machine ended, 604 of 940 operations answered, 291 gets found a value, 3 to 7 servers
(3 runs of 3, 12 of more), 1 to 5 clients, every configuration knob varied (server modes 0 and 1,
pipelines 1-4, epochs 1-5). Runs with epochs of 1 slot answer few operations in time (5 of 20 to 17
of 60): MAB's summary every slot, slow, not wrong.
Before `MinServers`: 12 runs of 1-6 servers, the 8 of 3-6 servers accepted by porcupine (456 of 640
operations answered, 222 gets found a value), the 4 of 1 or 2 servers failed by the panic above.
`etc/goose.py --check --project dsv-quepaxa --perennial <the pin's checkout>`, with
`etc/dsv/quepaxa.py`'s package list without the twelve `./examples/quepaxanet/cmd/*` entries (the one
change; not committed, it is the conversion's: `packages=[…, "./replica/src", "./examples/quepaxanet"]`),
translates the new package without error and reports the expected 26 differing files (`Code/` and
`GeneratedProof/` of `examples/quepaxanet` and of the 12 removed commands).

## 3. The statement (draft)

Name `quepaxa_robust`, definitions in `quepaxa_dist`, file
`QuePaxa/Spec/raxos/examples/quepaxanet/TopLevelRobustness.lean`. Its form is vr's: every deployment,
no premise, the deployment's structures, `deploymentLit`, the programs and `machines` in the statement
file. Thread bound: quantified (`threads`), as today and as vr: no net/rpc, no `RWMutex` reader pools;
the standard gRPC server's run contract passes each handler a `threadTok` it gives back
(`grpcRunOkMd`, `InvGrpcBase.lean:1120`) and asks only `4 ≤ threadBound` inside its own lemmas
(`InvGrpcRun.lean:577`), to be checked in phase 2 (§7 R3). Steps: `remoteStepBound` (`2 ^ 63`), unless
§7 Q1's answer takes a smaller step bound.

```lean
/- Lean-first (no Rocq counterpart).

**quepaxa: a key-value store replicated by QuePaxa over Go's net and gRPC** (dsverify-lab's
quepaxa-bump-1 fork and our driver, `examples/dsverify/quepaxa`), **over every deployment** `d`
(`quepaxa_dist.Deployment`, Go's `quepaxanet.Deployment`: each server machine's proxy, recorder and
configuration addresses, each client machine's QuePaxa, configuration and serve addresses), passed to
every machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d`
(Go's `quepaxanet.WellFormed`: 3 to 255 servers, at least one client, servers × clients × 20 below
10^6; every address valid and distinct from the others; each server's recorder on its proxy's host;
and each proxy's and recorder's port the port of no other address) and returns at once if the check
fails, so the statement takes no premise on `d`: on a malformed deployment every machine stops after
its check. The bounds: QuePaxa's replica panics with fewer than 3 replicas (leader mode 2 executes
its epoch summary as a key-value command, shorter than a command's key with 1 or 2 replicas); the
configuration carries its number of replicas in one byte; a proxy keeps a timer per slot in a slice
of 10^6, and the proof bounds the slots by one ticket per replica, client and request (20 per
client); QuePaxa's proxies and recorders listen at the wildcard `0.0.0.0:<port>`, which in the net
extension takes every address with that port. The machines (`quepaxa_dist.machines d σ`, from the
local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `quepaxanet.Orch(d)`): chooses a configuration at random (`N` the number
  of servers; server mode 0 or 1, a pipeline of 1 to 5 slots, epochs of 1 to 5 slots, a leader
  timeout of 5 to 40 ms) and sends it to every client and server machine, each until it acknowledges
  it; then `remote.Check` of the clients' operations, a number drawn at random from 1 to 20 each,
  against the key-value map with pending puts (porcupine over `model.go`'s `Model()`, run to
  completion; below);
* client `c`'s machine (`σ (1 + c)`, `quepaxanet.Client(d, c)`): waits for the configuration, makes
  its QuePaxa client (name `21 + c`; it listens at its QuePaxa address for the proxies' connections
  back and connects to every proxy), then `remote.ServeClient` at its serve address, an operation one
  request (a `ClientBatch` of one command, sent to every proxy) answered by the first reply within
  its wait, at most 20 requests;
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `quepaxanet.Server(d, i)`): waits
  for the configuration, then runs QuePaxa replica `i + 1` (its proxy over TCP, its recorder over
  gRPC, its proposers, which dial every recorder over gRPC) with the resident key-value store.

**What porcupine is asked to accept.** An operation is a put of a value at one of two keys, or a get
of a key; a put's value names its client (`"v<c>-<j>"`), so two puts never write the same value. A
put is the command `"0" ++ key ++ value`, a get `"1" ++ key`, both through QuePaxa's log; the store
answers a get with the key's value (`"nil"` if none). An operation that gets no reply in time has
an unknown outcome. The model (`Model()`) accepts a history only if its operations can be put in one
order, consistent with real time (an operation that returned before another was called comes first),
in which every answered put sets its key to its value, every answered get returns its key's value at
its point (nothing if it has none), and every put of unknown outcome takes effect once, at some point
after its call, or never. A get of unknown outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `threads` live threads, for every `threads`, no thread of any machine is stuck and none has
a top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); QuePaxa's own
panics (`panic("should not happen")`, an index out of range) are excluded too.

**The bounds** are the proof's. Steps: remote's clock hands out one receipt per step and its
counters must not wrap (`remoteStepBound`). Threads: none.

**Premises**: none. The deployment is checked by the programs (above); the configuration is chosen
by the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to
be a fresh Go process and the machines and the network to start in their extensions' initial states
(no listener, no connection). The class is the translation's package assumptions
(`quepaxanet.Assumptions`); the extensions are the net extension's (`netExts`, with reflect, which
grpc's initialization needs), closed world. Trusted besides: the Goose translation of the fork and the
driver (`QuePaxa/Code/raxos/`), of protobuf-go and of grpc's model (`models/grpc`, the main tree's
`Code/google_golang_org/grpc`), and the axioms the proof rests on, listed in
`etc/tcb-collections/quepaxa.txt`: protobuf's and gRPC's trust boundary (`proto.MarshalPb`/
`UnmarshalPb`, `grpc.ClientConn.Invoke`, `grpc.Server.Serve`, `grpc.Dial` and their opaque
predicates), the registrations of QuePaxa's messages, `sync.Map`'s, the initializers of yaml.v2,
encoding/gob and (§7 Q8) go-redis, `math/rand.Seed`, `fmt.Println`.
-/
module

public import GooseLang.Ext.Net.Adequacy
public import QuePaxa.GeneratedProof.raxos.examples.quepaxanet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace quepaxa_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `quepaxanet.ServerAddrs`: a server machine's proxy address (where the clients connect), its
recorder's (where the proposers dial it over gRPC; on the proxy's host) and its configuration
listener's. QuePaxa's proxy and recorder listen at the wildcards `0.0.0.0:<port>` of the first two. -/
structure ServerAddrs where
  proxy : GoString
  recorder : GoString
  conf : GoString

/-- Go's `quepaxanet.ClientAddrs`: a client machine's QuePaxa address (where it listens for the
proxies' connections back), its configuration listener's, and its serve address (the
orchestrator's calls). -/
structure ClientAddrs where
  client : GoString
  conf : GoString
  serve : GoString

/-- Go's `quepaxanet.Deployment`: the server machines (`servers[i]` runs QuePaxa replica `i + 1`) and
the client machines (`clients[c]` is client `c`'s, QuePaxa name `21 + c`). Which deployments the
programs run is Go's `quepaxanet.WellFormed` (the file header); on any other deployment every
machine's program returns at once. -/
structure Deployment where
  servers : List ServerAddrs
  clients : List ClientAddrs

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

open raxos.examples in
/-- **The deployment as a Go value**: the composite literal
`quepaxanet.Deployment{Servers: []quepaxanet.ServerAddrs{{Proxy: …, Recorder: …, Conf: …}, …},
Clients: []quepaxanet.ClientAddrs{{Client: …, Conf: …, Serve: …}, …}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let srvE (s : ServerAddrs) := KeyedElement none (ElementExpression quepaxanet.ServerAddrs.ty
    (lit quepaxanet.ServerAddrs.ty [fld go!"Proxy" go.string (Val #s.proxy),
      fld go!"Recorder" go.string (Val #s.recorder), fld go!"Conf" go.string (Val #s.conf)]))
  let cliE (c : ClientAddrs) := KeyedElement none (ElementExpression quepaxanet.ClientAddrs.ty
    (lit quepaxanet.ClientAddrs.ty [fld go!"Client" go.string (Val #c.client),
      fld go!"Conf" go.string (Val #c.conf), fld go!"Serve" go.string (Val #c.serve)]))
  lit quepaxanet.Deployment.ty
    [fld go!"Servers" (go.GoType.SliceType quepaxanet.ServerAddrs.ty)
       (lit (go.GoType.SliceType quepaxanet.ServerAddrs.ty) (d.servers.map srvE)),
     fld go!"Clients" (go.GoType.SliceType quepaxanet.ClientAddrs.ty)
       (lit (go.GoType.SliceType quepaxanet.ClientAddrs.ty) (d.clients.map cliE))]

variable [GoSemanticsFunctions]

open raxos.examples in
/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `quepaxanet`'s initialization, then its entry point on the deployment as a Go value:

* the orchestrator (`σ 0`): `quepaxanet.Orch(d)`;
* client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`): `quepaxanet.Client(d, c)`;
* server `i`'s machine (`σ (1 + d.clients.length + i)`, `i < d.servers.length`):
  `quepaxanet.Server(d, i)`. -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (quepaxanet.initialize' #() ;; (@! quepaxanet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (quepaxanet.initialize' #() ;; (@! quepaxanet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (List.range d.servers.length).map (fun (i : Nat) =>
      (quepaxanet.initialize' #() ;; (@! quepaxanet.Server) (deploymentLit d) #(W64 i),
        σ (1 + d.clients.length + i))))

end programs

end quepaxa_dist

/-! ## The statement -/

namespace raxos.examples.quepaxanet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def quepaxa_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [quepaxanet_sem : raxos.examples.quepaxanet.Assumptions]
    (d : quepaxa_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads : Nat),
    Robustness.Robust [] (quepaxa_dist.machines d σ) g threads remoteStepBound

end raxos.examples.quepaxanet
end Perennial
```

Gone against today's `quepaxa_remote_robust`: the twelve `cmd.*.Assumptions` binders,
`go.BasicIntoValInj`, `heapAt`, go-redis's and grpc's `InitHyp` premises, `∀ qv : QpVocab`,
`GrpcHyp`, `GrpcWorldHyp`, `MapHyp`, and `DistDeploy quepaxaKitAddrs`. `quepaxa_robust` is
proved by vr's pattern: `by_cases hD : d.WF`, the bridge at `d.addrs` with the wildcard listeners
(`Net.Statement.DistBridgeLis`'s `robust_of_distProtoLisRB`, as today) for a well-formed `d`, or at no
address for a malformed one (`wp_*Prog_bad`).

## 4. What each kit concept becomes, file by file

| today | becomes |
|---|---|
| `etc/dsv/quepaxa.py` `GOOSE` | an ordinary `Project(name="quepaxa", root="QuePaxa", local=examples/dsverify/quepaxa)` in `etc/goose.py` (vr's); packages without `cmd/` and **without grpc's four** (`google.golang.org/grpc{,/codes,/status,/internal}`: the main tree's `models/grpc` translation instead, PLAN §2a); `lean_roots`: `raxos=QuePaxa`, `gopkg.in/yaml.v2=QuePaxa`, go-redis per Q8, `io/ioutil=` (main tree, swiftpaxos's move), `google.golang.org/grpc=` (main tree), the rest as today; `owned`: `raxos`, `gopkg_in/yaml_v2`; `module_models` kept (`models/grpc`) |
| `PKGS`/`PROGRAMS`/`MAIN`/`HYP_INITS`/`OWN`/`special(g)` | a `Part(name='quepaxa', root='QuePaxa', …)` in `etc/gen-init.py`'s `PLAIN_PARTS` (vr's): `pkgs` without the twelve `cmd.*` and the four grpc packages; `programs={'raxos.examples.quepaxanet': 'Proof/raxos/examples/quepaxanet/PkgTable.lean'}`; `main` = today's `MAIN` + grpc's package closure (its `Init`s are the main tree's, proved: R7); `hyp_inits` = yaml.v2, encoding/gob (+ go-redis per Q8); `OWN` gone; `special`: `raxos.replica.src`'s (the descriptor, now over the main tree's `grpc.ServiceDesc`; io/ioutil's and grpc's two leave with the main-tree moves) |
| `KITGEN` | gone (the statement hand-written; `addrs_module`'s lists replaced by `d`; `challenge_allow`: §6) |
| `Spec/.../TopLevelRobustness.lean` (kitgen's) | hand-written, §3 |
| `Proof/.../examples/quepaxanet/Addrs.lean` (kitgen's), `StartAddr.lean` (`kitLis`, `kitAddrs_lit`), `TopLevelDefs.lean` (`quepaxaKitAddrs`) | a class `QpWire.Cfg` (vr's `VsrWire.Cfg`) over `d`: `proxyAddr k`, `recAddr r`, `confAddr k`, `clientAddr c`, `cconfAddr c`, `clientAddrs` become `d`'s fields; `proxyLis k`/`recLis r` the wildcards of their ports (`"0.0.0.0:" ++ port`); `kitAddrs` = `d.addrs`, `kitLis` = the servers' wildcards; `unusedAddrs`/`orchAddr` gone |
| `Proof/.../examples/quepaxanet/cmd/<node>/{Base,Init,PkgTable}.lean` (36 files), `Code`/`GeneratedProof` of `cmd/*` | gone; one `PkgTable.lean` for `quepaxanet` |
| `Mains.lean` (twelve `wp_main`s), `Linked.lean` | `ProgsLinked.lean` (vr's: the first-run boot, `deploymentLit`, `wp_orchProg`/`wp_clientProg`/`wp_serverProg`, `wp_*Prog_bad`) |
| `BootTable.lean` | `etc/gen-driver-boottable.py`'s, a `quepaxa` entry |
| `NonVacuityLinked.lean` | gone (no premise to witness) |
| `Kit.lean`, `KitLib`-like files (`Kit*.lean`, 17) | renamed by content (`ClientSpec`, `Orch`, `Server`, `Client`, `Gen`, `Codec`, `Conf`, `Await`, `Op`, `Recv`, `Conn`, `Wire`, `Sys`); the driver's new functions `WellFormed`, `AddrOk`, `decimal` (vr's proofs), `host`/`port`/`portAlone` (swiftpaxos's), `Deployment.Addrs`, `config(d)`, `serveAddrs`, `deploymentLit` |
| `Hyp.lean` (`QpVocab`, `GrpcVocab`/`GrpcHyp`/`GrpcWorldHyp`, `MapVocab`/`MapHyp`, `PbHyp`, `qpCodec`) | PLAN §2a: shrinks to `math.rand.Seed.spec`, `time.Time.UTC.spec`, `sort.Ints.spec`, `fmt.Println.spec` and their small classes |
| `Dsverify/Proof/{fmt/Println,sort/Ints,time/Time__UTC}.lean`, `google_golang_org/protobuf/proto/{Marshal,Unmarshal}.lean` (quepaxa's, namespace `raxos.hyp`) | the first three move into `QuePaxa/`; the protobuf two are deleted (the main tree's `MarshalPb`/`UnmarshalPb`) |
| `Dsverify/{Code,GeneratedProof,ManualProof,Proof}/google_golang_org/grpc*` (quepaxa-owned names-only grpc), `PkgInitDsv`'s grpc entry | deleted (PLAN §2a) |
| `Dsverify/Proof/gopkg_in/yaml_v2/` (quepaxa's only) | moves into `QuePaxa/` |
| `Dsverify/Proof/google_golang_org/protobuf/Base.lean` (imported only by quepaxa) | moves into `QuePaxa/` or goes for the main tree's protobuf facts (`Proof/google_golang_org/protobuf/PkgInit.lean`) |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` (shared by every kit) | `QuePaxa/` uses the main tree's `Proof/runtime/PkgInitExt.lean` and `PkgInitFirst.lean` (vr's) |
| `notes/dsv-quepaxa.md` | stays as history; its header points here |
| `etc/tcb-collections/dsv-quepaxa.txt` | `etc/tcb-collections/quepaxa.txt`, roots `^QuePaxa/Proof/`; baseline §9 |
| `etc/exit-allow.txt` (three QuePaxa lines), `etc/pb-init-check.py` (`proto/client`, `replica/src`), `etc/gates.sh:208` | unchanged (Go paths unchanged) |

## 5. The Lean proof work and its size

Today: 183 files, 43.3k lines under `Dsverify/{Proof,Spec}/raxos/`. The two halves (the gRPC/`sync.Map`
port, PLAN §2b; the deployment) touch mostly different files.

**The places that decide facts on the fixed deployment** (`git grep` under `Dsverify/{Proof,Spec}/raxos`,
lines / files): `recAddr` 73/12, `recLis` 69/8, `clientAddr` 45/11, `clientAddrs` 42/9, `proxyLis` 40/7,
`c < 6` 38/18, `[1, 2, 3, 4, 5]` 31/11, `proxyAddr` 26/5, `confAddr` 26/6, `kitLis` 21/4, `List.range 6`
19/9, `kitAddrs` 18/4, `cconfAddr` 14/6, `unusedAddrs` 7/4, `quepaxaKitAddrs` 6/4, `n = 3 ∨ n = 5` 1/1
(`KitServer.lean:100`; `Pure/Conf.lean:27`'s `c.n = 3 ∨ c.n = 5`), and **600** (the ticket count) 62/17.
The consensus core needs no change: `Pure/Consensus.lean` is stated for any `1 ≤ n`
(`quorum`, `agreement`, `inv_of_reach`). The port's: `qv` 214/97 (mechanical), `GrpcHyp` 25/13,
`MapHyp` 28/10, `PbHyp` 22/17, `grpcAddr` 20/4.

| piece | today | after | estimate (lines changed/new) |
|---|---|---|---|
| main-tree gRPC (PLAN step 1): `WithInsecure` (toml, spec, proof), `Dial` spec/axiom/Go test, `grpcLisAt`/`grpc_lis_set`/`grpcLisAt_addr`, `netListenerOpenOn`, `grpcServeTok`'s wildcard form | — | §9 axioms 9, 10 | 450 Lean, 200 Go |
| main-tree `sync.Map` (PLAN step 2) | `MapHyp` | axioms 11–17, `MapDefs`, witness | 400 Lean, 120 Go |
| messages (PLAN step 3): `PbClientBatch.lean`, `PerTypeConsensus.lean` | `qpCodec`, `marshalPre`/`unmarshalPre` | axioms 1–8, `ReqSat`/`RepSat`, `wireLen_ok` | 1800 Lean, 500 Go |
| translation switch (PLAN step 4) | the part's grpc, `PkgInitDsv` | the main tree's grpc | 100 |
| the port (PLAN step 5): `Proto.lean`'s `consensusSvc`, client stubs over `Invoke`, handlers over `grpcMethodOkMd`, the serve loop over `Serve`'s wildcard form, `setupgRPC` over `Dial`/`WithInsecure`, the store over `syncMapOwn`, `MarshalPb`/`UnmarshalPb` at the proxy and the client, `Start.lean`, `qv` removed | 97 files | | 2500 rewritten, 400 mechanical |
| message sizes (PLAN step 6, §7 Q1) | none needed | per the other helper's answer | 200–1500 |
| the deployment class `QpWire.Cfg` (addresses from `d`), `Proto.lean`'s `netProtos` over `d`'s lists, `recAddr`'s `find?` (`Proto.lean:155`) over `d` | literals | over `d` | 400–600 |
| the ticket supply over `n`, `nc` (`Ghost.lean:142-147`, `Cons/Lemmas.lean`'s `spent_le600`, `Cons/Laws.lean`, `smrInv`'s `c < 6 ∧ n ≤ 20`, `RunClientBatch`/`RunProposeLemmas`' slot `< 10^6` from `n·nc·K < 10^6`) | `600`, `6` | `n * nc * K` with `WellFormed`'s bound | 300–500 |
| `Pure/Conf.lean`'s `ConfOk` (`n = 3 ∨ n = 5` → `n = ns`), `MabCalc.lean` (`m ≤ 5`, `mab_decimal_digit` on one digit → `m ≤ 255`, digits of `m`), `MabSpecs.lean` | five replicas | `3 ≤ n ≤ 255` | 300–500 |
| driver: `WellFormed`, `AddrOk`, `decimal`, `host`/`port`/`portAlone`, `Deployment.Addrs`, `config(d)`, `serveAddrs`, `Gens(nc)`, `Gen`'s `digits c ++ "-"`, `deploymentLit` | `KitConf`, `KitGen`, `Addrs` | vr's `WellFormed.lean`/`AddrOk.lean`/`decimal.lean`/`Deployment__Addrs.lean`/`DeploymentLit.lean` adapted; swiftpaxos's `portAlone` proofs | 900–1200 |
| `KitOrch`, `KitClient`, `KitNewClient`, `KitServer`, `KitOp`, `KitAwait`, `KitSys`, `KitConn` | over the constant lists, `NC`, `MaxReplicas`, the idle server | over `d` (index check, `WellFormed` first, `nc`, every server a replica) | 400–600 |
| `Start.lean`, `StartGhost.lean` (wildcards' `lisToks` at `d`'s ports from `portAlone`), `TopLevelRobustness.lean`, `ProgsLinked.lean`, boot | twelve literal machines | vr's + swiftpaxos's wildcard split | 700–1000 |

Total: about 9–11k lines new or changed (6–7k for the port, PLAN §7, and 3–4.5k for the conversion);
deleted: about 1.7k hand-written (`Mains`, `NonVacuityLinked`, `Addrs`, `Hyp.lean`'s gRPC and Map
parts) plus the generated `cmd/` files and the part's grpc translation (over 5k lines).

## 6. Kitgen, the gates and the other kits

Nothing outside quepaxa imports its Lean: `git grep` of `Dsverify.{Proof,Spec}.raxos` finds only
quepaxa's own files, its four trust-boundary files (`Dsverify/Proof/{fmt/Println,sort/Ints,
time/Time__UTC}.lean`, `google_golang_org/protobuf/proto/{Marshal,Unmarshal}.lean`), `etc/dsv/quepaxa.py`,
`etc/dsv/tools/quepaxa-port.py`, `etc/iris-premise-baseline.txt` and the collection. Shared with other
examples:

- **go-redis** (`Dsverify/{Code,GeneratedProof,Proof}/github_com/go_redis`, owned by dsv-rabia; 26+2
  importers in quepaxa, 29 in rabia, one `etc/kitlibs-check-test` fixture): its home depends on the
  shared Q8 (rabia's Q1): under (a') a main-tree home serving both; under (b)/(c) for rabia it leaves
  rabia's closure and quepaxa takes it (`owned`), unless quepaxa's own replica gets the same treatment
  (`replica/src/kvStore.go` is QuePaxa's only go-redis user; benchmark mode 0, never mode 1).
- **`PkgInitDsv`** (every kit): quepaxa leaves it for the main tree's `PkgInitExt`/`PkgInitFirst`.
- **`Net.Statement.DistBridgeLis`** (the wildcard bridge, epaxos's and quepaxa's): already in `Net/`.
- **remote's `Bounds`** (`Net/`), **`Proof/math/rand/IntnPos`**, **encoding/gob's names and init** (main
  tree): already common; **io/ioutil** (quepaxa's `configuration` and zerolog): moving to the main tree on
  swiftpaxos's branch (assumed).
- **`AddrOk`/`decimal`** (vr, hraft, swiftpaxos, rabia copies) and **`host`/`port`/`portAlone`**
  (swiftpaxos's): copied in Go, proofs adapted (rabia's Q6: a common Go package is a separate item).
- **The main tree's gRPC** (etcd, grpcdriver): the `grpcServeTok` widening (§9 axiom 10) changes a
  shared definition and rebuilds the etcd cone; `WithInsecure`, `Dial` add to it.
- **`sync.Map`** (main tree, §9 11–17): new, etcd-usable.

Gates: `kitgen --check` stops seeing quepaxa once `etc/dsv/quepaxa.py` goes (vr's); `goose --check`,
`gen-init --check`, `tier-check`, `exit-check` (the programs in the statement file),
`pb-init-check` (unchanged paths), `tcb-report --collection etc/tcb-collections/quepaxa.txt`. A
quepaxa challenge export: as vr's (the coordinator's call), with PLAN's Q7 if exported.

## 7. Risks and open questions

Risks:
- **R1, message sizes** (PLAN R1): the standard `Invoke`/`Serve` need every request and reply below
  `2^32` (`grpcInvokerOk`; `grpcServeTok`'s `grpcRepliesBounded`, since `grpcRepliesFit`, its other
  branch, is an opaque workload premise, `InvGrpcServer.lean:604`, not to be used), `MarshalPb` below
  `2^48`. Q1.
- **R2, the wildcard** in the proof: the `lisToks` of every address at a proxy's or recorder's port,
  split off per server from `portAlone` (swiftpaxos's B3 pattern); and `Serve`'s wildcard form (§9, 10).
- **R3, threads**: the statement quantifies `threads`; the main tree's grpc lemmas use
  `4 ≤ threadBound` (`InvGrpcRun.lean:577-738`). If a reached spec needs a lower bound, `Robust` for
  `threads < 4` must be shown another way (or a fixed bound taken, swiftpaxos's form). Check in the port.
- **R4, grpc's initializer** in every machine (the twelve `PkgTable`s): its package closure joins the
  boot (`credentials`, `resolver`, `grpclog`, ...); re-probe its `#print axioms` on current `lean`
  (PLAN's probe was at `df0e97d053`: `grpclog.initFuncsOk`, `proto.EqualStatus.wp_proof`; since then
  `grpclog.SetLoggerV2.wp_proof` was revised on prove-grpcsmall: check whether the initializer reaches it).
- **R5, hidden constants**: `MabCalc`'s case splits on `m ≤ 5`, `Proto.lean`'s `find?` over
  `[1,2,3,4,5]`, the ticket list's `decide`s; `etc/importers.py --uses` before starting.
- **R6**: the port and the conversion each rebuild the whole quepaxa cone many times (PLAN: 35–50 VM
  builds for the port; the conversion's part move once more).

Open questions (defaults taken where PLAN proposes one; each flagged for Upamanyu):
- **Q1 (open; another helper investigates). Message sizes.** Not decided here. An input for that
  investigation: the proof already bounds every slot by the ticket supply (`n * nc * K`, below `10^6`
  by `WellFormed`), so a `ProposerMessage`'s `decidedSlots` (`proposer.go:391`) has fewer than
  `10^6` entries, each a decided proposal of at most `BatchSize` = 50 batch ids (`proxyclienthandler.go:158-178`;
  an epoch summary is one string of at most `5 + 4·255` bytes) of a few bytes each (`"<name>.<seq>"`,
  at most 8 bytes): on the order of `10^6 · 50 · 12 ≈ 6·10^8` bytes, below `2^32`. If that accounting
  holds (and `RecorderResponse`/`DecideResponse` similarly, from the ticket supply and the
  `nc · K` batches), the sizes follow from the existing ghost state without a step bound; to be
  checked against the other helper's analysis.
- **Q2. `Serve`'s wildcard.** Default (PLAN 1d): widen `grpcServeTok` with a wildcard form (a change
  of a shared axiom's statement, a full etcd rebuild). Alternative: a one-line fork change, the
  recorder listening at `IP + ":" + RECORDERPORT` (`recorder.go:69`), excluded by the decision not to
  change QuePaxa's Go. The proxy's wildcard (`proxy.go:205`) is plain TCP, already handled by the
  bridge.
- **Q2b. The port rule** (`portAlone`) excludes the natural multi-host deployment (one replica per
  host, every proxy at one port), as swiftpaxos's Q2: soundness is unaffected (every Linux run is a
  model run), only the model's wildcard is coarser than Linux (a wildcard takes every address at its
  port, D21). Swiftpaxos's option (b), the net extension knowing each machine's IPs, would let
  `WellFormed` check per host; shared with swiftpaxos (and epaxos). Default: accept the rule.
- **Q3. `sync.Map`'s home** (PLAN Q3). Default: the main tree, axioms at `HashTrieMap[any,any]` level
  (11–12, exactly Perennial's `sorry` instances, which are still `sorry` at the pin `d76fe0fd5` and at
  Perennial `origin/lean` `c8f01164b`).
- **Q4 → Q8.** PLAN's Q4 (go-redis's premise) cannot stand: no premise. See Q8.
- **Q5. gRPC message types** (PLAN Q5). Default: a registration axiom per type, the trusted `wireLen`
  checked by the Go tests; no separate encoder axiom.
- **Q6. `GrpcEntry.nr`** (PLAN Q6). Default: `false` for the three `Consensus` entries.
- **Q7. What a challenge ships** (PLAN Q7): moot unless quepaxa stays exportable (§6).
- **Q8 (for the lead; shared with rabia's Q1). go-redis's initializer.** QuePaxa's replica imports
  go-redis (`replica/src/kvStore.go:5`) for benchmark mode 1, which the driver never uses (mode 0,
  `runReplica`); every machine runs its initializer, which reaches `crypto/internal/fips140`'s
  (`GODEBUG=fips140=…` panics on an unknown value). Rabia's options (a)/(a') (a named axiom with the
  environment claim, or `GodebugFips140Off` as its own axiom), (b)/(c) (the fork drops the redis mode,
  or puts it behind a build tag: a change to QuePaxa's Go, which rule 5 does not list), (d) translate
  it. Whatever rabia's answer, quepaxa takes the same.
- **Q9 (new). QuePaxa panics with 1 or 2 replicas** (§1). **Decided (Upamanyu, 7328584833): fix the
  fork; done (helper h56, 2026-12-01).** `executeClientBatches` (`replica/src/proxysmrhandler.go`)
  skips the batches of sender `-1` (the `"nil"` batch and the epoch summaries: the proxy's own, never
  answered, `sendClientResponse` skips them; the leader-sequence logic reads the decided ids), and
  `MinServers = 1` (`deployment.go`; `TestWellFormed` and `TestDeployment` adjusted: the latter needs
  runs of 1-2 servers and of more). `TestDeployment` passes with 1-7 servers: 14 runs of random
  configurations (porcupine `Ok` in all, 542 of 760 operations answered, 254 gets found a value; 4 runs
  of 1-2 servers) and 7 with epochs of one slot (`QPNET_CONF=0,1,1,5000`, 1-7 servers, 49 of 400
  answered). `issues/quepaxa-epoch-summary-few-replicas-panic.md`, its test now upstream's own
  (dedis/quepaxa@bd16e25, `replica/`: the binaries as `safety-test.sh` runs them; fails for 1 and 2
  replicas, passes for 3). (Corrected 2026-12-01, helper h61: a single replica never fetches its
  summary, which its own recorder stores; a run with epochs of one slot answers `2N - 1` operations at
  every `N` because from slot `2N` on every slot is an epoch's first and only summaries are proposed:
  liveness only, `nonissues/quepaxa-single-replica-fetch-loop.md`. Storing the proxy's own summary,
  the fix once proposed and accepted, changed nothing measured and was not applied.) The translation (`Dsverify/Code/raxos/replica/src.lean`) and the kit's
  `Dsverify/Proof/raxos/Proxy/Exec.lean` (`wp_executeClientBatches`) follow the Go change in the
  conversion (step 6), which regenerates and re-proves them.
- **Q10. The size bound's form**: `len(Servers) * len(Clients) * K < 10^6` (the code's array through
  the proof's tickets), rather than separate maxima: the most permissive form; or round to separate
  bounds (e.g. 255 servers, 196 clients) for a simpler statement?
- **Q11. grpc's environment claim.** The main tree's grpc model proves its initializer; real grpc-go's
  imports reach `crypto/tls` and `crypto/internal/fips140` too, so the `GODEBUG=fips140` claim of Q8 is
  implicit in trusting `models/grpc` as grpc-go. Worth stating with Q8's answer.
- **Q12.** `Robust` gives a fresh process per machine; QuePaxa's proxy calls `rand.Seed`
  (`proxy.go:221`), the existing `math.rand.Seed.wp_proof` axiom: unchanged.

## 8. The order of work

Landable alone first, then the port, then the conversion (the coordinator's order):

1. **Message evidence (Go only, lands alone)**: `examples/stdlib/raxospb/` tests against protobuf-go
   v1.36.12 and grpc's codec: `ClientBatch`'s encoding and round trip with unknown fields
   (`clientbatch_test.go`, adversarial file as `snapshot_adv_test.go`), the six `Consensus` messages'
   `enc*`/`wireLen` against `proto.Marshal`/`proto.Size` (`consensus_test.go`). Then the
   `PbClientBatch.lean`/`PerTypeConsensus.lean` instances and axioms 1–8 (in `Dsverify/` until step 6
   moves them), `axiom`-skill reviews.
2. **Main-tree gRPC, client side (lands alone)**: `WithInsecure` in `grpc.toml`'s `translate`, spec
   and proof over `insecure.NewCredentials.wp_proof`; `grpc.Dial`'s spec and axiom 9, with its Go test
   against grpc-go v1.84 and `models/grpc`; review.
3. **Main-tree gRPC, server side (lands alone; Q2)**: `netListenerOpenOn`, `grpcLisAt`,
   `grpc_lis_set`, `grpcLisAt_addr` (theorems), `grpcServeTok`'s wildcard form (axiom 10 widened),
   Go test (`Serve` on `0.0.0.0:p` dialed at `127.0.0.1:p`), review; interfaces regenerated; a full
   build.
4. **Main-tree `sync.Map` (lands alone; Q3)**: `MapDefs`, axioms 11–17, the witness, Go test under
   `-race`, review, `notes/perennial-changes.md`.
5. **The port (one branch, in `Dsverify/`)**: the translation switch (drop the part's grpc), PLAN
   §2b, and the size bounds per Q1's answer. Lands as a statement change of `quepaxa_remote_robust`
   (premises `qv`, `GrpcHyp`, `GrpcWorldHyp`, `MapHyp` and grpc's `InitHyp` gone; go-redis's left for
   step 6), with Upamanyu's approval.
6. **The conversion (one branch)**: the Go of this branch (§2); project `quepaxa`, part `QuePaxa/`
   (the moves of §4), `PLAIN_PARTS` entry, translations regenerated; `MinServers` per Q9; the
   deployment class, tickets over `n·nc·K`, `ConfOk`/`MabCalc` over `n`, the driver proofs, the start
   with `d`'s wildcards, `ProgsLinked`, `quepaxa_robust` (§3); go-redis per Q8; `etc/dsv/quepaxa.py`
   gone; collection `quepaxa.txt`; notes; gates.

**Where step 1 and 2 stand (helper h39, branch `quepaxa-qp-msg/2026-12-01`, 2026-12-01; paused for
another priority, to resume from this branch).**

- Done: the QuePaxa bug filed (`issues/quepaxa-epoch-summary-few-replicas-panic.md`, its test in
  `issues/quepaxa-epoch-summary-few-replicas-panic/`, Q9). Step 1's Go evidence:
  `examples/dsverify/quepaxa/examples/raxospb/` (test-only package in the raxos module, not
  `examples/stdlib/raxospb`: `examples/go.mod` does not reach the raxos module): `clientbatch_test.go`,
  `clientbatch_adv_test.go`, `consensus_test.go`, all passing. `ClientBatch` registered:
  `Dsverify/Proof/raxos/proto/client/PbClientBatch.lean` (`CbC`/`CbM`, `cbEnc`, `cbRoC`, `cbOwnC`,
  `pbClientBatchC`, `pbClientBatchM_sat` proved on Lean's three; axioms 1 `cbEncC_ok`, 2
  `pbClientBatchC_reg`), builds.
- **Found (blocks axioms 3-8 before step 4):** a module stating the six gRPC registrations must import
  the main tree's `InvGrpcBase` (`grpcReqModelOf`, `ProtoMsgT`), and quepaxa's part imports its own
  names-only grpc (`Dsverify/Code/google_golang_org/grpc`, the same names): `environment already
  contains 'Perennial.google_golang_org.grpc.serverKey.ty'`. So the instances and axioms 3-8 can only be
  written with the translation switch (step 4). Done instead, buildable:
  `Dsverify/Proof/raxos/replica/src/PerTypeConsensusDefs.lean` (no grpc import): the models
  countable, the range predicates `*In`, the senders `*Send` (with `_in`, `_null`), all six trees,
  `repList_of_sepL2`, the tree lemmas `treeWp_pmSingle/pmBatch/pmSlot/prop/propOpt`, and
  `pm_store` (ProposerMessage's store in `ReqSat`'s shape), proved.
- (resumed) Every store proved in `PerTypeConsensusDefs.lean`: `pm_store`, `dReq_store`, `decs_store`
  (requests, `ReqSat`'s shape with the size premise as any `φ`), `rr_store`, `dResp_store`,
  `empty_store` (replies, `repSat_of_recvOwn_true`'s shape), over the tree lemmas of every
  sub-message. Left of step 1, with the switch (step 4/5): `PerTypeConsensus.lean`, six `ProtoMsgT`
  (`send := *Send`, `recv := rep* l .discard`, `wireLen := (enc* m).length`, `tree := *Tree`,
  `blank`/`own` the zero/any struct), `ReqSat`/`RepSat` from the stores and `*Send_null`
  (`BlankZero`/`OwnAny` by `.rfl` as `PerTypeStringValue.lean`), `wireLen_ok` at the empty value, and
  the six registration axioms.
- Step 2 done: `grpc.WithInsecure` translated (`Code/google_golang_org/grpc.toml`: `WithInsecure`,
  and grpc now imports `credentials/insecure`, so gen-init's grpc `Init`/`InitLinked` and ten
  `PkgTable`s and SpecPlan's grpc `PkgInit` are regenerated; the cache's `insecure` instance moved
  before grpc's in `Proof/go_etcd_io/etcd/cache/v3/Base.lean`), `Spec/`/`Proof/google_golang_org/grpc/
  WithInsecure.lean` proved over the model (callee `insecure.NewCredentials.spec`). `grpc.Dial`:
  `Spec/google_golang_org/grpc/Dial.lean` (the plan's draft, the passthrough condition inline: no
  resolvers, `.transportCreds ∈ ds`, no per-RPC credentials, `passthroughByteOk` bytes, a leading
  digit; post `err = nil`, `grpcConn conn [target] (unaryIcsOf ds) [] Ok`, `connCredsOk conn []`,
  `grpcConnOpts conn (connOptsOf ds)`) and the axiom `EtcdGrove.grpc.Dial.wp_proof`
  (`Proof/google_golang_org/grpc/Dial.lean`, justification in its docstring); Go test
  `examples/dsverify/quepaxa/examples/raxospb/dial_test.go`, passing against grpc-go v1.84.0 and the
  model (`GOTOOLCHAIN=go1.27.3 GOWORK=off models/grpc/gomodel.py examples/dsverify/quepaxa test
  ./examples/raxospb`). Nothing links `Dial` or `WithInsecure` yet (step 5's `setupgRPC`). A full
  `lake build` passed but for SpecPlan's grpc `PkgInit` (then regenerated and rebuilt with `SpecPlan`).
  The `axiom`-skill review of `Dial` and of the registrations is not done.

### `grpc.Dial` per option (b): the cost estimate (helper h56, 2026-12-01; investigation only)

Upamanyu chose (b) (#76, 7328575219): no `Dial` axiom; `Dial` and `DialContext` translated with their
bodies and proved over a widened `grpc.NewClient` axiom and one new axiom for `ClientConn.exitIdleMode`.
This estimates it; nothing Lean is changed yet (axiom 9 and `Spec/`/`Proof/google_golang_org/grpc/Dial.lean`
stay until the work is done; then `Dial.wp_proof` becomes a theorem with the same statement).

**What the code is.** grpc is the model's (`models/grpc`, grpc-go v1.84.0's API). `Dial`
(`clientconn.go:195`) is `DialContext(context.Background(), …)`. `DialContext` (`clientconn.go:210-283`)
prepends `withDefaultScheme("passthrough")` and `WithLocalDNSResolution()` (`dialoptions.go:756`,
`:438`: closures setting `defaultScheme`, `enableLocalDNSResolution`), calls `NewClient`, defers
`cc.Close()` on error, calls `cc.exitIdleMode()` (`model_clientconn.go:158`: builds the resolver;
error wrapped by `fmt.Errorf`), and returns at once if `!cc.dopts.block`. Only then does it read
`timeout`, `returnLastError`, `copts.FailOnNonTempDialError` and run the blocking loop (`GetState`,
`Connect`, `WaitForStateChange`, `connectionError`, `context.WithTimeout`, a deferred `select`). No
`GrpcDialOpt` sets `block` (`WithBlock`/`WithReturnConnectionError` have no descriptor), and every write
to `cc.dopts` is inside `NewClient` (`clientconn.go:143,148,157,344,376`), so `block` is `false` and
read-only after `NewClient` returns: **the blocking loop is excluded, not proved** (QuePaxa's
`setupgRPC` passes `WithInsecure()` alone). Proving the loop would take four more axioms (the
connectivity state manager's `GetState`/`Connect`/`WaitForStateChange`/`connectionError`) for code no
verified program reaches; not proposed. So of what `DialContext` reads of the connection, only
`dopts.block` is needed; `exitIdleMode` is the axiom, and `Close` is only on the error path (its
existing axiom, `ClientConn__Close.lean`, applies).

**Translation (tried, then reverted).** `grpc.toml`'s `translate` += `"Dial", "DialContext",
"withDefaultScheme", "WithLocalDNSResolution"`; `etc/goose.py --project etcd` succeeds: 356 generated
lines in `Code/google_golang_org/grpc/chunk0.lean`, four `FuncUnfold`s in `grpc.lean`, no unsupported
construct (the anonymous `interface{ Temporary() bool }` assertion, the named results, both `defer`s
translate); no new package import, so no gen-init change. (The diff:
`/shared/tmp/zeldovich-proving-3/i76/h56/dial-translation.diff`.) `exitIdleMode` stays names only.

**The Lean work (≈ 650 lines):**

| piece | where | lines |
|---|---|---|
| `GrpcDialOpt.defaultScheme s`, `.localDNS` (+ their `dialOptSets`/`dialOptsKeep` cases); `dialDefaultPassthrough ds target addrs` (no resolvers, the last `.defaultScheme` is `"passthrough"`, a target `url.Parse` finds no scheme in: `passthroughByteOk` bytes, a leading digit); `dialTargetOk`'s third disjunct; `unaryIcsOf`/`credsOfDial`/`connOptsOf`/`dialOk` lemmas over the two prepended options | `InvDial.lean` | 90 |
| `grpcConnIdle conn rb scheme addrs` (exclusive, axiomatized: the fresh connection's resolver not built yet, and which one `exitIdleMode` builds) | `InvDial.lean` | 15 |
| **widened `grpc.NewClient.spec`**: success post += `grpcConnIdle conn …` and `conn.dopts.block ↦□ false` (field points-to, read-only); premise `dialTargetOk` with the new disjunct; the axiom's docstring | `{Spec,Proof}/…/grpc/NewClient.lean` | 40 |
| **new axiom `grpc.ClientConn.exitIdleMode.wp_proof`**: `{grpcConnIdle conn rb scheme addrs}` → `err = nil` when the dial is a (default or explicit) passthrough to a non-empty endpoint (`passthrough.go`'s `Build` fails only on an empty endpoint), any `err` otherwise; the token consumed | `{Spec,Proof}/…/grpc/ClientConn__exitIdleMode.lean` | 70 |
| `withDefaultScheme`, `WithLocalDNSResolution`: specs and proofs over the bodies (as `WithNoProxy`: 35 + 54 lines) | 4 new files | 120 |
| `DialContext`: spec (non-blocking, the passthrough premise of `Dial.spec`; ctx any) and proof (slice literal + `append`, persisted for `dialOptsAt`; `NewClient`; `exitIdleMode`; the dead `fmt.Errorf` branch refuted by the post; the `block` load; both deferred closures, `Close` not run) | 2 new files | 250 |
| `Dial`: proof over `context.Background`'s spec and `DialContext.spec` (statement unchanged; the axiom goes) | `Proof/…/grpc/Dial.lean` | 50 |
| users of `NewClient.spec` (one more conjunct to drop, `dialTargetOk`'s disjuncts renumbered) | `client/v3/Client__dial.lean` (2 calls), `lib/grpcdriver/Client.lean` (1 call) | ~10 |
| Link lists (`Dial`, `DialContext`, the two options), `tcb-baseline`, collections (`grpc.txt` etc. gain `exitIdleMode`, lose nothing), interfaces regenerated | `etc/`, `interface/` | generated |

Plus Go evidence for the two axioms (~80 lines): `dial_test.go` extended (a target with a leading digit
dialed through `DialContext` with a cancelled context still returns at once; `exitIdleMode` through the
model's package-internal test, `models/grpc/`, on a fresh `NewClient` connection to `passthrough:///a`
and to a scheme-less target with the default scheme: nil, and `"passthrough: received empty target"`
for an empty endpoint), and fresh `axiom`-skill reviews of the widened `NewClient` and of
`exitIdleMode`.

**How widely it breaks etcd's proofs: narrowly.** `grpc.NewClient.spec` is applied by **2 proof files,
3 call sites** (`Proof/go_etcd_io/etcd/client/v3/Client__dial.lean:195,238`,
`Proof/…/examples/lib/grpcdriver/Client.lean:154`) and linked in 2 `Link.lean`s (client/v3, grpcdriver),
which pass `grpc.NewClient.wp_proof` unchanged. Each call site's `icases … ⟨%Herr, #Hconn, #Hcc, #Hco⟩`
gains `, -` (the idle token and the `block` fact go unused), and grpcdriver's `iright` for the
passthrough disjunct becomes `iright; ileft`. No other proof mentions `NewClient`'s post (`grpcConn`'s
users take it from `isEtcdConnG`, unchanged). (Alternative with no user edit: keep today's spec as a
theorem `grpc.NewClient.spec_narrow` derived from the widened axiom; not needed for 3 sites.)

**Rebuild cost: a full build, twice or three times.** The regenerated `Code/google_golang_org/grpc/chunk0.lean`
is imported, directly or not, by 10756 modules (`etc/importers.py --count`: the whole tree and every
part); `InvDial.lean` by 2933; `Spec/…/grpc/NewClient.lean` by 160. So the translation and the
`InvDial` change each cost a full build (1-2 h on the VM, queue included), and the final check of
record another; the iteration on `DialContext`'s proof is `lean-check` on its own file.

**Days: about 2 (agent-days), not more than 3.** Half a day for the translation, `InvDial` and the two
option proofs (first full build); one day for `DialContext`'s proof (the `defer`/`exceptionSeq`
plumbing is the risk; `Proof/…/grpcdriver/Client.lean`, 322 lines, is the size of the nearest proof
that steps through a `NewClient` call), `Dial`'s and the users' fixes; half a day for the Go evidence,
the two `axiom` reviews, the collections and the final full build. Net trust change: axiom 9 (`Dial`)
gone, `exitIdleMode` new, `NewClient` widened (two facts more in its post, one more target form). By
the coordinator's threshold (more than a few days, or wide breakage), (b) is small: proceed unless
Upamanyu says otherwise.

**Done (helper h61, 2026-12-01, branch `quepaxa-dial/2026-12-01`).** As estimated, with two findings.
`Dial`, `DialContext`, `withDefaultScheme`, `WithLocalDNSResolution` translated and proved; axiom 9 gone;
`grpc.ClientConn.exitIdleMode.wp_proof` new; `NewClient` widened (`dialDefaultPassthrough`; no error on
`dialNoErr`; `dopts.block ↦□ false`). (1) `exitIdleMode` cannot claim `nil` on any connection with
`Close`'s axiom unchanged (a `Close` first makes it `errConnClosing`), so `NewClient`'s facts are released
by giving up an exclusive token `grpcConnFresh` that `exitIdleMode` takes (one `ispecialize` at each of
the 3 call sites). (2) Axiom 9's premise `.transportCreds ∈ ds` admitted `WithTransportCredentials(nil)`
(`errNoTransportSecurity`): `WithInsecure`'s descriptor is now `.insecure` (`insecureCredsIs`,
`NewCredentials`' post) and `Dial.spec` takes `dialInsecure ds` and no `.defaultScheme` in `ds`
(ledger 2026-12-01). Evidence: `models/grpc/model_exitidle_test.go`, `raxospb/dial_test.go`
(`TestDialExitIdle`). Review notes: `notes/axiom-review/grpc-dial-b.md` (independent review pending).

**Progress (2026-12-01, helper h40, branch `quepaxa-qp-srv/2026-12-01`; nothing landed, both need
Upamanyu's approval):**
- Step 3 done (commit "plan step 3"): `grpcServeTok := grpcServeTokAt ∨ grpcServeTokOn`
  (`InvGrpcRun.lean`; the old body is `grpcServeTokAt`, `grpcServeTok_at`; the wildcard form takes
  `grpcSrvNew`, `netListenerOpenOn`, `grpcRepliesBounded` only, `grpcLisAt`), sealed `grpcLisAt` with
  `grpc_lis_set`, `grpcLisAt_addr`, `grpcLisAt_ok`, `grpcLisAt_slots`, `grpc_listen_lis_au`
  (`InvGrpcWire.lean`), `netListenerOpenOn` with `netListenerOpen_on`, `netListenerOpenOn_open`,
  `netListenerOpenOn_of_listen` (`Proof/net/InvNet.lean`); Go test `examples/stdlib/grpcwild` (grpc-go
  v1.84 and `models/grpc`). Full VM build green; `tier-check` ok; `tcb-report --check` matches the
  baseline (names only: `Serve`'s statement changes through `grpcServeTok`, its name does not). No
  `interface/` directory exists on this branch, so nothing to regenerate.
- Step 4 done (commit "plan step 4"): `Proof/sync/MapDefs.lean` (axioms 11-14, restated `sync.Map`
  instances), `Spec/sync/Map__{Load,Store,Delete}.lean`, `Proof/sync/Map__{Load,Store,Delete}.lean`
  (axioms 15-17), `Proof/sync/MapWitness.lean`, Go test `examples/stdlib/syncmap` (`-race`),
  `notes/perennial-changes.md` updated. The restated instances print only 11/12 (no `sorryAx`). Full
  build green. The new axioms are reached by no root yet, so `tcb-report` does not list them.
- Checks (resumed 2026-12-01): every collection matches (`tcb-report --reuse --collection … --check`);
  the axiom-tok gate found one new rule-7 finding on `Serve` (`∃ P : IProp` in `isCancelCtxOf`, the
  handler context's Done proposition, reached through the run contract that both disjuncts carry),
  accepted by a new key `7:P:IPropGF` on its existing entry in `etc/axiom-tok-allow.txt`, with the reason
  the client axioms' entries give. The author's self-review: `notes/axiom-review/quepaxa-serve-wild-syncmap.md`.
- Left: an independent `axiom`-skill review of 10 and 11-17 (with counterexample programs); Upamanyu's
  approval; `etc/gates.sh` as a whole is not green on this branch (phase 1's Go makes `goose --check`
  fail until step 6 regenerates).

**Step 5 progress (helper h70, branch `quepaxa-port/2026-12-02`, 2026-12-02; not landed).** Integrated
first: `quepaxa-qp-srv/2026-12-01` (steps 3-4) and `origin/lean` `c41bf61651` merged into
`quepaxa-dial/2026-12-01` (step 2); full VM build green at the merge. Then, each a building commit:

- **Marshal failures** (coordinator-E's question): §9, "Marshal failures of the `Consensus` messages":
  both directions admitted by the gRPC specs; `send` kept; Go evidence `raxospb/marshalfail_test.go`.
- **The translation switch** (done): `etc/dsv/quepaxa.py` drops the part's grpc (packages, `lean_roots`
  `google.golang.org/grpc=Dsverify`, `owned`, `OWN`, `special`'s grpc `internal`/`codes`, `HYP_INITS`'s
  grpc); `MAIN` gains `google_golang_org.grpc{,.codes,.status}` (the main tree's `Init`s, proved) and loses
  protobuf's `proto` (its `wp_initialize'` is raft's `Init`'s, `RAFT_INIT`, which grpc's initializer
  reaches: the part's own copy clashed). `Dsverify/{Code,GeneratedProof,Proof}/google_golang_org/grpc*` and
  `Dsverify/Proof/google_golang_org/protobuf/proto/Init.lean` deleted; gen-init and kitgen rerun (the
  part's `Init`s of grpc's importers split into `Init`/`InitLinked`); `quepaxa_remote_robust` loses its
  premise `google_golang_org.grpc.InitHyp` (statement text regenerated by kitgen; `TopLevelRobustness`,
  `NonVacuityLinked` adjusted; `etc/iris-premise-baseline.txt` updated). The collection
  `dsv-quepaxa.txt` gains the two main-tree axioms grpc's initializer rests on (§9 "Reached from the main
  tree": `grpclog.initFuncsOk`, `proto.EqualStatus.wp_proof`). **The translation of `raxos/replica/src`
  was regenerated from `origin/lean`'s Go of `examples/dsverify/quepaxa`** (goose.py has no `--src` for a
  local project: the old tree was put in place for the run and restored): the phase-1 driver and the Q9
  fix stay step 6's; `goose --check` fails for `dsv-quepaxa` as before (every other project passes).
- **Registrations** (done): `Dsverify/Proof/raxos/replica/src/PerTypeConsensus.lean`: the six
  `ProtoMsgT` (`pb{ProposerMessage,DecideRequest,Decisions,RecorderResponse,DecideResponse,Empty}T`),
  `ReqSat`/`RepSat` proved from `PerTypeConsensusDefs.lean`'s stores, axioms 3-8. Not reached by any
  root yet (so not in the collection).
- **The service table** (done, unused): `Dsverify/Proof/raxos/ProtoGrpc.lean`: heap-free wire parts
  `pmWire` … `emptyWire` (`pb*T_wire`, `rfl`), `espSpecT`/`fetchSpecT`/`informSpecT` (`Proto.lean`'s
  byte-level specs restated over the models; the error continuation unused), `consensusSvc γ r`.

**Left of step 5, in order** (the old byte-level route stays until each piece is replaced; `qv`, `GrpcHyp`,
`GrpcWorldHyp`, `MapHyp`, `PbHyp`'s users per file, from `git grep -c`):

1. **Message sizes** (Q1's answer, #76 7323774368: workload bound, every message below `2^20`, no
   statement bound): `*Send` (`PerTypeConsensusDefs.lean`) or the specs must give `wireLen < grpcMsgMax`
   at every send (the client's `grpcInvokerOk` premise, `Req.wireLen m < grpcMsgMax`) and
   `grpcRepliesBounded (consensusSvc γ r)` (Serve's wildcard token, which has no `grpcRepliesFit`
   branch). Cleanest: a pure size conjunct in `rrSend`/`dRespSend`/`emptySend` (replies; `RepSat` keeps
   holding), proved where the handlers build replies; for requests the stub's caller proves
   `(encPM m).length < 2^32` from the ticket bound (≤ 600 decided slots × ≤ 50 ids × ≤ 25 bytes). New
   invariant facts per the Q1 answer: a response token for `ProposeResponse`s, `ids.length ≤ 50` in the
   consensus invariant's `init` clause, id and command length bounds (850-1400 lines).
2. **Client stubs** (`Proposer/Esp.lean`: `wp_ESP`, `wp_FetchBatches`, `wp_InformDecision`, 10 uses): over
   `grpc.ClientConn.Invoke.spec` with no interceptors (`unaryIcsOf [WithInsecure] = []`, so `chainWP` is the
   invoker itself) and `grpcInvokerOk`: request `pbProposerMessageT.send ml m` (= `pmSend`: the message
   shared `.discard`, `pmIn`, `isPkgInit`), `Rep.own` of the stub's `new(RecorderResponse)`,
   `isGrpcRpcsMd [recAddr r] espName (espSpecT γ r)` from `grpcLisAt`/`grpcAddrAt` at `recAddr r`, metadata
   `outMD ctx none`. **Changed post:** the reply is `repRR out .discard rr` (`recv`, shared), not owned:
   the callers (`Proposer/Propose.lean`, 1273 lines; `Proposer/Fetch.lean`) must read replies through
   shared representations; the request is persisted before the call (the proposer builds it as a literal
   and never writes it after). Error branch: any `clientErr` (the stubs already return `err ≠ nil`).
3. **`setupgRPC`** (`replica/src` `server.go`; `Replica/Server.lean`, `Proposer/Run.lean`): `grpc.Dial`
   (`Spec/google_golang_org/grpc/Dial.lean`, now a theorem) with `WithInsecure` (proved), giving `grpcConn
   conn [target] [] [] Ok`; drop `qv.grpc.isClientConn`.
4. **Handlers** (`Replica/HandleESP.lean`, `Replica/Fetch.lean`, `Replica/Handlers.lean`, `Replica/EspImpl.lean`;
   the generated `_Consensus_*_Handler`s): `grpcMethodOkMd` at `pbProposerMessageT`/`pbRecorderResponseT` …
   with `grpcDecOk dec` (the decoded request `recv l m` shared, `recvOwn` True: the handlers must not write
   it) in place of `Hyp.lean`'s `decOk`/`handlerOk`; return `Rep.send` of the reply (`rrSend`: shared,
   `rrIn`, the size conjunct of item 1) and `handlerErrOut_nil`. Then `grpcRunOkMd` through the adapters
   (as etcd's `grpcRunOkMd_of_pools`, `Proof/go_etcd_io/etcd/server/v3/etcdserver/RunAdapt.lean`, or the grpcdriver's server).
5. **Server and serve loop** (`Replica/Serve.lean`, 31 uses; `Replica/Server.lean`): `grpc.NewServer.spec`,
   `grpc.Server.RegisterService.spec` with `srcState`'s descriptor (`replica/src/Base.lean`, unchanged), the
   token `grpcServeTokOn gs lis (recLis r) (consensusSvc γ r)` (`grpcSrvNew`, `netListenerOpenOn` of the
   wildcard listener, `grpcRepliesBounded`, `grpcLisAt (recLis r)`, `grpcServes`), `grpc.Server.Serve.spec`.
   `Proto.lean`'s `recLisP`/`netProtos` recorder clause becomes `grpcLisAt (recLis r) (consensusSvc γ r)`
   (from `grpc_listen_lis_au`/`grpc_lis_set` at the start), and `world`/`consensusMS` go.
6. **The store** (`Proxy/Store.lean`, `Proxy/StoreDefs.lean`, `StoreInst.lean`, `ReplicaDefs.lean`,
   `Replica/Server.lean`; `MapHyp` 23 uses in `Hyp.lean`): `Spec/sync/Map__{Load,Store,Delete}.lean` over
   `syncMapOwn` (`Proof/sync/MapDefs.lean`, axioms 11-17), instances `syncMapHtm_tp`/`_ivt`.
7. **`MarshalPb`/`UnmarshalPb` at the proxy and the client** (`Proxy/MsgBuf.lean`, `Proxy/NetUnmarshal.lean`,
   `examples/quepaxanet/Kit{Wire,Recv,Op,Conn,NewClient,Client}.lean`): `ClientBatch` through
   `proto.MarshalPb.spec`/`UnmarshalPb.spec` at `pbClientBatchC` (`PbClientBatch.lean`, axioms 1-2), its
   `marshals` premise from `strOk` of the batch's strings; `PbHyp` and `Dsverify/Proof/google_golang_org/
   protobuf/proto/{Marshal,Unmarshal}.lean` (the `raxos.hyp` axioms) deleted.
8. **`Start.lean`, `TopLevelRobustness`, `Linked`, `NonVacuityLinked`, `Hyp.lean`, kitgen's statement in
   `etc/dsv/quepaxa.py`**: the binders `qv`, `hgrpc`, `hworld`, `hmap` go (`hredis` stays for step 6);
   `NonVacuityLinked.lean` goes (no premise left but go-redis's); `Hyp.lean` shrinks to `RandHyp`,
   `UtcHyp`, `SortHyp`, `PrintlnHyp`; `qv` removed from the 96 files that bind it (mechanical:
   `[qv : hyp.QpVocab GF]` section variables). Collection: axioms 3-8, 11-17, the main tree's gRPC client
   and server axioms (§9 "Reached from the main tree") join; `Marshal`/`Unmarshal` `raxos.hyp` leave.

**Step 5 progress, continued (helper h72, same branch, 2026-12-02).**

- **Item 6, the store, done** (a building commit): `Hyp.lean`'s `MapVocab`/`MapHyp` and `QpVocab.map` gone;
  `hyp.MapSpecs` (the main tree's `sync.Map.{Load,Store,Delete}.spec`, built in the top-level proof from
  axioms 15-17); `StoreInst.lean` uses the main tree's `sync.Map` instances (`Proof/sync/MapDefs.lean`);
  `storeInv` over `syncMapOwn`, `isStoreDef` carries `⌜MapSpecs GF⌝`; `isStore_alloc_proof` over
  `syncMap_own_zero`. **Statement**: premise `(∀ G L, letI := heapAt G L; raxos.hyp.sync.MapHyp qv.map) →`
  removed (kitgen); `NonVacuityLinked`'s map axioms gone; `etc/iris-premise-baseline.txt` loses its line;
  the collection gains axioms 11-17 and `opaque syncMapOwn`.
- **Why item 1 (sizes) gates everything else.** No piece of items 2-5 can land alone: the stubs need
  `isGrpcRpcMd` at `recAddr r`, which only `grpcLisAt (recLis r) (consensusSvc γ r)` in `netProtos` gives,
  and that replaces the old `recLisP` the old `Serve` hypothesis needs (one `lisUnset` per wildcard), so
  the client and server sides switch together, with `Start`; and the switched proof needs, at the top,
  every request's `wireLen < grpcMsgMax` (`grpcInvokerOk`) and `grpcRepliesBounded (consensusSvc γ r)`
  (`grpcServeTokOn`). So the sizes are proved first, in the old route, as facts the old stubs and handlers
  are made to take/give (each a building commit), and the switch then plugs them in.
- **Finding (Q1's table is incomplete).** `ProposerMessage` (a step-0 or ids-and-batches ESP carries the
  proposal's client batches, `bsP`) and `DecideResponse` carry whole client batches, whose commands hold the
  put values; the only bound on a value today is `QIn`'s `qInOk`, `(k.length + v.length) < 2^48`
  (`Pure/QIn.lean:403`). So the batches, not only the ids, need a workload bound: `Gen` makes values
  `"v<c>-<j>"` (quepaxanet.go:27; the kit's `KitGen.lean` proves `qInOk` of them), so `qInOk` (not in the
  statement: `QIn` is the proof's) is narrowed to a short value and the registry's `inputOk` carries it.
- **The argument, fact by fact** (`N = 50` ids per value, the kit's `BatchSize`; `600` the ticket supply;
  each line a lemma or an invariant conjunct):
  - F1 inputs short: `qInOk i` gains `i.v.length ≤ 64` (`KitGen.lean`: `Gen`'s values are at most 6
    bytes); `inputOk` gains it too (`op_register_top` takes `qIn_inputOk`), so every registered op does.
  - F2 ids short: `batchReg`'s `.op` clause gains `j < 20` (the registry has `j < n ≤ 20`); then
    `batchReg γ x b ⊢ ⌜x.length ≤ 32⌝` (`"nil"`; `summaryId p`, `p` a permutation of `1..3`/`1..5`: at
    most 14; `opId c j` with `c < 6`, `j < 20`: at most 5).
  - F3 batches short: `batchReg γ x b ⊢ ⌜(encBatch b).length ≤ 128⌝` (F1, F2, `RegEntry.batch`).
  - F4 values of at most `N` ids: `consInv`'s per-`init` clause gains `⌜ids.length ≤ 50⌝` (the proxy's
    `proposeToIndex` takes at most `batchSize` ids, or `["nil"]`, or one summary id); every value of the
    history is `Real` or `bot` (`Inv`), so its ids are an `init`'s: at most 50, each registered (F2).
  - F5 the recorder's states: `rrOf st` of a recorder's state: its values are sent values (`SF`), so F4
    bounds them; the handler reads them under the recorder's lock (`recHalf`), whose agreement with
    `recState W` is in `consInv`: the bound is carried as a lock-invariant conjunct `stShort st` (kept by
    each `record`, whose new values come from the request's proposal, F6's `pmShort`).
  - F6 decided slots per message at most 600: the proxy's `lastDecided*` grows by one per
    `ProposeResponse` and is reset by `proposeToIndex`; each response answers one request of a distinct
    slot (a response token minted with the request, consumed when the proxy reads it), and the slots
    are the proxy's init tokens, at most 600 (`T`, `1 ≤ i ≤ S.length ≤ 600`). So `decidedSlotsP` gains
    `length ≤ 600`.
  - F7 the requests: `pmShort m` (F4 for the proposal's ids, F3 for its batches, F6 + F4 + F2 for its
    decided slots) gives `(encPM m).length < 2^21`; a fetch's ids are a decided value's (F4, F2); an
    inform's decided slots are a `Decision`'s (bounded as F6).
  - F8 the replies: `rrSend`/`dRespSend`/`emptySend` gain `⌜wireLen < grpcMsgMax⌝` (so
    `grpcRepliesBounded (consensusSvc γ r)` is immediate); `fetchSpecT` takes `ids.length ≤ 50` (F7),
    and the fetch handler's reply has at most one store batch per id (F3 through `storeEnt`'s
    `batchReg`); `HandleESP`'s reply is `rrOf st` (F5) or `rrNotFound`.
  Each fact is first added to the old route (the old stubs take the request bound, the old handlers give
  the reply bound), then the switch uses it.

**Handoff (helper h72, 2026-12-02; branch head builds: full `lake build Dsverify` green, the TCB
collection matched at the item-6 commit).** Done since h70, each a building commit: item 6 (the store,
statement premise `MapHyp` gone); sizes F1-F3 (`inputOk`'s 64-byte value, `batchReg`'s `j < 20`,
`MsgSize.lean`: `regId_len`, `regBatch_len`, `batchReg_short`, the encodings' building blocks
`varint_len`, `fVarint_len`, `fBytes_len`, `fStr_len`, `fStrs_len`, `flatten_map_len`); the port's
pieces, **unused, building**:
- `Hyp.lean`: `hyp.GrpcSpecs GF` (the six main-tree specs; to build at the top from
  `grpc.ClientConn.Invoke.wp_proof`, `grpc.Dial.wp_proof` over `DialContext`'s linked proof (see
  `Proof/google_golang_org/grpc/Dial.lean`'s callees), `grpc.WithInsecure.wp_proof
  insecure.NewCredentials.wp_proof`, `grpc.NewServer.wp_proof …`, `grpc.Server.RegisterService.wp_proof
  (grpc.Server.register.wp_proof grpc.Server.printf.wp_proof grpc.Server.wrapUnaryHandler.wp_proof)`,
  `grpc.Server.Serve.wp_proof`: the grpcdriver's `Link.lean:220-230` shows each application).
- `ProtoGrpc.lean`: `recLisG γ r` (`∃ σ, grpcLisAt (recLis r) (consensusSvc γ r)`), `netProtosG` (Proto's
  `netProtos` with the recorders' clause `[∗list] r ∈ [1..5], recLisG γ r`; at the switch delete
  `Proto.lean`'s `recLisP`/`netProtos`/`world`/`consensusMS`/`espSpec…` and rename `netProtosG`),
  `recConn γ r cc` (`grpcConn cc [recAddr r] [] [] anyRes` and the three `isGrpcRpcMd`), `espSpecH`/
  `fetchSpecH`/`informSpecH` (**use these, not `*SpecT`, wherever a `GrpcSpecMd` at the registered models
  is expected**: instance search does not unfold `pbProposerMessageT.M` to `PM`), `consensusSvc_esp/
  _fetch/_inform`, `recLisG_rpcs` (needs `recAddr_ok`, `Replica/Serve.lean`).
- `Proposer/EspGrpc.lean`: `wp_ESPg`, `wp_FetchBatchesg`, `wp_InformDecisiong` over `qp_Invoke` (a copy of
  the grpcdriver's `plain_Invoke` at `gs.Invoke`). Preconditions: `recConn`, `ctxOk ctx cd`,
  `metadata.outMD ctx none` (both from `ctxValueFrom backgroundCtxVal ctx`, which
  `context.wp_WithTimeout_Background` gives as its third conjunct, which `Propose.lean:450` drops today:
  `metadata.outgoingCtxOkC_bgFrom`, `metadata.outMD_bgFrom`, then `ctxOk_of_isContext`), the request's
  `*Send` (`pmSend` = `⌜pmIn m⌝ ∗ isPkgInit ∗ repPM ml .discard m`), the size `⌜(enc* m).length <
  grpcMsgMax⌝`, and the spec's facts **including `⌜pmOk m⌝`** (the old stub took `⌜pmOk m⌝ -∗ pmFacts`:
  the caller must now prove `pmOk`; its strings are registered ids and decided-slot ids,
  `decidedSlotsP` carries `strOk`, `batchesP` carries `batchFit`). Posts: the reply shared
  (`repRR out .discard rr`): `Propose.lean`'s `repRR_persist` / `replyP` (line 55, `repRR r (own 1)`)
  and `Fetch.lean:226`'s `repDResp_persist` become unnecessary.
- `Replica/UnaryHandler.lean`: `unaryHandlerImplC`/`wp_unaryHandlerOwnMdC` (QuePaxa's generated handler
  writes the full method name as a constant: etcd's lemma does not apply, its script does).
- `Replica/HandlersGrpc.lean`: `esp/fetch/inform_handlerOkG` (`grpcHandlerOkMd` of the old
  `wp_GRPCConnection_*`), `esp/fetch/inform_runOkG` (`grpcRunOkMd` of the generated handlers). It keeps a
  `[qv : hyp.QpVocab GF]` section variable only because `Replica/Fetch.lean`'s theorems still take one;
  it goes with `qv`.

**Left, in order** (none can land green before the sizes, see above):
1. **Sizes F4-F8** (the argument above). F8 needs `rrSend`/`dRespSend`/`emptySend`
   (`PerTypeConsensusDefs.lean`) to gain `⌜(enc* m).length < grpcMsgMax⌝`; then `HandlersGrpc`'s
   `isplitr` for `Rep.send` must prove it (ESP: from F5; fetch: `fetchSpecT` gains `ids.length ≤ 50`
   and F3 through the store's `batchReg`; Empty: 0), and `grpcRepliesBounded (consensusSvc γ k)` is
   immediate (the grpcdriver's `drvSvc_repliesBounded`, `ServerServesStream.lean:384`, as a model).
2. **`grpcServes (consensusSvc γ k) [] [] (descRegs "Consensus" mds (connIface gc)) []`** from the
   `*_runOkG` (the grpcdriver's `drv_serves`/`echo_servesEnt`, `ServerStart.lean:131`,
   `ServerServes.lean`); `grpcFullName "Consensus" "ESP" = espName` by `decide`.
   **Blocker found:** `RegisterService.spec` takes `grpcDescIs sd sn ht mds sds`, which needs
   `ssl ↦*□ sds` of the descriptor's `Streams`; `srcState` (`replica/src/Base.lean`, proved by gen-init's
   `SPECIAL['raxos.replica.src']` in `etc/dsv/quepaxa.py:96-118`) states only `sd.Streams'.len = 0`,
   and also lacks the `Metadata` field's points-to. Strengthen `srcState` to `sd.Streams' ↦*□ []` (and
   keep the rest), adjust the `SPECIAL` proof script, rerun `etc/gen-init.py`.
3. The registration (`RegisterConsensusServer` over `gs.RegisterService`, `grpcImplements` with
   `conn_isConsensusServer`) and the serve loop (`Replica/Serve.lean`'s `wp_serve`):
   `gs.NewServer slice.nil [] []`, registration, `QpNetDeps.listen` with the atomic update from
   `grpc_listen_lis_au` (from `recLisG`), `netListenerOpenOn_of_listen` for the token, then
   `gs.Serve` with `grpcServeTok`'s right disjunct, `grpcServeTokOn gs lis (recLis k) (consensusSvc γ k)`
   (`grpcSrvNodup` by `decide` on the three names).
4. `setupgRPC` (`Replica/Server.lean:140`): `gs.WithInsecure` (`grpcDialOptIs o .insecure`), the slice
   literal as `dialOptsAt sl [.insecure]`, `gs.Dial` with the target `recAddr r` (`127.0.0.1:…`: a leading
   digit, `passthroughByteOk` bytes), giving `grpcConn conn [recAddr r] (unaryIcsOf [.insecure]) [] anyRes`
   (`unaryIcsOf [.insecure] = []` by `rfl`/`simp`); with `recLisG_rpcs` from `netProtosG`, `recConn`.
5. The switch, one commit: `netProtos := netProtosG`; `peersP`/`peersAcc`/`peerOk` over `recConn γ (j+1) cc`
   (a `sed` of `qv.grpc.isClientConn cc (world γ) (recAddr (j + 1))`); `Esp.lean` replaced by `EspGrpc`'s
   stubs; callers in `Proposer/Propose.lean` (3 ESP calls), `Proposer/Fetch.lean` (fetch, inform);
   `Handlers.lean`/`Fetch.lean`'s `handlerOk`s and `Serve.lean`'s `descOk` deleted; `Start.lean`'s
   `recLisP` allocation (`kit_start`, lines 92-112, over `GrpcWorldHyp.world_alloc`) becomes
   `depSlots_alloc` (once, for `σ`) and `grpc_lis_set` per recorder wildcard; `qv` removed from every file
   (`[qv : hyp.QpVocab GF]`, `omit … qv`, `[gh : hyp.grpc.GrpcHyp qv.grpc]` → `[gs : hyp.GrpcSpecs GF]`:
   three `sed`s, tried, mechanical); `Hyp.lean`'s gRPC part, `QpVocab`, `GrpcWorldHyp` deleted;
   kitgen's statement in `etc/dsv/quepaxa.py` loses `qv`, `hgrpc`, `hworld` (and its docstring lines);
   `NonVacuityLinked.lean` deleted (only go-redis's `InitHyp` stays, whose instance is
   `InitInstancesLinked`'s); `TopLevelRobustness` builds `hyp.GrpcSpecs` from the linked proofs;
   `etc/iris-premise-baseline.txt` loses the `GrpcHyp` line; the collection gains the gRPC axioms
   (`grpc.ClientConn.Invoke.wp_proof`, `grpc.Server.Serve.wp_proof`, `grpc.NewClient.wp_proof`,
   `grpc.ClientConn.exitIdleMode.wp_proof`, …: take them from the report) and axioms 3-8.
6. Item 7 (`MarshalPb`/`UnmarshalPb` of `ClientBatch`) is independent of 1-5 and can be done first in
   green steps.

**Step 5 progress, continued (helper h77, same branch, 2026-12-02).** Sizes F4-F6 and F8 done, F7's
lemmas done; each a building commit (full `lake build Dsverify` green at `15e8ffab10`).

- **F4 (ids per value), as h72's argument**, in the history rather than a lock conjunct: `consInv`'s
  `init` clause gains `⌜ids.length ≤ 50⌝` (`cons_init`'s new premise `hlen`; the proxy proves it from
  `batchSize = 50`, the summary and `"nil"` from their one id). `Cons/Short.lean`: `init_short`,
  `decided_short` (`Inv.decide_init`), `sent_short` (`Inv.sent_real`), `record_short` (a recorder's state
  after a `record` event: `F`, `M` are sent values or `⊥`, `Inv.recs`/`SF`), `slotDec_short` (the proxy's
  log). **F5 needs no lock conjunct**: the ESP handler already has the `record` event of the state it
  replies (`espReply`), so `record_short` bounds the reply.
- **F6 (decided slots per message): the argument, as built.** `lastDecided*` grows by one per
  `ProposeResponse`, and nothing in the code bounds the responses; the proof bounds them by a receipt.
  `cons_init` splits the slot's init token (own 1): a quarter stays in `consInv`'s `init` clause (it was the
  whole token: uniqueness of `init` events is unchanged, a full token against any fraction is
  contradictory), three quarters (½ + ¼) are returned as `respTok γ me i` with `⌜1 ≤ i ≤ tickets.length⌝`
  (from `T`'s clause and `spent_le_tickets`). Two receipts of one slot hold ½ + ½ = 1 and a ¼: invalid, so
  receipts are exclusive (`respTok_excl`), a list of them has distinct slots in `[1, tickets.length]`
  (`respToks_nodup`), so at most `tickets.length` entries (`respToks_len`, `slots_len`). The receipt
  travels with the proposal: `proposeReqP = proposeReqD ∗ respTok` (the bag channel carries
  non-persistent elements), the proposer frames it around `handleProposeRequest` (whose post now says
  `r.index' = msg.instance'`) and returns it with the response (`proposeRespP = proposeRespD ∗ respTok`);
  the proxy keeps every receipt it got in `decState γ k pr` (`∃ rs, [∗list] respTok γ k r ∗
  ⌜sint.nat ls.len ≤ rs.length⌝`: receipts are never given back, the resets of `lastDecided*` keep them).
  So `decidedSlotsP` carries `ds.length ≤ tickets.length` (RunDecide from `respToks_len_keep`), and with it
  `pmFacts` (`m.slots.length ≤ tickets.length`), `informSpec`/`informSpecT`, `HandleDecisions`,
  `extractDecidedSlots`/`extractDecisionSlots`' posts. Stated over `tickets.length`, not 600 (the lead's
  request; h75's `tickets_length_lt` gives `< 10^6` after the generalization).
- **F8 (replies), done.** `rrSend`/`dRespSend` carry `(enc* m).length < 2^32` (`rrSend_wire`,
  `dRespSend_wire`); `HandlersGrpc` proves it (`Replica/ReplySize.lean`: `espReply_wire` from `record_short`
  and `regs_short`, `fetchReply_wire`: `HandleFetch` returns at most one batch per requested id, and
  `fetchSpec`/`fetchSpecT`/`fetchReqP` carry `ids.length ≤ 50`, the proxy's from `slotDec_short`);
  `consensusSvc_repliesBounded` (`HandlersGrpc.lean`) is `Serve`'s `grpcRepliesBounded`.
- **F7 (requests): the lemmas are done, the call sites are not.** `MsgSize.lean`: `idsShort` (≤ 50 ids of
  ≤ 32 bytes), `propShort`, `encPM_len` (proposal `propShort`, fewer than `10^6` slots of short ids),
  `encDecs_len`, `encDReq_len`, `encRR_len`, `encDResp_len` (all `< 2^32`). Left, at the switch's stubs
  (`EspGrpc`'s `⌜(enc* m).length < grpcMsgMax⌝` premises): (a) FetchBatches (`Proposer/Fetch.lean`): ids
  `≤ 50` is in `fetchReqP`; each `≤ 32` needs `fetchReqP` to carry `idsShort` (Usm: `decided_short` gives
  the registrations, `regs_short` their length; move `regs_short`/`bregs_short` from `ReplySize.lean` to
  `MsgSize.lean` so `Cons/Short` can return `idsShort`); (b) InformDecision (`Proposer/Fetch.lean`
  `handleDecisionRequest`): `ds.length ≤ tickets.length < 10^6` (have) and each slot's `idsShort` from its
  `decided` (a bigSepL form of `decided_short` at the proposer, which has `#Hinv`; wrap it in the heap
  section as `RunProposeLemmas`' `rs_cons_init` does: a law stated under `GooseGlobalGS` does not
  `imod` in a `HeapGS` proof otherwise); (c) the three ESP calls (`Proposer/Propose.lean`): `p.ids` from
  `sent_short` of `pmFacts`' `evIn (.send ...)`, `p.batches` each `≤ 192` from `bregs_short`, their count
  `≤ 50`: `bsP` is the request's `bs` (`bs.map id = ids`, `ids` an `init`'s: `init_short` on `#Hinit`) or
  `[]` (track `bsP.length ≤ 50` where `Propose.lean` fixes `bsP`), the slots from (b)'s law.
- **Fixed constants left** (step 6 must generalize them; h75's finding): `idsShort`'s 32 (F2, the
  summaries of at most 5 replicas: with 255 replicas a summary id is ~1 KB, so bound a value's ids by
  bytes, e.g. `(fStrs ids).length ≤ 2^11`, a summary being one id), F3's 192, the batch size 50 (the
  code's, general). `encPM_len`/`encDecs_len` already take `slots.length < 10^6`, not 600.
- **Note on `isplitl`/`isplitr`**: `isplitr` gives every hypothesis to the right goal (as Rocq's
  `iSplitR`); `isplitr [Hs]` gives `Hs` to the right.

**Left now, in order** (h72's list below, item 1 reduced to F7's call sites): F7 (a)-(c); then items 2-6
below unchanged (`grpcRepliesBounded` is now `consensusSvc_repliesBounded`).

**Step 5 progress, continued (helper h79, same branch, 2026-12-02).** Each a building commit (full
`lake build Dsverify` green at each); nothing switched yet, the old route still carries the proof.

- **F7 call sites, done** (`936c4853c4`). The old stubs take the request bounds the switched ones need,
  so the switch only moves them: `wp_FetchBatches` takes `idsShort ids` (`fetchReqP` carries it: the
  proxy's from `slotDec_short`, now `idsShort`, through `decided_idsShort`; `regs_short`/`bregs_short`
  moved to `MsgSize.lean`), `wp_InformDecision` `(encDecs ds).length < 2^32` (`prop_decideds_idsShort`,
  `Proposer/Esp.lean`, and `consLemmas.tickets_length_lt`, h75's text), `wp_ESP`
  `(encPM m).length < 2^32` (`prop_pm_wire`: the sent value's ids by `sent_short`, the batches registered,
  at most 50: `propRep` now carries `bs.length ≤ 50`, from the request's `init` by `prop_init_len`; the
  decided slots). At the switch: `encDReq_len ids h`, and `grpcMsgMax = 2 ^ 32` by `rfl`/`unfold`.
- **`srcState`, done** (same commit): the descriptor's `Streams` is `↦*□ []`; `SPECIAL['raxos.replica.src']`'s
  script keeps the slice literal's points-to (`Hsl`, persisted); `Init`/`InitLinked` regenerated.
- **Server, registration, serve loop, dial: built, unused** (`2056cbd598`,
  `Dsverify/Proof/raxos/Replica/ServeGrpc.lean`): `consensusMds`, `consensus_regs` (the registrations
  under their full names), `consensus_descIs` (`srcState` as `grpcDescIs`), `consensus_serves`
  (`grpcServes (consensusSvc γ k) [] [] (descRegs "Consensus" consensusMds (connIface gc)) []` from the
  `*_runOkG`), `consensus_nodup`, `wp_RegisterConsensusServerG`, `wp_serveG` (NewServer, registration,
  `QpNetDeps.listen` with `grpc_listen_lis_au` from `recLisG`, `Serve` with `grpcServeTok_on`), and
  `wp_Recorder_NetworkInitG` (pre: `recLisG γ k` in place of `recLisP`); `recAddr_dialOk`,
  `insecure_dialOk`, `unaryIcsOf_insecure`, `recConn_of_dial` (`Dial`'s `grpcConn` and `recLisG` give
  `recConn`). The section variable for the specs is `[gsp : hyp.GrpcSpecs GF]` (a `gs` would shadow the
  server's location).
- **`pmOk` at the ESP callers, done** (`32c91fe516`): `regId_strOk`/`regs_strOk` (registered ids are
  ASCII), `pmOk_of`; `prop_pm_wire` also returns the sent ids' `strOk`; `extractDecidedSlots` returns
  `dslotOk` of its slots and `Propose`'s loop invariant keeps `∀ d ∈ ds', dslotOk d` beside `Hdsl`;
  `wp_ESP` takes `⌜pmOk m⌝` (the old wand stays until the switch drops it).
- **The stubs' other premises, done** (`a2a4c4a294`): the callers keep `WithTimeout`'s third conjunct
  (`#Hfrom`) and derive `#Hcok : ctxOk ctx cd`, `#Hom : metadata.outMD ctx none`
  (`EtcdGrove.metadata.outgoingCtxOkC_bgFrom`, `outMD_bgFrom`, `ctxOk_of_isContext`, imported from
  `Proof.context.LibKeysChain`); `extractDecisionSlots` returns `dslotOk`; the old stubs take all three.
  So at the switch the callers' `iframe #` already finds what `wp_ESPg`/`wp_FetchBatchesg`/
  `wp_InformDecisiong` ask, but `recConn`, the `*Send` forms (`pmSend` = `⌜pmIn⌝ ∗ isPkgInit ∗ repPM
  .discard`; `pmIn` from `pmOk`) and the replies.
- **Found (blocks the switch's ESP callers): the proposer copies the reply.** `proposer.go:509`,
  `responsesArray = append(responsesArray, *r)`, loads the whole `RecorderResponse` the stub returned.
  Over the main tree's `Invoke` the reply is the model's `recv` (`repRR out .discard rr`, `recvOwn` the
  default `True`): its fields read-only and its protobuf runtime fields (`state`, `sizeCache`) in the
  invariant `inv pbRtN (rtRR out)`. A whole-struct load is field by field (`Golang/Theory/Auto.lean`'s
  `struct_load_fields`, over a uniform `structFieldsPointsto … dq`), so no existing lemma loads it. Two
  ways: (a) a load lemma for a shared message, each field's load atomic, the runtime fields' loads
  opening `pbRtN` (a variant of `struct_load_fields` with a per-field resource; local to
  `Dsverify/`, general enough to propose to Perennial); the copy's value then has the reply's `S'`,
  `F'`, `M'`, which is all `rrVal`/`repliesRep` use; (b) `pbRecorderResponseT.recvOwn` giving the runtime
  fields (the client allocated the reply and owns it after `Invoke`), which changes what registration
  axiom 6 states: needs Upamanyu's approval. (a) is the default. Independently, `rpRep`
  (`Proposer/Defs.lean`: `l ↦□ x` of a `RecorderResponse_Proposal`) must become the shared form
  (`repRRProp l .discard`, field reads only: `proposer.go:268-289, 542-589` read `F.Priority` …, never
  copy `*F`), and `repRR_persist`, `replyP`'s `repRR r (own 1)` and `final_check`'s
  `ptRR out (DFrac.own 1) xr` go to `.discard`. The fetch reply (`DecideResponse`) is read field by field
  (`convertToClientBatches`); check its nested `*ClientBatch` copies the same way.

**Left now, in order:** (1) the shared-reply load (above) and the callers over shared replies, in the
old route first (the old stubs' posts weakened to `.discard`: each stub persists its owned reply, then
the callers adapt; a green step); (2) the switch, one commit: `Proto.lean`'s `netProtos`/`recLisP`/
`world`/`consensusMS`/`espSpec…` deleted and `netProtosG` renamed (its users import `ProtoGrpc`);
`peersP`/`peersAcc`/`peerOk` over `recConn γ (j+1) cc`; `Esp.lean`'s stubs deleted, `EspGrpc`'s used
(callers: `pmSend` from `repPM` and `pmOk`; drop the `⌜pmOk⌝ -∗` wand); `setupgRPC` over
`gsp.WithInsecure`, the slice literal as `dialOptsAt sl [.insecure]`, `gsp.Dial` with
`recAddr_dialOk`/`insecure_dialOk`, then `recConn_of_dial`; `Serve.lean`'s `descOk`/old serve and
`Handlers.lean`/`Fetch.lean`'s `handlerOk`s deleted, `ServeGrpc`'s used (`Replica/Server.lean`'s
`NetworkInit`); `Start.lean`'s `recs_setup` over `grpc_lis_set` (from `depSlots_alloc` once and the
wildcards' `lisUnset`), `kit_start` without `GrpcWorldHyp.world_alloc`; `qv` and the gRPC part of
`Hyp.lean` removed; kitgen's statement in `etc/dsv/quepaxa.py` loses `qv`, `hgrpc`, `hworld`;
`TopLevelRobustness` builds `hyp.GrpcSpecs` from the linked proofs; `NonVacuityLinked.lean` deleted;
`etc/iris-premise-baseline.txt`; the collection (gRPC axioms, 3-8); (3) item 7 (`MarshalPb`/
`UnmarshalPb`), independent.

**The shared-reply load, option (a): the argument, and why it fails (helper h81, 2026-12-02; nothing
built).** The lead chose (a); written down before the lemma, the argument does not go through, so
nothing was built and the switch stays blocked on this.
- *What the invariant holds.* `ptRR l .discard x` (`Msg.lean:1284`) is `fieldsRR l .discard x` (the
  program's fields `unknownFields`, `S`, `F`, `M`, `ClientBatchesNotFound`, persistent) and
  `inv pbRtN (rtRR l)`, where `rtRR l` (`:1275`, sealed) is `∃ st sc, state ↦ st (own 1) ∗ sizeCache
  ↦ sc (own 1) ∗ ⌜stateOk (replicaMI 1) st⌝`: the whole points-to of the two runtime fields, so that the
  trusted `proto.Marshal`/`Unmarshal` (and nothing else) may store into them.
- *What (a) needs.* `*r` (`proposer.go:509`) is `GoLoad RecorderResponse #r`, which unfolds to one
  `GoLoad` per field (`load_struct`, Perennial `Golang/Defn/PostLang.lean:527`; `struct_load_fields`,
  `Golang/Theory/Auto.lean:1276`). For the program's fields the `.discard` points-tos suffice. For
  `state` and `sizeCache` the load would have to open `inv pbRtN (rtRR l)` and close it again with the
  same content, so each load would have to be **one atomic step**.
- *Why that fails.* None of them is. `state` is a `MessageState`, a struct whose only non-empty field is
  the pointer `atomicMessageInfo`; a pointer load is `load_predeclared`/`load_primitive`
  (`Defn/Predeclared.lean:1249`, `PostLang.lean:524`): `Read l`, which is `StartRead l; FinishRead l`
  (`GooseLang/Lang.lean:370`), two steps. `sizeCache` (`int32`) is `load_plain_scalar`
  (`Predeclared.lean:1255`): four byte `Read`s, eight steps. Between `StartRead` and `FinishRead` the
  reader holds `naHeapPointstoSt (RSt 1) l q v` (`GooseLang/Lifting.lean:1590-1622`), not the
  `heapPointsto l q v` the invariant must be closed with, and the invariant holds the whole fraction,
  so no part of it can be kept outside across the two steps. This is Go's race model, not a gap of the
  lemma: a non-atomic read of `state` concurrent with protobuf's `atomic.StorePointer` (which the
  invariant lets any `Marshal` of the shared reply make) is a data race, which the logic must refuse.
  So no load lemma can copy a message whose runtime fields are only in `pbRtN`; it needs some fraction
  of them outside the invariant, which is a change of the reply's representation.
- *What is left.* (b) as h79 wrote it: `pbRecorderResponseT.recvOwn l r` = the two runtime fields owned
  (the client allocated `out` and grpc-go keeps no reference to it after `Invoke` returns), `recv l r`
  the reply's fields `.discard` with `F`/`M` as today (their `repRRProp`, read field by field only:
  `proposer.go:268-289, 542-589`), `pbRecorderResponseT_repSat` re-proved from `rr_store` (the top
  struct's runtime fields not given to an invariant). The copy then persists the two owned fields
  (nothing stores into the reply after) and loads `l ↦□ v` whole. A main-tree precedent:
  `pbLeaseGrantRequest.recvOwn` (the request's owned `ID`, `InvLease.lean:79`). This changes the
  definition axiom 6 (`pbRecorderResponseT_repReg`) names, so what it asserts: it needs the lead's and
  Upamanyu's approval (stopped there, as the task says). (c) A one-line Go change (the proposer keeping
  `[]*RecorderResponse` and never copying) is excluded by the decision not to change QuePaxa's Go.
  `DecideResponse` (fetch) is read field by field (`convertToClientBatches`) and is not affected.

**The shared-reply load, option (b): `recvOwn` (helper h87, branch `quepaxa-recvown/2026-12-02`, 2026-12-02;
speculative: Upamanyu's approval asked through coordinator-E, #76 7335123441; it lands only if approved).**
- *The claim.* After `ClientConn.Invoke` returns, the reply it decoded into (`out`, the generated stub's
  `new(RecorderResponse)`) is the caller's alone, protobuf's runtime fields `state`/`sizeCache` included:
  grpc-go keeps no reference to it. So `pbRecorderResponseT.recvOwn l r` is those two fields owned
  (`rrRtOwn l`: `state ↦ st`, `sizeCache ↦ sc`, `stateOk (replicaMI 1) st`, as `rtRR`'s body and as the
  owned case of `ptRR`), and `recv l r` (`rrRecv l r`) the program's fields read-only (`fieldsRR l .discard`)
  with `F`/`M` as before (`repOpt repRRProp _ .discard`, their runtime fields in `pbRtN`). Axiom 6's text is
  unchanged; what it asserts changes with the model: a decoded reply's top-level runtime fields are owned,
  not given to an invariant. Nested messages are unchanged (the program never copies `*F`/`*M`).
- *grpc-go v1.84.0, read.* `invoke` (`call.go:69-97`) passes `reply` to `cs.RecvMsg` twice and returns;
  `RecvMsg` (`stream.go:1124`) runs `a.recvMsg(m, …)` under `cs.withRetry` (synchronous, `stream.go:930`);
  `recvMsg` (`stream.go:1262`) calls `recv(…, m, …)` (`stream.go:1289`), which decodes with the codec
  (`rpc_util.go:1053-1066`: `c.Unmarshal(data, m)`, then frees `data`, not `m`), whose `Unmarshal`
  (`encoding/proto/proto.go:85-97`) is `proto.Unmarshal(buf.ReadOnlyData(), vv)`, synchronous. The only
  other references to `m` are `a.trInfo.tr.LazyLog(&payload{msg: m})` (`stream.go:1307`, only when
  `grpc.EnableTracing`, `trace.go:33`, default false) and the stats handler's `InPayload{Payload: m}`
  (`stream.go:1315`, only with a stats handler); QuePaxa sets neither (`server.go:116`: `grpc.Dial(addr,
  grpc.WithInsecure())`). The second `RecvMsg` gets `io.EOF` from `recv` before any `Unmarshal`. So no
  goroutine of grpc's touches `out` after `Invoke` returns.
- *Go evidence.* `examples/dsverify/quepaxa/examples/raxospb/replycopy_test.go` (`TestReplyCopy`): 8
  goroutines × 200 ESP calls on one connection; each reply copied by value the instant the stub returns
  (`cp := *r`, as `proposer.go:509`), then the original and the copy marshaled and sized concurrently
  (`proto.Marshal` stores `sizeCache`, and `state` on first use), the bytes compared. Passes under `go test
  -race` against grpc-go v1.84.0 and against `models/grpc` (`gomodel.py … test -race`). Negative control (not
  committed): copying while a goroutine marshals the original is reported as a `DATA RACE`.
- *The proof.* `rr_store` gives `rrSend ∗ rrRecv l r ∗ rrRtOwn l` (the store's whole struct split, the
  program's fields persisted, the runtime fields kept); `pbRecorderResponseT_repSat` directly (not
  `repSat_of_recvOwn_true`). The copy: `rrRecv_copy : rrRecv l r ∗ rrRtOwn l ⊢ |==> repRRc l r`, where
  `repRRc l r` is the whole struct `l ↦□ x` with `F`/`M` shared: the runtime fields are persisted too (nothing
  stores into the reply after: the proposer never marshals it), and the fields combine
  (`typedPointsto_combine`). Then `*r` is an ordinary load from `l ↦□ x`. The old stub's owned reply
  converts the same way (`repRR_own_copy`), so the callers move to `repRRc` in the old route first:
  `replyP` holds `repRRc` (persistent), `final_check` reads `S`/`ClientBatchesNotFound` from `l ↦□ x`,
  `repRR_persist` becomes `repRRc_val`, and `rpRep` the shared form (`ptRRProp l .discard x`, field loads
  through its `Access` instances, no `iStructNamed`).

**The switch, done (helper h87, same branch, 2026-12-02; speculative on option (b), see above).** Two
building commits on `quepaxa-recvown/2026-12-02`: (1) option (b) and the callers over `repRRc`, in the
old route; (2) the switch, one commit:
- `Hyp.lean`: the `grpc` namespace (`UnarySpec`, `GrpcWorld`, `GrpcVocab`, `grpcAddr`, `replyOk`, `decOk`,
  `handlerOk`, `descOk`, `encPre`, the six byte-level specs, `GrpcHyp`, `GrpcWorldHyp`) and `QpVocab`
  deleted; `GrpcSpecs` stays (built in `TopLevelRobustness` from `ClientConn.Invoke`, `Dial` over
  `DialContext` (`withDefaultScheme`, `WithLocalDNSResolution`, `NewClient`, `exitIdleMode`),
  `WithInsecure` over `insecure.NewCredentials`, `NewServer`, `RegisterService`, `Serve`).
- `Proto.lean`: `espSpec`/`fetchSpec`/`informSpec`, `recOfAddr`, `consensusMS`, `world`, `recLisP` and the
  old `netProtos` deleted; `ProtoGrpc.lean` merged into it (`netProtosG` is `netProtos`); `ProtoGrpc.lean`
  deleted.
- `Proposer/Esp.lean`: the old stubs and `consensusMS_rec` deleted, `EspGrpc.lean`'s stubs moved in under
  the old names (`wp_ESP`, `wp_FetchBatches`, `wp_InformDecision`); `EspGrpc.lean` deleted. Callers:
  `Propose.lean` (three ESP calls: `pmSend` from `repPM .discard` and `pmIn_of_pmOk`, the wand gone),
  `Proposer/Fetch.lean` (`dReqSend`/`decsSend`, the fetch reply shared: `repDResp_persist` gone).
- `peersP`/`peersAcc` over `recConn γ (j+1) cc`; `setupgRPC` over `gsp.WithInsecure`, the literal
  persisted as `dialOptsAt _ [.insecure]`, `gsp.Dial` at `anyRes`, `recConn_of_dial` with `recLisG` from
  `netProtos` (`netProtos_recLis`); `Server.NetworkInit` over `wp_Recorder_NetworkInitG`.
- `Replica/Serve.lean`: the old serve loop, `descOk`, `recLisP_grpcAddr` deleted (the addresses and
  `src_state` stay); `Replica/Handlers.lean`/`Fetch.lean`'s `*_handlerOk` deleted.
- `Start.lean`: `recs_setup` over `grpc_lis_set` (one slot map from `depSlots_alloc`), `kit_start` with no
  `GrpcWorldHyp`; `QNames.grpc` is now unused (left: `Ghost.lean` untouched).
- `qv` removed from every file (`[qv : hyp.QpVocab GF]`, `omit … qv`; `[gh : hyp.grpc.GrpcHyp qv.grpc]` →
  `[gsp : hyp.GrpcSpecs GF]`).
- **Statement** (kitgen, `etc/dsv/quepaxa.py`): the binders `∀ (qv : raxos.hyp.QpVocab remoteGF)`,
  `(∀ G L (π : NetProtoGS), letI := heapAt G L; raxos.hyp.grpc.GrpcHyp (cd := raxos.hyp.qpCodec) qv.grpc) →`,
  `(∀ G : GooseGlobalGS HasLC.hasLC remoteGF, raxos.hyp.grpc.GrpcWorldHyp (Gg := G) qv.grpc) →` and their
  two docstring bullets removed; "Not premises" gains gRPC. Nothing else (imports unchanged).
- `NonVacuityLinked.lean` deleted (only go-redis's `InitHyp` is left, never instantiated);
  `etc/iris-premise-baseline.txt` loses the `GrpcHyp` line; collection `dsv-quepaxa.txt`'s header updated,
  **its baseline not** (below).
- Gates the switch moved (commit 3): `model-param` (rule 7 now sees the six registrations: the models and
  their `Sat` theorems drop the unused `[HasExt Net.netExt]`, the axioms keep their section and text;
  `pb*T_wireLen_ok` for the three requests; `MIN_REGS` 50): ok. `etc/api/grpc.txt`: the `GrpcSpecs`
  instance is built in `Replica/Results.lean` (`grpcSpecs_linked`, a linking file), not in
  `TopLevelRobustness`: ok. Collection `grpc.txt` gains `grpc.ClientConn.exitIdleMode.wp_proof`: ok.
  Tier ok. `goose`, `exit-check` fail on quepaxanet's `cmd/` as before.
- **Found (stopped on): the proved `Dial` rests on a `sorry`.** Full `lake build` green, tier ok, but
  `etc/tcb-report.py --check` reports, besides what the plan expects (axioms 3-8
  `pb*T_reqReg`/`pb*T_repReg`, `grpc.ClientConn.exitIdleMode.wp_proof`; in the collection also
  `ClientConn.Invoke`, `NewClient`, `Server.Serve` and their opaques), two NEW `sorry`s:
  `google_golang_org.grpc.resolver.Target.Target_typed_pointsto` and `Target_into_val_typed`, the
  generated instances of an axiomatized type (`sorry -- axiomatized type`). `#print axioms` (VM,
  2026-12-02): `grpc.DialContext.wp_proof` depends on `sorryAx`, `grpc.Dial.wp_proof` itself (over its
  callees' specs) and the other callees do not. So step 2's `Dial` proof (over `DialContext`, landed on
  `quepaxa-port`) reaches them; no root linked it before the switch. Not accepted into a baseline (the
  rule: no `sorry`). To fix before landing: find what in `DialContext.wp_proof` needs `resolver.Target`'s
  instances (`ClientConn`'s struct, whose `parsedTarget` field has that type, is the likely path) and
  either avoid it or give `resolver.Target` a translation (`Code/google_golang_org/grpc.toml`), then
  `--check --update` the global baseline and the collection with the expected axioms only.
- **Fixed (helper h89, 2026-12-02): the `sorry` came from instance search, not from the proof's
  reasoning.** Bisected on the VM (copies of the proof cut after each step, `#print axioms`): the step is
  the last `wp_auto` (after `exitIdleMode`), the `cc.dopts.block` load. Its `StructFieldRef ClientConn.ty`
  step (`structFieldRef_step'`) needs `TypeRepr ClientConn.ty ClientConn`, and instance search took it as
  `IntoValTyped.type_repr` of `underlying_to_into_val_typed` over the generated
  `ClientConn_into_val_typed`, a structure built from every field's instance, `parsedTarget`'s
  `Target_into_val_typed` (`sorry`) among them. With `ClientConn_into_val_typed` erased in the proof's
  section (`attribute [-instance]`, with a comment), search takes the package assumption's
  `ClientConn.type_repr` instead (`go.type_repr_underlying`) and the proof is unchanged and `sorry`-free
  (`#print axioms`: only `grpcConn`, `grpcConn_persistent`, `grpcResolverAt`). Chosen over (ii),
  translating `resolver.Target`: its field `URL url.URL` would pull `net/url` into grpc's closure (the
  resolver package is types-only with `imports = ["!*", ...]`), a larger change for a type the proof never
  reads. The general hazard (any field load off a struct with an axiomatized field type reaches `sorryAx`
  through `type_repr`) is `notes/perennial-changes.md`, "A field load's `TypeRepr` through an axiomatized
  field's `sorry`".

**Item 7 done (helper h82, 2026-12-02; three building commits, full `lake build Dsverify` green).**
`proto.Marshal`/`proto.Unmarshal` of `ClientBatch` are the main tree's `proto.MarshalPb.spec`/
`UnmarshalPb.spec` at `pbClientBatchC` (axioms 1-2), bundled as `hyp.PbSpecs` (built in
`TopLevelRobustness` from `EtcdGrove.proto.{MarshalPb,UnmarshalPb}.wp_proof`); `PbHyp`,
`hyp.proto.Marshal.spec` and the part's two axioms (`Dsverify/Proof/google_golang_org/protobuf/proto/
{Marshal,Unmarshal}.lean`) deleted; collection `dsv-quepaxa.txt` updated. No new axiom or premise; no
statement text changed.
- *Unmarshal* (`Proxy/NetUnmarshal.lean`, used by the proxy and the client): D2 gives back exactly
  `cbOfBatch b0` when the bytes are `encBatch b0` of a well-formed `b0`; `cbOwnC_repCB` turns the
  decoded object into `repCB … (own 1)` (`PbClientBatch.lean`, with `cbOfBatch`, `cbEnc_cbOfBatch`).
- *Marshal has no failure branch*, so the batch must be shown to marshal (`batchOk`) and short
  (`< 2^48`) before the call. This was not available: stage 3 had dropped UTF-8 from the kit's
  premises (`goodVal`: "its UTF-8 validity is no longer assumed") and let `Marshal` fail. Now
  `inputOk` asks ASCII keys and values (`asciiStr`; `wp_Gen` proves it of `Gen`'s inputs), `goodVal`
  (moved to `Pure/Smr.lean`) a value's length `≤ 64` and ASCII, and the store invariant's facts on a
  get's value are `goodVal`. `batchReg_ok` (`MsgSize.lean`): a registered batch is `batchOk` and at most
  192 bytes; `ans_ok`: an answer `⟨x, clientName c, [r]⟩` with `opAns γ x r` is too (`ansOf_ascii`,
  `ansOf_len`, through the registry's agreement).
- *Frozen representation*: `MarshalPb` takes `cbRoC` (its runtime fields and `unknownFields` in
  `cbHidden`'s invariant), which `repCB`'s shared form (`rtCB`, sealed, without `unknownFields`)
  cannot become, so both senders freeze their batch while it is still owned (`cbRoC_freeze`, from a
  literal: no unknown fields). The client (`KitOp.lean`) freezes its request once and `wp_send`/
  `cbMarshal.spec` take `cbRoC`. The proxy: `residentExecute`'s answers are `ansVal` (`Kv.lean`: owned,
  `unknownFields = nil` at both levels), frozen in `Usm.lean` in place of `ptCB_share`;
  `commit_ghost`, `ansP` (now at the element's location), `sendClientResponse` (reads `Sender` through
  the frozen field), `sendMessage`, `outP`, `internalSendMessage.spec` and `marshal_buf` carry
  `cbRoC l (cbOfBatch ⟨x, clientName c, [r]⟩)` and `batchOk`/size.

Steps 1–4 are independent of each other (any order, in parallel). Q8 and Q9 can be decided any time
before step 6; Q1 before step 5's size work.

**Step 6 progress, the parts independent of the port (helper h75, branch `quepaxa-conv/2026-12-02`
off `quepaxa-port` `bb5cd96824`, 2026-12-02; not landed; each a building commit, `lake build Dsverify`).**

- **The configuration and leader mode 2 over any `n`** (§5's `ConfOk`/`MabCalc` row): `Pure/Conf.lean`
  `QConf.valid` (1 to 255 replicas and `ok`'s other bounds), `QConf.okFor ns` (`N = ns`, vr's `ConfOk`;
  unused until the driver's `decode(b, ns)` is proved), `ok.valid`, `encConf_inj_valid`. `MabSpecs`'s six
  specs take `c.valid` (slots up to `10^7`, `calculateSequence`'s epochs up to `2·10^6`); `MabCalc`,
  `MabLeader` proved for any `n` over the general `decimal` facts in `SumPure` (`decimal_lt10`,
  `decimal_split`, `fmtInt_decimal`: `FormatInt(i, 10) = decimal i`; `decimal_decVal`,
  `decimal_length_le`, `decimal_atoi`: `Atoi`'s side). Callers pass `ok.valid`.
- **Found: `n = 1` needed a change of the leader evidence.** A lone replica that has not learned the
  previous epoch's summary puts itself last in `sequenceWithSelfLast`, which with one replica is first:
  it proposes as leader without the summary. `pure.leaderOk` and `leadEv` gain the disjunct
  `n = 1 ∧ me = 1` (`leaderOk_one`, `leaderOk_unique` re-proved, `leadEv_one`; `getLeaderSequenceFromLastEpoch`'s
  post gives the summary or `c.n = 1`). Safe: with one replica every leader is replica 1.
- **The slot bound is the code's `10^6`** (§5's ticket row, first half): `Cons/Lemmas.tickets_length_lt`
  (the one fact of the workload's size the proof uses), `spent_lt` (was `spent_le600`); every downstream
  `≤ 600`/`≤ 601` (Laws, Issue, OwnProp, RunClientBatch(2), RunDecideGhost, RunSummary, StateDefs'
  `smrP`, RunSmrHelpers, RunProposeLemmas, putBack, `EspImpl`'s spec) is now `< 10^6`/`≤ 10^6`.
  **Left**: `tickets`/`serverIds` (`Ghost.lean:142-147`, still `5 × 6 × 20`) over the deployment's
  `n·nc·K`, and `tickets_length_lt` from `WellFormed`'s product bound; and `c < 6` (smrInv's
  `c < 6 ∧ n ≤ 20`, `batchReg`, `Proto.lean`'s client frames, the proxy's client maps `SharedNet`,
  `NewProxy`, `NewShared`, `Send`, `StateDefs`, `Smr/Laws`): both need the deployment as a class or
  as fields of `QNames` (a class means a section variable in ~100 files, every one the port edits;
  `QNames` fields need the kit's γ to carry `ns = 5`, `nc = 6`): with `QpWire.Cfg`, after the port.
- **Driver Go**: `WellFormed` calls `scw.AddrOk` (its copy deleted, go.mod replaces `examples/lib/scw`);
  `decimal` kept for `port` until the branch has `scw.Decimal` (on `lean` since `22dae4c70e`).
  The translation is not regenerated (it would delete the kit's functions and `cmd/`, which the kit's
  proofs use), so no driver proof (`WellFormed`, `host`/`port`/`portAlone`, `Addrs`, `config`, `Gens`,
  `deploymentLit`) is written yet; `etc/dsv/quepaxa.py` (or the project replacing it) will need scw.
- **For the port's size work (§8 F2, F3, F6)**: with any `n` up to 255 a summary id is up to
  `5 + 4·255` bytes (not 14), with `nc` up to 16666 clients an op id up to 8 bytes, and the decided
  slots per message up to `10^6` (not 600): `MsgSize.lean`'s `regId_len` (32 bytes) and `regBatch_len`
  (192 bytes) are fixed-deployment bounds that the conversion must widen (`sumPerm_small`,
  `summaryId_length`, `c < 6` are what they use).
- Conflicts expected with `quepaxa-port`: `Ghost.lean` (the `batchReg` line is the port's; `leadEv` is
  mine), `Replica/EspImpl.lean` (one spec line), `Proxy/RunSummary.lean`, the `[qv : …]` section lines
  of the touched files, and this section.

**Step 6 progress, continued (helper h92, branch `quepaxa-recvown/2026-12-02`, 2026-12-02; not landed).**

- **(1) done, a building commit** (`lake build QuePaxa Dsverify` green): the part `QuePaxa/` (project
  `quepaxa` in `etc/goose.py`, `etc/dsv/quepaxa.py` deleted, so kitgen no longer sees quepaxa); the
  translation regenerated from the phase-1 Go (cmd/ gone; the driver's unused `decimal` copy deleted:
  `port` reads its digits itself); gen-init's `PLAIN_PARTS` entry `quepaxa` (`quepaxa_special`); the
  fips140 section hypothesis (`FIPS_INITS`) now also put in a split package's `InitLinked.lean` (the
  replica's), so go-redis's initializer is the main tree's axiom under the condition (no `InitHyp`);
  `lean_lib QuePaxa`. The fork's Q9 fix re-proved: `wp_executeClientBatches` (the proxy's own batches of
  sender -1 marked executed, neither executed nor answered; the model still executes their commands,
  which are reads, so the store is the same: `Proxy/Pure.lean`'s `liveB`, `execBatch_reads`,
  `runBatches_filter_store`, `execSeq_results_filter`); its post and `commit_ghost`'s hypothesis now
  say `x ∈ freshIds …` (only membership was used). Set aside, not built, in `old/quepaxa-driver/`: the
  `Kit*` proofs, `Mains`, `Linked`, `Start`, `StartAddr`, `StartGhost`, `TopLevelDefs`, the kit statement
  and its proof (they are over the old driver; the rewrite starts from them). `Addrs.lean` kept
  (`Ghost.lean` imports it), now hand-kept.
- **The statement written** (`QuePaxa/Spec/raxos/examples/quepaxanet/TopLevelRobustness.lean`, builds):
  §3's draft with the approved changes only: 1 to 255 servers (Q9; the sentence on the panic with
  fewer than 3 replicas dropped), the fips140 premise line and its paragraph (rabia's), the wildcard
  caveat (the port rule stricter than Linux on several hosts; `Serve`'s wildcard form), the epochs-of-
  one-slot liveness note, go-redis's axiom in the trusted list, the import of
  `Perennial.TrustedCode.crypto.fips140`. Its exact diff against the draft: the lead's report.
- **(3), the driver's deployment functions** (each building): `DeployDefs.lean` (the lists,
  `Deployment.addrs` in Go's order, `wildAddrs`, `hostOf`/`portNat`, `Deployment.WF` = Go's
  `WellFormed`, decidable), `DeployRepr.lean`, `DeploymentLit.lean` (`wp_deploymentLit`),
  `AddrFacts.lean` (swiftpaxos's, its `RPCAddr` part left out), `host`, `port`, `portAlone`,
  `Deployment.Addrs` (spec and proof), `WellFormed` (spec built; its proof, written from swiftpaxos's,
  is `old/quepaxa-driver/wip/WellFormed.lean`, not yet checked: its first version passed every step up
  to the slot bound's `if` (Go's `(MaxSlots-1)/(n*K) < m`, whose division the translation guards with a
  zero test: `hmul`), the division rewritten (`hdiv`: `BitVec.toNat_udiv`) after a version with `rfl` on
  BitVec constants hung the check; the VM then refused to build (disk below 48G). Move it back to
  `QuePaxa/Proof/raxos/examples/quepaxanet/` and `lean-check -a` it).
  Left of (3): `config(d)` (QuePaxa's configuration from `d`: `Peers[i] = {decimal(i+1), host, port
  strings}`), `Gens(nc)`, `Gen`'s `"v<c>-<j>"`, `choose`/`decode(b, ns)`, `Configure`, `awaitConf`,
  `serveAddrs`, `newClient`, `runReplica`, `runClient`, the entry points with their `_bad` forms
  (rabia's `EntryBad.lean`, `OrchProof`, `ClientProof`, `ServerProof`).
- **(2) not started: the design for it.** A class `QpCfg` (`cfgD : quepaxa_dist.Deployment`, `cfgWF :
  cfgD.WF`), rabia's `RbCfg`, in `examples/quepaxanet/QpCfg.lean` over `DeployDefs`; `Addrs.lean`'s
  names redefined over it with the same names, 1-based as now (`proxyAddr k := (cfgD.servers.getD (k-1)
  default).proxy`, `recAddr`, `confAddr` likewise; `clientAddr c`, `cconfAddr c` 0-based; `recLis r :=
  "0.0.0.0:" ++ decimalNat (portNat (recAddr r))`, `proxyLis` likewise); `serverIds := (List.range'
  1 ns).map Int.ofNat`, `tickets` over `ns`, `nc`, 20 (`Ghost.lean:142-147`), `tickets_length_lt` from
  `cfgWF.slots`. Every section downstream of `Ghost.lean` then needs the instance: add one line
  `variable [QpCfg]` right after the first `namespace Perennial.raxos…` of each file that imports
  `Ghost` (a namespace-level variable covers all its sections; theorems take it as an instance
  argument). Then `c < 6` → `c < nC`, `List.range 6` → `List.range nC`, `[1, 2, 3, 4, 5]` →
  `List.range' 1 nS` (`Proto.lean`'s `netProtos`, the proxy's client maps, `batchReg`, `smrInv`), and
  the configuration model (`ReplicaDefs.peersCfg`/`clientsCfg`: `ipOf`/`decStr (7606+k)` →
  `hostOf`/`decimalNat (portNat …)` of `d`'s addresses), whose users (`Proxy/NewHelpers`' `np_decStr_*`
  on `k ≤ 5` and clients `< 6`, `Proxy/NetDial`, `Replica/Server`) re-prove the address round trip with
  `AddrFacts`' `split_addrOk`/`eq_hostPort` and the general `decimal` facts (`SumPure`'s, h75), and
  `MsgSize.lean`'s fixed-deployment bounds (`regId_len` 32, `regBatch_len` 192: h75's note). The
  start (`Start*`, step 4) builds the instance from `by_cases hD : d.WF`.

**Step 6 progress, continued (helper h98, same branch, 2026-12-02; not landed).**

- **(0) done**: the statement's header calls the `fips140` line the machines' initial state ("**The
  machines' initial state.** Every process is launched with ..."), not a premise; the def unchanged.
- **(1)/(3) done, each lean-checked and `lake build` of the modules green** (nothing imports them yet):
  `WellFormed.wp_proof` (h92's proof; the hang was the `rfl` over the division: `uZ_div`, a lemma over
  variables, `BitVec.toNat_udiv` + `Int.natCast_ediv`); `Digits.lean` (`wp_digit`, `wp_digits`,
  `bstr_len_w64`), `Conf.lean` (`goConf`, `wp_choose ns` with `okFor ns`, `wp_encode`/`wp_decode` over
  `c.valid` with `decode(b, c.n)`, `wp_String`, `wp_attemptMs`/`wp_attempt`, `wp_log_Println`),
  `Gen.lean` (`qiv`, `QIn.countable`, `wp_mix`, `wp_Gen` with `"v<c>-<j>"`, `wp_Gens nc` for
  `0 < sint.Z nc`, lock invariant of `nc` counters), `serveAddrs.lean` (`wp_serveAddrs`: `D.serveAddrs`),
  `config.lean` (`peerCfg`/`clientCfg`, `Deployment.peersCfg`/`clientsCfg` = `mapIdx` of them, `cfgValD`,
  `wp_config` for a `D` whose addresses are all `addrOk`). Proof pattern of a `for i, x := range`
  with a key: the loop's counter shadows the key's cell (`i_ptr✝`); `rename_i ki_ptr` and
  `irename : (ki_ptr ↦ (_ : w64) : IProp GF) => ki` before the invariant.
- **Left of (3)**, all over the ghost state and so after (2): `Configure`/`sendConf` (old `KitOrch`'s
  `wp_sendConf_of`/`wp_send_of`), `awaitConf` (old `KitAwait`, now `decode(b, ns)`: `wp_decode` at
  `c.n = ns` from `okFor`), `newClient` (old `KitNewClient`, now over `d.Clients[c]` and
  `d.Servers`' proxies), `runReplica` (old `KitServer` after `wp_config`: `cfgVal n` becomes `cfgValD D`,
  so `raxos.New`'s spec and `ReplicaDefs.cfgVal`/`peersCfg`/`clientsCfg` move to `D`'s: (2)),
  `runClient`, `Orch`/`Client`/`Server` with their `_bad` forms, the `ClientSpec` (old `Kit.lean`:
  `qR`, `sharedRes`, `orchRes`/`clientRes`/`serverRes`, the specs; `qiv` now in `Gen.lean`).
- **(2) not started**; h92's design above stands. One point to settle first: a section `variable
  [QpCfg]` is included in every theorem of the section (an instance-implicit with no dependencies),
  as rabia's `variable [Perennial.rabia.RbCfg]`; acceptable, but `ReplicaDefs.peersCfg`/`clientsCfg`
  should become `cfgD.peersCfg`/`cfgD.clientsCfg` (`config.lean`'s, over `DeployDefs`), so that
  `wp_config`'s post is the replica's `cfgVal` unchanged in shape.

**Step 6 progress, continued (helper h101, same branch, 2026-12-02; not landed).**

- **(2) done, a building commit** (`2912176489`, `lake build QuePaxa` green): the class `QpCfg`
  (`cfgD`, `cfgWF`) in `examples/quepaxanet/Addrs.lean` (now over `AddrFacts`), rabia's `RbCfg`:
  `nS`/`nC`; `proxyAddr k`, `recAddr k`, `confAddr k` (1-based, server `k - 1`'s), `clientAddr c`,
  `cconfAddr c`, `serveAddr c` lookups (`getD … []`), `server_get`/`client_get`, `*_mem`, `*_ok`;
  `recLis`/`proxyLis` = `"0.0.0.0:" ++ decimalNat (portNat …)` (exactly what `recorder.go`/`proxy.go`
  form from the configuration, so `rfl`), `recAddr_ok`, `proxyLis_accepts`, `*_listenOk`, `range'_get`;
  **`QConf.ok := c.okFor nS`** (Pure/Conf's fixed `n = 3 ∨ n = 5` `ok` gone; `ok.valid`, `ok.n_eq`,
  `ok.n_le`, `ok.n_pos`, `encConf_inj`). `variable [Perennial.raxos.QpCfg]` after `@[expose] public
  section` in the 95 modules downstream of `Ghost.lean` (not in `Smr/OpId` and the driver's `Conf`,
  `Digits`, `Gen`, `config`; in `Ghost.lean` only from its ghost definitions on, so `KIn.countable`,
  `opId`, `clientName` take no instance). `serverIds`/`tickets` over `nS`, `nC`, 20, `tickets_length`,
  `tickets_length_lt` from `cfgWF.slots`; `c < 6` → `c < nC` everywhere (`nC_lt : nC < 50000`);
  `netProtos` over `List.range nC`/`List.range' 1 nS` (5 parts: the orchestrator's and the unused
  addresses are gone); `ReplicaDefs.peersCfg`/`clientsCfg` = `cfgD.peersCfg`/`clientsCfg`
  (`config.lean`'s), `cfgVal cv` (no `n`), `peersCfg_get`, `clientsCfg_get`, `recAddr_peer` (from
  `WF.host`), `clientAddr_peer`; NewProxy's loops over `len(Clients) = nC`; the handshake for names
  below `2^16` (`hs_client`, `hs_decode16` by `bv_decide`, `hs_bytes` by `word`); `recAddr_dialOk`
  from `etcd_dist.addrOk_bytes` (`ServeGrpc` imports `dist/AddrPlain`); `conf_n_sint`/`conf_maj_sint`
  for `1..255` (the majority `≤ n`, not `< n`); `rc_msWait_nonneg`/`rp_flag` for orders of 255.
- **Summaries of any `n`**: `sumPerm p := ∃ n, 1 ≤ n ≤ 255 ∧ isPerm n p`; `summaryId_len ≤ 1025`; the
  proxy's `cmdOk` invariant (`StateDefs`' `Bm`, `knownP`'s `known_extend`, `Usm`) holds only for
  batches of a sender other than `-1` (`summaryId_cmdOk` gone: a summary of 1 or 2 replicas is shorter
  than a command, and the fork's Q9 fix never executes them).
- **Message sizes over `n ≤ 255`** (`MsgSize.lean`): a registered id is at most 1025 bytes, 32 unless a
  summary's (`regId_len`); a registered batch at most 2100 bytes (`regBatch_len`, `bregs_short`,
  `propShort`, `encDResp_len`, `batchReg_ok`); **`idsFit ids`** (`Ghost.lean`: at most 50, and one only
  or each at most 32 bytes) replaces `ids.length ≤ 50` in `consInv`'s `init` clause, `cons_init`,
  `init_short`/`real_short`/`decided_short`/`sent_short`/`record_short`; `idsShort := idsFit ∧ each ≤
  1025` (so a decided slot still encodes in ≤ 2172 bytes, and `10^6` of them below `2^32`). Client
  proposals get the `≤ 32` from the frames: **`proxyInProto` now requires `b.id.length ≤ 32` of every
  frame's batch** (an `opId c j` is at most 8 bytes: the client proof of (3) must give it),
  through `recv_frames`, `reader_frame`, `incomingP`, `cbReqP` and `idP` (`rp_ids_short`); a summary
  proposal is one id.
- Deleted (dead after the generalization): `Proposer/Strings.lean` (`recAddr_1..5`, `decStr_four`),
  `NewHelpers`' `np_decStr_1..26`, `SumPure`'s `decimal_digit`/`decimal_small` (≤ 5),
  `NetAcceptLib`'s `proxyLis_1..5`, `Serve`'s `recLis_1..5`/`decStr_1..5`.
- **Left: (3), (4), (5)** as h98 listed, now unblocked by (2): `Configure`/`sendConf`, `awaitConf`
  (`decode(b, ns)`, `wp_decode` at `c.n = ns`), `newClient` (over `d.Clients[c]`, the proxies
  `proxyAddr 1..nS`; its frames must carry the id bound above), `runReplica` (`wp_config`'s `cfgValD
  cfgD` is `cfgVal` by `rfl`: `cfgVal cv` unfolds to `cv.Peers' ↦*□ cfgD.peersCfg ∗ …`), `runClient`,
  `Orch`/`Client`/`Server` and their `_bad` forms, the `ClientSpec` (old `Kit.lean`); the old proofs
  to adapt are `old/quepaxa-driver/QuePaxa/Proof/raxos/examples/quepaxanet/Kit*.lean` (6.8k lines,
  over the fixed deployment: `[1,2,3,4,5]`, `List.range 6`, `NC`, `kitAddrs`). Then the start
  (`Start*` over `d`'s wildcards from `portAlone`, the instance `⟨d, hD⟩` from `by_cases hD : d.WF`),
  `ProgsLinked`, the `TopLevelRobustness` proof, the collection, boottable, gates (§8 h98's list).

**Step 6 progress, continued (helper h102, same branch, 2026-12-02; not landed).**

- **(3) done** (commit `7f90f1ae6c`): the driver over the deployment, adapted from the old `Kit*.lean`
  (renamed by content, `old/quepaxa-driver/` then deleted): `ClientSpec.lean` (old `Kit.lean`: `qR`,
  the shares `sharedRes`/`orchRes`/`clientRes`/`serverRes`, `ticketsOf c` over `1..nS`, the entry
  points' specs `Orch.spec`/`Client.spec`/`Server.spec` over `QpCfg.cfgD` with `deployRepr`, and their
  `specBad`s, `omit [QpCfg]`), `Codec`/`CodecFn` (unchanged), `Await` (`awaitConf(addr, ns, ch)`,
  `decode(b, ns)` at `ns = nS` from `c.ok`; `cconfProto_of_shared`/`confProto_of_shared`), the client
  (`ClientWire`, `Conn`: `frOk b := batchFit b ∧ b.id.length ≤ 32`, `wp_send` takes the id bound
  (h101's `proxyInProto` obligation), the handshake for names below `2^16`; `Sys`: `nc` field,
  `ticketsFromL` over `1..nS`; `Recv`: `after_framesFit`; `Op`: `opId_len` (≤ 32 bytes), the stagger
  `nC·1000+1`; `NewClient`: `d.Clients[c]`, the replicas from `for _, sv := range d.Servers`;
  `ClientProof`: `WellFormed`, the index check, `runClient` inline), `OrchProof` (`wp_Configure_of`
  over `d.Clients` then `d.Servers`, `Orch.wp_proof`: `WellFormed`, `choose(nS)`, `serveAddrs(d)`,
  `Gens(nC)`), `ServerProof` (`WellFormed`, index check, `awaitConf`, `runReplica` inline over
  `wp_config`), `EntryBad.lean` (rabia's). Helper lemmas `slice_idx`, `len_eq_w64`, `lt_of_lt_len`,
  `not_lt_eq` (`NewClient.lean`). **Hazard found**: an `omega` inside a long Iris proof under the
  section `variable [QpCfg]` produced a kernel error (`application type mismatch` on an abstracted
  `_proof_1_*`); the fix is to state the arithmetic facts before `wp_start` (`hnC32`, `hk1`, …).
- **(4) done** (commit `97e28f11cc`): `StartGhost` over `QpCfg`; `Start.lean`: the listed addresses
  `listedAddrs` (every address of `d` but the proxies' and recorders', `addrs_perm` a permutation of
  `d.addrs` with `d.wildAddrs`), the wildcards `wildLis` (`= d.wildAddrs.map wildOf`), the bridge's side
  conditions from `WF` (`wildLis_pairwise` from `WF.alone`, `wildLis_disj` from `WF.lisAccepts_wild`),
  `net_setup`, `qp_start`; `BootTable.lean` (`etc/gen-driver-boottable.py` entry `quepaxa`),
  `BootLinked.lean` (rabia's); `Link.lean` (`EtcdGrove.quepaxa`: `wp_WellFormed`, `wp_Orch`,
  `wp_Client`, `wp_Server`, `wp_*_bad`); `ProgsLinked.lean` (rabia's form); `TopLevelRobustness.lean`:
  **`quepaxa_robust` proved** (`by_cases hD : d.WF`; `robust_of_distProtoLisRB` at
  `listedAddrs`/`wildLis`, or `robust_of_distProtoRB` at no address). `#print axioms`: no `sorryAx`;
  exactly §9's list plus go-redis's initializer (Q8). h101's `hs_decode16` used `bv_decide`, whose
  native-evaluation axiom (`hs_decode16._native.bv_decide.ax_1_9`) reached the result: re-proved bit by
  bit.
- **(5)**: collection `etc/tcb-collections/quepaxa.txt` (was `dsv-quepaxa.txt`, roots
  `^QuePaxa/Proof/raxos/`), the old statement's line out of `etc/iris-premise-baseline.txt`,
  CLAUDE.md's part entry, `old/quepaxa-driver/` deleted; `origin/lean` merged (Perennial
  `9e7bd1791`), generated files regenerated.

## 9. The axioms

Checked against `origin/lean` `166b9fdfab` (Perennial pin `d76fe0fd5`). Every name below either exists
there or is new; "PLAN #" is PLAN §1's numbering.

**New (each needs Upamanyu's approval and an `axiom`-skill review):**

| # | name | what | file (new) | evidence |
|---|---|---|---|---|
| 1 | ~~`Perennial.raxos.msg.cbEncC_ok`~~ (a theorem since 2026-12-03, #37: `cbDecode` defined, the round trip proved) | `ClientBatch`'s encoder decodes back (`walpb`'s `snapEncC_ok` pattern, `PbSnapshot.lean:75`) | `QuePaxa/Proof/raxos/proto/client/PbClientBatch.lean` | step 1's Go test |
| 2 | ~~`Perennial.raxos.msg.pbClientBatchC_reg`~~ (deleted 2026-12-03 with the registry, #37 S5: `PbCodecOk pbClientBatchC` proved) | `pbModelOf … ClientBatch.ty = some pbClientBatchC` (`pbSnapC_reg` pattern, `PbSnapshot.lean:308`) | same | same |
| 3–5 | `Perennial.raxos.msg.pb{ProposerMessage,DecideRequest,Decisions}T_reqReg` | `grpcReqModelOf` registrations (`PerTypeStringValue.lean:299`'s pattern) | `QuePaxa/Proof/raxos/replica/src/PerTypeConsensus.lean` | step 1's Go test (`wireLen` against `proto.Size`) |
| 6–8 | `Perennial.raxos.msg.pb{RecorderResponse,DecideResponse,Empty}T_repReg` | `grpcRepModelOf` registrations | same | same |
| 9 | ~~`Perennial.EtcdGrove.grpc.Dial.wp_proof`~~ (retired 2026-12-01 by option (b): a theorem over `NewClient` widened and the new `Perennial.EtcdGrove.grpc.ClientConn.exitIdleMode.wp_proof`, §8) | `Dial(target, opts)` with a transport-credentials option, no resolvers, a passthrough target: nil error and `grpcConn` (PLAN §1c's draft). Not provable now: `NewClient` is itself an axiom with no points-to of `cc` | `Spec/` and `Proof/google_golang_org/grpc/Dial.lean` | Go test against grpc-go v1.84 and `models/grpc` |
| 11 | `Perennial.EtcdGrove.syncMapHtm_tp` | Perennial's `sorry` `HashTrieMap_typed_pointsto` at `any, any` | `Proof/sync/MapDefs.lean` | the witness (`MapWitness.lean`) |
| 12 | `Perennial.EtcdGrove.syncMapHtm_ivt` | Perennial's `sorry` `HashTrieMap_into_val_typed` | same | same |
| 13 | `Perennial.EtcdGrove.syncMapOwn_timeless` | `Timeless (syncMapOwn m M)` | same | `own := True` |
| 14 | `Perennial.EtcdGrove.syncMap_own_zero` | a zero `sync.Map` owns `∅` | same | same |
| 15–17 | `Perennial.EtcdGrove.sync.Map.{Load,Store,Delete}.wp_proof` | logically atomic, string keys (`Hyp.lean`'s `MapHyp` specs over `syncMapOwn`) | `Spec/sync/Map__*.lean`, `Proof/sync/Map__*.lean` | Go test under `-race` |

**Changed (default of Q2):** 10, `Perennial.EtcdGrove.grpc.Server.Serve.wp_proof`
(`Proof/google_golang_org/grpc/Server__Serve.lean:50`), through `grpcServeTok`
(`InvGrpcRun.lean:219`) gaining the wildcard form `grpcSrvNew … ∗ netListenerOpenOn lis la ∗ grpcLisAt
la Svc`. Since PLAN, `grpcServeTok` has `⌜grpcRepliesFit⌝ ∨ grpcRepliesBounded Svc`: quepaxa must use
`grpcRepliesBounded` (R1).

**Kept (existing, quepaxa's today):** `Perennial.encoding.gob.wp_initialize'`,
`Perennial.gopkg_in.yaml_v2.wp_initialize'`, `Perennial.math.rand.Seed.wp_proof`,
`Perennial.raxos.hyp.fmt.Println.wp_proof`; the opaques `Perennial.raxos.msg.clientMI`/`replicaMI`
(collection lines; whether they survive the message instances is step 1's to see). go-redis's
`wp_initialize'` per Q8.

**Reached from the main tree (existing, shared; join quepaxa's collection):**
`Perennial.EtcdGrove.proto.MarshalPb.wp_proof`, `…UnmarshalPb.wp_proof`
(`Proof/google_golang_org/protobuf/proto/{MarshalPb,UnmarshalPb}.lean:24`),
`Perennial.EtcdGrove.grpc.ClientConn.Invoke.wp_proof` (`ClientConn__Invoke.lean:44`), `grpcConn`,
`grpcConn_persistent`, `grpcWrotePeer` (`InvGrpcBase.lean:1234-1253`), `grpcProtoCodec`,
`grpcSrvAtLis` (`InvGrpcServer.lean:117,128`), `grpcStatsHandlerOk` (`InvGrpcStats.lean:26`); grpc's
initializer's: `google_golang_org.grpc.grpclog.initFuncsOk` (`Proof/google_golang_org/grpc/grpclog/Init.lean:49`),
`proto.EqualStatus.wp_proof` (`EqualStatus.lean:27`), to re-probe (R4).

**Removed:** `Perennial.raxos.hyp.proto.Marshal.wp_proof`, `…Unmarshal.wp_proof`, and the statement's
premises (`GrpcHyp`, `GrpcWorldHyp`, `MapHyp`, `QpVocab`, both `InitHyp`s).

Confirmed present on `origin/lean` (PLAN §3's specs): `grpc.NewServer.spec` (proved),
`grpc.Server.RegisterService.spec` (proved), `grpc.Server.Serve.spec` (axiom),
`grpc.ClientConn.Invoke.spec` (axiom), `grpc.NewClient.spec` (axiom), `insecure.NewCredentials.wp_proof`
(a theorem), `grpc_addr_set`, `grpc_addr_set_tok`, `isGrpcRpcMd_of_addr`, `netProto_alloc`,
`depSlots_alloc`, `lis_set_proto`, `lisProto_addr`, `netListenerOpen`, `ProtoMsgT`, `pbModelOf`,
`grpcReqModelOf`/`grpcRepModelOf`. Absent (new in steps 2–4): `grpc.WithInsecure` (translated names
only; the model's body at `models/grpc/dialoptions.go:410`), `grpc.Dial`'s spec (names only; the
model's `clientconn.go:195`), `grpcLisAt`, `netListenerOpenOn`, `dialDefaultPassthrough`,
`syncMapOwn`.

### Marshal failures of the `Consensus` messages (registrations 3-8): `send` kept (helper h70, 2026-12-02)

The question (coordinator-E, #76 comment 7331884252): protobuf-go refuses to marshal a proto3 `string`
holding invalid UTF-8 (`proto.Marshal` returns `errInvalidUTF8`: protobuf-go v1.36.12
`internal/impl/codec_gen.go:5042-5048,5107,5250`, the `*ValidateUTF8` coders). Every `Consensus` message
has such fields (`replica/src/consensus.proto:1` is `proto3`; `ids`, `id`, `message`), and the
registrations' `send` (`PerTypeConsensusDefs.lean`'s `*Send`) say nothing of UTF-8. Do the main tree's
gRPC specs allow the marshal to fail, in both directions? **Yes, in both: nothing in them claims that a
message `send` holds marshals, only that its encoding is short; so `send` stays as it is (no `strOk`).**

**Client direction (a request that fails to marshal).** `ClientConn.Invoke`'s axiom
(`Spec/google_golang_org/grpc/ClientConn__Invoke.lean`, `Proof/…/ClientConn__Invoke.lean`) runs the
chain over an invoker meeting `grpcInvokerOk` (`Proof/google_golang_org/grpc/InvGrpc.lean:796`). Its
precondition takes `Req.send inp m` and `⌜Req.wireLen m < grpcMsgMax⌝` (`:806`), a size bound only; its
postcondition is a disjunction whose second branch (`:813-820`) is any non-nil `clientErr` with a gRPC
status (`hasGRPCStatus`), the reply back as `Rep.own`, no `Φ`, and only the description constraints
(not a refusal under `kvMethod`/NR, `Ψe d` only for `d ∈ handlerDescs`). What grpc-go v1.84.0 does:
`invoke` returns `cs.SendMsg(req)`'s error (`call.go:75-76`); `SendMsg` returns `prepareMsg`'s
(`stream.go:1072-1075`), which returns `encode`'s (`rpc_util.go:818-820`):
`status.Errorf(codes.Internal, "grpc: error while marshaling: …")`. That is a `*status.Error`
(`hasGRPCStatus`, `clientErr`, `statusErrOk`, `errCellOk`, `notLearnerErr`), with a description that is
none of `refusalDescs` (`Proof/go_etcd_io/etcd/cache/v3/Base.lean:84`) or `handlerDescs`
(`InvGrpcBase.lean`), so it is an instance of the error branch; nothing reaches the server (the
handler never runs). The model (`models/grpc`) is the same code: `call.go:75`, `stream.go:784-786`,
`rpc_util.go:813-820`. The allocation before the failure is `proto.Size` bytes
(`encoding/proto/proto.go:43-80`: `Size`, then `Marshal`/`MarshalAppend`, which return the error),
which `wireLen` bounds whatever the strings hold (`proto.Size` does not check UTF-8, and the Lean
`enc*` counts a string's bytes): the precondition's size bound is exactly what the allocation needs.
The server side of a request (`grpcDecOk`, `InvGrpcBase.lean:713-722`) allows `dec` to fail too, so a
request that fails to *unmarshal* is covered as well (it cannot occur from this client, which never
sends one).

**Server direction (a reply that fails to marshal).** A handler's run contract (`grpcRunOkMd`,
`InvGrpcBase.lean:1120`, and `grpcMethodOkMd`, `:767`, which handlers are proved against) asks of a
successful reply only `Rep.send l m' ∗ Φ m'` (`:1129`, `:776`): no claim that it marshals. `Serve`'s
axiom (`Proof/google_golang_org/grpc/Server__Serve.lean:56`) gives the client what `grpcInvokerOk` says
(the reply's `Φ m'` on a success; the error branch otherwise) and, for the reply, needs only
`grpcRepliesBounded Svc` (`InvGrpcRun.lean:205-211`): every reply `send` holds has `wireLen` below
`grpcMsgMax`, the allocation bound (`grpcReplyMax`, `InvGrpcServer.lean:548-554`, whose docstring
already says that a reply that fails after marshalling, `ResourceExhausted`, is one "which the client's
attempt contract allows"). What grpc-go v1.84.0 does: `wrapUnaryHandler` returns `stream.SendMsg(reply)`'s
error (`server.go:1281-1289`); `serverStream.SendMsg` returns `prepareMsg`'s `encode` error
(`stream.go:1842-1845`) and its deferred function writes that status to the client
(`stream.go:1822-1824`, `writeStatus` of `codes.Internal`); `processStreamingRPC` then sees a status error
(`server.go:1460-1467`, `status.FromError` ok), whose `writeStatus` is a no-op (written once), and returns:
no panic (grpc-go's only panic on a send error is the old unary path's for a non-status error, and
`encode`'s error is a status). The client's `RecvMsg` gets the `Internal` status, `invoke` returns it: the
error branch of `grpcInvokerOk` again, and the handler's `Φ m'` is dropped, which the error branch
allows. The model is the same code (`models/grpc/server.go:1166-1173,1276-1286`,
`stream.go:1088-1112`).

**Evidence** (Go, run against grpc-go v1.84.0 and the model, both passing):
`examples/dsverify/quepaxa/examples/raxospb/marshalfail_test.go`. `TestMarshalFailRequest`:
`FetchBatches` with an id `"\xc3\x28"` returns `Internal` "grpc: error while marshaling" and the handler
does not run (a later valid call does). `TestMarshalFailReply`: an `ESP` handler replying with an id
`"\xff"` makes the call return `Internal` "grpc: error while marshaling", and the server goes on serving
(a valid reply after each failed one comes back).

**So** the registrations' `send` need not pin UTF-8: a message that does not marshal is one the specs
already let fail, at the cost of an error the program must handle (QuePaxa's stubs' callers already
take `err ≠ nil`). `strOk` would be needed only by a spec that claims a send succeeds; none of the gRPC
ones does (`proto.MarshalPb.spec` does, and takes `I.data.marshals`, which `ClientBatch`'s registration,
axioms 1-2, discharges). Two docstrings overstate the claim and could be sharpened when the files are
next touched (a docstring edit rebuilds their cones): `grpcRepliesBounded`'s headline "Every reply …
marshals" (`InvGrpcRun.lean:188`) and `Serve`'s "below `grpcReplyMax` it marshals"
(`Server__Serve.lean:55`): both mean "its marshalling allocates below `maxAlloc`"; the statements are size
bounds only.
