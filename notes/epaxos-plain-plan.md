# epaxos as a plain top-level example (2026-12-01; etcd-grove#76)

Branch `epaxos-plain-h7/2026-12-01` (helper h7 of track i76), off `epaxos-plain/2026-12-01`. Phase 1
of converting the EPaxos kit to vr's form (`notes/vr-plain-plan.md`, its template; swiftpaxos's and
rabia's plans of this round are its siblings): this plan and the Go driver change. Nothing Lean is
changed; phase 1 lands nothing (the translation in the tree is still the kit's until phase 2
regenerates it).

Today: the kit `etc/dsv/epaxos.py`; the kitgen-generated statement
`Dsverify/Spec/github_com/imdea_software/swiftpaxos_epaxos/examples/epaxosnet/TopLevelRobustness.lean`
(`epaxos_remote_robust`: 17 `cmd.*.Assumptions` binders, `go.BasicIntoValInj`, one fixed deployment
`epAddrs`, premise `DistDeploy epAddrs (system σ) g`, threads `rpcThreadBound`); the Lean under
`Dsverify/{Spec,Proof}/github_com/imdea_software/swiftpaxos_epaxos/` (362 files, 102.5k lines, of
which 68 generated `cmd/` files, 9.6k lines); the Go in `examples/dsverify/epaxos` (dsverify-lab's
fork of swiftpaxos, module path `github.com/imdea-software/swiftpaxos-epaxos`, its packages
unchanged, and our driver `examples/epaxosnet`); history in `notes/dsv-epaxos.md`; trust base
`etc/tcb-collections/dsv-epaxos.txt` (axioms `context.WithCancel.wp_proofValBg`,
`context.WithValue.wp_proofPtr`, Net's interim `net.http.wp_init_first`, `net.http.wp_initialize'`:
they stay named axioms, the round's decision).

Decisions of the round, cited not reopened (PHASE1 brief): names `epaxos_robust`, `epaxos_dist`,
goose project `epaxos`, collection `epaxos.txt`, part `Epaxos/` (vr's choices); no corollary at the
old deployment; no `go.BasicIntoValInj` binder; N = the number of replica machines (every replica
machine runs a replica); common homes for anything shared; existing trust-boundary axioms stay named
axioms; no statement premise of any kind.

## 1. The deployment's bounds (from the Go)

The system: SwiftPaxos's master (`master.New`, `master.Run`), N EPaxos replicas (each registers with
the master over net/rpc, then `epaxos.New` with the node list the master returns, and serves its
net/rpc methods over HTTP), and clients, each a machine of its own sending one `Propose` per
operation on a connection of its own to one replica (`Op`). There is no configuration protocol: the
kit has no orchestrator-chosen configuration (unlike vr and swiftpaxos), so a deployment is only
addresses. What the system and the driver need of them, and so what `WellFormed` checks
(`examples/dsverify/epaxos/examples/epaxosnet/deployment.go`):

| check | why | where |
|---|---|---|
| exactly `NReplicas` = 5 replicas | **the proof's**: the protocol model and the replica's proofs are for five replicas (`Model/State.lean:71` `nR := 5`, `Interface/Net.lean:62` `nRep := 5`; the handlers' proofs decide on `W64 5`, `(5 : Nat) - 1`, `sdiv 5 2`, slices of length 5 in `epaxos/New.lean:78-113`, `HandlePreAccept.lean:95`, `HandlePreAcceptReply.lean:42-469`, `BcastOthers.lean`, `ExecuteCommandsProof.lean:122-210`: 1236 lines in 123 files name `nR`/`nRep`/the literal 5). The code takes any N ≥ 1 with `F = (N-1)/2` failures (the driver's choice, `Replica`), but its fast path (`fastQuorumReplies() = 2F-1` replies, the leader included `2F` replicas, `epaxos/epaxos.go:610-616`) needs `N = 2F+1`, an odd N: for an even N two fast quorums need not intersect (Q1; the experiment below) | `deployment.go`, `NReplicas` |
| 1 to `MaxClients` = 2^31 - 1 clients | **the code's**: a client's commands carry `ClientId int32(c)` (`Op`; replies go back on the command's own connection, `GPropose.Reply`, so ids need not be distinct for the replies, but `int32(c)` stays non-negative), and remote's `Check` spec takes fewer than `2^31` client addresses (`Net/Spec/.../remote/Check.lean:38`, with `addrs.len * ops < 2^60`, `ops ≤ Ops = 2`). Whether the proof's client side needs less is phase 2's to confirm (today's proofs fix 10: `KitSpecs.lean:45` `uint.nat c < 10`, `OpDefs.lean:246`, `ClientProof.lean:163,214`, all the driver's, none the protocol's; Q2) | `deployment.go`, `MaxClients` |
| every address `AddrOk` (net extension's `addrOk`) | the net extension's `Listen`/`Dial` take only canonical valid addresses (D20); the master re-forms each replica's address as `fmt.Sprintf("%s:%d", args.Addr, args.Port)` (`master/master.go:209`, the node list the replicas listen at and dial, `replica.go:151,393`) from the host and port the driver registers (`host(a)`, `port(a)`), which gives the string back only on a canonical address | hraftnet's `AddrOk` and `decimal`, copied |
| each replica's net/rpc address `RPCAddr(a)` = `host(a):(port(a)+1000)` valid (`AddrOk`) | the master dials replica `(ip, port)`'s net/rpc server at `fmt.Sprintf("%s:%d", ip, port+1000)`, hard-coded (`master/master.go:95`); the driver listens there (`Replica`). The port + 1000 must not be above 65535 nor in Linux's ephemeral range | `deployment.go`, `RPCAddr`, `WellFormed` |
| every address (the given ones and the derived `RPCAddr`s) distinct from the others | one listener per address (the replicas' peer/client listeners, their net/rpc listeners, the clients' serve listeners); the master dedups registrations by `"ip:port"` (`master.go:209-216`), so two replicas at one address would be one and the master would wait forever; distinctness also keeps one protocol per address in the proof | `WellFormed` |
| the master's port the port of no other address of `d` (on any host) | the master listens at `":port"` (`master/master.go:72`): a wildcard. In the net extension a wildcard listener takes **every** valid address with its port (D21, `GooseLang/Ext/Net/Impl.lean`, `lisAccepts`; more than Linux, where it takes only its own machine's), so its listening right needs every address with that port. A model bound, stricter than Linux for deployments on several hosts: swiftpaxos's Q2, the same decision (the replicas here listen at their exact address, so only the master is concerned) | `deployment.go`, `portAlone` |

**The master's address** comes from the deployment without changing the system's code:
`master.New(N, port, …)` takes only a port, and `Run` listens at `":port"`; the driver passes
`port(d.Master)`. Its host part only tells the replicas where to dial (`register(…, d.Master)`,
`rpc.DialHTTP`). The clients never contact the master (`Op` dials a replica directly).

Per client: 1 to `Ops` = 2 operations (`Orch` draws it), as today. Values: `Gen(c)`'s values stay
`"v<c mod 10><d>"` (one length, so that a scan's concatenation is short to check): with more than 10
clients two clients can put the same value, which the model does not need distinct (porcupine
searches every order; a get or scan is checked against the store's value, whoever put it).
Get or scan: clients below `NReplicas` get, the others scan (unchanged; with `N = 5` fixed, `Gen`
keeps reading the constant, since `remote.Check`'s generator takes no deployment).

**Experiment: other replica counts** (the code, not the theorem; the driver with `NReplicas` set to N
for the run, `TestDeployment`, 3 runs each, no faults, not committed): N = 3 and N = 7: porcupine
`Ok`, every operation answered (24 and 50); N = 4 (even, `F = 1`): the same (56 answered; without
faults the two fast quorums of 2 that need not intersect are not exercised: no evidence either way);
N = 1 (`F = 0`): porcupine `Ok` but **no operation answered** in any run (0 of 4, 24, 20): a leader
commits only on its peers' `PreAcceptReply`s (`handlePreAcceptReply`, `bcastPreAccept` sends to
`N - 1 = 0` peers), so a single replica never commits. A liveness limit of the code, not a panic or a
wrong result (nothing for `issues/`); it says `N ≥ 3` (odd) is what the code supports, should Q1
generalize.

## 2. The Go change (done)

`examples/dsverify/epaxos/examples/epaxosnet/` (our driver; the fork's packages unchanged):

- `deployment.go` (new): `Deployment{Master string, Replicas []string, Clients []string}` (one
  address per machine: no configuration listener, the kit has no configuration protocol),
  `NReplicas` (5), `MaxClients` (2^31 - 1), `RPCOff` (1000, the master's), `host` (moved from
  `kit.go`, unchanged), `port` (new: `decimal` of what follows the last colon, so that `decimal`'s
  proof serves), `RPCAddr`, `Deployment.Addrs()`, `WellFormed`, `portAlone`, `AddrOk` and `decimal`
  (hraftnet's, copied so that their proofs are reused), `ExampleDeployment()` (the old fixed
  addresses: master 7501, replicas 7502..7506, clients 7511..7520).
- `epaxosnet.go` (was `kit.go`): a package header in vr's style (the machines, the workload,
  exactly what porcupine accepts); four entry points, each first `WellFormed(d)` (and an index check)
  and returning at once if it fails: `Orch(d)`, `Client(d, c)`, `Master(d)`, `Replica(d, i)`
  (0-based; was `Server(id)`, `1 ≤ id ≤ 6`, id 1 the master). `Master` runs `master.New(len(d.Replicas),
  port(d.Master), nodeConfig(1, …))`; `Replica` registers `(host(d.Replicas[i]), port(d.Replicas[i]))`
  with the master at `d.Master`, runs `epaxos.New(…, (N-1)/2, …)` and serves net/rpc over HTTP at
  `RPCAddr(d.Replicas[i])` (was `ip+":"+itoa(port+1000)`: the same string). `Op(reps, c, x)` dials
  `reps[c mod len(reps)]` (was `addrs[1 + c mod NReplicas]`); `start(n)` staggers by
  `n*StaggerMs` (was the constant). Gone: `NC`, `ServerAddrs()`, `ClientAddrs()`, `Port0`,
  `Server`, `serve`. The protocol (registration loop, the one-command connection, the timing) is
  unchanged.
- `cmd/` (the seventeen per-machine mains) deleted: the programs are the entry points applied to the
  deployment's Go value, as vr's and hraft's.
- `epaxosnet_test.go` (was `kit_test.go`): `TestWellFormed` (random deployments of 1-16 and up to
  1000 clients, `ExampleDeployment`; each kind of malformed one refused: four or six replicas, no
  client, repeated addresses within and across roles, a client or a replica at a replica's net/rpc
  address, the master's port used elsewhere (another host's address, a net/rpc port), a replica's
  net/rpc port ephemeral or above 65535, an ephemeral port, no port, a host name, a leading zero,
  port 0, a wildcard or `0.0.0.0` master address, a class-D address), `TestBadDeployment` (every
  program returns at once on a malformed deployment or an index that is no machine's),
  `TestDeployment` (non-vacuity: `EPAXOSNET_RUNS` runs, default 3, `EPAXOSNET_PAR` at once, each a
  child process `TestDeploymentRun` of one random well-formed deployment of 5 replicas and 1-12
  clients on loopback addresses (127.0.0.0/8, every address at a port of its own, free at the
  time): the master and each replica a process of its own running `Master(d)`/`Replica(d, i)`
  (net/rpc's `Register`/`HandleHTTP` are per process), the clients `Client(d, c)` in the run's
  process, then `Orch`'s steps with `remote.Run` in place of `remote.Check` at `Ops` per client;
  porcupine must accept every history, every operation be answered, no server machine end, and over
  the runs puts, gets and scans be made and some get or scan find a value), and the old
  `TestControlPhantom`, `TestModel`, `TestCodec` (their `NC` now 10).
- `rpc.toml`: comment only ("the driver's programs").

Results (go1.27.3, `GOTOOLCHAIN`): `go build ./...` and `go vet ./examples/epaxosnet/` clean
(`go vet ./...` reports the fork's `replica/replica.go:85`, unkeyed `defs.Stats` literal,
before any change of ours too); `go test ./...` passes (epaxos, master, replica, replica/defs, state,
epaxosnet). `EPAXOSNET_RUNS=6 EPAXOSNET_PAR=3`: 6 runs, porcupine `Ok` in every one, 54 of 54
operations answered (21 puts, 20 gets, 13 scans; 24 gets or scans found a value), 1, 2, 2, 3, 7 and
12 clients (43 s).

`etc/goose.py --check --project dsv-epaxos`, with `etc/dsv/epaxos.py`'s package list without the 17
`./examples/epaxosnet/cmd/*` entries (the one change; not committed, it is phase 2's:
`packages=[…, "./epaxos", "./master", "./examples/epaxosnet"]`), translates the new package without
error and reports the expected 36 differing files (`Code/` and `GeneratedProof/` of
`examples/epaxosnet` and of the 17 removed commands).

Found on the way (pre-existing, not ours to fix in phase 1): `examples/dsverify/epaxos/go.mod`
replaces `models.lab` without requiring it, so `models/net/rpc/rpcgen.py --check` of epaxosnet's
`rpc.toml` fails ("module models.lab ... is replaced but not required"; swiftpaxos's passes, its
`go.mod` requires it). Nothing runs that check for epaxos today (its `KITGEN` has no `codecs`, and
`etc/gates.sh` lists json codecs only). Phase 2: add the `require` line and the check to the gates.

## 3. The statement (draft)

Name `epaxos_robust` (the strongest theorem, the plain name; `epaxos_remote_robust` retires),
namespace of the definitions `epaxos_dist`. Its form is vr's and swiftpaxos's: every deployment, no
premise, the machines from `epaxos_dist.machines d σ`, the structure, `deploymentLit`, the programs
and `machines` in the statement file. The thread bound is **fixed**, `rpcThreadBound` (`2 ^ 30`,
`Net/Proof/.../examples/lib/remote/Bounds.lean`), as today: the master and the replicas run net/rpc's
server under net/http's `Serve`; Net's `Server.ServeCodec.spec` needs the machine's thread bound
`≤ 2 ^ 31` (its `sync.WaitGroup`'s counter is an `int32`) and net/http's first initialization
(`net.http.wp_init_first`) `≤ 2 ^ 30` (the reader-slot pools of `DefaultServeMux`'s `RWMutex`), so a
quantified `threads` (vr's) is not available (swiftpaxos's case). The extensions are `netExts` (net
and reflect; no hashing), as today. One assumption class, `epaxosnet.Assumptions` (the translation's,
over the closure).

`Epaxos/Spec/github_com/imdea_software/swiftpaxos_epaxos/examples/epaxosnet/TopLevelRobustness.lean`,
draft:

```lean
/- Lean-first (no Rocq counterpart).

**epaxos: a key-value store with scans replicated by EPaxos over Go's net** (dsverify-lab's fork of
imdea-software/swiftpaxos, run epaxos-e1nogs-1, and our driver, `examples/dsverify/epaxos`),
**over every deployment** `d` (`epaxos_dist.Deployment`, Go's `epaxosnet.Deployment`: the master's
machine's address, each replica machine's address, each client machine's serve address), passed to
every machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d`
(Go's `epaxosnet.WellFormed`: 5 replicas, 1 to 2^31 - 1 clients; every address valid, and each
replica's net/rpc address, its port plus 1000, too; all of them distinct; and the master's port the
port of no other address) and returns at once if the check fails, so the statement takes no premise
on `d`: on a malformed deployment every machine stops after its check. The bounds: the proof of the
EPaxos replica is for five replicas (the code runs other odd numbers from three); a client's commands carry its
index as an `int32` client id; the master dials each replica's net/rpc server at its port plus 1000;
the master listens at its port on every local address, which the net extension lets take every
address with that port. The machines (`epaxos_dist.machines d σ`, from the local states `σ k`), none
of which crashes:

* the orchestrator (`σ 0`, `epaxosnet.Orch(d)`): `remote.Check` of the clients' operations, a number
  drawn at random from 1 to `Ops` (2) each, against the key-value store with scans and pending puts
  (porcupine over `model.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `epaxosnet.Client(d, c)`): `remote.ServeClient` at its address,
  an operation one SwiftPaxos command (`PUT`, `GET` or `SCAN`, client id `c`) on a connection of its
  own to the replica at `d.replicas[c mod 5]`, its reply read from that connection; the first
  operation waits for the replicas' start-up;
* the master's machine (`σ (1 + m)`, `m` the number of clients, `epaxosnet.Master(d)`): SwiftPaxos's
  master for the five replicas (`master.Run`: net/rpc over HTTP at its port, on every local
  address): it takes the replicas' registrations, dials their net/rpc servers and pings them;
* replica `i`'s machine (`σ (2 + m + i)`, `epaxosnet.Replica(d, i)`): registers its address with the
  master until the master has every replica, makes its EPaxos replica (`epaxos.New`, two failures,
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

**Premises**: none. The deployment is checked by the programs (above). `Robust` itself requires every
machine to be a fresh Go process and the machines and the network to start in their extensions'
initial states (no listener, no connection). The class is the translation's package assumption
(`epaxosnet.Assumptions`); the extensions are the net extension, closed world (only the deployment's
machines use the network), and reflect (`netExts`). gods' treemap, which `state` keeps its store in,
is not a premise: its specs are proved of gods' own code. Trusted besides: the Goose translation of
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

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def epaxos_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [epaxosnet_sem : github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Assumptions]
    (d : epaxos_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (epaxos_dist.machines d σ) g rpcThreadBound remoteStepBound

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet
end Perennial
```

(The machine order is today's: orchestrator, clients, then the servers, the master first.
`epaxosnet.initialize'` runs net/rpc's, net/http's and encoding/json's first initialization on the
machine, as each command's did; on the orchestrator and the clients it now also runs the server
packages' initializers, which the commands' tables already held: `epaxosnet` imports them all.
Today's statement imports `Interface.Treemap` and remote's `counter.Shared` for `remoteGF`; the plain
statement names neither.)

## 4. What each kit concept becomes, file by file

| today | becomes |
|---|---|
| `etc/dsv/epaxos.py` `GOOSE` | an ordinary `Project(name="epaxos", root="Epaxos", …)` in `etc/goose.py`'s `PROJECTS` (vr's), packages without `cmd/` (the one-line change above). Its `lean_roots`: the fork and the driver `=Epaxos`; gods `=` (the main tree's, swiftpaxos step A, `swiftpaxos-plain-h4`, already switches epaxos's project); remote, `net`, net/rpc, net/http `=Net`; the rest as today; `owned`: `github_com/imdea_software/swiftpaxos_epaxos` |
| `etc/dsv/epaxos.py` `PKGS`/`PROGRAMS`/`MAIN`/`MAIN_GEN`/`HYP_INITS`/`special(g)` | an entry of `etc/gen-init.py`'s `PLAIN_PARTS` (a `Part`, vr's), root `Epaxos`; `PROGRAMS` becomes epaxosnet's own table (`Proof/.../examples/epaxosnet/PkgTable.lean`), the 17 `cmd.*` packages leave `PKGS`; `HYP_INITS` stays empty; `special` (dlog, replica.defs, replica, epaxos) moves unchanged; the part's registrations module `Epaxos/Proof/runtime/PkgInitDsv.lean` (net/rpc's and net/http's `ExternalInit`s, today `Dsverify/`'s, imported by `master/InitLinked.lean` and `epaxosnet/InitLinked.lean`) generated by `part_inits` |
| `etc/dsv/epaxos.py` `KITGEN` | gone. The statement is hand-written; the codec (`rpc.toml`) gets its `rpcgen.py --check` in `etc/gates.sh` (with the `go.mod` fix, §2); `challenge_allow`, `allowed_axioms`, `prompt`: as vr's §6 (a challenge export is the coordinator's call) |
| `Spec/.../epaxosnet/TopLevelRobustness.lean` (kitgen's) | hand-written, `epaxos_robust.spec` (§3), with the structure, `deploymentLit`, `machines` |
| `Proof/.../epaxosnet/TopLevelDefs.lean` (`boot`, `system`, `heapAt`) | gone (definitions in the statement file, vr's convention); the proof-side abbreviations (`orchProg`, `clientProg`, `masterProg`, `replicaProg`, `machines_eq` by `rfl`) in a `ProgsLinked.lean` |
| `Proof/.../epaxosnet/Addrs.lean` (kitgen's: `serverAddrs`, `replicaAddrs`, `replicaNodes`, `replicaIp`, `rpcAddrOf`, `replicaRpcAddrs`, `epClientAddrs`, `epStartAddrs`, `epAddrs`) | gone: functions of `d` (`d.replicas`, `rpcAddrs d`, `d.addrs`, `startAddrs d`, the listener `":" ++ decimal (port d.master)`) in a defs module `Deployment.lean`, and a class for the proofs (vr's `VsrWire.Cfg`: here `EpCfg` with `cfgD : Deployment`, `cfgWF : cfgD.WF`) |
| `Proof/.../epaxosnet/BootTable.lean` (kitgen's, 813 lines) | `etc/gen-driver-boottable.py`'s entry for epaxos (vr's `DRIVERS`), from epaxosnet's `PkgTable.lean`, owned `epaxosnet`, `master`, `net.rpc`, `net.http` (today's `boot.owned`) |
| `Proof/.../epaxosnet/BootCmdsLinked.lean` (285), `Mains.lean` (603), `cmd/<n>/{Base,Init,InitLinked,PkgTable}.lean` (68 generated files, 9.6k lines) | gone: one boot of epaxosnet's program (`BootLinked.lean`, 165 today, adapted to four entry points: `wp_orchProg`, `wp_clientProg`, `wp_masterProg`, `wp_replicaProg`, and the `_bad` ones); the orchestrator's and clients' boots were their commands' generated initializer specs, now the same first-run boot as the servers' (the server packages are initialized on every machine) |
| `Code`/`GeneratedProof` `.../epaxosnet/cmd/*` (goose's, 34 files) | gone with the regeneration |
| `TopLevelWitness.lean` (`premise_sat%` (renamed 2026-12-05: `assumption_sat%`) of `DistDeploy epAddrs`) | kept, trivial (no premise), as vr's |
| `Bridge.lean` (`robust_of_distBootLisRB{,T,TT}`, `robust_of_distProtoLisRB{,T,TT}`, `DistBootWpGT{,T}`, `nodeWp_of_distBootGT{,T}`) | **moves to Net** (below: it is shared) |
| `Kit.lean`, `KitProof.lean`, `KitSpecs.lean`, `KitVals.lean` | renamed by content: `Kit.lean` (the far side's store `epR`, the client spec) `ClientSpec.lean`; `KitSpecs` (`Client`/`Orch` specs) `DriverSpecs.lean`; `KitProof` (codec, `Gen`) `CodecProof.lean`; `KitVals` `DriverVals.lean`; "the kit" in docstrings becomes "the driver" |
| `ServerDefs`/`ServerSpecs`/`ServerProof`/`ServeDefs`/`ServeHelpers`/`ServeReplica` (`Server(id)`, `serve`) | split along `Master(d)`/`Replica(d, i)`: `serve`'s two branches become the two entry points' proofs (`port`, `RPCAddr` new; `host`, `itoa`, `digit`, `nodeConfig` unchanged) |
| `InitFirst` | none: epaxos already uses the main tree's `Proof/runtime/PkgInitFirst.lean` |
| `Dsverify.Proof.Bounds`, `Dsverify.Proof.math.rand.IntnPos` | Net's `remote/Bounds.lean`, the main tree's `Proof/math/rand/IntnPos.lean` (the latter switched by swiftpaxos step A already) |
| `notes/dsv-epaxos.md` | stays as history; its header points here; `etc/dsv/README.md` and `.claude/skills/dsverify` drop epaxos from the kit lists |
| `etc/tcb-collections/dsv-epaxos.txt` | renamed `epaxos.txt`, roots `^Epaxos/Proof/github_com/imdea_software/swiftpaxos_epaxos/`; the axiom lines unchanged (`context.WithCancel.wp_proofValBg`, `context.WithValue.wp_proofPtr`, `net.http.wp_init_first`, `net.http.wp_initialize'`; the `opaque` line) |
| `etc/exit-allow.txt:13-20` (the reasons name "the kit's `&dlog.Logger{}` (kit.go, serve …)") | the reasons say `epaxosnet.go`, `Master`/`Replica`; the paths are the fork's, unchanged |
| `etc/dsv-epaxos/port.py` (the lab port's script) | historical: it names `examples.epaxosnet.Assumptions` and the old layout; leave it (not run), or delete with the kit (Q6) |

### The deployment bridge: a common home under Net/

`Dsverify/Proof/.../epaxosnet/Bridge.lean` (234 lines; imports only `Net.Statement.DistBridge`;
namespace `github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet`) holds nine general
theorems, which name no program: `robust_of_distBootLisRB`, `robust_of_distProtoLisRB` (the
bridge over wildcard listeners: `addrs_lis_start` in place of `addrs_start`), `DistBootWpGT`,
`nodeWp_of_distBootGT`, `robust_of_distBootLisRBT`, `robust_of_distProtoLisRBT` (with the machine's
thread bound), `DistBootWpGTT`, `nodeWp_of_distBootGTT`, `robust_of_distBootLisRBTT`,
`robust_of_distProtoLisRBTT` (with the main thread's token). Who uses which (`etc/importers.py
Dsverify/Proof/.../epaxosnet/Bridge.lean`: six importers, all `TopLevelRobustness` proof modules):

| importer | uses |
|---|---|
| `Dsverify/Proof/github_com/imdea_software/swiftpaxos_epaxos/examples/epaxosnet/TopLevelRobustness.lean` | `robust_of_distProtoLisRBTT` |
| `Dsverify/Proof/github_com/hashicorp/raft/examples/hraftnet/TopLevelRobustness.lean:20,111` | `epaxosnet.robust_of_distProtoLisRBTT` |
| `Dsverify/Proof/github_com/hashicorp/raft/examples/antithesis/TopLevelRobustness.lean:28,253` | `epaxosnet.robust_of_distProtoLisRBTT` |
| `Dsverify/Proof/github_com/despreston/go_craq/examples/craqnet/TopLevelRobustness.lean:23,182` | `epaxosnet.robust_of_distProtoLisRBT` |
| `Dsverify/Proof/gryff/examples/gryffnet/TopLevelRobustness.lean:22,157` | `epaxosnet.robust_of_distProtoLisRBTT` |
| `Dsverify/Proof/raxos/examples/quepaxanet/TopLevelRobustness.lean:23,105` | `epaxosnet.robust_of_distProtoLisRB` |

Not importers but naming it: swiftpaxos's own `swiftnet/Bridge.lean` (a copy over `netShaExts`, the
`_sha` variants; its docstring cites this one), `Net/Statement/NetFsBridgeT.lean:13` (docstring), the
docstrings of the kitgen statements of craq, gryff, quepaxa, epaxos (from `etc/dsv/{craq,gryff,
quepaxa,epaxos}.py`: `gryff.py:201` and `quepaxa.py:207` name the path `epaxosnet/Bridge.lean`), and
`Dsverify/Proof/raxos/examples/quepaxanet/{Start,StartAddr}.lean` (docstrings).

The move (a step of its own, before epaxos's part move, since it is needed whatever order the
examples convert in): `Net/Statement/DistBridgeLis.lean`, namespace `Perennial.Net` (beside
`DistBridge.lean`, whose `robust_of_distProtoRB` it extends; `Net/Statement` is outside the
`Spec`/`Proof` roots, so base tier, which every tier may import), the nine theorems unchanged but
for the namespace. The six importers change their import line and the qualified name
(`epaxosnet.robust_of_…` to `Net.robust_of_…`, or `open Net` already there: the bare name); the three
kit files' docstrings name the new path and kitgen regenerates the craq, gryff, quepaxa statements
(their docstrings only: **a change to top-level statement text**, the header comments, not the
`Prop`; the lead's call whether that waits for each example's own conversion: Q7). No proof changes.
Later, optional: one bridge generic in the extension list (as `DistBridgeExts.lean` is for
`robust_of_distBoot`), of which swiftpaxos's `_sha` copy is an instance, and `Net.robust_of_…` at
`netExts` (a trust-neutral cleanup; swiftpaxos plan §4's last row says the same).

### What epaxos shares with the other Dsverify examples, and where each piece must go

From the import closure of today's statement and proof (every `Dsverify` module the epaxos tree
imports outside its own directories; nothing outside the tree imports it but `Bridge`):

| piece | other users | home |
|---|---|---|
| `Bridge.lean` (above) | hraft, antithesis, craq, gryff, quepaxa | `Net/Statement/DistBridgeLis.lean` (above) |
| gods: `Dsverify/{Code,GeneratedProof}/github_com/emirpasic/gods` (translated identically by dsv-epaxos and dsv-swiftpaxos from `models/gods`), `Dsverify/{Proof,Spec}/github_com/emirpasic/gods` (`treemap.Init`, `treemap.Results`, `treemap.Specs`: imported by 3 epaxos files, gods named in 77) | swiftpaxos | the main tree (project `gods`): done on `swiftpaxos-plain-h4/2026-12-01` (`ef989e5eef`), which already switches epaxos's `lean_roots` (`gods=`), its regenerated `state` translation and three import lines (`Interface/Treemap`, `state/{Base,Init}`, `TopLevelRobustness`) |
| `Dsverify/Proof/Bounds.lean` (`remoteStepBound`, `rpcThreadBound`) | craq, paxos, gryff, rabia, quepaxa (statements) | Net's `remote/Bounds.lean` (vr's); epaxos's statement switches (one import) |
| `Dsverify/Proof/math/rand/IntnPos.lean` | craq, paxos, gryff, rabia, quepaxa | the main tree's `Proof/math/rand/IntnPos.lean` (vr's); `ClientProof.lean` switched on `swiftpaxos-plain-h4` already |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` (net/rpc's and net/http's `ExternalInit` registrations) | every kit | the part's own, generated (`part_inits`, as for every plain part) |
| `Proof/runtime/PkgInitFirst.lean` | vr, hraft | the main tree's, already |
| the fork's packages shared with swiftpaxos: `dlog`, `config` (`config.go`, `proxy.go`), `rpc`, `replica/defs` (`defs.go`, `latency.go`), `replica/{mset,sender}.go` are **byte-identical** to swiftpaxos's (module path aside); `state` (9 lines), `replica/quorum.go` (22), `replica/replica.go` (193), `master` (63) differ | swiftpaxos (its own proofs of them: `dlog` 262 lines, `config` 123, `rpc` 367, `replica/defs` 1221, `state` 584; epaxos's: 110, 123, 105, 137, 116, mostly generated `Base`/`Init`) | **not shared**: the two kits are two module paths (`swiftpaxos` and `swiftpaxos-epaxos`, chosen so that their translations do not clash), so the translations declare different names, and nothing in one tree serves the other. Sharing the identical packages would mean one Go module for both forks' common packages (a fork change: the systems' own imports), then one translation and one proof; a later, separate item (recorded, not proposed for this round) |
| `NetRpc/` (epaxos's generated-codec bindings: `Bindings`, `Calls`, `Codec`, `CodecProof`, `CodecSrv`, `CodecSrvProof`, `Methods`, `Specs`, `Wire`), `Interface/RpcHttp*` | none (swiftpaxos has its own `lib/NetRpc` for its codec) | into the part |
| `ConnRead` (`io.ReadFull` over Net's conn) | rabia's copy | epaxos has its own `Interface/IoReadFullPre.lean`: into the part, or Net's common `ConnRead` if swiftpaxos step A puts one there and it fits (a later cleanup) |
| `etc/dsv-epaxos/port.py` | none | stays with the history, or goes (Q6) |

So `Epaxos/` holds: the fork's and the driver's translation, its proofs (the 294 hand-written files
of today's tree, less the kit files that go); and imports the main tree (gods, `PkgInitFirst`,
`IntnPos`, bufio, encoding/json, lintest, porcupine, txnwork's `PendModel`), Net (remote, `Bounds`,
net, net/rpc, net/http, `DistDeploy`, `DistBridgeLis`) and Perennial. No copy of `Dsverify/`.

## 5. The Lean proof work (phase 2) and its size

The protocol proofs (the EPaxos model, the replica's handlers, the master, the registration
exchange, the net/rpc codec, the client's `Op`, the model's porcupine proof) keep their logic. What
reaches them:

1. **The addresses become the deployment's.** Every place that decides on the fixed deployment
   (`git grep -E` of `serverAddrs`, `replicaAddrs`, `replicaNodes`, `replicaIp`, `rpcAddrOf`,
   `replicaRpcAddrs`, `epClientAddrs`, `epStartAddrs`, `epAddrs`, `epLas`, `127\.0\.0\.1`,
   `":7501"`, `NReplicas`, `NC`, `Port0` over the tree, the generated `cmd/` files left out):
   **271 lines in 31 files**. The heaviest: `epaxosnet/Start.lean` (51), `ServeDefs.lean` (27),
   `ServeReplica.lean` (22), `Interface/Registry.lean` (22: `peerAddrOf k = replicaIp k ++ ":" ++
   decimal (7500 + k)`, decided on `serverAddrs`), `master/Defs.lean` (18), `Addrs.lean` (18, goes),
   `master/{Run,RunLoop}.lean` (16 each), `NetRpc/Methods.lean` (16), `NetRpc/Specs.lean` (8), the
   top level (7+3+2), `OpDefs` (7), `master/Register.lean` (5), `NetRpc/Calls.lean` (5), and 17
   files with 1-4. The proofs already abstract part of it (`replicaIp k`, `portOf k`,
   `peerAddrOf k`, `rpcAddrOf k` are functions of the replica's index, `NetRpc/Bindings.lean:275-297`),
   so most uses become the class's fields; the facts decided on literals (`Registry.lean:60-64`, the
   master's `Sprintf("%s:%d")` of a registration, `fmt.decimal (8500 + k)`) become lemmas from
   `AddrOk` (`host`/`port` of a canonical address and the `Sprintf("%s:%d", host, port)` round trip:
   hraft's and etcd/dist's `AddrOk` proofs give most; swiftpaxos needs the same, one shared lemma).
2. **The client count.** Ten clients are the driver's only (`KitSpecs.lean:45`, `OpDefs.lean:246`,
   `ClientProof.lean:163,214`, the top level's per-machine case split
   over seventeen literal indices, `TopLevelRobustness.lean:227,362`); they become `m = d.clients.length`, `m < 2 ^ 31`.
3. **The replica count stays 5** (Q1): `nR`, `nRep` and the handlers' literal 5 are untouched; the
   driver's proofs get `d.replicas.length = 5` from `WellFormed`.
4. **The part move** (`Dsverify.*` to `Epaxos.*` for the tree, the common homes' import lines):
   mechanical, one script, as vr's.

| piece | today | phase 2 | estimate |
|---|---|---|---|
| bridge to Net (§4) | `epaxosnet/Bridge.lean` | `Net/Statement/DistBridgeLis.lean`, six importers' two lines each, three kit docstrings | 30 lines changed, mechanical; its own commit first |
| part move, common homes (Bounds, PkgInitDsv; gods and IntnPos by swiftpaxos step A) | `Dsverify/` | `Epaxos/`, main tree, Net | mechanical (scripts); the whole epaxos tree rebuilt (100k lines; the Model's 31k the longest) |
| deployment class, address lists over `d` | `Addrs.lean` literals, 31 files | `EpCfg`, `Deployment.lean`; one binder or name per file, plus the literal facts | 300-500 changed |
| literal-address facts (`Registry.lean`'s `peerAddrOf`, the master's `Sprintf` of `(ip, port)`, `rpcAddrOf`'s `8500 + k`, the wildcard `":7501"`) | decided by `simp`/`decide` on `127.0.0.1:750k` | from `AddrOk`: `host`/`port`, the `Sprintf("%s:%d")` round trip, `RPCAddr`; the wildcard's tokens from `portAlone` | 300-500 new |
| driver: `WellFormed`, `portAlone`, `port`, `RPCAddr`, `AddrOk`, `decimal`, `Deployment.Addrs`, `deploymentLit` | `ServeHelpers` (`host`, `itoa`) | hraft's/vr's `WellFormed.lean`, `AddrOk.lean` (316), `decimal.lean` (145), `Deployment__Addrs.lean`, `DeploymentLit.lean` adapted; `portAlone`, `port`, `RPCAddr` new (shareable with swiftpaxos's: same code) | 800-1100 |
| `ClientProof`, `KitSpecs`, `OpDefs`/`OpProof`, `ServerProof`/`ServeReplica`/`ServeDefs` | over the constant lists, `NC`, `Server(id)` | over `d` (`WellFormed` first, an index check), `Master`/`Replica` split from `serve` | 400-700 changed |
| `Start.lean` (395) | five replicas' and ten clients' shares over literal addresses | over `d`'s lists (vr's `Start.lean`); the replica count still 5 | 300-500 |
| `TopLevelRobustness.lean` (588), `BootLinked` (165), `ProgsLinked`, `TopLevelWitness` | seventeen literal cases, `DistDeploy epAddrs`, the commands' boots | vr's: `by_cases hD : d.WF`, the bridge at `d`'s addresses and the master's wildcard or at none (`wp_*Prog_bad`), four machine kinds, one boot | 600-900 |

Total: about 2.7-4.2k lines new or changed (1.2-2k new proof), plus the mechanical move; deleted
about 11k lines (`Mains`, `BootCmdsLinked`, `Addrs`, `TopLevelDefs`, the 68 generated `cmd` files).
Order: the bridge to Net (alone, first: others depend on it), then the part move and the common
homes (no logic change: the build tells whether it is clean), then the deployment class and the
literal facts, the driver's `WellFormed`, the start and the top level.

**What `DistDeploy epAddrs` gave, and where it comes from now** (vr's and swiftpaxos's answer): its
four fields are `addrs.Nodup`, `∀ a ∈ addrs, addrOk a`, the network's initial global state and each
machine's initial local state. `Robust` already gives the last two (its premises `extsInitGlobal g`,
`∀ m, extsInitLocal m.2 g`); a well-formed `d` gives the first two (`WellFormed`'s distinctness and
`AddrOk`, the derived `RPCAddr`s included), and `portAlone` gives the bridge's wildcard side
conditions (`hlas`, one listener: trivial; `hdisj`: no address of `addrs` has the master's port), today
read off the literal ports.

## 6. Kitgen, the gates and the other kits

As vr's §6: with `etc/dsv/epaxos.py` gone, `etc/goose.py`'s `dsv_kits()` and gen-init's `DSV_KITS`
no longer load epaxos; its explicit entries (`PROJECTS`, `PLAIN_PARTS`, `DRIVERS`) take its place.
`kitgen --check` iterates the kit files with `KITGEN`, so it skips epaxos (its kitgen-generated Lean
files, the statement, `Addrs`, `BootTable`, `BootCmdsLinked`, go in the same commit). The rpc codec check is added to `etc/gates.sh` (§2). `etc/exit-check.py` reads the
statement file's programs (vr's convention). The other kits are untouched except through the bridge
(above: hraft, antithesis, craq, gryff, quepaxa, one import line and one name each, plus the three
kit docstrings and their regenerated statements) and the common homes (swiftpaxos step A's). Who
imports this example's Lean today (`python3 etc/importers.py` over the tree): only the bridge's six
importers; after the move, nobody outside `Epaxos/`. A challenge export of epaxos: as vr's (the
coordinator's call).

## 7. Risks and open questions

Risks:
- **The literal facts in the registration exchange**: `Interface/Registry.lean` and `NetRpc/*` decide
  the master's `Sprintf("%s:%d", ip, port)` of each registration against the literal list; over `d`
  this needs the round trip on `AddrOk` addresses and injectivity of `(host, port)` on the
  replicas' addresses (from distinctness). Shared with swiftpaxos (its `master/Addr.lean`).
- **The wildcard listener**: today `":7501"` and the start's `lisUnset ":7501"` are literals; over
  `d` the listener string is `":" ++ decimal (port d.master)` and `hdisj` comes from `portAlone`.
- **The client count in the start**: today ten literal client shares; `List.range m` in big
  separating conjunctions (vr's start did the same).
- **The part move's build**: the whole tree rebuilds; do it first, alone, after the bridge.

Open questions for the lead:
- **Q1. `NReplicas = 5`**, exactly, is the proof's (the model and the handlers fix 5: 1236 lines in
  123 files). The code runs other odd N ≥ 3 (the experiment, §1; N = 1 makes no progress). Options:
  (a) keep 5 (this plan; `WellFormed` checks `len(d.Replicas) == 5`; one constant to relax later);
  (b) generalize the proof to every odd N ≥ 3: `nR`/`nRep` a parameter, the quorum arithmetic
  (`sdiv N 2`, `2F-1` with `F = (N-1)/2`) over it, the slices of length N; the Model (31k lines in 45
  files with N = 5 facts) is the bulk: a large, separate item, sized at several thousand lines. If
  (b), `WellFormed` becomes `N odd ∧ 3 ≤ N ≤ MaxReplicas` (or `1 ≤ N`: the theorem would hold at
  N = 1 too, with nothing answered). The code's precondition is `N = 2F+1`: with the driver's
  `F = (N-1)/2`, an even N gives fast quorums of `N - 2` replicas, two of which need not intersect,
  outside what EPaxos's fast path is correct for (a nonissue candidate for `nonissues/`, not filed:
  the driver, not the fork, chooses `F`; not demonstrated, §1).
- **Q2. `MaxClients = 2^31 - 1`** is the code's (`int32` client id, remote's `Check` spec); today's
  proofs fix 10 clients in the driver's specs only. If phase 2 finds a proof bound below it (none is
  visible: the model's per-key state does not grow with clients, the replicas keep no per-client
  table that the reply path reads), it becomes the proof's, as vr's `MaxClients`.
- **Q3. The wildcard rule** (`portAlone` for the master): swiftpaxos's Q2, the same decision (accept
  the model bound, or the net extension's per-machine addresses, option (b) there).
- **Q4. `Gen`'s values** stay `"v<c mod 10><d>"` (not distinct between clients `c` and `c + 10`), as
  swiftpaxos's: fine for porcupine and the model; distinct values (vr's `"v<c>-<r>"`) would change
  `Gen`'s proof and the scan's fixed-length rationale. Keep?
- **Q5. Names**: `epaxos_robust`, `epaxos_dist`, project `epaxos` (was `dsv-epaxos`), collection
  `epaxos.txt`, part `Epaxos/` (the round's), with the Lean namespace still the Go module path's
  (`github_com.imdea_software.swiftpaxos_epaxos`, from `github.com/imdea-software/swiftpaxos-epaxos`).
- **Q6. `etc/dsv-epaxos/port.py`** (the lab port's one-off script, names the kit's layout): keep as
  history, or delete with the kit file?
- **Q7. The bridge move's reach into other kits' statements**: moving `Bridge.lean` to Net edits the
  header comments of the kitgen statements of craq, gryff and quepaxa (they name
  `robust_of_distProtoLisRB*` and, for gryff and quepaxa, the old path), through their `etc/dsv/*.py`
  and kitgen. Do it with the move (comments only, no `Prop` changes), or leave the stale paths until
  each converts (the proofs' imports must change either way)?

## 8. Phase 2

### Step A: the part move (done 2026-12-01, helper h29 of i76)

Branch `epaxos-plain-a/2026-12-01`. `lake build Epaxos` on the VM: 3601 jobs, no error; `etc/gen-init.py
--check`, `etc/gen-driver-boottable.py --check`, `etc/goose.py --check --project epaxos`, `etc/tier-check.py
--check`, `etc/dsv/kitgen.py --check` pass.

- **Moved**: the fork's and the driver's translation (regenerated from phase 1's driver: the 17 `cmd`
  packages gone) and its proofs, `Dsverify/{Code,GeneratedProof,Spec,Proof}/github_com/imdea_software/
  swiftpaxos_epaxos` to `Epaxos/` (modules `Dsverify.*` to `Epaxos.*`); gods, `Bounds`, `IntnPos`,
  `DistBridgeLis` were already common homes. The part's registrations module
  `Epaxos/Proof/runtime/PkgInitDsv.lean` (generated).
- **Plumbing**: `etc/goose.py` project `epaxos` (`etc/dsv/epaxos.py` deleted); gen-init's `PLAIN_PARTS`
  entry `epaxos` (`epaxos_special`, the kit's `special` unchanged; programs: `epaxosnet`'s
  `PkgTable.lean`); `etc/gen-driver-boottable.py`'s `epaxos` (owned `epaxosnet`, `master`, net/rpc,
  net/http, `g_off_le`, `wfx` net/rpc and net/http; the table's `KitG` is now `BootG`); lakefile
  `Epaxos` (in `defaultTargets`); `etc/tcb-collections/epaxos.txt` (was `dsv-epaxos.txt`, roots
  `^Epaxos/Proof/...`, axioms unchanged); `examples/dsverify/epaxos/go.mod` requires `models.lab`;
  `etc/gates.sh` runs `rpcgen.py --check` of `examples/epaxosnet/rpc.toml`; `etc/exit-allow.txt`'s
  reasons name `epaxosnet.go`; CLAUDE.md's layout bullet.
- **Deleted**: the kit's statement (`epaxos_remote_robust`), `TopLevelRobustness`, `TopLevelDefs`,
  `TopLevelWitness`, `Mains`, `BootCmdsLinked`, the commands' `cmd/<n>/{Base,Init,InitLinked,PkgTable}`.
  `Addrs.lean` stays (hand-written now) until step B's deployment class replaces it.
- **Set aside** (`old/epaxos-driver/`, its README says why): `OpProof` (`Op(reps, c, x)`), `ServeDefs`
  (`serve` gone) and their importers `ServeHelpers`, `ServeReplica`, `ServerSpecs`, `ServerProof`,
  `ClientProof`, `Link`, and `KitSpecs` (the old `Client(c)`/`Orch()` specs). `BootLinked` builds
  unchanged (`epaxosnet`'s initializer order is the old one).

### B1: the statement, the deployment's functions, `EpCfg` (done 2026-12-01, helper h29 of i76)

Same branch. All in `Epaxos/{Spec,Proof}/github_com/imdea_software/swiftpaxos_epaxos/examples/epaxosnet/`:

- **The statement** `Spec/.../TopLevelRobustness.lean`: §3's draft, compiled as written
  (`epaxos_dist.{Deployment,deploymentLit,machines}`, `epaxos_robust.spec`).
- **Defs** `DeployDefs.lean`: `hostB` (Go's `host`: the last colon's prefix), `hostOf` (the first's:
  equal on a valid address, `AddrFacts.hostB_addrOk`), `portNat`, `rpcAddrOf`, `itoaB` (`itoaB_eq`:
  `fmt.decimalNat`), the lists `addrs` (Go's `Addrs()`: master, replicas, clients), `rpcAddrs`,
  `allAddrs`; **`Deployment.WF`** (`nr_eq` 5, `nc_pos`, `nc_le` 2^31 - 1, `nodup`, `ok`, `alone`: no
  address but the master's has its port), decidable. `AddrFacts.lean`: swiftpaxos's, with the master's
  wildcard (`WF.port_alone`, `WF.lisAccepts_wild`) and `hostB_addrOk`.
- **Specs and proofs**: `AddrOk`, `decimal`, `portAlone` (swiftpaxos's, the same Go), `host`, `itoa`
  (the kit's), `port` (new: the loop down to the colon, then `decimal`), `RPCAddr` (`host`, `port`,
  `itoa`), `Deployment.Addrs`, `WellFormed` (`RET #(decide D.WF)`); `DeployRepr` (`v.Master' =
  D.master`, the two slices read-only), `DeploymentLit` (`wp_deploymentLit`).
- **`EpCfg.lean`** (class `EpCfg`: `cfgD`, `cfgWF`), under the names `Addrs.lean` gave (deleted):
  `serverAddrs`, `replicaAddrs`, `replicaNodes` (still `[2..6]`: five replicas), `masterAddr`,
  `peerAddrOf`, `replicaIp`, `portOf`, `rpcAddrOf` (as the master forms it, `Sprintf("%s:%d", ip,
  port+1000)`), `replicaRpcAddrs`, `masterPort`, `masterLis`, `epClientAddrs`, `epStartAddrs`,
  `epAddrs`; the facts the literals gave: `peerAddrOf_fmt`, `peerAddrOf_inj`, `replicaAddrs_eq`,
  `rpcAddrOf_eq_dist` (the driver's `RPCAddr`), `*_ok`, `replicaAddrs_nodup`,
  `masterAddr_not_replicaRpc`, `masterLis_ok`/`_master`/`_alone`, `wild_not_replicaRpc`,
  `replicaIp_length`. `[EpCfg]` was added to the GF sections of `Interface/Client.lean`'s importers
  (125 modules; `BootLinked`/`RpcBoot` without it); literal facts replaced in `Registry`,
  `NetRpc/{Methods,Calls}`, `master/{Defs,Run,RunLoop,Register}`, `epaxos/New`, `replica/{New,Core}`
  (`hL5` from `cfg_nr`), `Interface/Replica`, `Start` (`epAddrs_nodup`/`_ok`, `epLas_disj` from `WF`).

### B2: the driver proofs and the top level (done 2026-12-01, helper h29 of i76)

Same branch. `lake build Epaxos Dsverify` on the VM: 8251 jobs, no error, no `sorry`; **`epaxos_robust`
proved**, `#print axioms`: Lean's three, `context.WithCancel.wp_proofValBg`, `context.WithValue.wp_proofPtr`,
`net.http.wp_init_first`, `net.http.wp_initialize'`; `etc/tcb-report.py --collection
etc/tcb-collections/epaxos.txt --check` matches (4 axioms, 0 sorries, 1 opaque). `old/epaxos-driver/` is
empty and deleted.

- **Entry specs** `Spec/.../epaxosnet/{Orch,Client,Master,Replica}.lean` (`spec` on `EpCfg.cfgD` from
  the machine's share and `deployRepr v EpCfg.cfgD`; `specBad` on `¬ D.WF`, or an index `≥` the count);
  `EntryBad.lean` (the four `wp_proofBad`, from `WellFormed.spec`).
- **The client side** (`ClientProof.lean`): `Orch.wp_proof` (`remote.Check` at `d.Clients` itself,
  read-only, `nc < 2^31`, `ops ≤ 2`), `Client.wp_proof` (`Op` on `d.Replicas`, `start(len(reps))`); no
  client bound (Q2: none was needed; `Op`'s old `c < 10` was unused). `OpProof.lean`: `Op(reps, c, x)` at
  `reps[c mod 5]` (`opAddr_get`).
- **The servers** (`ServerProof.lean`, was `ServerProof`+`ServeReplica`): `Master.wp_proof` (`port(d.Master)`
  = `masterPort`, `master.New(5, masterPort, …)`), `Replica.wp_proof` (`d.Replicas[i]`: `host`, `port`,
  `register`, `epaxos.New` with `(5-1)/2`, `RPCAddr(a) = rpcAddrOf (i + 2)`); `ServeDefs`/`ServeHelpers`
  (`digit`, `nodeConfig`), `ServerSpecs` (`serverRes`).
- **Linking**: `Link.lean` (the deployment functions `wp_WellFormed` etc., `wp_Master`, `wp_Replica`,
  `wp_Client`, `wp_Orch`, `wp_*_bad`); `ProgsLinked.lean` (vr's/swiftpaxos's: the four programs,
  `machines_getElem?`, the shares `orchMach`, `clientPers`, `srvShare`, `epPs`, `epPs_split`, `wp_boot`
  = `boot_epaxosnet` at the package table, `wp_*Prog`, `wp_*Prog_bad`); `TopLevelRobustness.lean`
  (`by_cases d.WF`: `EpCfg := ⟨d, hD⟩`, `robust_of_distProtoLisRBTT` at `epAddrs` and `[masterLis]`,
  `ep_start`, remote's map, protocols and pending library; malformed: the bridge at no address).

Left (not this step's): Q6 (`etc/dsv-epaxos/port.py`, untouched), the bridge docstrings of the other kits
(Q7), and a challenge export of epaxos (the coordinator's call).

## 9. The replica range: every F the code supports (2026-12-01, helper h48 of i76)

Upamanyu's request (#76, comment 7327061144): `epaxos_robust` for every F (N = 2F+1) the code supports,
not only F = 2. This section is the range, with its evidence, and the plan; nothing Lean is changed yet.
Go experiments: `/shared/tmp/zeldovich-proving-3/i76/h48/` (`fork/epaxos/h48_f0_test.go`,
`h48_f1_test.go` over the fork's `cluster_test.go` harness; `upstream-swiftpaxos/` is upstream at
`35c6936` with that harness ported).

### 9.1 The range: 0 ≤ F ≤ 2^30 - 1 (N odd, 1 ≤ N ≤ 2^31 - 1)

**Upper end: the int32 replica id, nothing narrower.** No fixed-width field carries N or a replica id
below int32: replica ids are `int32` (`replica/replica.go:70` `Id: int32(id)`, every message's
`LeaderId`/`Replica`/`AcceptorId`), the code loops `for q := int32(0); q < int32(r.N)`
(`epaxos/epaxos.go:448,634`, `exec.go:76`, `replica/sender.go:150`), so N ≤ 2^31 - 1, odd: N = 2^31 - 1,
F = 2^30 - 1. Checked and not narrower: the dependency vectors and `CommittedDeps` are varint-length
slices of int32 (`epaxos/defs.go:200-257`, no maximum); the peer handshake is a 4-byte little-endian
`uint32` compared with `uint32(r.N)` (`replica/replica.go:421,431`); ballots are int32 with the next
one computed in int64 and checked (`nextBallot`, `epaxos.go:513-519`: for N > 2^30 an instance has no
recovery ballot, a liveness gap only); `int8`/`uint8` fields are statuses and RPC codes, `uint16` a
string length (`state/state.go:230`), none a count of replicas; `MAX_INSTANCE` (`epaxos.go:17`) is a
row's capacity (80 MiB of pointers per row, N rows per replica: memory, not width); the master
(`master/master.go:41-54`) sizes its lists by N; no bitmap or constant-size array is indexed by
replica. The handshake's peer/client test (`serveConn`) would take a client's stream for a peer when
N > 256 and its first `CommandId` has a low byte ≠ 0, but the deployment's client always sends
`CommandId: 0` (`examples/epaxosnet/epaxosnet.go:112`, prefix `00 00 00 00`, id 0, never above
`r.Id`): no cap for the verified deployment.

**Lower end: F = 0 (N = 1) is safe, with no progress.** `fastQuorumReplies()` is -1 (`epaxos.go:615`)
but every commit decision is in a reply handler (`handlePreAcceptReply`, `handleAcceptReply`,
`handlePrepareReply`, `handleTryPreAcceptReply`), and a lone replica sends nothing: `bcastPreAccept`,
`bcastAccept`, `bcastPrepare`, `bcastTryPreAccept` loop over the N - 1 = 0 peers (`:559-576,591-608,
634,662-668`), and no handler replies to itself. So proposals stay PREACCEPTED, recovery
(`startRecoveryForInstance`, every `COMMIT_GRACE_PERIOD`) records its own `PrepareReply` and waits
for others' (`:1393`: `SlowQuorumSize` is checked only on a received reply), nothing commits, nothing
executes, no client is answered (they time out: `AttemptMs`). No panic, no index out of range (the
slices of length N - 1 = 0, `replica.go:378`, are never indexed). Test `TestH48N1` (propose three
commands, recover three instances, settle, execute): no message sent, nothing committed, agreement
and deps checks pass; the same test passes on upstream's code. **In the range.** No `issues/` or
`nonissues/` entry (a liveness gap of a configuration that cannot make progress by design).

**Upstream** (imdea-software/swiftpaxos `35c6936`) neither states nor enforces N = 2F+1: its README and
`aws.conf` (5 replicas) say nothing about parity, and its launcher computes `f := (len(c.ReplicaAddrs) -
1) / 2` for any replica count (`run.go:30`) with thrifty on (`epaxos/epaxos.go:136`). The even-N test,
with the harness ported to upstream's package, fails there at N = 4 as on the fork (upstream's fast
quorum is `F + (F+1)/2`, the fork's `2F`: at N = 4 both are 2), and with replicas 1 and 3 executing
before the other commit reaches them the two puts execute in different orders (key 1 ends `b` at
replicas 0 and 1, `a` at 2 and 3): moved to `issues/epaxos-even-replicas-disjoint-fast-quorums.md`
(2026-12-01, helper h51), its test run on upstream's code.

**`WellFormed`**: `n%2 == 1 && n <= MaxReplicas` with `MaxReplicas = 1<<31 - 1` (N = 1 included);
the header says why even N is excluded (outside N = 2F+1, the disjoint-fast-quorum example).

### 9.2 What the code does differently across the range

- **F = 0 (N = 1)**: nothing (above).
- **F = 1 (N = 3)**: `handlePreAcceptReply` skips the equality check (`epaxos.go:1013`, `r.N <= 3 &&
  r.Thrifty`; thrifty is always on, `replica.New(..., true, ...)`, `epaxos.go:155`). **The skip is
  inert**: the leader decides at its first counted reply (`2F - 1 = 1`; and `N/2 = 1`, so the slow
  path starts there too when the fast one is excluded), and at that reply its bookkeeping's `ballot`
  is -1 (`newLeaderBookkeeping`, `:1714`), below the reply's `VBallot` (the initial ballot, ≥ 0), so
  `lb` takes the reply's attributes (`:1003-1008`) and `mergeAttributes` merges the reply with itself:
  `allEqual` would be true there anyway. The fast-committed value is the replier's pre-accepted
  value, the case `fastReplies` with one reply already describes. Tested: `TestH48N3MergedIsReply`
  (the leader's deps `[-1 -1 -1]`, the replier's `[-1 0 -1]`, fast-committed `[-1 0 -1]`), and with
  the skip deleted from the code this test and the fork's whole `epaxos` test suite (mostly N = 5) still pass.
- **F = 2, 3 (N = 5, 7)**: the proved path.
- **F ≥ 4 (N ≥ 9)**: `allCommitted` (`:1025-1036`): the leader keeps `lb.committedDeps` (the maximum of
  the replies' `CommittedDeps` and its own `CommittedUpTo`) and takes the fast path only if every row
  of `inst.Deps` (its own Phase-1 deps) is committed there. A conjunct of the fast path's
  precondition: it only removes fast commits, and moves the slow path earlier (`slowQuorum`'s
  `!precondition`, `:1049`), so the leader may Accept at the initial ballot a value `v` that `2F - 1`
  identical replies also make fast-choosable.

### 9.3 The plan, in order

**Step 1, F = 2, 3: the replica count a parameter (the bulk).** Today `nR := 5`, `fR := 2`
(`Model/State.lean:71,73`) and `nRep := 5` (`Interface/Net.lean:62`).
- A class `EpN` in `Model/State.lean` (`n f : Nat`, `n = 2 * f + 1`, `n < 2 ^ 31`), `nR`, `fR`, `nRep`
  its fields (pure tier: the Model does not import the deployment); `EpCfg` gives the instance from
  `d.Replicas.length` (`WellFormed`). `variable [EpN]` in every module that names them, transitively
  (about 200 files, one line each: a script).
- The proofs that compute with 5: by grep, about 550-700 lines in 60-65 files (the earlier count, 530
  in 75, is the same order): `replica/ClosestPeers.lean` (86: `R5`, `List.range 5`, `decide`d nodup and
  lengths), `epaxos/BcastOthers.lean` (44: `cyc_step` etc. `unfold nR` then `decide`/`omega` on
  `% 5`), `replica/{ServeConn,Dial,New,Connect,ReplicaListener,Beacon,WaitPeers}` (~120: the
  handshake's `id < 5`, slices of length 5), `epaxos/{New,StartPhase1,Attributes,Bcast,Ballot,
  HandlePrepareReply,ExecuteCommandsProof,Strongconnect,...}` (~190), `master/{Defs,RunLoop,Register,
  New}` (~70: `master.New(5, ...)`), `Model/Proof/{HDecide,Decide,Safe,HAcceptReply,HRecover,HPARSlow,
  HPARFast,...}` (~110: `simp [nR]; omega`, `c = 0 ∨ ... ∨ c = 4` enumerations), driver (~40). Each
  becomes the general lemma (`List.nodup_range`, `Nat.mod_lt`, `word` with `nR < 2 ^ 31`); the loops
  are already proved by invariants, not unrolled (checked: `replica/New.lean`'s `List.replicate (5 - k)`),
  and the fast-path blocking set `2 ≤ B.length` (`fastBlocked`, `InvDefs.lean:537`) is `N - 2F + 1`,
  2 for every odd N: unchanged.
- The Go: `WellFormed` (9.1), `Gen`'s `NReplicas` (its only other use: gets for the first five
  clients) a constant of its own; regenerate (`etc/goose.py --project epaxos`).
- The driver and top level: `WellFormed`'s proof, `Start.lean` over `List.range n` replica shares
  (the clients already are), `ServerProof` (`(n-1)/2`, `master.New(n, ...)`), `OpProof`
  (`reps[c mod n]`), `Interface/Registry` (`replicaNodes` = 2..n+1).
- Estimate: 1.5-3k lines changed (rewriting a `decide` takes more lines than it had), 4-6 helper-days,
  three or four whole-part rebuilds (the Model's 31k lines are the critical path). Risk: hidden uses of
  5 behind `decide` on goals that do not mention `nR` by name (found only by building); word bounds
  that were closed by computation now need `nR < 2 ^ 31` threaded in.

**Step 2, F = 1 (N = 3): small, after step 1.** The model's `hPreAcceptReply` (`State.lean:657-697`)
gets the Go's branch (`nR ≤ 3`: `allEqual` unchanged); `HandlePreAcceptReply.lean:471` (today
`decide (5 ≤ 3) = false`) proves both branches (+50-100). The invariant: at N = 3 a PREACCEPTED
bookkeeping at the initial ballot has counted no reply (`preAcceptOKs = 0`: the first one decides,
fast or slow), and at phase 1's start `lb.ballot = -1` (likely already in `Inv.lbInv`, `InvDefs.lean:342`),
so `lbInv`'s `allEqual = true → m.seq = lb.seq ∧ m.deps = lb.deps` holds at the counted reply by the
`VBallot` replacement; `fast_agree` (`FastPath.lean`) is unchanged (its `Q` has one reply). Estimate
200-500 lines, 1 day. Risk: low; the argument is the test above, not a new safety argument (the
earlier "1-2k lines, uncertain" assumed merged attributes had to be justified; they never differ from
the reply's).

**Step 3, F ≥ 4 (N ≥ 9): the `allCommitted` step.** Model: `lb.committedDeps` (the field exists in the
model's `LeaderBookkeeping`, `State.lean:41`, unread today) updated by the reply's `committedDeps` and
`CommittedUpTo`, and `allCommitted` in the precondition when `nR > 7`. Code proof: the loop over N
(three conditionals, writes of `lb.committedDeps[q]`) in `HandlePreAcceptReply.lean`, with the
lengths of `pareply.CommittedDeps`, `lb.committedDeps`, `inst.Deps` and `CommittedUpTo` equal to N
(a message invariant like `reportDeps`, for `PreAcceptReply.committedDeps`) (+200-400). Invariant:
`accInit` (`AuxDefs.lean`: an Accept at the initial ballot ⇒ `∀ w, fastBlocked x w`) weakens to
`∀ w ≠ v` (as `safeAcc` already is above the initial ballot); `HPARSlow` establishes it in the new case
(identical replies, `allCommitted` false) from the counted replies, at least `N/2 = F ≥ 2` replicas
that pre-accepted `v` and so (`paUnique`) no `w ≠ v`, a blocking set; `fast_agree` uses it with
`u = v` allowed. The 44 uses of `accInit`/`fastBlocked` over 20 files are mostly framing. Estimate
500-900 lines, 2-3 days. Risk: medium (an invariant change under the whole Model's frame lemmas).

**Step 4, F = 0 (N = 1).** `fastReplies` (`InvDefs.lean:150`) needs `2 * fR - 1 ≤ Q.length` with
Nat subtraction, vacuous at fR = 0 (every value would be "fast-choosable" with no reply): add the
floor `1 ≤ Q.length` (the fast path runs in a reply handler; same meaning for F ≥ 1), and write the
model's threshold as Go's int (`2F - 1 = -1`) in `hPreAcceptReply` and the bcast's `need`. Then every
reply-handler step is vacuous at N = 1 (no message has a sender other than its receiver; an invariant
the Model has or gets), and the lemmas that assume two distinct peers get an `nR = 1` case. Estimate
200-500 lines, 1 day. Risk: low-medium (hidden `3 ≤ nR` assumptions). It can go with step 2 (both
touch the fast path's definitions).

**Total**: about 2.5-5k lines changed, 8-11 helper-days, steps 1, 2+4, 3 in that order (each lands on
its own: after step 1 `WellFormed` takes `N ∈ {5, 7}`; after step 2+4 `N ∈ {1, 3, 5, 7}`; after step 3
every odd N ≤ 2^31 - 1). Cross-cutting checks for every step: thread accounting (a replica runs N - 1
peer listeners; `Robust`'s bound is per run, `rpcThreadBound`, but any per-replica token
preallocation must become N-dependent) and the top-level statement's header (the range, the even-N
exclusion).

### 9.4 Step 1 progress (2026-12-01, helpers h53 and h59 of i76; branch `epaxos-f/2026-12-01`): done

Done:
- **The replica count a parameter.** `Model/State.lean`: class `EpN` (`n f`, `n = 2f + 1`, `2 ≤ f ≤ 3`);
  `nR`, `fR` its fields, `@[irreducible]` (a term `W64 nR` must stay stuck at `nR`: unfolding into the
  instance made `omega`/`word` time out); facts `nR_eq`, `fR_ge/le`, `nR_ge/le`, `nR_cases` (`nR = 5 ∨
  nR = 7`, for arithmetic with `nR` as a divisor: `makeBallotZ`, `srem`, `sdiv`), the tactic `ep_n`;
  general list lemmas `cyc_nodup`, `cyc_peers`, `List.length_range_filter_ne`. `nRep` is `abbrev nR`
  (`Interface/Net.lean`, with `sintZ_nR` etc. for `rw`). `EpCfg` takes `[EpN]` and `cfg_n :
  cfgD.replicas.length = nR`; `epNOf d hD` the instance of a well-formed deployment (the top level makes
  both). `variable [EpN]` by script in every module reaching `State` or `EpCfg` (199).
- **The Model, generalized and building** (`lake build ...Model.Inv`): the counting arguments rewritten for
  any `F`: `ar_chosen` over all counted acceptors (a majority `i :: Q`, not `[i, a1, a2]`), `safe_sub56`'s
  "at most `N/2 - 1` reporters pre-accepted `w`" (was "at most one"), the slow path's `slow_wit`/`slow_sup`
  over all counted replies, `slow_fb` from `preAcceptsSent ≤ 2F - 2`, the recovery's sub-case 3 witnesses
  and command majorities over the whole report list, `ctx_arOk`'s committed-acceptor case by the earlier
  replier's own majority (the old three-replica intersection holds only at N = 5). `G1Replay` keeps a
  local N = 5 instance (a concrete schedule).
- **Go**: `WellFormed` takes odd `N`, `MinReplicas = 5 ≤ N ≤ MaxReplicas = 7`; `GetClients` (5) for
  `Gen`; tests over 5 and 7 replicas (`TestWellFormed` sweeps 0..12; `TestDeployment` 6 runs, porcupine
  `Ok`, 56 answered); retranslated. Lean `Deployment.WF` (`nr_odd`, `nr_ge`, `nr_le`), `WellFormed.wp_proof`
  over the five checks (checked).
- **The Iris proofs**, 5 → `nR` (lengths, loops, `W64 nR`, `F` field `W64 fR`, `FastQuorumSize`/
  `SlowQuorumSize`/`fastQuorumReplies` specs `F + (F+1)/2`, `(N+1)/2`, `2F - 1`): master (all checked but
  `RunLoop`, whose proof now needs more heartbeats: set to 0 for the check), replica (`New`, `ServeConn`,
  `Dial`, `Beacon`, `Stream`, `SendMsg`, `Quorum`, `Connect`, `ReplicaListener`, `ClosestPeers`'s pure part
  over `R5 := range nR`), epaxos (`Bcast`, `BcastOthers`, `BcastKeep`, `Ballot`, `New`, `StartPhase1`,
  `Strongconnect`, `OutsWfProof`, `HandleCommit`, `HandleAcceptReply`, `HandlePreAccept(Reply)`,
  `HandlePrepareReply`, `HandlersLink`, `ExecuteCommandsProof`, `Attributes`), driver (`OpDefs`/`OpProof`
  `reps[c mod N]`, `ClientProof`, `ServerProof` `(N-1)/2`, `ProgsLinked`, `TopLevelRobustness`), the
  statement's header (N ∈ {5, 7}, why odd, the even-N issue).
- Merged `lean` (f07ca98ee5) and switched to `scw.AddrOk` (epaxos keeps `decimal` for `port`).

Left (last full build: errors in `ClosestPeers` (Iris part: `if` conditions with `sint.Z (W64 nR)` to
normalize by `sintZ_nR`, two heartbeat timeouts), `replica/New`, `ExecuteCommandsProof`, `ServeConn`
(heartbeats), `OpProof`, `epaxos/New` (the `replica.New` call), `Ballot` (the `wp_join` after `hn0b`),
and whatever they block downstream: `HandlersLink`/`Results`, the driver's `Start`/`ProgsLinked`/top level).
The recurring fixes: after `wp_slice_make2 (W64 nR)`, `rw [sintNat_nR]`; after `wp_if_destruct`,
`simp only [sintZ_nR] at Hif`; `have := nR_le` before `word` on small words; per-theorem heartbeats.
Then: `etc/tcb-report.py --collection etc/tcb-collections/epaxos.txt --check`, tier-check, gates.

Finished (h59): `lake build Epaxos` green, `#print axioms epaxos_robust` unchanged (Lean's three, the two
context axioms, Net's two net/http initializer axioms), `etc/tcb-report.py --collection
etc/tcb-collections/epaxos.txt --check` and `etc/tier-check.py --check` pass, no `sorry`, no axiom; lean
merged. What the last proofs needed, besides the recipe above:
- `replica.New.spec` passes `W64 fR` (it said `W64 2`); `epaxos.New`, `replica/New` (the `% N`'s
  divide-by-zero `if` on `sint.Z (W64 nR) = 0`, also in `Ballot`'s `makeBallot`: `rw [sintZ_nR, if_neg]`
  then `wp_auto`), `RecHelpers` (`newNilDeps` over `W64 nR`).
- `handlePreAcceptReply`'s `if r.N > 7` (`allCommitted`'s loop): `wp_auto` no longer decides it; the
  condition is rewritten to `false` by `nR_not_gt7` before the join (step 3 replaces this with the loop).
- Recovery's sub-case 3 (`HandlePrepareReply`): the threshold `N/2` (`sint.Z (sdiv (W64 N) 2) = N/2` by
  `nR_cases`), was the literal 2.
- `word` and `omega` over a large Iris context are much costlier with the symbolic `nR` than with 5 (a
  `word` in `master/RunLoop`'s ping loops ran one compile to 377 GB under `maxHeartbeats 0`): the loop
  bounds there, in `ClosestPeers`, `ServeConn`, `WaitPeers`, `ServerProof` are by small lemmas
  (`toNat_lt_of_lt'`, `lt_of_toNat_lt'`, `succ_bounds`, `cp_len_eq_of_toNat`, `w64_small_sint`, ...) instead.
  Heartbeats: `RunLoop` 6.4M (was 3.2M at N = 5; `0` removed), `ComputeClosestPeers` 4M, `serveConn` 2M.
  `word` also failed with "unknown free variable" on goals with `model.nR` in `ServerProof`/`OpProof`
  (closed by `rcases nR_cases` and literal `word`, or the lemmas).
- After an earlier error in the same declaration, `wp_if_destruct` leaves `Hif` as `#(decide p) = #true`
  (not `p`): a cascade, not a new failure; fix the first error.

### 9.5 Steps 2 and 4 attempt (2026-12-02, helper h68 of i76; branch `epaxos-f2/2026-12-02`): stopped, WIP

*Addendum (landed 2026-12-02 by helper h93 of i76, text only): §9.5-§9.7 are notes of branch
`epaxos-f2/2026-12-02`, whose Lean (the WIP below) is not on `lean`; `lean`'s Epaxos part is step 1's
(§9.4: N ∈ {5, 7}). §9.8 is upstream's own N = 3 recovery bug.*

Not done; the branch's head commit is WIP and does not build. Step 2 (N = 3) is larger than §9.3
says: at N = 3 the **first** counted reply decides (fast or slow), and the Model's fast/slow-path
proofs (and recovery sub-case 3) assumed at least two counted replies or `N/2 ≥ 2` reporters.

Done in the WIP (builds up to the items below): `EpN` with `f ≤ 3` only (`nR_ge : 1 ≤ nR`,
`nR_cases`/`fR_cases` four-way, `ep_n` without `fR_ge`); the model's `hPreAcceptReply` with the
Go's `r.N <= 3 && r.Thrifty` branch (`allEqual` unchanged at `nR ≤ 3`); `InvPM.paOne` (at `N ≤ 3`
a pre-accepting bookkeeping has counted no reply; proved in every step, `par_one` in the counting
branch) so `par_common` is unchanged; `fastReplies`'s floor (`max 1 (2F - 1) ≤ |Q|`; `meet_fast`,
`fast_agree` take it); `fastQuorumReplies`'s spec `W64 (2F - 1 : Int)`; `nonleaders` now "the
leader reported, or ≥ 2 non-leader reporters" with `three_le_of_nonleader` (sub-case 5/6 at N = 1, 3);
`HandlePreAcceptReply.lean`'s both branches (`parLb4_fields` over the stored `aeN`; not yet
checked); Go `MinReplicas = 1`, Lean `minReplicas = 1`, the statement header; the tests
(`EPAXOSNET_REPLICAS`; N = 1 expects no answers): `TestDeployment` passes at N = 3 (3 runs, 36
answered, porcupine Ok) and N = 1 (3 runs, 0 answered, porcupine Ok, no machine ended).

Open, each a new argument (not framing):
- **Recovery sub-case 3 at N = 3** (`Decide.safe_sub3`): `N/2 = 1` agreeing non-leader report, so
  the blocking set for `w ≠ v` (two non-leaders) needs the other reporter to have no pre-accept
  vote at the initial ballot: true only by thrifty (the initial-ballot PreAccept goes to `2F - 1 = 1`
  peer). Needs a persistent bound `(S.paRcpt x).length ≤ 2F - 1` (an `InvPM` field; `paSent` gives it
  only while the leader's bookkeeping is at the initial ballot; `Aux.paRecipients` states it but is
  unused). Without thrifty this case would be unsafe at N = 3 (two different replies, the leader
  fast-commits one, recovery picks the other).
- **The first-reply fast and slow paths** (`HPARFast` `kst1`, `HPARSlow` `hst5`, `c_stEq` needs a
  counted reply before): the bookkeeping has just taken the reply's ballot, attributes and
  **status** (`parLb2`). Fast path (initial ballot): the reply's status is PA or committed (not
  ACCEPTED, `par_not_acc`). Slow path (above the initial ballot): the reply may be ACCEPTED or
  committed, and the leader then Accepts `(lb.cmds, reply's seq, reply's deps)`: the Phase 1's
  commands with another vote's attributes, a path N ≥ 5 never takes (there the bookkeeping stops
  pre-accepting and waits). Proving it safe needs that vote's commands to equal `lb.cmds` (at N = 3 an
  Accept at `a` follows pre-accept votes of a majority at `a`, so `cmdSafe` of the Phase 1 at `b > a`
  should give it) and the witness/support obligations (`slow_wit`, `slow_sup`) for that value.
- Smaller: `FastPath.lean:102`, `HPARSlow.lean:191,192,304` (arithmetic at small N), then whatever
  the build reaches past `HPARFast`/`HPARSlow` (the Iris side, the driver, `WellFormed.lean`).

Estimate for the open part: 800-1500 lines, 2-4 helper-days; step 4 (N = 1) looks small once step 2
builds (the reply handlers are vacuous: no message has a sender other than its receiver).

### 9.6 The N = 3 argument on paper (2026-12-02, helper h71 of i76): blocked, the ballot invariants are false at N = 3

Written before building, as §9.5 asked; it found that the third open case is not a missing argument
but a state the invariant excludes and the code reaches. Nothing Lean was changed (the branch is
still h68's WIP, `Decide.lean:390` the first error, `lake build Epaxos`, 2026-12-02).

Notation: N = 3, F = 1, leader `L = x.q`, the two others `a`, `z`; `2F - 1 = N/2 = 1`: the fast and
slow paths decide on the first counted reply, the recovery on two reports (its own and one).

**(1) Recovery sub-case 3 (`Decide.safe_sub3`): sound, needs one new conjunct.** The reports are
`a`'s and `z`'s (the leader's is excluded by `!lr`); `maxVbal = initBal x`; `a`'s is PA at the initial
ballot with `v`. `safeAcc` at the recovery ballot `n`: (i) `blocked x b w` for `w ≠ v` and real
`b < n`: `a` and `z` both promised `n > b` and neither voted ACCEPTED at `b` (`a`: its report is the
highest vote, PA at the initial ballot, and an ACCEPTED vote at `≥ vballot` would make it ACCEPTED,
`Inv.reports`; `z`: NONE, or PA at the initial ballot, same); (ii) `fastBlocked x w`, `B = [a, z]`:
`a` pre-accepted `v ≠ w` (`paUnique`); `z` reports NONE (no vote before, votes after only `≥ n`, and
it promised `n`: `noPA`'s first disjunct), or PA at the initial ballot with `u`. If `u = v`, as `a`.
If `u ≠ v` the thrifty bound excludes it: both `a` and `z` pre-accepted at the initial ballot, so
both received the initial-ballot PreAccept (`paVoteMsg`, `slow_paRcpt_mem`): `2 ≤ |paRcpt x|`, but
the bound is `2F - 1 = 1`. The bound must hold after the leader left its initial ballot (`!lr` says
nothing about the leader's bookkeeping), so `paSent` (which needs `lastTriedBallot = initBal x`) is
not enough: new conjunct `InvPM.paCap : ∀ x, x.q < nR → (S.paRcpt x).length ≤ 2 * fR - 1`.
Establish/preserve: `propose` (the new instance's `paRcpt = []`, `HPropose.lean`'s `hRx`, others
unchanged); `bcastStep` of the initial-ballot PreAccept (`PMBcast.lean`: the post-state `paSent`,
whose bookkeeping is at the initial ballot while the broadcast is pending); every other step
`paRcpt` does not grow (`RecPhase1.pm_paRcpt_le` for handler steps sending no initial-ballot
PreAccept; `flush` moves the head of the outbox to `sent`, `lose` drops it). Sites: every `InvPM`
construction, the same as h68's `paOne` (`AuxSteps:73`, `HCommit:1126`, `LbCount:589`,
`HRecover:1440`, `RecCommit:657`, `RecAccept:985`, `HAccept:1628`, `HPreAccept:1580`,
`PMFrame:359,427`, `RecPhase1:1164`, `HPropose:1225`, `PMBcast`).

**(2) The fast path on the first reply (`HPARFast`, `kst1`): the PA reply is fine, the committed
reply needs one more fact.** The bookkeeping is pre-accepting at the initial ballot with no counted
reply (`paOne`), `lb.ballot = -1` (`paFresh`); the reply `p` (from `a`) is PA or committed
(`par_not_acc`), and `parLb` takes its ballot, attributes and status (`parLb_upd`; `par_common` must
export this for `preAcceptOKs = 0`, it now gives only the status set).
- PA: `parLb.status = p.status` is PA (not `lb.status`, `kst1`'s claim: PA vs PA_EQ), ballot `p.vballot
  = p.ballot = initBal`; then as today with `Q = [(fr, p)]`, `max 1 (2F - 1) = 1 ≤ |Q|`. `fast_agree`'s
  fast/fast case (`FastPath.lean:102`, `meet_fast`) needs `paCap`: two fast reply sets are both inside
  `paRcpt x` (`paVoteMsg`), `|Qu| + |Qv| ≥ 2 > 1 ≥ |paRcpt x|`, so they meet.
- committed: the leader commits `(lb.cmds, p.seq, p.deps)` at ballot `p.vballot` and sets `inst.bal :=
  p.vballot`. `parCom` gives `a`'s commit at `c ≤ initBal` with those attributes, and
  `commitProp`/`par_propAt_init` give `c = initBal` and the Phase 1's commands, so the value is the
  committed one (`fast_agree`'s `hcomm`). But `inv_commit_new` needs `initBal ≤ p.vballot` (the record's
  `bal` must not drop: `0 ≤ p.vballot ≤ initBal` only, `parSt`), and nothing links a committed record's
  `vbal` to a commit: needs `parCom`'s `c = m.vballot`, hence a record conjunct "a committed record's
  `vbal` is the ballot of one of its replica's commit events" (true at N = 5, 7 as far as checked:
  `hCommit` sets both from `m.ballot`, the fast path's commit is at `lb.ballot = vbal`, the slow and
  recovery commits at `bal = vbal`); with it, `c = initBal` gives `p.vballot = initBal`.

**(3) The slow path on the first reply (`HPARSlow`, `hst5`): the invariant is false at N = 3.** At a
recovery ballot `n` (a Phase 1 from sub-case 5/6), the first reply may report `a`'s ACCEPTED (or
committed) vote at `c < n`; the bookkeeping takes `lb.ballot = c`, and the slow path sets `inst.bal :=
lb.ballot = c` (Go `epaxos.go:1089`, model `hPreAcceptReply`), with `inst.vbal = lastTriedBallot = n`
(its own Phase 1 vote). So `Inv.ballots` (`vbal ≤ bal`; every vote `≤ bal`) and `InvAux.lastLeBal`
(`lastTriedBallot ≤ bal`) fail, and `Sys.blocked` (which reads the current `bal` as the promise) can
become false for a blocking set containing that replica. Reached by a test on the fork (replica 1
accepts at 4 by sub-case 3, replica 2 recovers at 8 by sub-case 5 and gets replica 1's ACCEPTED reply
first: `bal 4 < vbal 8`): `issues/epaxos-three-replicas-slow-path-lowers-promise.md` (a nonissue when
written; §9.7 found the violation). No
disagreement found (the replicas that could still propose between `c` and `n` promised `n` or carry
the copied value), but proving that is a redesign of the ballot conjuncts (a promise that is
`max(bal, lastTriedBallot)` or a ghost "highest promise", and a conjunct on the Accepts in flight at
ballots in `(lb.ballot, lastTriedBallot)` to a replica in this state), under all 31k lines of the
Model. Not the 800-1500 lines of §9.5.

**Options for the lead** (not taken: each changes the plan): (a) `N ∈ {1, 5, 7}`: `WellFormed`
excludes 3 (header: the lowered promise), `EpN` with `f ≠ 1`, h68's N = 3 changes reduced to what
N = 1 needs (§9.3 step 4); (b) a fork fix `inst.bal = lb.lastTriedBallot` in both paths (a code change
of the system under test: needs the user; the fast path's is `lb.ballot = lastTriedBallot` already at
N ≥ 5), then (1) and (2) above; (c) the redesign in (3).

Side result (Go, upstream): with thrifty off, N = 3 recovery diverges from a fast commit, but upstream
cannot turn thrifty off (`epaxos.New` passes `true`; the `thrifty` configuration option is parsed and
never read): `nonissues/epaxos-thrifty-off-three-replicas-recovery-diverges.md`. Noted there too:
upstream's `startRecoveryForInstance` gives its own report the new ballot as `VBallot` (the fork
removed it), so its recovery always prefers the recovering replica's own state.

### 9.7 The lowered promise is a real bug (2026-12-02, helper h88 of i76): option (c) is closed

A schedule at N = 3 (thrifty, FIFO links, no loss, no replica marked dead, recoveries as the executor
starts them) turns the lowered promise into two committed values and divergent stores:
`issues/epaxos-three-replicas-slow-path-lowers-promise.md`, `TestThreeReplicasStaleAcceptAfterLoweredPromise`.
Replica 1 leads 2.0 at `n = 10` with its Phase 1 quorum `{1, 2}` (its own pre-accept at 6 the highest
report, replica 2's ACCEPTED at `c = 5` the first PreAccept reply), so its promise drops to 5; replica 0,
the leader of ballot 6, is in neither of replica 1's quorums, so the Accept at 6 it sent before hearing
of 10 is still on its link and arrives after the drop: replica 1 takes it (6 ≥ 5), and commits it
when its own Accept at 10 is acked (`handleAcceptReply` commits `inst` as it is). §9.6's "the replicas
that could still propose between `c` and `n` promised `n`" fails because the stale leader need not
have talked to the lowered replica: at N = 3 both of the lowered replica's quorums can be the same
peer. No invariant can replace `Inv.ballots`/`InvAux.lastLeBal`: (c) is impossible, the code needs
the fix (b), which on a scratch copy makes the test, the fork's `epaxos` tests and a random explorer
(400k runs: 23 violations before, every one after a lowered promise; none after) pass. Upstream's
three-replica recovery is unsafe without the lowered promise (the explorer: most violating runs have
none), so the schedule is shown on the fork only.

### 9.8 Upstream's own recovery bug, at any N (2026-12-02, helper h93 of i76)

§9.7's explorer broke upstream (imdea-software/swiftpaxos@35c6936) in 40-60% of runs, mostly without
a lowered promise. A minimized violation: `issues/epaxos-own-instance-recovery-loses-put.md`. One put,
no loss, FIFO links. The proposer's executor recovers the proposer's own slow instance twice, and the
proposer executes the put while the other replicas commit an empty command (N = 3) or a no-op (N = 5).
The explorer also finds divergent stores at N = 7. Three upstream defects combine, and each fix alone
makes both tests pass:
- a replica recovers its own instance at the initial ballot (`makeBallot`), so the original Phase 1,
  the recoveries and the Phase 1 a recovery starts all share ballot 0;
- `PrepareReply.Marshal` drops `VBallot`;
- every bookkeeping starts with `preparing = true`, and `handlePrepareReply` does not check that the
  instance is uncommitted.

The fork has none of them (`nextBallot`, `TestPrepareReplyCarriesVBallot`, `startPhase1` clears
`preparing`), so this changes nothing in the proof. Upstream keeps other recovery defects: with these
three and two more fixed on a copy, the explorer still finds violations, which are not analyzed.
