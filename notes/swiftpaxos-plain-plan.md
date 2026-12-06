# swiftpaxos as a plain top-level example (2026-12-01; etcd-grove#76)

Branch `swiftpaxos-plain-h2/2026-12-01` (helper h2 of track i76), off `swiftpaxos-plain/2026-12-01`.
Phase 1 of converting the swiftpaxos kit to vr's form (`notes/vr-plain-plan.md`, its template):
this plan and the Go driver change. Nothing Lean is changed; phase 1 lands nothing (the
translation in the tree is still the kit's until phase 2 regenerates it).

Today: the kit `etc/dsv/swiftpaxos.py`; the kitgen-generated statement
`Dsverify/Spec/github_com/imdea_software/swiftpaxos/examples/swiftnet/TopLevelRobustness.lean`
(`swiftpaxos_remote_robust`: 13 `cmd.*.Assumptions` binders, `go.BasicIntoValInj`, one fixed
deployment `swAddrs`, premise `DistDeploy swAddrs (system σ) g`); the Lean under
`Dsverify/{Spec,Proof}/github_com/imdea_software/swiftpaxos/` (584 files, 152k lines); the Go in
`examples/dsverify/swiftpaxos` (the fork's system packages, unchanged, and our driver
`examples/swiftnet`); history in `notes/dsv-swiftpaxos.md`; trust base
`etc/tcb-collections/dsv-swiftpaxos.txt`.

Decided by coordinator-E (#76, relayed 2026-12-01): **gob is option (a)**: the eight
`encoding/gob` axioms stay named axioms in the conversion (it is about form, not trust); a
hand-written MSync codec (b) is a later, separate trust-reduction item (sized in §7).

## 1. The deployment's bounds (from the Go)

The system: the master (`master.New`, `master.Run`), N replicas (each registers with the master,
then `swift.New`), clients (`client.NewClientLog`, `NewBufferClient`, `Connect`,
`swift.NewClient`). What it and the driver need of the addresses, and so what `WellFormed` checks
(`examples/dsverify/swiftpaxos/examples/swiftnet/deployment.go`):

| check | why | where |
|---|---|---|
| 1 to `MaxReplicas` = 34 replicas | **the code's** (raised from 7 to 30, then to 34, 2026-12-01, etcd-grove#76, §8 "Bounds raised"): every replica and quorum proof is stated for `1 ≤ N ≤ 34` (`QuorumPure.lean`'s `numAQ_eq`: each leader leads exactly `C(N-1, N/2)` fast quorums, `pascal_half_lt`: below `2^31` for `N ≤ 34`, so `NumAQ` fits an int32; `QuorumOkDefs.lean`'s `SameHigherOk` bound from `|h tdiv m * m| ≤ |h|`). The code's hard bound is 34: `int32(len(qs[repId]))`/`int32(len(lqs))` (`replica/quorum.go:266,284`) wrap once `C(N-1, N/2) > 2^31`, at N = 35 (the configuration message carries N in one byte: 255). Each replica enumerates all `C(N, N/2+1)` majority quorums at its start (`replica/quorum.go:244-258`, `subsets`, from `swift/swift.go:247`), about `2^N` time and memory (measured: N = 19 0.9 s and 237 MB, N = 22 8.7 s and 2 GB), which makes a large N impractical. The code needs no lower bound: `N = 1` and `N = 2` run (TestDeployment, below) | `deployment.go`, `MaxReplicas` |
| at least 1 replica | with none, nothing serves the clients' commands (`master.New(0, …)` lists no replica); `choose`/`decode` carry `N = len(d.Replicas)` | `WellFormed` |
| 1 to `MaxClients` = 130 clients | **the code's** (gob's message limit; raised from 8 to 32, then to 130, 2026-12-01, etcd-grove#76): the client IDs are `int32` (`client/client.go:23`), but the new leader's `MSync` carries every client's commands, fewer than `MaxOps` = 1000 of each, and is gob-encoded; Go 1.27.3's gob refuses a message of `tooBig` = `2^33` bytes or more (`encoding/gob/decoder.go:19`, `encoder.go:71`), and the gob axioms bound the measure below `2^33 - 2^12` (`wireFits_of`: gob's value message is at most the measure plus 13 bytes, `notes/axiom-review/gob-wirefits-2-33.md`); `swift.syncFits_of` (`Proof/.../swift/SyncFits.lean`) gets there for `E ≤ 130000` entries: a command depends on at most two others per entry in all (`sp.recoverSync_deps_sum`: a get on its key's last put, a put on the last put and the gets since, `recovery.go:328-343`, `key.go:117-144`), so the measure is at most `43 + 65656 E`, under `2^33 - 2^12` exactly for `E ≤ 130832`: 130 clients. 131 clients' worst case is refused by gob (measured, `swift/gobfits_test.go`) | `deployment.go`, `MaxClients` |
| every address `AddrOk` (net extension's `addrOk`) | the net extension's `Listen`/`Dial` take only canonical valid addresses (D20); the clients re-form the master's address as `fmt.Sprintf("%s:%d", host, port)` (`client/client.go:320`) and the master each replica's as `fmt.Sprintf("%s:%d", ip, port)` (`master/master.go:220`), which give the string back only on a canonical address | hraftnet's `AddrOk` and `decimal`, copied |
| each replica's net/rpc address `RPCAddr(a)` = `host(a):(port(a)+1000)` valid (`AddrOk`) | the master dials replica `(ip, port)`'s net/rpc server at `ip:(port+1000)`, hard-coded (`master/master.go:98`); the driver listens there (`runReplica`). The port + 1000 must not be above 65535 nor in Linux's ephemeral range | `deployment.go`, `RPCAddr`, `WellFormed` |
| every address (the given ones and the derived `RPCAddr`s) distinct from the others | one listener per address; the master dedups registrations by `"ip:port"` (`master.go:220-228`), so two replicas at one address would be one; distinctness also keeps one protocol per address in the proof | `WellFormed` |
| the master's port and each replica's port the port of no other address of `d` (on any host) | the master listens at `":port"` (`master/master.go:72,78`) and a replica at `"0.0.0.0:port"` (`replica/replica.go:426,432`): wildcards. In the net extension a wildcard listener takes **every** valid address with its port (D21, `GooseLang/Ext/Net/Impl.lean:199-206`, `Ghost.lean:239-241` `lisToks`: more than Linux, where it takes only its own machine's), so its listening right needs the tokens of every address with that port. A model bound, stricter than Linux for deployments on several hosts (Q2) | `deployment.go`, `portAlone` |

**The master's address** comes from the deployment without changing the system's code:
`master.New(N, port, …)` takes only a port (and `Run` listens at `":port"`); the driver passes
`port(d.Master.Addr)`. The host part only tells the clients (`NewClientLog("", host(m),
port(m), …)`) and the replicas (`register(…, d.Master.Addr)`, `rpc.DialHTTP`) where to dial. So
`WellFormed` checks it as any address (`AddrOk`, distinct), plus the wildcard rule above.

Per client: 1 to `K` = 8 operations (`Orch` draws it), at most `MaxOps` = 1000 per client and values
below `MaxVal` = `2^16` bytes (both the driver's, unchanged: `op1` answers unknown beyond them).
Values: `Gen` draws `"v0".."v999"` for every client (not distinct between clients; the model does not
need them distinct: porcupine searches every order, and `Model`'s `Equal` is `false`).

## 2. The Go change (done)

`examples/dsverify/swiftpaxos/examples/swiftnet/` (our driver; the fork's packages unchanged):

- `deployment.go` (new): `ServerAddrs{Addr, Conf}` (the master's and each replica's),
  `ClientAddrs{Serve, Conf, Start}`, `Deployment{Master, Replicas, Clients}`, `MaxReplicas` (7; 34 since
  etcd-grove#76), `MaxClients` (8; 32, then 130, since etcd-grove#76), `RPCOff` (1000, the master's), `host`/`port` (moved from `kit.go`, unchanged),
  `RPCAddr`, `Deployment.Addrs()`, `WellFormed`, `portAlone`, `AddrOk` and `decimal` (hraftnet's,
  copied so that their proofs are reused), `ExampleDeployment()` (the old fixed addresses, less the
  orchestrator's and the client machines' unused first addresses).
- `swiftnet.go` (was `kit.go`): a package header in vr's style (the machines, the workload, exactly
  what porcupine accepts); four entry points, each first `WellFormed(d)` (and an index check) and
  returning at once if it fails: `Orch(d)`, `Client(d, c)`, `Master(d)`, `Replica(d, i)` (0-based).
  `choose(n)` picks `N = len(d.Replicas)` (was 3 or 5 of five servers, vr's Q6: every server a
  replica), `decode(b, n)` accepts only that `N`; a leader change's `Node` is a replica's index
  (was its server node id `2..N+1`), `plan(conf, nc)` draws its client below `len(d.Clients)`;
  `configure(d, …)`, `awaitConf(addr, n, ch)`, `newClient(d, c)`, `Sys.d`, `changeLeaders`
  (`RPCAddr(d.Replicas[Node].Addr)`), `connect` (the master at `d.Master.Addr`, stagger
  `len(d.Clients)·StaggerMs`), `serveAddrs(d)`, `runMaster(d)`, `runReplica(d, i)`,
  `nodeConfig(alias, …)`. Gone: `NC`, `MaxReplicas` (the old 5), `RPCOff`/`ConfOff`/`StartOff`
  offsets, `Addrs()`, `ClientAddrs()`, `at`, `New`, `orch`, `serve`, `Server(id)`. The protocol
  (configuration then start message, the leader changes, the register loop, the client's
  connection) is unchanged.
- `cmd/` (the thirteen per-machine mains) deleted: the programs are the entry points applied to the
  deployment's Go value, as vr's and hraft's.
- `swiftnet_test.go` (was `kit_test.go`): `TestWellFormed` (random deployments of every size
  within the bounds, the four corners, `ExampleDeployment`; each kind of malformed one refused:
  sizes, repeated addresses within and across roles, a client at a replica's net/rpc address, the
  master's or a replica's port used elsewhere, two replicas at one port, a replica's net/rpc port
  colliding, ephemeral or above 65535, an ephemeral port, no port, a host name, a leading zero,
  port 0, a wildcard master address), `TestBadDeployment` (every program returns at once on a
  malformed deployment or an index that is no machine's), `TestDeployment` (non-vacuity:
  `SWIFTNET_RUNS` runs, default 6, `SWIFTNET_PAR` at once, each a child process running one random
  well-formed deployment of 1-7 replicas and 1-6 clients on loopback addresses (127.0.0.0/8,
  every address at a port of its own) with a random configuration and leader changes: the master
  and each replica a process of its own running `Master(d)`/`Replica(d, i)` (net/rpc's
  `Register`/`HandleHTTP` are per process), the clients `Client(d, c)` in the run's process, then
  `Orch`'s steps with `remote.Run` in place of `remote.Check`; porcupine must accept every history,
  operations must be answered, gets must find values, leader changes must be made, and deployments
  of 1 replica and of more than 2 must run), and the old `TestControlPhantom`, `TestModel`,
  `TestGenCodec` (`rpc_gen_test.go` unchanged).
- `rpc.toml`, `gen-rpc.sh`: comments only ("the driver's"); `rpcgen.py --check` passes.

Results (go1.27.3, `GOTOOLCHAIN`): `go build ./...` and `go vet ./examples/swiftnet/` clean;
`go test ./...` passes but for `client`'s `TestIssueU1_ConnectWithoutRoute`, which fails here
before any change of ours too (it brings `lo` up in a new network namespace: "operation not
permitted" in this VM; the package is the fork's, unchanged). `SWIFTNET_RUNS=14 SWIFTNET_PAR=7`:
14 runs, porcupine `Ok` in every one, 376 operations answered, 150 gets found a value, 9 leader
changes made, `N = 1` in 2 runs, `N = 2` in 2, `N > 2` in 10, 1-6 clients (33 s). An earlier
5-run batch: all `Ok`, 128 answered.

`etc/goose.py --check --project dsv-swiftpaxos`, with `etc/dsv/swiftpaxos.py`'s package list
without the 13 `./examples/swiftnet/cmd/*` entries (the one change; not committed, it is phase 2's:
`packages=[…, "./master", "./examples/swiftnet"]`), translates the new package without error and
reports the expected 28 differing files (`Code/` and `GeneratedProof/` of `examples/swiftnet` and
of the 13 removed commands). `etc/dsv/kitgen.py --check` still passes (swiftpaxos's KITGEN
generates no Go).

## 3. The statement (draft)

Name `swiftpaxos_robust` (the strongest theorem, the plain name; `swiftpaxos_remote_robust`
retires), namespace of the definitions `swiftpaxos_dist`. Its form is vr's: every deployment, no
premise, the machines from `swiftpaxos_dist.machines d σ`, the structures, `deploymentLit`, the
programs and `machines` in the statement file. It differs from vr's in two places:

- **the thread bound is fixed**, `rpcThreadBound` (`2 ^ 30`, `Net/Proof/.../examples/lib/remote/
  Bounds.lean`), as today: the master and the replicas run net/rpc's server under net/http's
  `Serve`; Net's `Server.ServeCodec.spec` needs the machine's thread bound `≤ 2 ^ 31` (its
  `sync.WaitGroup`'s counter is an `int32`), and net/http's first initialization
  (`net.http.wp_init_first`) `≤ 2 ^ 30` (the reader-slot pools of `DefaultServeMux`'s `RWMutex`).
  vr quantifies `threads` because it has no net/rpc; hraft fixes its own for the same reason;
- **the extensions** are `netShaExts` (the net extension, SHA-256 with `sha256NoCollisionFilter`,
  reflect: `Dsverify/Proof/.../swiftpaxos/Exts.lean:33`), since the replicas hash
  (`swift/dpath.go`). Its definition is part of what the statement trusts: either it moves into the
  statement file, or into a common home (Q5).

No `go.BasicIntoValInj` binder (an instance of `go.Semantics`, vr's finding). One assumption class,
`swiftnet.Assumptions` (the translation's, over the closure; it brings `net.FieldAssumptions`).

`SwiftPaxos/Spec/github_com/imdea_software/swiftpaxos/examples/swiftnet/TopLevelRobustness.lean`,
draft (the part's name is Q4):

```lean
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
statement takes no premise on `d`: on a malformed deployment every machine stops after its check.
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

* the orchestrator (`σ 0`, `swiftnet.Orch(d)`): chooses the configuration at random (the number of
  replicas, the number of replica machines; fast reads on or off, the replicas' pool level and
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
of a key; values are drawn from `"v0".."v999"` (not distinct). The model (`Model()`) accepts a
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

**Premises**: none. The deployment is checked by the programs (above); the configuration is chosen
by the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine
to be a fresh Go process and the machines and the network to start in their extensions' initial
states (no listener, no connection). The class is the translation's package assumption
(`swiftnet.Assumptions`); the extensions are the net extension, closed world (only the deployment's
machines use the network), SHA-256 with its no-collision filter, and reflect (`netShaExts`). Trusted
besides: the Goose translation of the fork and the driver, gods' model (`models/gods`), google/uuid's
model (`models/uuid`), the net/rpc and net/http models with the codec generated from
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
public import <home of netShaExts>   -- Q5
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section
noncomputable section
set_option linter.iris.style.nameCheck false

namespace Perennial
open Iris Iris.BI Net Dsv

namespace swiftpaxos_dist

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

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has

/-- See the file header. -/
def swiftpaxos_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [swiftnet_sem : github_com.imdea_software.swiftpaxos.examples.swiftnet.Assumptions]
    (d : swiftpaxos_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (swiftpaxos_dist.machines d σ) g rpcThreadBound remoteStepBound

end github_com.imdea_software.swiftpaxos.examples.swiftnet
end Perennial
```

(The machine order is today's: orchestrator, clients, then the servers, the master first.
`swiftnet.initialize'` runs net/rpc's, net/http's and encoding/json's first initialization on the
machine, as each command's did.)

## 4. What each kit concept becomes, file by file

| today | becomes |
|---|---|
| `etc/dsv/swiftpaxos.py` `GOOSE` | an ordinary `Project(name="swiftpaxos", root="SwiftPaxos", …)` in `etc/goose.py`'s `PROJECTS` (vr's), packages without `cmd/` (the one-line change above). Its `lean_roots`: the fork and the driver `=SwiftPaxos`; gods, encoding/gob, os/signal to their common homes (below: `=` for the main tree); google/uuid and concurrent-map `=SwiftPaxos` (swiftpaxos alone uses them); `owned`: `github_com/imdea_software` (not `swiftpaxos_epaxos`: goose's owned dirs are per root, so `SwiftPaxos/` owns its own), `github_com/google/uuid`, `github_com/orcaman` |
| `etc/dsv/swiftpaxos.py` `PKGS`/`PROGRAMS`/`MAIN`/`MAIN_GEN`/`HYP_INITS`/`special(g)` | an entry of `etc/gen-init.py` as vr's (`VR`; h1's `PLAIN_PARTS` machinery, in progress on `plain-parts-h1/2026-12-01`), run at the root `SwiftPaxos`; `PROGRAMS` becomes swiftnet's own table (`Proof/.../examples/swiftnet/PkgTable.lean`), the 13 `cmd.*` packages leave `PKGS`; `HYP_INITS = ['encoding.gob']` moves with gob's `Init` to its home; `special` (uuid's `xvalues`, dlog, replica.defs, replica, …) moves unchanged |
| `etc/dsv/swiftpaxos.py` `KITGEN` | gone. The statement is hand-written; the codec (`rpc.toml`) is checked by `rpcgen.py --check` (add it to `etc/gates.sh`'s list beside vr's `json.toml` if it is not there: today kitgen's `codecs` check runs it) |
| `Spec/.../swiftnet/TopLevelRobustness.lean` (kitgen's) | hand-written, `swiftpaxos_robust.spec` (above), with the structures, `deploymentLit`, `machines` |
| `Proof/.../swiftnet/TopLevelDefs.lean` (`boot`, `system`, `swAddrs` re-export) | gone (definitions in the statement file, vr's convention); the proof-side abbreviations (`orchProg`, `clientProg`, `masterProg`, `replicaProg`, `machines_eq` by `rfl`) in a `ProgsLinked.lean` |
| `Proof/.../swiftnet/BootTable.lean` (kitgen's, 878 lines) | `etc/gen-driver-boottable.py`'s entry for swiftpaxos (vr's), from swiftnet's `PkgTable.lean` |
| `Proof/.../swiftnet/BootCmdsLinked.lean` (586), `Mains.lean` (425), `cmd/<n>/{Base,Init,PkgTable}.lean` (39 generated files) | gone: one boot of swiftnet's program (`BootLinked.lean`, 418 today, adapted to four entry points: `wp_orchProg`, `wp_clientProg`, `wp_masterProg`, `wp_replicaProg`, and the `_bad` ones) |
| `Code`/`GeneratedProof` `.../swiftnet/cmd/*` (goose's, 26 files) | gone with the regeneration |
| `Proof/.../swiftnet/Addrs.lean` (kitgen's: `swAddrs`, `replicaAddrs`, `confAddrs`, …, 91 lines of literals) | gone: the address lists become functions of `d` (`Deployment.addrs`, `replicaAddrs d`, `rpcAddrs d`, …) in a defs module `Deployment.lean`, and the proofs take them from a class (vr's `VsrWire.Cfg`: here `SwCfg` with `cfgD : Deployment`, `cfgWF : d.WF`) |
| `TopLevelWitness.lean` (`premise_sat%` (renamed 2026-12-05: `assumption_sat%`) of `DistDeploy swAddrs`) | kept, trivial (no premise), as vr's |
| `Bridge.lean` (`robust_of_distProtoLisRBTT_sha`) | kept (swiftpaxos's own bridge over `netShaExts`), called at `d.addrs` and the wildcard listeners `rpcLis d`/`replicaLis d`, or at no address for a malformed `d` |
| `KitDeps.lean`, `KitLike.lean`, `KitModel.lean` | renamed by content (`DriverDeps`, `ClientLike`, `Model…`); "the kit" in docstrings becomes "the driver" |
| `InitFirst.lean` (swiftnet's copy of the first-run lemma) | gone: `Proof/runtime/PkgInitFirst.lean` (main tree, `EtcdGrove.wp_package_init_first`; vr's) |
| `Dsverify.Proof.Bounds` | `Net/Proof/.../examples/lib/remote/Bounds.lean` (vr's) |
| `notes/dsv-swiftpaxos.md` | stays as history; its header points here; `etc/dsv/README.md` and `.claude/skills/dsverify` drop swiftpaxos from the kit lists |
| `etc/tcb-collections/dsv-swiftpaxos.txt` | renamed `swiftpaxos.txt` (Q4), roots `^SwiftPaxos/Proof/github_com/imdea_software/`; the axiom lines unchanged (gob's eight, `os.signal.Notify.wp_proofUsr1Sigs`, Net's interim ones) |
| `etc/exit-allow.txt:32` (`…/swiftnet/kit.go`, `NewClientLog`) | the path and line become `swiftnet.go:372` |

### What swiftpaxos shares with the other Dsverify examples, and where it must go

From the import closure of today's statement and proof (every Dsverify module it reaches outside
its own tree; `etc/importers.py` and the import lines), with the other importers of each:

| piece | other users | home |
|---|---|---|
| `Dsverify/Proof/Bounds.lean` (`remoteStepBound`, `rpcThreadBound`) | craq, epaxos, paxos, gryff, rabia, quepaxa (statements) | Net's `remote/Bounds.lean`, already there (vr); swiftpaxos switches; the others later (vr's follow-up) |
| `Dsverify/Proof/math/rand/*` (`Spec`, `IntnPos`, `New`, `NewSource`, `rngSource__Int63`, `RngDefs`, `RandsLinked`, `HypsLinked`, `Seed`: 9 files, 535 lines) | `IntnPos`: craq, epaxos, paxos, gryff, rabia, quepaxa; `Spec`/`New`/`NewSource`/`RandsLinked`: rabia, gryff (19 files outside) | the main tree's `Proof/math/rand/` (it has `IntnPos.lean` already, vr's); the rest moves there; the others switch their imports (19 files) or later |
| `swiftnet/InitFirst.lean` | none (hraft, epaxos already use `Proof/runtime/PkgInitFirst`) | the main tree's, already there |
| `Dsverify/Proof/rabia/examples/rabianet/{ConnRead,ConnReadFull}.lean` (`io.ReadFull.specLt` over Net's conn) | rabia (2 files) | `Net/Proof/net/` (they are about Net's `Conn`); rabia switches |
| gods: `Dsverify/{Code,GeneratedProof}/github_com/emirpasic/gods` (translated identically by dsv-epaxos and dsv-swiftpaxos from `models/gods`), `Dsverify/{Proof,Spec}/github_com/emirpasic/gods` (28 files, 5.6k lines: the treemap and red-black tree proofs, `treemap.hyps_true`) | epaxos (6 files: its translation's imports, `Interface`, `state`, `epaxosnet`) | the main tree: a project `gods` (from `models/gods`, `Code/github_com/emirpasic/gods`) and `Proof`/`Spec` moved as they are (they import only Perennial and the main tree); epaxos's project maps gods `=` and regenerates (import lines only) |
| encoding/gob: `Dsverify/{Code,GeneratedProof}/encoding/gob` (names only), `Proof/encoding/gob/{Base,Init}.lean` (the fact, and the axiom `encoding.gob.wp_initialize'`) | quepaxa (32 files, mostly its commands' generated `Init`/`PkgTable`) | the main tree (`Code/encoding/gob.lean` with its toml; `Proof/encoding/gob/{Base,Init}`; gen-init's axiom init there), quepaxa regenerated. gob's **specs and axioms** (`Spec/encoding/gob/*`, `Proof/encoding/gob/{Vocab,NewEncoder,NewDecoder,Encoder__EncodeW,Decoder__Decode}`) are swiftpaxos's alone and import its `Base`, `swift/Wire`, `swiftnet/Codec`, `lib/NetRpc`: they move **into the part** |
| os/signal: `Dsverify/{Code,GeneratedProof}/os/signal` (names only), `Proof/os/signal/{Base,Init,Spec,Notify,HypsLinked}` (the axiom `Notify.wp_proofUsr1Sigs`, `NoSignals`) | rabia (7 files) | the main tree (`Code/os/signal`, `Proof/os/signal/`), rabia regenerated and switched |
| google/uuid (`models/uuid` translated, `Proof/github_com/google/uuid`, 4 files), concurrent-map (`Proof/github_com/orcaman`, 28 files, 3.9k lines) | none (their proofs import swiftpaxos's `lib/LibSpecs`, `Base`) | into the part |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` (gen-init's registry of the part's axiom inits) | every kit | the part gets its own (gen-init, as for `Vr`), or none if gob's init registration moves with gob to the main tree's `PkgInitExt` |
| `netShaExts` (`swiftpaxos/Exts.lean`) | gob's and uuid's proofs only (moving into the part) | stays in the part, or a common home (Q5) |
| epaxos's bridge `robust_of_distProtoLisRBTT` (`swiftpaxos_epaxos/.../epaxosnet/Bridge.lean`) | hraft, craq, gryff, quepaxa, antithesis | not used by swiftpaxos (it has its own `_sha` variant). When epaxos converts it must move to `Net/Statement/` (both are instances of `Net.Statement.DistBridge`; one generic in the extension list would serve both) |
| `Dsverify/Proof/github_com/mit_pdos/` (`lib/durable`) | hraft | not reached by swiftpaxos |

So `SwiftPaxos/` holds: the fork's and the driver's translation, uuid's and concurrent-map's, its
proofs (584 files), concurrent-map's and uuid's proofs, gob's specs and axioms; and imports the main
tree (gods, gob's names and init, os/signal, math/rand, `PkgInitFirst`), Net (remote, net, net/rpc,
net/http, `Bounds`, `ConnRead`) and Perennial. No copy of `Dsverify/`.

## 5. The Lean proof work (phase 2) and its size

The protocol proofs (the swift replica, the client, the master, the quorum system, the model) keep
their logic. What reaches them:

1. **The addresses become the deployment's.** Every place that decides on the fixed addresses:
   `git grep` of `swAddrs`, `swStartAddrs`, `plainAddrs`, `rpcLis`, `replicaLis`, `replicaAddrs`,
   `replicaRpcAddrs`, `confAddrs`, `masterAddr`, `clientAddrs`, `clientStartAddrs`,
   `clientConfAddrs`, `clientNodeAddrs`, `orchAddr`, `replicaIps`, the literals `127.0.0.1`,
   `":7001"`, `0.0.0.0` gives **558 matching lines in 97 files** (counted with the client and
   replica literals below). The heaviest: `swiftnet/Start.lean` (46), `ClientNodeShare.lean` (41),
   `Addrs.lean` (41, goes), `TopLevelRobustness.lean` (29), `ServeProof.lean` (28),
   `Spec/.../swift/Inv.lean` (21), `Spec/.../swiftnet/Interface.lean` (20), `ClientNodeDefs.lean`
   (19), `master/Addr.lean` (14: `replicaAddrs_eq`, the five literal IPs and ports decided by
   `simp`), `ServersSpecs.lean` (14), `KitDeps.lean` (13), `master/Run.lean` (12),
   `swift/RepsOkInv.lean` (11), `Register.lean` (11), `client/ConnectSpecs.lean` (10:
   `masterAddr_port` decides `127.0.0.1:7001`), and 80 files with 1-9 each (mostly a `replicaAddrs`
   or `masterAddr` in a statement, which becomes the class's field). Proposed, as vr's: a class
   `SwCfg` (`cfgD : Deployment`, `cfgWF : cfgD.WF`) in the sections that need it; `masterAddr`,
   `replicaAddrs`, `replicaRpcAddrs` become functions of `cfgD`; the facts decided on literals
   (`master/Addr.lean`'s `replicaAddrs_eq`, `ConnectSpecs.masterAddr_port`, `replica/ConnAddr.lean`'s
   `addr_split`) become lemmas from `AddrOk` (`host`/`port` of a canonical address, the
   `fmt.Sprintf("%s:%d")` round trip: hraft's and etcd/dist's `AddrOk` proofs give most).
2. **The client count.** The protocol invariant fixes six clients: `Spec/.../swift/Inv.lean`
   (`allPNodes`, `l2Nodes`, `cfgPNodes`: `List.range 6`; client ids `1 .. 6`, lines 177-184,
   531-540, 622-646, 932, 1102-1158, 1622-1662, 2059), `client/L2Laws.lean` (8: `k < 6`,
   `clOf_lt`), `swift/SyncFits.lean` (`6 * 2 ^ 10`), `OrchNew.lean`, `Start.lean`,
   `TopLevelRobustness.lean` (`List.range 6`). They become `nc` (the deployment's, `≤ 8`) and
   `syncFits_of` at `8 * 2 ^ 10` (the arithmetic is checked in §1).
3. **The replica count.** `N ∈ {3, 5}` (`master/New.lean:43`, `OrchNew.lean:95`,
   `OrchParts.lean:99`: `decode`'s check) becomes `N = len(d.Replicas)`, `1 ≤ N ≤ 7`; the replica and
   swift proofs already take `1 ≤ N ≤ 7`. `Inv.lean`'s `allPNodes` fixes five replica slots
   (`List.range 5`): to `List.range 7` or `N`. A leader change's `Node` is now a replica index
   (`decode`'s `ch.Node < c.N`), in `Decode.lean`, `OrchParts*.lean`, `ClientLeaders.lean`.
4. **The part move** (`Dsverify.*` → `SwiftPaxos.*` for the 584 files, the gob/uuid/cmap files, and
   the common homes' import lines): mechanical, one script, as vr's.

| piece | today | phase 2 | estimate |
|---|---|---|---|
| part move, common homes (gods, gob names/init, os/signal, math/rand, `ConnRead`), the other kits' import lines and regenerations | `Dsverify/` | `SwiftPaxos/`, main tree, Net | mechanical (scripts); 60-70 other-kit files touched; the heaviest build (the whole swiftpaxos tree, about 150k lines, rebuilt) |
| deployment class, address lists over `d` | `Addrs.lean` literals, 97 files | `SwCfg`, `Deployment.lean`; one binder or name per file, plus the literal facts | 600-900 changed |
| literal-address facts (`master/Addr.lean`, `ConnectSpecs.masterAddr_port`, `replica/ConnAddr.lean`, `ClientNodeDefs`'s `host`/`port`) | decided by `simp`/`decide` on `127.0.0.1:700k` | from `AddrOk`: `host`/`port` of a canonical address, the `Sprintf("%s:%d")` round trip, `RPCAddr` | 300-500 new |
| wildcard listeners (`rpcLis`, `replicaLis`, the `lisToks` of every address at a wildcard's port) | five literal ports | from `portAlone` (`WellFormed`): the tokens at a wildcard's port are the owner's alone | 150-250 |
| client count (`Inv.lean`, `L2Laws`, `SyncFits`, `OrchNew`) | `6` | `nc ≤ 8` | 200-400 changed (`Inv.lean` is 2k+ lines; most uses are `List.range 6` in big separating conjunctions) |
| replica count, leader-change index (`master/New`, `Decode`, `OrchParts*`, `ClientLeaders`, `Inv.allPNodes`) | `N ∈ {3,5}`, nodes `2..N+1` | `N = len(d.Replicas) ≤ 7`, index `< N` | 150-300 |
| driver: `WellFormed`, `portAlone`, `RPCAddr`, `AddrOk`, `decimal`, `Deployment.Addrs`, `serveAddrs`, `deploymentLit` | `KitDeps`/`ClientNodeDefs` (`host`, `port`, `at`) | hraft's/vr's `WellFormed.lean`, `AddrOk.lean` (316), `decimal.lean` (145), `Deployment__Addrs.lean`, `DeploymentLit.lean` adapted; `portAlone`, `RPCAddr` new | 900-1200 |
| `OrchProof`, `OrchNew`, `OrchParts`, `OrchSend`, `ClientMachine`, `ClientConnect`, `ClientLeaders`, `ServeProof`, `Register` | over the constant lists and `NC` | over `d` (`WellFormed` first, an index check), `Master`/`Replica` split from `serve` | 500-800 changed |
| `Start.lean` (293), `ClientNodeShare.lean` (174) | thirteen machines' shares, `List.range 6` | over `d`'s lists (vr's `Start.lean`) | 300-500 |
| `TopLevelRobustness.lean` (502), `BootLinked` (418), `ProgsLinked`, `TopLevelWitness` | thirteen literal cases, `DistDeploy swAddrs` | vr's: `by_cases hD : d.WF`, the bridge at `d`'s addresses or at none (`wp_*Prog_bad`), four machine kinds | 600-900 |

Total: about 3.7-5.7k lines new or changed (1.5-2.5k new proof), plus the mechanical move;
deleted about 2k lines (`Mains`, `BootCmdsLinked`, `Addrs`, `InitFirst`, the 39 generated `cmd`
files). Order: the move and the common homes first (no logic change: the build tells whether it is
clean), then the deployment class and the literal facts, the client and replica counts in `Inv.lean`
(riskiest: the invariant's size), the driver's `WellFormed`, the start and the top level.

**What `DistDeploy swAddrs` gave, and where it comes from now** (vr's and hraft's answer): its four
fields are `addrs.Nodup`, `∀ a ∈ addrs, addrOk a`, the network's initial global state and each
machine's initial local state. `Robust` already gives the last two (its premises `extsInitGlobal g`,
`∀ m, extsInitLocal m.2 g`); a well-formed `d` gives the first two (`WellFormed`'s distinctness and
`AddrOk`, the derived `RPCAddr`s included), and `portAlone` gives what the wildcard listeners need
(today read off the literal ports).

## 6. Kitgen, the gates and the other kits

As vr's §6: with `etc/dsv/swiftpaxos.py` gone, `etc/goose.py`'s `dsv_kits()` and gen-init's
`DSV_KITS` no longer load swiftpaxos; its explicit entries take its place. `kitgen --check`
iterates the kit files with `KITGEN`, so it skips swiftpaxos (its four kitgen-generated Lean files,
statement, `TopLevelDefs`, `Addrs`, `BootTable`, `BootCmdsLinked`, go in the same commit). The rpc
codec check moves from kitgen's `codecs` to `etc/gates.sh`'s explicit list. The other kits are
untouched except through the common homes (§4): epaxos (gods), rabia (os/signal, `ConnRead`,
math/rand), quepaxa (gob's names and init), and later craq/paxos/gryff (`Bounds`, `IntnPos`), whose
translations are regenerated with the new `lean_roots` and whose hand-written import lines change;
no proof changes there. A challenge export of swiftpaxos: as vr's (the coordinator's call).

## 7. Risks and open questions

Risks:
- **`Inv.lean`'s client count**: the six clients are spelled out in the invariant and its laws
  (`List.range 6` inside separating conjunctions, `decide` on `k < 6`); a variable `nc` may turn
  `decide`s into arithmetic in many places, and the invariant's elaboration time may change.
- **The wildcard rule in the proof**: today the five replica ports and the master's are literals,
  and the listening tokens of every address at those ports are read off the list. From `portAlone`
  the same holds for every `d`, but the address space's tokens at a wildcard's port must be split
  off before the per-address ones (the start's `lisToks` over `addrSpace`).
- **The part move's build**: the whole tree rebuilds (hours on the VM); do it first, alone.
- **gen-init**: swiftpaxos has the most special initializers (uuid's `xvalues`, `swift`'s mutable
  globals, `client`'s node ghost, concurrent-map's `SHARD_COUNT`, through `InitFirst`): they must
  run at the root `SwiftPaxos` (h1's `PLAIN_PARTS`).

Option (b), for later (coordinator-E: a separate trust-reduction item). `MSync`
(`swift/defs.go:144-150`: `Replica`, `Ballot`, maps `Phases map[CommandId]int`, `Cmds
map[CommandId]state.Command`, `Deps map[CommandId]Dep`) is the one message on `encoding/gob`
(`defs.go:417-428`); every other message has a fastrpc-style hand codec (e.g. `MNewLeaderAckN`'s
`Marshal`, `defs.go:3039`: fixed fields as little-endian bytes, each slice a varint length then its
elements), proved in `swift/Marshal{Base,Fac,Opt,Acks,AckN}.lean` (366-850 lines each). (b) would
write `MSync.Marshal`/`Unmarshal` the same way, iterating the three maps (about 150-200 lines of Go
in the **fork's** `swift/defs.go`: a change to the system under test, which phase 1 does not make;
Goose translates map iteration with a nondeterministic order, which the wire spec's
`KitVal.equiv` reordering already allows), and prove them as `MarshalAckN` is (about 1.5-2k lines:
`MarshalSync.lean` 386 rewritten, an `Unmarshal` proof new, `Wire.lean`'s `GobFmt` (part of 392)
replaced by a concrete byte function, `SyncFits.lean` (187) gone with gob's size limit, the 97 files
that name the gob vocabulary mostly unchanged since `Msg.sync`'s `bs`/`wf` stay). It deletes gob's
specs and 7 of its 8 axioms (the names-only `wp_initialize'` stays while the package is imported) and
lifts `MaxClients`' gob-derived bound.

Open questions for the user:
- **Q1. `MaxClients = 8`** is the proof's (gob's size bound through `syncFits_of`, with
  `MaxOps = 1000`); 9 would fit. Alternatively lower the driver's `MaxOps` (the orchestrator makes at
  most 8 operations per client) to raise the client bound (64 operations per client allows about
  2^8 clients), which changes the proof's seq bound `2 ^ 10` in `client/GhostDefs`, `ISpecs`,
  `L2Laws`, `Inv.lean`.
- **Q2. The wildcard rule** (`portAlone`) excludes the natural multi-host deployment (every replica
  at port 7070 on its own host), because the net extension lets a wildcard listener take every
  valid address with its port (D21), on any machine. Accept (a model bound, stated in the header),
  or make the net extension know a machine's own addresses (a change to `GooseLang/Ext/Net`, then
  `WellFormed` could check per host)?
  **Soundness or completeness?** (coordinator-E's question, 2026-12-01) Only completeness. The net
  extension's behaviours contain Linux's (`GooseLang/Ext/Net/Impl.lean` D6, D7, D21): `Listen` never
  fails for another node's listener (only `sys`, which Linux's `EADDRINUSE`/`EADDRNOTAVAIL` also give,
  and always `sys` for a second open listener at the same string on the same node), so the model adds
  no listen failure; what it adds is an `Accept` behaviour: a wildcard listener at port `p` on any
  machine may accept a connection dialed to *any* valid address with port `p` (`lisAccepts`), where
  Linux delivers it only to a listener on the address's own machine. The theorem stays sound (every
  Linux run is a model run); but in the model, with another address at the wildcard's port (say client
  `c`'s serve address `10.0.0.5:7070` and replica 2 on `":7070"` elsewhere), replica 2's listener may
  accept the orchestrator's connection to client `c`, a run Linux cannot make and the proof cannot
  rule out. So the proof needs the tokens of every address with that port (`lisToks`), and
  `WellFormed` must give them: the restriction is a consequence of the model being coarser than Linux.

  **Option (b)'s trusted diff, sketched.** Give each node its machine's IPs, and let a wildcard take
  only those:
  - `NetLocal` gains `ips : List GoString` (the machine's IPv4 addresses, fixed for the node's life;
    a crash keeps it), and `NetLocal.init` takes them; `initLocal` of `Robust`'s machines then needs
    them, so `Robustness.Robust`'s machine list (or `netExts`' `initLocal`) carries each machine's IPs:
    a change to the statement's shape (every example's), unless the IPs are an extension parameter
    fixed per machine index.
  - `lisAccepts la a` becomes `la = a ∨ ∃ p, wildPort la = some p ∧ portOf a = some p ∧ ipOf a ∈
    L.ips`, so `AcceptStep` takes `L` (a node step sees its local state; today it passes `(a,
    isOpen)` and `g` only).
  - Optionally `Listen` of a valid address not in `L.ips` fails `sys` (`EADDRNOTAVAIL`), as Linux
    does; not needed for (b), and it only removes behaviours.
  - Evidence: `examples/net/semantics/`'s `TestWildcardListen` extended to two network namespaces
    (a wildcard in one does not accept a connection to the other's address), a new D-entry.
  - Ghost side (`Ghost.lean`): `lisToks` of a wildcard becomes the tokens of the machine's own
    addresses at the port; each example's start splits the tokens per machine.
  With it, `WellFormed`'s `portAlone` becomes "no other address *of the same host* has the master's or
  a replica's port" (per host, as Linux), which admits one replica per host at a common port. It is a
  Net-semantics change (Upamanyu's; a Perennial PR if the extension's trusted part is Perennial's,
  else this repository's `GooseLang/Ext/Net`), shared with quepaxa's PLAN Q2 (its recorder's
  `0.0.0.0:port`).
- **Q3. `MaxReplicas = 7`** (resolved 2026-12-01: 30, then 34, the code's limit, etcd-grove#76, §8 "Bounds raised") is the proof's (`1 ≤ N ≤ 7` throughout the replica and quorum proofs);
  the code's hard bound is 255, with `C(N, N/2+1)` quorums enumerated per replica. Keep 7, or
  generalize the quorum proofs (their int32 arithmetic) to a larger N?
- **Q4. Names**: `swiftpaxos_robust`, `swiftpaxos_dist`, project `swiftpaxos` (was
  `dsv-swiftpaxos`), collection `swiftpaxos.txt`, part `SwiftPaxos/` (vr's choices)?
- **Q5. `netShaExts`** (net + SHA-256 + reflect): in the statement file (everything to trust in one
  file) or a common home (`GooseLang/Ext/Net/` beside `netExts`, or Net's statement), since other
  examples that hash would need it too?
- **Q6. Common homes now or later**: moving gods, os/signal, gob's names and init and math/rand to
  the main tree in this conversion regenerates epaxos's, rabia's and quepaxa's translations (import
  lines only). The alternative, vr's precedent for `Bounds`/`IntnPos`, leaves the others on their
  `Dsverify/` copies until they convert; for translated packages (gods, gob, os/signal) that means two
  translations of one package in the tree meanwhile (no closure imports both).
- **Q7. A corollary at `ExampleDeployment`** (the old 5 replicas, 6 clients; hraft has one, vr
  none)?

- **Q8. The start message** (Upamanyu's review, point 3, 2026-12-01; helper h30 of i76): **kept.** In Go
  it is not needed: with the clients' start listener and the orchestrator's start loop removed (clients
  configured, then serving, connecting at their first operation), 48 runs of `TestDeployment` answered
  1288 of 1288 operations, every run answering and porcupine `Ok` in all 48 (with the start message, 48
  runs: 1453 of 1464 answered, all `Ok`). The proof needs it: a client's first invocation
  (`client/L2Laws.lean`'s `l2_invoke`) needs `sp.allPredsReg`, every predicted node registered, **all
  `nc` clients** and the `N` replicas, because `l2Inv`'s strategy (`StratOk ... (predsOf c.n mW l)`,
  `swift/Inv.lean`) is over every node's predicted future once the history is not empty; a client
  registers its prediction on receipt of its configuration, so only the orchestrator, after every
  client's acknowledgment, knows them all, and the start message hands that to each client. Dropping it
  means either a prophecy invariant that admits nodes registering after the first invocation (the L2
  design's core, `StratOk` and its lemmas), or carrying `allPredsReg` on remote's first request to each
  client (a persistent resource from `Check`'s caller to `ServeClient`'s op: a change to remote's specs,
  shared with every example): neither is the local change (`Orch`, `Client`, `Deps`/`Start`/
  `ClientNodeShare`) Upamanyu's rule asks for, so the driver keeps it. (`TestDeployment` now logs each
  run's answered operations.)

## 8. Phase 2, step A: the part move (done 2026-12-01, helper h4 of i76)

Branch `swiftpaxos-plain-h4/2026-12-01`. Decided (lead): Q4 as proposed, Q5 a common home, Q6 now.

- **Moved**: swiftpaxos's translation and proofs, google/uuid's and concurrent-map's, gob's specs and
  axioms to `SwiftPaxos/`; gods (project `gods`, from `models/gods`, `encoding/json` the main tree's)
  and its proofs, encoding/gob's names (project `dist-std`) with its fact and init axiom, os/signal
  (project `dist-std`) and its proofs, math/rand's lemmas (`Dsverify/Proof/math/rand/*`; `IntnPos` was
  already there) to the main tree; rabia's `ConnRead`/`ConnReadFull` to `Net/Proof/net/` (namespace
  `net`: `net.wp_connReadFull`, `net.io.ReadFull.specLt`/`wp_proofLt`); `netShaExts` to
  `GooseLang/Ext/Net/ShaExts.lean` (namespace `Dsv` kept; it imports iris's `NaInvariants` in place of
  remote's `Base`). swiftnet's `InitFirst` copy deleted (the main tree's `PkgInitFirst`, same statement,
  namespace `EtcdGrove`). epaxos, rabia, quepaxa map gods/os-signal/gob to the main tree (their
  translations: import lines only; their trust bases unchanged).
- **Plumbing**: `etc/goose.py` projects `gods`, `dist-std`, `swiftpaxos` (`etc/dsv/swiftpaxos.py`
  deleted); gen-init's swiftpaxos entry of `PLAIN_PARTS` (`swift_special`), gods and os/signal main-tree
  `ROOTS`, a part's hypothesis init taken from the main tree when the part has none (`part_hyp_fix`);
  `etc/gen-driver-boottable.py`'s `swiftpaxos`; lakefile `SwiftPaxos`; `etc/tcb-collections/swiftpaxos.txt`;
  the rpc codec check in `etc/gates.sh`; kitgen's export leaves `SwiftPaxos/` out.
- **Deleted**: the kit's statement (`swiftpaxos_remote_robust`, `Spec/.../swiftnet/TopLevelRobustness.lean`),
  `Proof/.../swiftnet/{TopLevelRobustness,TopLevelDefs,TopLevelWitness,Mains,BootCmdsLinked,InitFirst}.lean`,
  the 13 commands' `cmd/<n>/{Base,Init,PkgTable}.lean` and their translations.
- **Set aside** (`old/swiftpaxos-driver/`, its README says why): the driver proofs that no longer
  type-check against phase 1's driver (`KitDeps`, `ServersSpecs`, `ClientNodeDefs`, `Decode`, `OrchParts`
  and their 16 importers, `Link` among them) and `BootLinked` (the initializer's new import order runs
  `client` before `swift`). `ServersSpecs`'s `setMaxDesc.spec` stays (`swiftnet/MaxDescSpec.lean`), and
  swiftnet's `Init.lean` is hand-written (the commands' were). Phase 2 redoes them over the deployment.

### B2: the client and replica counts (done 2026-12-01, helper h11 of i76)

Branch `swiftpaxos-plain-b2/2026-12-01`. `SwiftPaxos` builds (no `sorry`, no axiom added).

- **The client count is a class**, `SwCounts` (`nc`, `1 ≤ nc`, `nc ≤ 8`;
  `Spec/.../swift/Counts.lean`, imported by `Wire.lean`, so wherever `sp.GobFmt` is): `sp.inv` and
  every predicate built on it take it by instance, so the hundreds of `sp.inv γ γc γm γl` and the
  invariant's own statements are unchanged; an explicit section variable would have been an extra
  argument at every use. The cost is one binder: `[SwCounts]` is appended to every `variable` line
  that has `sp.GobFmt`, `SwiftNetPkgState` or `SwiftLibs` (and to their `omit … in` lines and a few
  inline binder lists), about 380 files, mechanical. A deployment's proof provides the instance
  (`nc := d.Clients.length`, from `SwCfg`'s `WellFormed`).
- `Inv.lean`: `allPNodes` = `nc` clients and **7 replica slots** (`MaxReplicas`; a configuration of
  `N ≤ 7` replicas uses the first `N`; simpler than `N`: the allocation happens before the
  configuration is known); `allPredsReg`, `l2Nodes`, `cfgPNodes`, `predsOf`, `clientsStart` over
  `nc`; the client ids `1 ≤ cl ≤ nc` (`invBody`'s `hdom`); the replica nodes' initial states for
  `k < 7`; `alloc` gives `clientsStart` (range `nc`), `replicaStart` over `List.range 7`;
  new `w32_succ_toInt`, `clientIds_nodup`, `allPNodes_nodup` (the allocation's distinctness, no
  longer `decide`). `cmds_bound`/`loc_bound` take `hdom` at `nc`.
- The bounds at 8: `swift.syncFits_of` at `8 * 2 ^ 10` (§1's arithmetic: about `1.61·10^9 < 2^31`),
  `sp.cmds_len`, `RepsReg`, `RunArmSync`/`SyncAux`'s `M.length ≤ 8 * 2 ^ 10`; `swift.idSmall` is
  `1 ≤ cl ≤ 8` and `small_ids_len` `8 * 2 ^ 32` (with `FillAckN`, `HandleProposeProof`,
  `HandleSyncEntry`, `NewLeaderDesc`, `ProposePure`); `client/L2Laws`: `clOf_lt` (`< nc`),
  `cfgPNodes_cl`, `predsOf_head`, `predsOf_upd` at `nc`.
- **The replica count**: `Conf.valid`'s `N` is `1 ≤ c.n ≤ 7` (was `3 ∨ 5`); `master/New.lean`,
  `Run.lean`, `Defs.lean` (`master.isMaster`'s `N ≤ 7`), `Methods.lean`, `swift/NewProof.lean` (the
  majority's `N/2+1` decided for each `N ≤ 7`), `swift/client/NewClientBody.lean`; `Steps.nodeOf_lt`
  is `k < 7`.
- **Shapes changed for the set-aside driver** (`old/swiftpaxos-driver/`, to redo over `d`):
  `sp.alloc`, `sp.clientsStart_split`, `sp.inv`, `allPredsReg`, `conf.startP`, `ownState` (and every
  theorem of a section with `sp.GobFmt`/`SwiftNetPkgState`) now take `[SwCounts]`; `alloc`'s replica
  shares and prediction tokens are seven slots (drop those `≥ N`); `Conf.valid` is `1 ≤ n ≤ 7`, so
  `Decode`'s check is `decode`'s `N = len(d.Replicas)`; `sw_start` (`swiftnet/Start.lean`, still over
  the literal addresses) takes `hnc : nc ≤ 6`, gives `clientNodeShare` over `List.range nc` and drops
  the replica slots 5 and 6: it is redone over `d` with the rest of the start.
- **Left for the next steps** (addresses, h10's `SwCfg`): `Change.valid`'s node (still server node
  `2 .. N+1`; plan §5 item 3: a replica index `< N`), `OrchPartsDefs`'s `Client' < 6` (the driver's
  `plan`, to `len(d.Clients)`), and `memIs`'s `l ⊆ replicaAddrs` (five literal addresses: until
  `replicaAddrs` is the deployment's, a membership of `N > 5` replicas cannot be fixed).
- Elaboration of `Inv.lean`: 3.5 s before and after (`lake env lean` 3.48 s wall before; the build's
  3.5 s after); `L2Laws` 2.3 s, `Steps` 3.0 s, `Start` 2.1 s after. No `iframe` over a big list was
  added (the lists are at most 15 long).
### B1: the statement, the driver's pure functions, `SwCfg` (done 2026-12-01, helper h10 of i76)

Branch `swiftpaxos-plain-b1/2026-12-01`. No `sorry`, no axiom; every file below builds (`lake build` of
each module on the VM). All in `SwiftPaxos/{Spec,Proof}/github_com/imdea_software/swiftpaxos/examples/swiftnet/`:

- **The statement** `Spec/.../TopLevelRobustness.lean`: §3's draft, compiled as written (imports
  `GooseLang.Ext.Net.ShaExts` for `netShaExts`, Net's remote `Bounds`); `swiftpaxos_dist.{ServerAddrs,
  ClientAddrs,Deployment}`, `deploymentLit`, `machines`, `swiftpaxos_robust.spec`.
- **Defs** `DeployDefs.lean`: the driver's address functions as pure functions, `hostOf` (Go's `host`,
  `strings.split a ":"`'s head), `portNat` (`port` on a valid address: `Net.parseAddr`'s port),
  `rpcAddrOf` (`RPCAddr`: `hostOf a ++ ":" ++ decimalNat (portNat a + 1000)`); the lists `addrs` (Go's
  `Addrs()`: master's two, each replica's two, each client's three, interleaved as the Go appends them),
  `replicaAddrs`, `rpcAddrs`, `serveAddrs`, `allAddrs` (`addrs ++ rpcAddrs`, Go's `all`), `wildAddrs`
  (`master.addr :: replicaAddrs`); **`Deployment.WF`** (`nr_pos`, `nr_le` 7, `nc_pos`, `nc_le` 8,
  `nodup : allAddrs.Nodup`, `ok : ∀ a ∈ allAddrs, addrOk a`, `alone : ∀ w ∈ wildAddrs, ∀ a ∈ allAddrs,
  a ≠ w → portNat a ≠ portNat w`), decidable.
- **The address facts** `AddrFacts.lean` (pure, from `addrOk`): `addrOk_shape` (`a = hostOf a ++ ":" ++
  decimalNat (portNat a)`, no colon in the host, `strings.split a ":" = [host, port]`, `portOk`),
  `portNat_le`, `split_addrOk`, `getD_one_split`, `decimalNat_of_decNat` (a canonical numeral is the
  decimal of its value), `decimalNat_inj`, `eq_hostPort` (injectivity: `a = ip ++ ":" ++ decimalNat n`, no
  colon in `ip`, only for `ip = hostOf a`, `n = portNat a`), `sprintf_hostPort`/`_sint` (the
  `Sprintf("%s:%d", host, port)` round trip, port as `uint64`/`int`), `uint_portNat`, `W64_portNat_inj`,
  `prefix_colon` (a prefix `ip ++ ":"` of `a` is its host's, and `a` splits there), `rpcAddrOf_eq`,
  `rpcAddrOf_host_port`, `portOf_addrOk`, `portOf_eq_iff`, `wildPort_any` (`":p"`), `wildPort_zero`
  (`"0.0.0.0:p"`), `lisAccepts_wild_iff`, `WF.port_alone`, `WF.lisAccepts_wild` (a wildcard at a wildcard
  owner's port takes no other address of the deployment), `toDigits_map` (`sp.addrPort ip p = ip ++ ":" ++
  decimalNat p.toNat` by `unfold sp.addrPort; rw [toDigits_map]`).
- **`SwCfg.lean`**: `class SwCfg` (`cfgD`, `cfgWF`) in namespace `Perennial.github_com.imdea_software.swiftpaxos`,
  and, under **the names `Addrs.lean` gives the literal lists** (so the switch is: `Addrs.lean`'s import
  replaced by `SwCfg`, `[SwCfg]` added), `masterAddr`, `replicaAddrs`, `replicaRpcAddrs`, `clientAddrs`
  (serve), `clientConfAddrs`, `clientStartAddrs`, `confAddrs` (master's then replicas'), `masterLis`
  (`":" ++ decimalNat (portNat masterAddr)`), `wildOfAddr`, `replicaLis`, `rpcLis`, `rpcAddrs`,
  `plainAddrs`, `swStartAddrs`, `swAddrs`, plus `nReplicas`, `nClients`; gone: `orchAddr`,
  `clientNodeAddrs`, `addrs` (the old node list). The replacements of the literal facts:
  `replicaAddrs_shape`, `replicaRpcAddrs_get` (for `replicaAddrs_eq`/`replicaRpcAddrs_eq`),
  `replicaAddrs_hostPort` (`addrPort_replica`), `masterAddr_hostPort` (`masterAddr_port`),
  `replica_addr_split` (`addr_split`, same statement), `wildOf_eq` (`replica.wildOf a = wildOfAddr a`),
  `masterLis_alone`, `replicaLis_alone`, `swAddrs_ok`, and the other `*_ok`, `length_*`, `nReplicas_bounds`, `nClients_bounds`.
- **Specs and proofs** (`Spec/…/<fn>.lean`, `Proof/…/<fn>.lean`; callee specs as hypotheses):
  `AddrOk`, `decimal` (vsrnet's, copied: the Go is byte for byte the same), `host` (any string:
  `RET #(hostOf a)`), `port` (`addrOk a →` `RET #(W64 (portNat a))`), `RPCAddr` (`addrOk a →`
  `RET #(rpcAddrOf a)`), `portAlone` (valid addresses: `RET #(decide (∀ a ∈ l, a ≠ w → portNat a ≠ portNat
  w))`), `Deployment.Addrs` (`sl ↦* D.addrs` and its capacity), `WellFormed` (`RET #(decide D.WF)`);
  `DeployRepr.lean` (`deployRepr v D`: `⌜v.Master' = D.master.val⌝` and the two slices read-only),
  `DeploymentLit.lean` (`wp_deploymentLit`). Not in a `Link.lean` yet (none exists for swiftnet now).
- `ClientAddr.lean` (the kit's `adapter.host`/`port` over `netDistGF`, imported by nothing) is
  superseded by `host.lean`/`port.lean`: delete it in the next step.

**What must take `[SwCfg]` next** (`git grep` of the list names and the literal ports, 2026-12-01;
`Addrs.lean` is imported only by `Spec/.../swiftnet/Base.lean`, whose cone is 371 modules: every
definition that mentions a list gets the instance argument, and so does everything that uses it;
`Code/`, `GeneratedProof/` matches are Go field names). Files naming the lists or literals directly,
with the literal facts each decides:

| file | uses | literal facts to replace |
|---|---|---|
| `Proof/.../swiftnet/Addrs.lean` | the literal lists | delete; import `SwCfg` in its place (`Spec/.../swiftnet/Base.lean`) |
| `Proof/.../swiftnet/Start.lean` | `swStartAddrs_lit`, `swAddrs_nodup`/`_ok` (`decide`), `replicaLis_ok`, `replicaRpcAddrs_ok`, `masterLis` (`":7001"`), `swLas_disj` (`decide` on `lisAcceptsB`), the clients' `clientNodeAddrs` | `swAddrs_ok` (`SwCfg.lean`); `swAddrs.Nodup` from `WF.nodup` (`swAddrs` is a permutation of a sublist of `allAddrs`: not proved yet), `masterLis_alone`/`replicaLis_alone`, `wildPort_any`/`_zero` for `listenOk`; `masterLis` is `SwCfg.masterLis` |
| `Spec/.../swiftnet/Interface.lean` | `confAddrs`, `clientConfAddrs`, `clientStartAddrs`, `replicaAddrs.idxOf?`, `replicaRpcAddrs`, `plainAddrs`, `replicaLis`, `rpcLis`, `orchAddr`, `clientNodeAddrs`, `lisAcceptsB ":7001"` | `":7001"` → `masterLis`; `orchAddr`/`clientNodeAddrs` gone (the orchestrator and client machines own no such address now) |
| `Spec/.../swiftnet/Base.lean` | `replicaAddrs` (`memIs`, `nodeOf`) | none (instance only) |
| `Proof/.../swiftnet/Laws.lean` | `replicaAddrs` | none |
| `Spec/swift/Inv.lean` (h11's file) | `replicaAddrs[k]? = some (addrPort ip port)` (`masterSpec`, lines 414, 875) | instance only; `sp.addrPort` via `toDigits_map` |
| `Spec/swift/New.lean` | `replicaAddrs[k]?`, `ip ++ ":" <+: a` | none |
| `Proof/swift/NewProof.lean` | `swift.replicaAddrs_idxOf` (`decide` per literal) | from `WF.nodup` (`replicaAddrs` ⊆ `allAddrs`, nodup): `List.idxOf?` of a nodup list |
| `Proof/swift/Steps.lean` | `replicaAddrs.length = 5 := rfl`, `replicaAddrs[k]?` | `length_replicaAddrs` (`= nReplicas ≤ 7`) |
| `Proof/swift/Pkg.lean` | `swift.replicaNode` (`∃ a ∈ replicaAddrs, ip ++ ":" <+: a`) | none |
| `Proof/master/Addr.lean` | `replicaIps`, `replicaAddrs_eq`, `replicaRpcAddrs_eq`, `addrPort_replica` (literals `7002 + k`, `8002 + k`) | `replicaAddrs_shape`, `replicaRpcAddrs_get`, `replicaAddrs_hostPort`; `replicaIps` becomes `hostOf` of each address |
| `Proof/master/Defs.lean` | `replicaAddrs.take N` (`regOk`) | none |
| `Proof/master/RegisterDefs.lean`, `Register.lean` | `replicaAddrs[k]? = some (addrPort ip port)` | none |
| `Proof/master/RunDefs.lean` | `ports[i]? = some (W64 (7002 + k))`, `rpc_of_reg` (`8002 + k`) | `replicaRpcAddrs_get`, `eq_hostPort`: the port is `portNat a`, the net/rpc port `portNat a + 1000` |
| `Proof/master/RunLoop.lean` | `W64 (7002 + k) + W64 1000`, `replicaRpcAddrs` | as `RunDefs` (`RPCAddr`'s `rpcAddrOf_eq`) |
| `Proof/master/RunVocab.lean`, `Spec/master/Master__Run.lean` | `replicaRpcAddrs`, `W64 7001`, `":7001"` | the master's port `W64 (portNat masterAddr)`, listener `masterLis` |
| `Proof/master/Run.lean` | `":7001"`, `W64 7001`, `decimal 7001 = "7001"` (`simp`) | `master.Run` gets `port(d.Master.Addr)` from the driver: `uint_portNat`, `masterLis`; `hport` from `fmt.decimal_natCast` |
| `Proof/client/ConnectSpecs.lean` | `masterAddr_port` (`127.0.0.1:7001`), `masterAddr` | `masterAddr_hostPort` (with `toDigits_map`) |
| `Proof/client/Client__dialMaster.lean` | `masterAddr_port`, `decimal_addrPort` | `masterAddr_hostPort`, `sprintf_hostPort_sint` |
| `Proof/client/Client__callMaster.lean`, `CodecG.lean`, `BufferClient__Connect.lean`, `Spec/client/BufferClient__Connect.lean` | `masterAddr`, `replicaAddrs` | none |
| `Proof/replica/ConnAddr.lean` | `addr_split` (five literals) | `replica_addr_split` (same statement) |
| `Proof/replica/ConnSpecs.lean` | `replica.wildOf`, `replicaAddrs.contains`, `N ≤ 7` | `wildOf_eq` |
| `Proof/replica/Conn.lean` | `replica.wildOf a = "0.0.0.0:" ++ port` (`rfl` on the split) | `getD_one_split` |
| `Proof/replica/Reconcile.lean`, `ConnectToPeers.lean` | `replicaAddrs` | none |
| `Proof/lib/RpcHttpHyps.lean` | docstring only (`":7001"`) | text |

Besides these, the files h11 generalizes (`Inv.lean`'s client and replica counts, `L2Laws`, `SyncFits`,
`master/New`) and the set-aside driver proofs (`old/swiftpaxos-driver/`), which phase 2 redoes over `d`
(`deployRepr`, `WellFormed`'s `decide D.WF`, `wp_deploymentLit`, `SwCfg` from a well-formed `d`).

### B3a: the deployment replaces the literal addresses (done 2026-12-01, helper h12 of i76)

Branch `swiftpaxos-plain-b3/2026-12-01` (off B1+B2's merge `e759ef8ecd`). `SwiftPaxos` builds (`lake
build SwiftPaxos` on the VM: 4316 jobs, no error), no `sorry`, no axiom added; `etc/tier-check.py --check`
passes.

- **Integration of B1 and B2**: `SwCfg` imports `Counts.lean` and gives the instance
  `SwCfg.toSwCounts : SwCounts := ⟨nClients, …⟩` (`swCounts_nc : SwCounts.nc = nClients := rfl`). In
  every module importing `Spec/.../swiftnet/Base.lean` (the old `Addrs.lean`'s cone, 359 modules),
  `[SwCounts]` became `[SwCfg]` (variables, `omit` lines, inline binders): one instance argument, the
  count derived from the deployment. Below that cone (`Counts`, `Wire`, the quorum/state/cmap files)
  `[SwCounts]` stays. Where `[SwCfg]` is now needed outside a section that has it, the declaration
  takes it (`memIs`/`memIs_*`, `nodeOf`, `mem.is`/`mem.write`, `swift.replicaNode`, `swift.rcvrRes`,
  `master.regOk*`, `rlPhi`, `nodeOf_lt`/`nodeOf_inj`, `planOk`, `mineL_ok`); `BatcherDefs`' `omit`s
  no longer omit it (its lemmas mention `swift.rcvrRes`).
- **Deleted**: `Proof/.../swiftnet/Addrs.lean` (the literal lists; `Spec/.../swiftnet/Base.lean` imports
  `SwCfg` in its place) and `ClientAddr.lean`.
- **The literal facts, replaced** (all from `addrOk`, so for every well-formed deployment):
  `master/Addr.lean`: `replicaIps`, `replicaAddrs_eq`, `replicaRpcAddrs_eq` gone; `addrPort_eq`
  (`sp.addrPort ip p = ip ++ [W8 58] ++ decimalNat p.toNat`), `addrPort_valid` (a valid `sp.addrPort ip
  port` names its host `ip` and port, `port.toNat ≤ 65535`), `addrPort_replica` (now `k < nReplicas ∧
  ip = hostOf _ ∧ port.toNat = portNat _ ∧ port.toNat ≤ 65535`); `master.rpc_of_reg` gives the
  registration's port `p` (was `W64 (7002 + k)`) and `replicaRpcAddrs[k]? = some (ip ++ ":" ++ decimal
  (sint.Z (p + W64 1000)))` (`replicaRpcAddrs_get`, `RPCAddr`'s); `client.cn.masterAddr_port`:
  `port.toNat ≤ 65535 ∧ port = masterPort`; `replica/ConnAddr.addr_split` is `replica_addr_split`;
  `swift.replicaAddrs_idxOf` (decided per literal) is `SwCfg.replicaAddrs_idxOf` (from
  `replicaAddrs_nodup`); `Steps.nodeOf_lt` from `length_replicaAddrs ≤ 7`.
- **The master's port**: `masterPort : w64 := W64 (portNat masterAddr)` (the driver's
  `port(d.Master.Addr)`, `port.lean`'s `RET`), listener `masterLis` (`":" ++ decimalNat (portNat
  masterAddr)`), `masterLis_sprintf` (`fmt.Sprintf(":%d", port)`): in `master.Master.Run.spec`,
  `run.spec`, `Run.specFull`, `master.worldOk` and `Run.lean` in place of `W64 7001`/`":7001"`;
  `services` (`Interface.lean`) at `lisAcceptsB masterLis`.
- **B2's leftovers**: `memIs` is over `replicaAddrs` of the deployment (any `N ≤ 7`);
  `Change.valid` is `ch.node < c.n ∧ 1 ≤ ch.after ∧ ch.after < 8` (`decode`'s `ch.Node >= c.N` check: a
  replica index); `orch.planOk`'s client is `< nClients` (`plan`'s `rand.Intn(nc)`).
- **New pure facts** (`AddrFacts.lean`): `decNat_portNat`, `portOf_any`/`portOf_zero` (the listeners'
  ports), `listenOk_any`/`listenOk_zero`, `wild_disj` (two wildcards at different ports take no address
  in common). (`SwCfg.lean`): `count_flatMap2/3`, `Deployment.count_allAddrs`, `count_sw` (each address
  once among `swAddrs`, `replicaAddrs`, `[masterAddr]`, from `WF.nodup`), `swAddrs_nodup`,
  `replicaAddrs_nodup`, `replicaAddrs_idxOf`, `masterAddr_not_sw`, `replica_not_sw`,
  `masterAddr_not_replica`, `swAddrs_sub`, `replica_port_ne_master`, `replica_port_ne` (from
  `WF.alone`), `length_confAddrs`, `length_clientConfAddrs`, `length_clientStartAddrs`.
- **`Interface.lean`'s shares**: `orchShare` without the orchestrator's address token (it has none);
  `clientNodeShare γ c` holds the tokens of client `c`'s configuration and start addresses only (its
  serve address stays remote's); `serverAddrs`/`serverShare` unchanged in form (index 0 the master,
  `i + 1` replica `i`).

**What the driver proofs build on** (step B3b, `old/swiftpaxos-driver/`):

```lean
-- SwiftPaxos/Proof/.../examples/swiftnet/SwCfg.lean, namespace Perennial.github_com.imdea_software.swiftpaxos
class SwCfg where
  cfgD : swiftpaxos_dist.Deployment
  cfgWF : cfgD.WF
instance SwCfg.toSwCounts [SwCfg] : SwCounts            -- nc := nClients
-- [SwCfg] ⊢ abbrevs: nReplicas (= cfgD.nr), nClients (= cfgD.nc), masterAddr, replicaAddrs,
--   replicaRpcAddrs (map rpcAddrOf), clientAddrs (serve), clientConfAddrs, clientStartAddrs,
--   confAddrs (master's :: replicas'), masterPort, masterLis, wildOfAddr, replicaLis, rpcLis,
--   rpcAddrs, plainAddrs (clientConf ++ clientStart ++ conf), swStartAddrs (plain ++ replicaRpc),
--   swAddrs (swStart ++ clientAddrs)
-- facts: *_ok, length_*, nReplicas_bounds (1..7), nClients_bounds (1..8), swAddrs_nodup,
--   replicaAddrs_nodup, count_sw, swAddrs_sub, masterLis_alone, replicaLis_alone, masterLis_sprintf,
--   replicaAddrs_hostPort, masterAddr_hostPort, replicaRpcAddrs_get, replica_addr_split, wildOf_eq

-- SwiftPaxos/Proof/.../examples/swiftnet/Start.lean
def swLas [SwCfg] : List GoString := masterLis :: replicaLis
theorem swLas_pairwise [SwCfg] :
    swLas.Pairwise (fun l1 l2 => ∀ a, lisAccepts l1 a → ¬ lisAccepts l2 a)
theorem swLas_disj [SwCfg] : ∀ a ∈ swAddrs, ∀ la ∈ swLas, ¬ lisAccepts la a
theorem masterLis_ok [SwCfg] : listenOk masterLis = true
theorem replicaLis_ok [SwCfg] : ∀ la ∈ replicaLis, listenOk la = true
theorem masterLis_master [SwCfg] : lisAccepts masterLis masterAddr
-- variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [SwiftNetPkgState netDistGF] [SwCfg]
theorem sw_start [RA : RpcHttpAddr netDistGF] :
    ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ swStartAddrs, addrUnset a) -∗
      ([∗list] la ∈ swLas, lisUnset la) ={⊤}=∗
      ∃ (γ : SwiftNames netDistGF) (γk : GName),
        common γ ∗ conf.writer γ ∗ cnode.linkInv γ γk ∗
        cnode.sysK γk (examples.swiftnet.swB.init) ∗
        ([∗list] c ∈ List.range nClients, clientNodeShare γ c) ∗
        ([∗list] i ∈ List.range (nReplicas + 1), serverShare γ i)
```

The bridge (`Bridge.lean`'s `robust_of_distProtoLisRBTT_sha`) takes the exact addresses and the
listeners with `swAddrs_nodup`, `swAddrs_ok`, `swLas_pairwise`, `swLas_disj`; it starts from
`DistDeploy swAddrs` (the kit's premise), which the plain statement has no more: B3b gives it from
`Robust`'s initial state and `WF` at the deployment's addresses (vr's `DistBridge` form), or at none
for a malformed `d` (`wp_*Prog_bad`). Not done here: `serveAddrs`' remote setup (`clientAddrs`, the
top level's, as before), the `WellFormed` check in the programs, the `SwCfg` instance from `deployRepr`.

### B3b-0: the driver proofs' foundations (done 2026-12-01, helper h15 of i76)

Branch `swiftpaxos-plain-f/2026-12-01` (off B3a + the common homes, `b350435fd3`). `lake build SwiftPaxos` on
the VM: 4330 jobs, no error; no `sorry`, no axiom; `etc/tier-check.py --check` passes. Brought back from
`old/swiftpaxos-driver/` into `SwiftPaxos/Proof/.../examples/swiftnet/`, over `[SwCfg]` and the new Go:

- **`Deps.lean`** (was `KitDeps.lean`): `SwNetDeps`, `ownLis`, `conf.startP_closed`/`_full`; new, over the
  deployment: `count_plain` (each address once among `clientConfAddrs`, `clientStartAddrs`, `confAddrs`,
  `replicaAddrs`, from `count_sw`), `not_mem_of_count`, `idxOf?_of_nodup`, the lists' `_nodup`, the nine
  `X_not_Y` disjointness facts, `replica_get` (replica `i`'s `ServerAddrs` and its entries of
  `replicaAddrs`, `confAddrs[i+1]`, `replicaRpcAddrs`), `client_get` (client `c`'s `ClientAddrs`, its serve,
  configuration and start addresses); `srvAckQ`, **`protoP_conf`** (server `k`'s configuration address:
  `conf.dialP`, `srvAckQ γ k`), **`protoP_clientConf`** (`conf.dialPC`, `conf.ackQP γ (cl c)`),
  **`protoP_clientStart`** (`conf.startP`, `conf.ackQ`), **`protoP_replica`** (`sp.inP`, `sp.outQ`), all
  for every deployment (were `match` over six literals); `confEnv`, `common_confEnv`, `ackQP_reg`,
  `swiftnet_ed_init` (was `kit_ed_init`), `wp_closeConn`, `wp_ack`; **`awaitConf.spec`** now takes the
  replica count `n : Nat` (`n < 2^64`; Go's `uint64(len(d.Replicas))` is `#(W64 n)`) and fulfills the future
  with `confMsg γ (fun c cs => Ok c cs ∧ c.n = n) R` (a message of another `N` is neither acknowledged nor
  handed on); `sendConf.spec` unchanged. `New.spec` gone (no `New`).
- **`Decode.lean`**: `wp_decode s dq c cs n hn hc hcs` (`decode(b, n)`): `RET (goConf c, sl, decide (c.n =
  n))`, `sl ↦* cs.map goChange` if `c.n = n`; `W64_n_eq_iff`; `Change.valid_lt` for the new `Change.valid`.
- **`AwaitConf.lean`**: `awaitConf.wp_proof` for the new spec (`decode`'s check: a mismatch closes the
  connection unanswered).
- **`NodeConfig.lean`** (was `Addr.lean`, less the kit's `host`/`port`/`at`/`Addrs` proofs, which `host.lean`,
  `port.lean`, `RPCAddr.lean` replace): `wp_digits`, `wp_nodeConfig` (`nodeConfig(al, port, conf)`).
- **`ServersSpecs.lean`**: `nodeConfig.spec` (alias a string), `register.spec` (unchanged statement, `masterAddr`
  is `SwCfg`'s); `atStr*`, `Addrs`/`host`/`port`/`at` specs gone.
- **`ClientNodeDefs.lean`**: `cidOf_pnode` (`c < 8`); `isSysL` holds `s.d ↦□ v ∗ deployRepr v SwCfg.cfgD` (was
  `s.addrs`) and `⌜cf.n = nReplicas⌝`; specs `Register`, `callBtl`, `Sys.changeLeaders` (each `Node <
  nReplicas`), `Sys.connect`, `op`, `newClient` (`newClient(d, c)`, from `deployRepr`), `clientRes` (unchanged),
  `clientNode` (`clientNode(d, c)`); gone: `AddrsC`, `atConf`, `atStart`, `atRpc`, `hostMaster`, `portMaster`,
  `ClientAddrs`, and `Client`/`Orch` (now the entry points' spec files).
- **`RegisterCodec.lean`**: `cnode.Register.wp_proof`, unchanged.
- **`ServeDefs.lean`**: `srvBoot`, `serverRes` (server `0` the master, `i + 1` replica `i`); `runMaster.spec γ`
  (`RET #(); True`), `runReplica.spec γ i` (`RET #(); False`); `serve`/`Server` gone.
- **`OrchPartsDefs.lean`** (live, fixed): `choose.spec` (`choose(n)`, `1 ≤ n ≤ 7`: `c.valid ∧ c.n = n`),
  `plan.spec` (`plan(conf, nc)` at `W64 nClients`), new `serveAddrs.spec` (`sl ↦* clientAddrs`) and
  `configure.spec γ` (`configure(d, conf, cs)`, `c.n = nReplicas`, from `deployRepr`, `conf.is`, `confEnv`;
  `RET #(); sp.allPredsReg`).
- **`DeployRepr.lean`** (B1's, added): `deployRepr_lens` (the slices' lengths are `nr`, `nc`),
  `deployRepr_master` (`v.Master'.Addr' = D.master.addr`, `Conf'`).
- **The entry points' specs** `Spec/.../swiftnet/{Orch,Client,Master,Replica}.lean` (below), and
  **`EntryBad.lean`**: the four `specBad`s proved (`Orch.wp_proofBad` etc., from `WellFormed.spec`).

The entry points' specs (`namespace Perennial.github_com.imdea_software.swiftpaxos`, `hG : HeapGS .hasLC
netDistGF`, the swiftnet section classes, `RpcHttpAddr`, `RpcHttpHyp`; the good ones also `[SwCfg]`, `Orch`
and `Client` `[ρ : RemoteGS]`):

```lean
abbrev examples.swiftnet.Orch.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (γk : GName) (γp : PendNames) (v : examples.swiftnet.Deployment),
  receiptBound netDistGF ≤ 2 ^ 63 →
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗ conf.writer γ ∗ common γ ∗
      ([∗list] a ∈ clientAddrs, remoteAddr (cnode.swRK γk) a) ∗ mapCtx (I := KIn) ∗
      pendCtx (cnode.swRK γk) swS0 γp ∗ pendLib swS0 γp swS0.M.init ∗
      [∗list] a ∈ clientAddrs, budUnits a 24 }}
    (App (Val (@! examples.swiftnet.Orch)) (Val #v))
  {{ RET #(); True }}
abbrev examples.swiftnet.Orch.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment), ¬ D.WF →
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (Val (@! examples.swiftnet.Orch)) (Val #v))
  {{ RET #(); True }}

abbrev examples.swiftnet.Client.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (γk : GName) (c : Nat) (v : examples.swiftnet.Deployment),
  c < nClients →
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗ cnode.clientRes γ γk c }}
    (App (App (Val (@! examples.swiftnet.Client)) (Val #v)) (Val #(W64 (c : Int))))
  {{ RET #(); False }}
abbrev examples.swiftnet.Client.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment) (c : w64),
  ¬ D.WF ∨ D.nc ≤ uint.nat c →
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (App (Val (@! examples.swiftnet.Client)) (Val #v)) (Val #c))
  {{ RET #(); True }}

abbrev examples.swiftnet.Master.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (v : examples.swiftnet.Deployment),
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗ serverRes γ 0 }}
    (App (Val (@! examples.swiftnet.Master)) (Val #v))
  {{ RET #(); True }}
abbrev examples.swiftnet.Master.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment), ¬ D.WF →
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (Val (@! examples.swiftnet.Master)) (Val #v))
  {{ RET #(); True }}

abbrev examples.swiftnet.Replica.spec : Prop :=
  ∀ (γ : SwiftNames netDistGF) (i : Nat) (v : examples.swiftnet.Deployment), i < nReplicas →
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v SwCfg.cfgD ∗ serverRes γ (i + 1) }}
    (App (App (Val (@! examples.swiftnet.Replica)) (Val #v)) (Val #(W64 (i : Int))))
  {{ RET #(); False }}
abbrev examples.swiftnet.Replica.specBad : Prop :=
  ∀ (v : examples.swiftnet.Deployment) (D : swiftpaxos_dist.Deployment) (i : w64),
  ¬ D.WF ∨ D.nr ≤ uint.nat i →
  {{ isPkgInit swiftnetPkg ∗ swiftpaxos_dist.deployRepr v D }}
    (App (App (Val (@! examples.swiftnet.Replica)) (Val #v)) (Val #i))
  {{ RET #(); True }}
```

(The written files carry the `(Gg := hG.goose_globalGS)`/`(G := …)`/`(GF := netDistGF)` arguments and
`(PROP := IProp netDistGF)` the block above drops.)

**The rest of the driver, for three helpers** (each module from `old/swiftpaxos-driver/`, moved back and
adapted; specs in the foundation modules above unless said; every proof takes its callees' specs):

*Orchestrator*:
- `OrchParts.lean`: `choose.wp_proof` (now `choose(n)`: `Conf{N: n, …}`; post `c.valid ∧ c.n = uint.nat
  n`), `plan.wp_proof` (`plan(conf, nc)`: `rand.Intn(int(nc))`, `planOk`'s `< nClients`, `Node <
  c.n` by `rand.Intn(int(conf.N))`), `mine`, `Conf.encode`, `Conf.String` unchanged; add
  `serveAddrs.wp_proof` (a loop over `d.Clients` appending `Serve`: `deployRepr`'s `v.Clients' ↦*□`, as B1's
  `Deployment__Addrs.lean`).
- `OrchSend.lean`: `sendConf.wp_proof` unchanged but `kit_ed_init` → `swiftnet_ed_init`, `KitDeps` → `Deps`.
- `OrchNew.lean`: `configure.wp_proof` (the spec is in `OrchPartsDefs`): four loops now (the master's
  `d.Master.Conf`, `for _, r := range d.Replicas`, `for c, cl := range d.Clients` twice) in place of
  `at(addrs, …)`; each address's protocols from `confEnv` (index `0` the master's, `i + 1` replica `i`'s:
  `replica_get`; client `c`'s: `client_get`); `allPredsReg_of` over `List.range nClients` and `c.n =
  nReplicas`. `New.wp_proof` goes (no `New`; `Orch` calls `choose`, `conf.write`, `plan`, `configure`).
- `OrchProof.lean`: `examples.swiftnet.Orch.wp_proof` (`Spec/.../swiftnet/Orch.lean`): `WellFormed` (true, by
  `decide_eq_true SwCfg.cfgWF`), `choose(uint64(len(d.Replicas)))` (`deployRepr_lens`, `nReplicas_bounds`),
  `conf.write`, `plan`, `configure`, then `serveAddrs(d)` in place of `ClientAddrs()`; the rest
  (`remote.Check`, `swS_pendDec`, the masks) as before.

*Client*:
- `ClientNodeAddr.lean`: **gone** (its `at`/`host`/`port` literal proofs have no Go left: the addresses are
  read off `d`, `host`/`port`/`RPCAddr` are B1's).
- `ClientNodeShare.lean`: `clientNodeShare_split γ c (hc : c < nClients)` from `protoP_clientConf`,
  `protoP_clientStart`, `protoP_replica`, `client_get` (were the literal `protoP_confAddrC` etc.); the
  `masterAddr_lis`/`replicaLis_acc` literals from `SwCfg`'s `masterLis_master` (`Start.lean`),
  `wildOf_eq`, `replicaLis_alone`.
- `ClientMachine.lean`: `newClient.wp_proof` (reads `d.Clients[c].Conf`/`.Start` through `deployRepr`'s
  slice and `client_get`; `awaitConf` with `n = nReplicas`, whose `c.n = nReplicas` gives `isSysL`'s; the
  `Sys{d: d, …}` field), `clientNode.wp_proof` (`d.Clients[c].Serve`), and
  `examples.swiftnet.Client.wp_proof` (`Spec/.../swiftnet/Client.lean`: `WellFormed` true, `len(d.Clients) >
  c` by `deployRepr_lens`).
- `ClientConnect.lean`: `Sys.connect.wp_proof` (`hc : c < nClients`): the stagger reads `len(s.d.Clients)`,
  the master's `host(m)`/`port(m)` by `host.spec`/`port.spec` and `masterAddr_hostPort`,
  `sprintf_hostPort_sint` (were `masterAddrPort`, the literal `127.0.0.1:7001`); `swift.NewClient(b,
  int(s.conf.N))` with `isSysL`'s `cf.n = nReplicas`.
- `ClientLeaders.lean`: `Sys.changeLeaders.wp_proof`: `RPCAddr(s.d.Replicas[ch.Node].Addr)` by
  `RPCAddr.spec` and `replica_get` (`replicaRpcAddrs[Node]`), the `rpcHttp` of `nodeEnv`; `callBtl.spec`.
- `ClientOp.lean`: `op.wp_proof`, `op1.wp_proof`, `Sys.returned.wp_proof`: unchanged but `hc : c < 8`
  (`cidOf_pnode`).

*Servers*:
- `Register.lean`: `register.wp_proof` (`register.spec`; unchanged statement): `services`' master entry at
  `masterAddr` by `masterLis_master` (was `by decide`), `addrPort_replica` (B3a's `master/Addr.lean`).
- `ServeProof.lean`: split into `runMaster.wp_proof γ` and `runReplica.wp_proof γ i (hi : i < nReplicas)`
  (`ServeDefs`), and `examples.swiftnet.Master.wp_proof`/`Replica.wp_proof` (`Spec/.../swiftnet/{Master,
  Replica}.lean`): `awaitConf` at `d.Master.Conf`/`d.Replicas[i].Conf` (`deployRepr_master`,
  `replica_get`, `protoP_conf` at `0`/`i + 1`, `srvAckQ`), `n = nReplicas`; the master's port
  `port(d.Master.Addr)` = `masterPort` (`port.spec`, `uint_portNat`), `master.New`/`Run` at `masterLis`; the
  replica's `host(a)`, `port(a)` (`replica_addr_split`, `replicaAddrs_hostPort`), `nodeConfig("r"+digits(i),
  …)` (`wp_digits`, `wp_nodeConfig`), `register(host(a), p, d.Master.Addr)`, `swift.New`, `net.Listen` at
  `RPCAddr(a)` (`RPCAddr.spec`, `replicaRpcAddrs[i]`), `http.Serve`, then the idle loop (`False`).

*Linking (after the three)*: `Link.lean` (the machines' section: `wp_Orch`, `wp_Client`, `wp_Master`,
`wp_Replica` from the proofs above, the four `wp_proofBad`s of `EntryBad.lean` at
`WellFormed.wp_proof`; `swNetDeps`, `wp_swiftNew`, `netRpcHttpHyp`, the server facts as before), then
`BootLinked.lean` (the boot of `swiftnet`'s initializer in its new order, `client` before `swift`), a
`ProgsLinked.lean` (vr's: `orchProg`, `clientProg`, `masterProg`, `replicaProg`, `machines_eq`, the `_bad`
programs) and the top level, for whoever finishes first or the lead.

### B3b-cl: the client machine's proofs (done 2026-12-01, helper h17 of i76)

Branch `swiftpaxos-plain-cl/2026-12-01` (off B3b-0, `d2b955f99a`). `lake build SwiftPaxos` on the VM: 4337
jobs, no error; no `sorry`, no axiom; `etc/tier-check.py --check` passes. Moved back from
`old/swiftpaxos-driver/` and redone over the deployment (`ClientNodeAddr.lean` deleted: its `at`/`host`/`port`
literals have no Go left). No foundation module (Deps, ClientNodeDefs, ...) or B3b-0 spec was changed.

- **`ClientNodeShare.lean`** (defs): `clientNodeShare_split γ c (hc : c < nClients)`, statement unchanged
  (`confAddrC c`/`startAddrC c` are still the `getD`s of `clientNodeShare`); `confAddrC_get`,
  `startAddrC_get` (from `client_get`), the protocols from `protoP_clientConf`/`protoP_clientStart`, the
  master's rpc listener by `Start.lean`'s `masterLis_master`, `replicaLis_acc` (replica `k`'s listener
  `wildOfAddr a` takes `a`: `wildPort_zero`, `portOf_addrOk`). New pure facts for the proofs (one place, as
  proofs import no proof): `len_le`, `idx_lt` (a `uint64` index below a slice's count is in bounds, and its
  `sint.Z` is its `uint.nat`), `len_eq` (`len = W64 count`), `uint_nat_W64_lt` (`c < nClients`).
- **`ClientConnect.lean`**: `Sys.connect.wp_proof γ c (hc : c < nClients)` over `host.spec`, `port.spec`,
  `NewClientLog`, `NewBufferClient`, `BufferClient.Connect.spec`, `Disconnect.spec`, `swift.NewClient.spec`:
  the stagger's `rand.Intn(len(s.d.Clients)*200+1)` (`deployRepr_lens`, `nClients ≤ 8`), `m = s.d.Master.Addr`
  (`deployRepr_master`; `isSysL`'s `s.d ↦□ v` split into its fields), `masterAddrPort` (`sp.addrPort (hostOf
  m) (W64 (portNat m)) = m`, from `master.addrPort_eq`, `addrOk_shape`; was the literal `127.0.0.1:7001`), the
  master's service at `masterLis` (`services`), `cidOf_pnode` from `c < 8`.
- **`ClientLeaders.lean`**: `Sys.changeLeaders.wp_proof γ c` over `RPCAddr.spec`, `NewBeTheLeaderReply`,
  `callBtl.spec`, `Client.Close`: `s.d.Replicas[ch.Node].Addr` read through `deployRepr`'s slice
  (`ownSlice_elem_acc`, the element's fields), bounds by `idx_lt` (`Node < nReplicas`, the spec's premise),
  `RPCAddr(a)` = `replicaRpcAddrs[Node]` by `replica_get`; the rpc service by `services`' second case.
- **`ClientOp.lean`**: `Sys.returned`, `op1`, `op.wp_proof` unchanged but the `isSysL` patterns (`[SwCfg]`
  in the sections). They need no bound on `c` (`op.spec` takes none; `Sys.connect`'s proof takes it).
- **`ClientMachine.lean`**: `newClient.wp_proof γ c (hc : c < nClients)` (callees `awaitConf.spec`,
  `client.claimGhost.spec`, `Register.spec`, `Sys.changeLeaders.spec`): `n = uint64(len(d.Replicas))` is
  `W64 nReplicas` (`len_eq`), `d.Clients[c].Conf`/`.Start` through `deployRepr`'s slice (`client_get`,
  `confAddrC_get`), each `awaitConf` at `nReplicas` with the futures' `Ok` conjoined with `c.n = nReplicas`
  (which gives `isSysL`'s `⌜cf.n = nReplicas⌝`), the `Sys{d: d, …}` field persisted with `deployRepr`; the
  leader changes' `Node < nReplicas` (`changes_node`, from `Change.valid` and `c.n = nReplicas`).
  `clientNode.wp_proof γ γk c (hc : c < nClients)` (callees `newClient.spec`, `op.spec`, `Codec.spec`,
  `ServeClient.spec`): `d.Clients[c].Serve` is `clientAddrs.getD c ""` (`client_get`), remote's address.
  `examples.swiftnet.Client.wp_proof` (callees `WellFormed.spec`, `∀ γ γk c, c < nClients →
  clientNode.spec γ γk c`) proves `Client.spec`: `WellFormed` true (`decide_eq_true SwCfg.cfgWF`), the branch
  `len(d.Clients) <= c` impossible (`deployRepr_lens`).

What remains of the client side: nothing; its linking (`Link.lean`: `wp_Client` from these with the
callees' linked specs, `host`/`port`/`RPCAddr`/`WellFormed` from B1's proofs) is with the others'.

### B3b-os: the orchestrator's and the servers' proofs (done 2026-12-01, helper h16 of i76)

Branch `swiftpaxos-plain-os/2026-12-01` (off B3b-0, `d2b955f99a`). `lake build SwiftPaxos` on the VM: 4338
jobs, no error; no `sorry`, no axiom; `etc/tier-check.py --check` passes. Moved back from
`old/swiftpaxos-driver/` (`git mv`) into `SwiftPaxos/Proof/.../examples/swiftnet/` and redone over the
deployment; every `wp_proof` takes its callees' specs (or `SwNetDeps`) as hypotheses. No spec of B3b-0
changed, and no foundation module was edited.

- **`OrchParts.lean`**: `choose.wp_proof` (`choose(n)`: `c.n = uint.nat n`, the three draws), `plan.wp_proof`
  (`Client` from `rand.Intn(nc)`, `Node` from `rand.Intn(conf.N)`, `1 ≤ N ≤ 7`), `mine`, `Conf.encode` (its
  `c.n < 2^32` from the new `Conf.valid`), `Conf.String` unchanged; new **`serveAddrs.wp_proof`** (a range
  loop over `d.Clients` appending `Serve`, invariant `(clients.take k).map serve`). `math.rand.Hyps` gone
  from the variables (Perennial proves `Intn`: `Proof/math/rand/IntnPos.lean`).
- **`OrchSend.lean`**: `sendConf.wp_proof`, unchanged but `KitDeps` → `Deps`, `kit_ed_init` → `swiftnet_ed_init`.
- **`OrchNew.lean`**: **`configure.wp_proof`** (spec `OrchPartsDefs.configure.spec`): the master's loop at
  `d.Master.Conf` (`deployRepr_master`, `confAddrs[0]`), a range loop over `d.Replicas` (`replica_get`:
  `confAddrs[k+1]`, `srvAckQ γ (k+1)` = replica `k`'s registration; invariant the registrations of the first
  `k` replicas), one over `d.Clients` with its index (`client_get`, `mine(cs, uint64(c))`, the client's
  registration), then the start messages (`clientStartAddrs`, `conf.startP` with `allPredsReg_of`, now over
  `List.range nClients`). `New.wp_proof` gone. (`lt_of_toNat`/`eq_of_toNat`: an `omega` inside the loop
  proofs left a kernel-rejected auxiliary proof; the two lemmas avoid it.)
- **`OrchProof.lean`**: **`examples.swiftnet.Orch.wp_proof`** against `Spec/.../swiftnet/Orch.lean`'s spec:
  `WellFormed` (true, `decide_eq_true SwCfg.cfgWF`), `choose(len(d.Replicas))` (`deployRepr_lens`,
  `nReplicas_bounds`), `conf.write`, `plan(conf, len(d.Clients))` at `W64 nClients`, `configure`, `Sleep`,
  then `remote.Check` at `serveAddrs(d)` (persisted, length `nClients ≤ 8`); the namespace lemmas
  (`lintestN_sw`, ...) stay in `cnode`. Callees: `WellFormed`, `choose`, `plan`, `configure`, `serveAddrs`,
  `Model`, `Codec`, `Gen`, `remote.Check`.
- **`Register.lean`**: `register.wp_proof` (`register.spec`, unchanged): the args' frame bound from
  `Net.addrOk_length` (21 bytes, was the literal 14), `services`' master entry by `lisAcceptsB_iff` of
  `masterLis`'s acceptance of `masterAddr` (was `by decide`).
- **`ServeProof.lean`**: the kit's `serve` split into **`runMaster.wp_proof γ`** (`awaitConf` at
  `d.Master.Conf` with `n = nReplicas`, `Register`, `port(d.Master.Addr)` = `masterPort`, `nodeConfig`,
  `master.New`/`Run`; `worldOk_of` over `masterLis` by `masterLis_alone` + `masterAddr_not_sw`),
  **`runReplica.wp_proof D γ i (hi : i < nReplicas)`** (`d.Replicas[i]` through `ownSlice_elem_acc` and
  `iStructNamed`; `awaitConf` at `.Conf`, `port`/`digits`/`nodeConfig`/`host`, `register(host(a), p,
  d.Master.Addr)` with `sp.addrPort (hostOf a) (W64 (portNat a)) = a`, `setMaxDesc`, `swift.New` (the peer
  listener `replica.wildOf a = wildOfAddr a` by `wildOf_eq`, every replica address's protocols from
  `replicaLis`: `srv_lis_replicaAddrs`), `rpc.Register`, `HandleHTTP`, `net.Listen` at `RPCAddr(a)` =
  `replicaRpcAddrs[i]`, `http.Serve`; a listen error now falls through to the idle loop, as the Go does),
  **`examples.swiftnet.Master.wp_proof`** and **`examples.swiftnet.Replica.wp_proof`** (`WellFormed` true;
  the index check false by `deployRepr_lens`). `Server.wp_proof` gone. The literal-address lemmas
  (`replicaAddrs_addrPort`, `wildOf_lis`, `lis7001_not_rpc`) are replaced by deployment facts; ServeProof
  no longer imports `ClientNodeShare` (its own `srv_replicaLis_acc`, `srv_lis_replicaAddrs`).

What remains of B3b: the client side (h17), then the linking (`Link.lean`: `wp_Orch` from
`Orch.wp_proof` with `choose`/`plan`/`configure`/`serveAddrs`/`sendConf`/... linked, `wp_Master` from
`runMaster.wp_proof`, `wp_Replica` from `runReplica.wp_proof` at `swNetDeps`, the `wp_proofBad`s),
`BootLinked`, `ProgsLinked` and the top level.

### B3c: the linking layer and the top-level proof (done 2026-12-01, helper h19 of i76)

Branch `swiftpaxos-plain-top/2026-12-01` (off B3b-cl, `e7f373e936`, with B3b-os merged, `80cc0eebb2`).
`lake build SwiftPaxos` on the VM: 4486 jobs, no error; **`swiftpaxos_robust` proved**, no `sorry`, no
axiom added (its `#print axioms`: exactly the collection's baseline, gob's, os/signal's `Notify`, Net's
net/http and context axioms); `etc/tier-check.py --check`, `etc/gen-driver-boottable.py --check`,
`etc/gen-init.py --check` pass. All in `SwiftPaxos/Proof/.../examples/swiftnet/`; `old/swiftpaxos-driver/`
is empty and deleted.

- **`BootLinked.lean`** (moved back, redone for the new initializer order: remote, `dlog`, `config`,
  **`client`** (net/rpc's and net/http's first runs inside it), ..., net/http, ..., **`swift`**
  (concurrent-map's first run inside it, `client`'s second), `master`, net/rpc, ...): tables `bootS1`
  (all six owned), `bootS2` (in `swiftnet`'s body), `bootSR` (in `client`'s, before net/rpc's),
  `bootSW` (`swift`, concurrent-map: between `client`'s first run and `swift`'s), `bootSC`
  (concurrent-map); `boot_client` now ends at `gOff bootSW G` and returns `client.ghostFresh ∗
  rpcBootRes`; `boot_swift` returns `swift.mutGlobalsInit` only; `boot_swiftnet` gathers `bootRes`
  (same definition). net/rpc's and net/http's facts at `gOff bootSW G` (for `RpcFirstInit` and for
  `swiftnet`'s own net/http import) are the boot table's `wfX_net_rpc`/`wfX_net_http`:
  **`etc/gen-driver-boottable.py`** gained `wfx_chain` (an owned library of `wfx` may import another,
  net/rpc's net/http, each taking its `pkg_id.r ∉ S`); only swiftpaxos's entry sets it (with `wfx`
  net/rpc, net/http), so Net's and vr's tables are unchanged.
- **`Link.lean`** (moved back, hand-written as vr's: there is no `etc/gen-link.py` mode for either):
  `wp_WellFormed` (over `Deployment.Addrs`, `AddrOk`/`decimal`, `RPCAddr`/`host`/`port`, `portAlone`),
  `wp_Orch` (`Orch.wp_proof` with `choose`, `plan`, `configure` over `sendConf`, `serveAddrs`, the model,
  codec, generator and `remote.Check`), `wp_Client` (`Client.wp_proof` over `clientNode`/`newClient`/
  `changeLeaders`/`op`/`connect`; `connect` takes the plain `BufferClient.Connect.spec`, `wp_Connect`, not
  the `G` form), `wp_Master` (`runMaster`), `wp_Replica` (`runReplica` at `swNetDeps`, `register`,
  `setMaxDesc`, `wp_swiftNew`), and the four `wp_*_bad` (`wp_proofBad` at `wp_WellFormed`, in a section
  without `SwCfg`); the `srv` and `machines` sections now take `[SwCfg]`.
- **`ProgsLinked.lean`** (vr's): `swiftpaxos_dist.{orchProg,clientProg,masterProg,replicaProg}`,
  `machines_eq` (`rfl`), `machines_getElem?` (four kinds); the machines' shares `orchMach` (`Orch.spec`'s
  precondition), `clientMach` (`clientNodeShare` with the persistent `clientPers`: link invariant, the
  serve addresses' remote protocols, remote's map), servers' `serverShare` (master `0`, replica `i` at
  `i + 1`); `swPs` and `swPs_split` (`machines`' order); `wp_boot` (`boot_swiftnet` at `getIsPkgInit`),
  `bootRes_client`, `bootRes_server`; `wp_orchProg`, `wp_clientProg`, `wp_masterProg`, `wp_replicaProg`
  (from the entry points' specs, as hypotheses) and the four `_bad` programs (from the `specBad`s).
- **`TopLevelRobustness.lean`**: `theorem swiftpaxos_robust : swiftpaxos_robust.spec`, vr's structure:
  `by_cases hD : d.WF`; well formed: `SwCfg := ⟨d, hD⟩`, `robust_of_distProtoLisRBTT_sha` at `swAddrs`,
  `swLas` (`swAddrs_nodup`, `swAddrs_ok`, `swLas_pairwise`, `swLas_disj`; the network's start from
  `Robust`'s `extsInitGlobal`/`extsInitLocal`, `hg.1`, `(hl m _).1`: no `DistDeploy` premise), `sw_start`,
  remote's `mapCtx_alloc` over `clientAddrs` (nodup as a sublist of `swAddrs`), their protocols, the
  pending library, then the four machine kinds (instances per machine as before: `swiftHyps_holds`,
  `hyps_holds`, `Notify.wp_proofUsr1Sigs`, `swiftOsRandom_holds`, `netRpcHttpHyp`, `rpcFirstInit_of` at
  the machine's thread bound); malformed: the bridge at no address and no listener, every machine's
  `_bad` program. (The boot's statement names a client count, `RpcBoot.lean`'s section binding
  `SwCounts`; on a malformed deployment the proof passes a dummy one, which nothing uses.)
  `TopLevelDefs`/`TopLevelWitness` not recreated (no witness).
- `etc/tcb-collections/swiftpaxos.txt`: the roots pattern already covers `Link`/`TopLevelRobustness`; its
  header now names `swiftpaxos_robust` as proved.

### Review fixes (Upamanyu, 2026-12-01; helper h30 of i76, branch `swiftpaxos-plain-v/2026-12-01`)

- **Point 1, distinct values**: `Gen(c, j)` puts `"v<c>-<j>"` (was `"v0".."v999"`); `gens(nc)` is remote's
  generator, client `c`'s `j` from its own `atomic.AddUint64` counter (rabia's). `Model()` unchanged (it
  never assumed distinct values). Translation regenerated; `PkgTable`/`BootTable` regenerated (`swiftnet`
  imports `sync/atomic`), `BootLinked` runs its initializer before `sync`'s. Proof: `KitModel`'s
  `Gen.spec` became `gens.spec`; `ModelProof`'s `wp_Gen` (the existing `wp_digits` at 20 digits: values
  of at most 42 bytes, below `KIn`'s `2^48` and the `2^16` of `MaxVal`) and `gens.wp_proof` (rabia's:
  the counters' slice in an invariant); `Orch.wp_proof` takes `wp_gens`; `Link` passes it. Statement
  header: "What porcupine is asked to accept" says the values are distinct. 14 runs of
  `TestDeployment`: all `Ok`, 320 operations answered.
- **Point 3, the start message**: kept, §7 Q8.

### Bounds raised: 30 replicas, 32 clients (done 2026-12-01, helper h32 of i76, etcd-grove#76)

Branch `swiftpaxos-plain-b/2026-12-01`; no axiom, `sorry` or premise added; the statement's text
changes only in its header's bounds sentences.

- **Replicas, 7 → 30.** `replica/QuorumPure.lean`: `qcomb_length_le` (`|qcomb k l| ≤ 2 ^ |l|`),
  `qcomb_of_sublist`, `exists_quorum_mem` (the `N/2+1` consecutive replicas around `l`), so
  `numAQ_pos` (`0 < numAQ N l ≤ 2 ^ 30`) and `quorums_length` hold for every `N ≤ 30` instead of by
  `decide` up to 7. `QuorumOkDefs.lean`: `maxBallot_val` by `BitVec.toInt` arithmetic (was a
  `match` over N), `sameHigher_emod` bounds `q * m` by `|h|` (`Int.natAbs_tdiv`), not by `2^31 · 35`.
  The four `match N` of `replica/Sender.lean`, `swift.srem_m1` (`BeTheLeaderDefs.lean`) and
  `New`'s quorum size (`swift.half_succ`, `NewProof.lean`) by `word`/`toInt` lemmas.
  `AliveQuorum`'s `tries ≤ 36` became `≤ 2^30 + 1`. `sp.inv` has 30 replica slots
  (`allPNodes`, `alloc`, `k < 30`; nodup from `List.nodup_range`, no `decide`); every `N ≤ 7`
  premise is `N ≤ 30` (a literal, as before: `omega` does not unfold a named constant).
- **Clients, 8 → 32.** `swift/SyncFits.lean`: `sp.recoverSync_deps_sum` (the dependency lists hold
  at most `2 · |M|` ids in all; amortized over `unpaid`, the non-puts no later put of their key has
  paid for: `unpaid_snoc`, `cntK_snoc`, `since_length`) replaces `recoverSync_deps_len` (each list
  at most `|M| + 1`, quadratic), so `syncFits_of` holds for `|M| ≤ 32 · 1000`. The sequence-number
  bound is `MaxOps` = 1000 (was `2 ^ 10`: `invBody`, `client/GhostDefs`, `ISpecs`,
  `BufferClient__{Read,Write}` specs, `L2Laws`, `ClientOp`, `RepsOkInv`), `SwCounts.nc_le` is
  `nc ≤ 32`, `small_ids_len` `32 · 2 ^ 32`, `w32_succ_toInt` without enumeration.
- Go: `MaxReplicas = 30`, `MaxClients = 32` (`deployment.go`, comments with the code's limits 34 and
  about 130); TestDeployment's run sizes stay small (`runMaxReplicas` 7, `runMaxClients` 6).

### Replicas raised to 34, the code's limit (done 2026-12-01, helper h44 of i76, etcd-grove#76)

Branch `swiftpaxos-34/2026-12-01` (on `swiftpaxos-plain` @ `b5f2296ce1`); no axiom, `sorry` or
premise added; the statement's text changes only in its header's replica sentence.

- `replica/QuorumPure.lean`: the `2 ^ N` bound (`qcomb_length_le`, `quorums_length`) is gone.
  `pascalRow`/`pascal` (Pascal's row `n`, built row by row), `qcomb_length` (`|qcomb k l| =
  C(|l|, k)`), `qcomb_filter_mem_length` (the `k+1`-subsets of a duplicate-free `L` containing `a ∈
  L`: `C(|L|-1, k)`), so `numAQ_eq` (`numAQ N l = C(N-1, N/2)` for `l < N`); `pascal_half_lt`
  (`C(N-1, N/2) < 2^31` for `N < 35`, `decide +kernel`: no `native_decide`, no axiom);
  `numAQ_pos` now gives `numAQ N l < 2 ^ 31` and `numAQ_lt` covers any `l` (none for `l ≥ N`), for
  `subsets`' per-leader precondition (`QuorumSet.lean`). `QuorumOkDefs.lean`'s `sameHigher_emod`/
  `sameHigher_leader` take `m < 2^31` (was `≤ 2^30`; `|q·m| ≤ |h|` needs nothing more);
  `AliveQuorum`'s `tries ≤ 2^31 + 1`. `RepsOkInv`: `34 · 32 · 1000` still far below `2^31`.
- Every `N ≤ 30` premise is `N ≤ 34`; `sp.inv` has 34 replica slots (`allPNodes`, `k < 34`);
  `DeployDefs.maxReplicas` 34, `Start`'s `List.range (34 - nReplicas)`.
- Go: `MaxReplicas = 34` (`deployment.go`, its comment the derivation: `C(33,17) = 1166803110 <
  2^31 < C(34,17) = 2333606220`); the translation regenerated (`etc/goose.py --project swiftpaxos`).

### Clients 32 → 130, gob's real limit (done 2026-12-01, helper h45 of i76, etcd-grove#76)

Upamanyu's review (item 2): the client bound at the code's own limit. One trusted axiom widened,
`encoding.gob.wireFits_of` (`Proof/encoding/gob/Vocab.lean`, and `sp.GobFmt.fits_of`, `Wire.lean`):
`m.cEnc.length < 2 ^ 31 → wireFits m` became `m.cEnc.length < 2 ^ 33 - 2 ^ 12 → wireFits m`. gob's value
message is at most the measure plus 13 bytes (re-derived from go1.27.3's `encode.go`/`encoder.go`;
review and tests: `notes/axiom-review/gob-wirefits-2-33.md`), and the encoder refuses one of `2 ^ 33`
bytes or more. `swift.syncFits` is the new bound, `syncFits_of` takes `|M| ≤ 130 · 1000`
(`43 + 65656 · 130000 = 8535280043 < 8589930496`; 131 clients: `8600936043`, over `2 ^ 33`).
`SwCounts.nc_le` is `nc ≤ 130`, `maxClients` 130, the registered-command bounds `130 · 1000`
(`sp.cmds_bound`, `sp.cmds_len`, `RepsReg`, `RunArmSync`, `SyncAux`), `small_ids_len`
`130 · 2 ^ 32` (still under `depWf`'s `2 ^ 62`), `w32_succ_toInt`/`cidOf_pnode` `c < 130`. The
couplings hold: `RepsOkInv`'s reports' total `30 · 130000 < 2 ^ 31` (`34 · 130000` too). Go:
`MaxClients = 130` with the derivation in its comment; the statement header's bound sentence.
`swift/gobfits_test.go`: the measure-plus-13 bound on small values of every shape, and (with
`SWIFT_GOB_BIG=1`) 130 clients' worst-case `MSync` accepted and decoded, 131 clients' refused.

The two branches merged (branch `swiftpaxos-bounds/2026-12-01`, helper h58 of i76): 34 replicas and
130 clients together; `RepsOkInv`'s reports' total `34 · 130 · 1000 < 2 ^ 31`; the statement header
states both bounds.
