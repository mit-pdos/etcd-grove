# gryff as a plain top-level example (2026-12-01; etcd-grove#76)

Branch `gryff-plain-h8/2026-12-01` (helper h8 of #76's lead), off `gryff-plain/2026-12-01` `31a46f6816`.
Template: vr (`notes/vr-plain-plan.md`, landed: `Vr/`, `examples/dsverify/vr/examples/vsrnet/`); models
read: `notes/rabia-plain-plan.md`, `notes/swiftpaxos-plain-plan.md`, `notes/craq-plain-plan.md` (their
branches), and epaxos's driver in progress (helper h7: the same master/replica shape as gryff's, whose
`Deployment` this one follows field for field).

## State (2026-12-01): phase 1 done (this plan and the Go driver change); phase 2 (the Lean) not started

Phase 1 changes only our driver, `examples/dsverify/gryff/examples/gryffnet/` (§2); the fork's packages
(`src/`) are unchanged. No Lean file is touched, so the branch is **not landable** until phase 2:
`etc/goose.py --check` (the translation of `gryffnet` and of the deleted `cmd/`) fails until phase 2
regenerates the translation and retires the kit, as on vr's branch after its phase 1.
(`etc/dsv/kitgen.py --check --no-codecs gryff` still passes: gryff's `KITGEN` writes no Go mains.)

Decided before this plan (coordinator-E, #76, 2026-12-01; not reopened): names `gryff_robust`,
`gryff_dist`, goose project `gryff`, collection `gryff.txt`, part `Gryff/`; no corollary at the old
deployment; no `go.BasicIntoValInj` binder; N = the number of servers (every server machine runs the
system); the common homes (math/rand, `Bounds`, ...; §4) are being made on swiftpaxos's branch;
existing trust-boundary axioms stay named axioms (`context`'s two, `math.rand.Seed`, Net's interim
net/http init axioms; trust reductions are later items, §7); no statement premise of any kind.

**Two findings that shape the plan.** (1) The proof is for **three replicas**: the protocol model and
every pure unit (`Pure*`, including **`PureLc`, stated over `Fin 3`**: `execSeq (r : Fin 3)`,
`proj_ind (r : Fin 3)`, ...; `Cfg gNet` with three replicas), and the handlers' proofs, `Fin 3` in 224
files (1636 lines). So `WellFormed` fixes the number of replicas at 3, a bound of the proof (Q1).
(2) The proof bounds a run's client **requests by 24** (6 clients x `K` = 4: the model's `nReqs < 24`,
the tags' `ts <= 72`), so today's proof covers at most 6 clients; the Go takes `MaxClients = 2^18`,
which needs that budget made a parameter (Q2).

## 1. The deployment's bounds (from the Go)

What Gryff, its master and the driver support, and so what `WellFormed` checks
(`examples/dsverify/gryff/examples/gryffnet/deployment.go`):

| check | why | where |
|---|---|---|
| exactly `NReplicas` = 3 replicas | **the proof's, not the code's.** Gryff, the master and the driver are generic in the number `N` of replicas: `masterlib.NewMaster(numNodes, …)` waits for `N` registrations (`src/masterlib/master.go:28`, `:64`), quorums are `N/2 + 1` (`src/gryff/sdprmwhandler.go:492`, `:648`, `:735`; `gryffcommon/coordinator.go:464`), the EPaxos RMW handler sizes everything by `r.N` (`epaxosrmwhandler.go:175-204`), and the driver passes `len(d.Replicas)` and sends client `c` to replica `c mod len(d.Replicas)`. Measured (the deployment test with the constant changed, not committed): `N` = 2, 4, 5 run and every operation is answered, porcupine `Ok`; `N = 1` answers only writes (its reads and CASes are never answered: liveness, not safety; porcupine `Ok`). The proof is over `Fin 3` throughout (above), its listeners and registry over three ports (`Proto/Wire.lean:54` `portAddr`, `Rpc/Defs.lean:146`) | `deployment.go:29` (`NReplicas`), `:104` |
| 1 to `MaxClients` = 2^18 clients | **the proof's** (Q2). Today's proof: a run's requests are a budget of 24 units, 4 per client node (`Names.lean:40`, `Proto2/InvDefs.lean:206-215`: every replica has handled fewer than 24 client requests, the model's `nReqs`; `PureLa/Inv.lean:42`: tags' `ts <= Tc <= 72 = 3 * 24`; `Shares.lean:72`: Gryff client id `c + 6g`), so 6 clients. Made a parameter `B = K * nc`, it must keep every replica's own instances inside its instance row, `2^21` slots (`epaxosrmwhandler.go:197`, the model's box, `Model/Types.lean:18`, `Model/StepEpaxos.lean:37`: "a new instance's slot is below 2^21 (budget)"), and `ts <= 3B` an int32: `B = 4 * 2^18 = 2^20` does, with margin. The code's own bounds are wider: Gryff client ids are int32s (`int32(c + nc*g)`, `g < K`, `gryffnet.go`'s `connect`), which `gryffcommon.ShiftInts` sign-extends (`coordinator.go:219-221`), so they must stay below 2^31 (`nc * K <= 2^31`, 2^29 clients); a replica's own RMW instances (one per CAS it coordinates, one CAS per client of `K` = 4 operations) must stay below `2^21` (about `3 * 2^21` clients) | `deployment.go:35` |
| every address `AddrOk` (the net extension's `addrOk`: canonical `a.b.c.d:p`, first octet 1-223, port outside Linux's ephemeral range), the replicas' net/rpc addresses `RPCAddr(r)` (`host:port+1000`) too | a replica registers `strings.Split(a, ":")`'s host and `atoi` of its port (`gryffnet.go`, `Replica`), the master renders them with `fmt.Sprintf("%s:%d", …)` (`master.go:132`) and hands the list to every replica, which dial it (`genericsmr.go:282`): on a canonical address the rendering is the address itself; the master dials `fmt.Sprintf("%s:%d", addr, port+1000)` (`master.go:76`), which must be a valid address too (a replica's port must not be 31768-32767 or above 64535); the net model's check (`DistDeploy`'s `∀ a ∈ addrs, addrOk a` today) tells configured addresses from accepted connections' ephemeral sources | `deployment.go:101-122`; `AddrOk`/`decimal` copied from vsrnet (itself hraftnet's) byte for byte, `host`/`port`/`itoa`/`RPCAddr` from epaxosnet's (h7) |
| every address (and every `RPCAddr`) distinct from the others | one machine per address; the replicas' Gryff ids are the master's registration order, keyed by the rendered address (`master.go:132-139`: two replicas at one address would register as one, and the master would wait forever) | `deployment.go:116-122` |
| the port of every address a server listens at on every local address (the master's, each replica's, each `RPCAddr`) the port of no other address | the master listens at `":port"` (`master.go:43`), a replica at `":port"` for peers and clients (`genericsmr.go:351-353`, `a[strings.Index(a, ":"):]`) and at `":port+1000"` for net/rpc (`serverlib.Serve`, `server.go:16`): such a listener takes every connection to its port on its machine, and in the net extension every valid address with its port (dsv-epaxos's D21; the proof's `gryffLas_pairwise`, `gryffLas_disj` today, `Start.lean:72-89`). Clients' ports may repeat on different IPs | `deployment.go:123-127` (`portAlone`, `:131`) |

Per client: 1 to `K` = 4 operations (`Orch` draws it), as today; the client answers at most `K`
(later ones unknown). Values: `Gen(c, j)`'s `100*(c+1) + j` are already distinct for every `c` (`j <
K < 100`): unchanged. The clients' start stagger `Start(nc)` is now over the deployment's number of
clients (was `NC` = 6).

## 2. The Go change (done)

`examples/dsverify/gryff/examples/gryffnet/` (our driver; the fork's `src/` unchanged):

- `deployment.go` (new): `Deployment{Master, Replicas, Clients}` (epaxosnet's shape: the master's
  address, the replicas', the clients' serve addresses), `NReplicas`, `MaxClients`, `RPCOff`, `host`,
  `port`, `itoa`, `RPCAddr`, `Deployment.Addrs()`, `WellFormed`, `portAlone`, `AddrOk` and `decimal`
  (vsrnet's, byte for byte), `ExampleDeployment()` (the old fixed addresses).
- `gryffnet.go` (was `kit.go`): a package header in vsrnet's style (the machines, the workload, exactly
  what porcupine accepts); `Orch(d)`, `Client(d, c)`, `Master(d)`, `Replica(d, i)` (0-based), each first
  `WellFormed(d)` and an index check, returning at once if either fails; `Sys` carries the replicas'
  addresses and the number of clients (`newSys(reps, nc, c)`), client `c` dials replica `c mod
  len(reps)` (was server `2 + c mod NReplicas` of the fixed list) under Gryff client id `c + nc*g`;
  `Start(nc)`; `Master`/`Replica` are the old `serve(id, addrs)`'s two branches (the same
  `strings.Split`/`atoi` of the address, `NewMaster(len(d.Replicas), port)`, `RegisterWithMaster(host,
  port, d.Master)`, `serverlib.Serve(port + RPCOff)`). Gone: `NC`, `ServerAddrs()`, `ClientAddrs()`,
  `Server(id)`, `serve`.
- `model.go` (new, moved from `kit.go` unchanged): the register model (`In`, `Out`, `apply`, ...,
  `Model`) and `Codec`. (The move reorders `gryffnet`'s imports in the translation, `pkgImportedPkgs`:
  porcupine now after `state`; harmless, regenerated.)
- `cmd/` (the eleven per-machine mains) deleted: the programs are the entry points applied to the
  deployment's Go value, as vr's and hraft's.
- `gryffnet_test.go` (was `kit_test.go`): `TestWellFormed` (2000 random deployments over the whole
  address space AddrOk allows, servers on one IP or on IPs of their own, 1-40 clients; the corners:
  one client, `MaxClients` clients, clients sharing a port on different IPs, `ExampleDeployment`; 31
  kinds of malformed ones refused: 0/2/4 replicas, no client, `MaxClients + 1`, empty, repeated
  addresses within and across roles, an address equal to a replica's `RPCAddr`, an `RPCAddr` in the
  ephemeral range or above 65535, a client or another server at a server's listening port, ephemeral
  port, no port, empty port, host name, leading zero, port 0, empty address, octet 256, class E, first
  octet 0, a wildcard address), `TestBadDeployment` (every program returns at once on a malformed
  deployment, and `Client`/`Replica` on an index that is no machine's), `TestDeployment` (non-vacuity:
  `GRYFFNET_RUNS` runs, default 4, `GRYFFNET_PAR` at once, default 2; each a random well-formed
  deployment of 1 to 8 clients on loopback addresses (127.0.0.0/8: servers on one IP or several,
  ports free on every local address and below the ephemeral range), every machine a process of its
  own (this test binary re-executed with the deployment as JSON and its role: net/rpc's
  `DefaultServer` and `DefaultServeMux` are per process) running the real `Master(d)`, `Replica(d, i)`,
  `Client(d, c)`, then `Orch`'s steps with `remote.Run` in place of `remote.Check`, 1 to `K` operations
  per client: porcupine must accept every history and every run must answer operations (no machine
  stuck at its start), and over the runs a read must find a value), and the old `TestControlPhantom`,
  `TestModel`, `TestGen` (now over 1000 clients), `TestOpNoServer`, `TestCodec`; `rpc_gen_test.go`
  unchanged.
- `rpc.toml`: its comment only ("the gryff driver"); `rpcgen.py --check` passes.

Results (go1.27.3, `GOTOOLCHAIN` as `etc/goose.py` pins): `go build ./...`, `go vet ./examples/gryffnet/`,
`gofmt` clean; `go test ./examples/gryffnet/` passes (10 s). `go test ./...` fails only on vet findings
in the fork's own packages, which have no tests (`src/genericsmr/genericsmr.go:370`, a `log.Println`
with `%v`; `src/gryff/epaxosrmwhandler.go:1582`, a `dlog.Printf` with one argument too many: unchanged
code, as before this branch); `go test -vet=off ./...` passes. `GRYFFNET_RUNS=48 GRYFFNET_PAR=6`: 48
runs in 39 s, porcupine `Ok` in every one, **634 of 634 operations answered**, 254 reads found a value,
239 clients over the runs (1 to 8 per run). (The model build, `-tags netmodel` over a
`models/goroot.py` GOROOT, was not run.)

`etc/goose.py --check --project dsv-gryff`, with `etc/dsv/gryff.py`'s package list without the eleven
`./examples/gryffnet/cmd/*` entries (`packages=[…the sixteen ./src/… unchanged…, "./examples/gryffnet"]`;
a local edit, not committed: phase 2's) translates the new package without error and reports the
expected 24 differing files (`Code` and `GeneratedProof` of `examples/gryffnet` and of the eleven
removed commands).

## 3. The statement (draft)

Name `gryff_robust` (`gryff_remote_robust` retires), definitions in `gryff_dist`. Its form is vr's,
rabia's and craq's: every deployment, no premise, the machines from `gryff_dist.machines d σ`, the
structure, `deploymentLit` and `machines` in the statement file (no `TopLevelDefs.lean`, no
`TopLevelWitness.lean`). It differs from vr's in **the thread bound, fixed** at `rpcThreadBound`
(`2 ^ 30`, `Net/Proof/.../examples/lib/remote/Bounds.lean`), as today and as craq's and swiftpaxos's:
the master and the replicas run net/rpc's server under net/http's `Serve`; Net's
`Server.ServeCodec.spec` needs the machine's `threadBound <= 2 ^ 31` (the server's `sync.WaitGroup`
counter is an `int32`) and net/http's first initialization (`net.http.wp_init_first`) `<= 2 ^ 30` (the
reader-slot pools of `DefaultServeMux`'s `RWMutex`). One assumption class, `gryffnet.Assumptions`:
today's statement also binds `[rpc_sem : net.rpc.Assumptions]`, which `gryffnet.Assumptions` already
gives (its field `import_rpc_Assumption`, `Dsverify/Code/gryff/examples/gryffnet.lean:6059`), so the
binder goes (as craq's statement has none). The extension is `netExts`.

`Gryff/Spec/gryff/examples/gryffnet/TopLevelRobustness.lean`, draft:

```lean
/- Lean-first (no Rocq counterpart).

**gryff: a register with compare-and-swap replicated by Gryff over Go's net** (dsverify-lab's
gryff-bump-1 fork of Gryff and our driver, `examples/dsverify/gryff`), **over every deployment** `d`
(`gryff_dist.Deployment`, Go's `gryffnet.Deployment`: the master machine's address, each replica
machine's address, each client machine's serve address), passed to every machine's program as a Go
value (`deploymentLit d`, below). Every program first checks `d` (Go's `gryffnet.WellFormed`: exactly
3 replicas, 1 to `2 ^ 18` clients, every address and every replica's net/rpc address (its port plus
1000) valid and distinct from the others, and the port of every address a server listens at on all
local addresses (the master's, the replicas' and their net/rpc addresses) the port of no other
address) and returns at once if the check fails, so the statement takes no premise on `d`: on a
malformed deployment every machine stops after its check. The bounds are the proof's: its model of
Gryff is for three replicas, and it bounds a run's requests (4 per client) so that every replica's
instances stay within Gryff's instance rows (`2 ^ 21` slots) and every tag's timestamp within an
`int32`. The machines (`gryff_dist.machines d σ`, from the local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `gryffnet.Orch(d)`): `remote.Check` of the clients' operations, a number
  drawn at random from 1 to `K` (4) each, against the register with pending operations (porcupine over
  `model.go`'s `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `gryffnet.Client(d, c)`): `remote.ServeClient` at its serve
  address, an operation one Gryff request (a read, a write or an RMW compare-and-swap, as Gryff's
  client sends it in proxy mode) to replica `c mod 3`, over a connection it opens at its first
  operation and after a failure, each time under a fresh Gryff client id; at most `K` answered;
* the master's machine (`σ (1 + m)`, `m` the number of clients, `gryffnet.Master(d)`): Gryff's master
  for the 3 replicas, its net/rpc server under net/http at its port;
* replica `i`'s machine (`σ (2 + m + i)`, `gryffnet.Replica(d, i)`): registers its address with the
  master over net/rpc (which gives its Gryff id and the replicas' addresses), runs a Gryff replica
  (proxy mode, linearizable, the EPaxos RMW handler) for its peers and clients at its port, and serves
  the master's pings over net/rpc at its port plus 1000.

**What porcupine is asked to accept.** An operation is a read, a write of a value, or a
compare-and-swap `CAS(A, B)` (set `B` if the value is `A`; Gryff's reply does not say whether it
swapped) on one int64 register, initially 0; client `c`'s `j`-th is a write of `100 (c + 1) + j`, a
read, a CAS from its own write, a read (and so on), so two writes never write the same value. An
operation whose call fails or gets no reply is unknown. The model (`Model()`) accepts a history only
if its operations can be put in one order, consistent with real time (an operation that returned
before another was called comes first), in which every answered read returns the register's value at
its point, every answered write and CAS takes effect there, and every write or CAS of unknown outcome
takes effect once, at some point after its call, or never. So a read that returns a value no write
wrote, a value overwritten before the read was called, or 0 after an answered write, is rejected. A
read of unknown outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any machine is stuck and none has a
top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless porcupine
accepts the history, this says porcupine accepts every history, under every fault the net extension
allows (connections cut at any read or write, any delay, a dial refused); Gryff's and the driver's own
panics (an index out of range, a nil map) are excluded too.

**The bounds.** Deployment: the proof's (above). Steps: the proof's; remote's clock hands out one
receipt per step and its counters must not wrap (`remoteStepBound`). Threads: Net's net/rpc server
under net/http (`rpcThreadBound`, its `int32` wait-group counter and `DefaultServeMux`'s reader slots).

**Premises**: none. The deployment is checked by the programs (above). `Robust` itself requires every
machine to be a fresh Go process and the machines and the network to start in their extensions'
initial states (no listener, no connection). The class is the translation's package assumption
(`gryffnet.Assumptions`); the extension is the net extension (`netExts`), closed world (only the
deployment's machines use the network). Trusted besides: the Goose translation of the fork and the
driver (`Gryff/Code/gryff/`), with the prophecy patch `etc/proph-patches/gryff/` (prophecy code only,
checked by `etc/prophcheck`), the net/rpc model's codec generated from `examples/gryffnet/rpc.toml`
(`models/net/rpc/rpcgen.py`), Net's net/rpc and net/http models (translated), and the named axioms
listed in `etc/tcb-collections/gryff.txt`: `context.WithCancel.wp_proofValBg`,
`context.WithValue.wp_proofPtr` (Net's interim), `math.rand.Seed.wp_proof` (an environment claim: the
deployment does not set `GODEBUG=randseednop=0`), Net's interim `net.http.wp_init_first` and
`net.http.wp_initialize'`, and the opaque `net.http.godebugHttpmuxgo121`.

This file holds everything the theorem is stated in beyond the translated Go and the framework, in
reading order: the deployment (`gryff_dist.Deployment`, Go's `gryffnet.Deployment` field by field),
the deployment as a Go value (`deploymentLit`), the machines and their programs (`machines`), and the
statement (`gryff_robust.spec`).
-/
module

public import GooseLang.Ext.Net.Adequacy
public import Gryff.GeneratedProof.gryff.examples.gryffnet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace gryff_dist

/-! ## The deployment, as the programs receive it -/

/-- Go's `gryffnet.Deployment`: the master machine's address (where the replicas register), the
replica machines' addresses (`replicas[i]` runs replica machine `i`: its peers and clients reach it
there, the master its net/rpc server at its port plus 1000), the client machines' serve addresses
(`clients[c]` is client `c`'s). Which deployments the programs run is Go's `gryffnet.WellFormed`: 3
replicas, 1 to `2 ^ 18` clients, every address and every replica's net/rpc address valid
(`Net.addrOk`) and distinct from the others, every server's listening port no other address's; on any
other deployment every machine's program returns at once. -/
structure Deployment where
  master : GoString
  replicas : List GoString
  clients : List GoString

/-! ## The programs -/

section programs
variable [GooseExts] [GoGlobalContext]

/-- **The deployment as a Go value**: the composite literal
`gryffnet.Deployment{Master: …, Replicas: []string{…}, Clients: []string{…}}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  let str (a : GoString) := KeyedElement none (ElementExpression go.string (Val #a))
  lit gryff.examples.gryffnet.Deployment.ty
    [fld go!"Master" go.string (Val #d.master),
     fld go!"Replicas" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.replicas.map str)),
     fld go!"Clients" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string) (d.clients.map str))]

variable [GoSemanticsFunctions]

/-- **Every machine of the deployment, none of which crashes**, from the local states `σ k`, each
running `gryffnet`'s initialization, then its entry point on the deployment as a Go value:

* the orchestrator (`σ 0`): `gryffnet.Orch(d)`;
* client `c`'s machine (`σ (1 + c)`, `c < d.clients.length`): `gryffnet.Client(d, c)`;
* the master's machine (`σ (1 + d.clients.length)`): `gryffnet.Master(d)`;
* replica `i`'s machine (`σ (2 + d.clients.length + i)`, `i < d.replicas.length`):
  `gryffnet.Replica(d, i)`. -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (gryff.examples.gryffnet.initialize' #() ;; (@! gryff.examples.gryffnet.Orch) (deploymentLit d), σ 0) ::
    ((List.range d.clients.length).map (fun (c : Nat) =>
      (gryff.examples.gryffnet.initialize' #() ;;
        (@! gryff.examples.gryffnet.Client) (deploymentLit d) #(W64 c), σ (1 + c))) ++
     (gryff.examples.gryffnet.initialize' #() ;;
        (@! gryff.examples.gryffnet.Master) (deploymentLit d), σ (1 + d.clients.length)) ::
     (List.range d.replicas.length).map (fun (i : Nat) =>
      (gryff.examples.gryffnet.initialize' #() ;;
        (@! gryff.examples.gryffnet.Replica) (deploymentLit d) #(W64 i),
        σ (2 + d.clients.length + i))))

end programs

end gryff_dist

/-! ## The statement -/

namespace gryff.examples.gryffnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def gryff_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [gryffnet_sem : gryff.examples.gryffnet.Assumptions]
    (d : gryff_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (gryff_dist.machines d σ) g rpcThreadBound remoteStepBound

end gryff.examples.gryffnet
end Perennial
```

(The machine order is today's: the orchestrator, the clients, then the servers, the master first.
`gryffnet.initialize'` runs every package's first initialization on the machine, as each command's
did, net/rpc's and net/http's and `gryff`'s (its trace prophecy) included, on every machine; the
boot is §4's. The Go package `gryff/examples/gryffnet` is translated at the root `Gryff`, namespace
`gryff.examples.gryffnet` as today. The header's numbers, 3 and `2 ^ 18`, follow Q1 and Q2.)

## 4. What each kit concept becomes, file by file

| today | becomes |
|---|---|
| `etc/dsv/gryff.py` `GOOSE` | an ordinary `Project(name="gryff", root="Gryff", local="examples/dsverify/gryff", …)` in `etc/goose.py`'s `PROJECTS` (vr's), packages without `cmd/` (§2); `lean_roots`: `gryff=Gryff`, the rest as today (remote, `net`, `vendor`, httpguts, `go/token` `=Net`; porcupine and the main tree's `=`); `owned`: `gryff`; `std_models` `net/rpc`, `net/http` unchanged |
| `etc/dsv/gryff.py` `PKGS`/`PROGRAMS`/`MAIN`/`MAIN_GEN`/`HYP_INITS`/`special(g)` | a `Part(name='gryff', root='Gryff', …)` in `etc/gen-init.py`'s `PLAIN_PARTS`: `pkgs` without the eleven `cmd.*`; `programs={'gryff.examples.gryffnet': 'Proof/gryff/examples/gryffnet/PkgTable.lean'}`; `main`, `main_gen` as today; no `hyp_inits`; `special=gryff_special` (today's `special`: `dlog`'s and `gryff`'s configurations, moved unchanged) |
| `etc/dsv/gryff.py` `KITGEN` | gone. The statement is hand-written (§3); `addrs_module`, `defs`, `mains`: gone (below); `challenge_allow`, `allowed_axioms`, `prompt`, `proof_roots`: §6. gryff's `rpc.toml` codec is checked by no gate today: phase 2 adds it to the explicit `rpcgen.py --check` list craq's plan proposes (`etc/gates.sh`) |
| `etc/dsv/_gryff_boot.py` (the four server commands' `Boot.lean`, from each command's `PkgTable.lean`; not in the gates) | a plain generator over **one** program, `gryffnet`'s `PkgTable.lean`, writing one `Boot.lean` (`wp_initialize'_own`: `gryffGlobals`, `bootProph`, `serverBoot`), named for its content (`etc/gen-gryff-boot.py`, or an `etc/gen-driver-boottable.py` entry if its `Driver` can express the excluded sets `wfNo`/`wfS0..2`); its `--check` joins `etc/gates.sh` |
| `Spec/.../gryffnet/TopLevelRobustness.lean` (kitgen's) | `Gryff/Spec/gryff/examples/gryffnet/TopLevelRobustness.lean`, hand-written (§3) |
| `Proof/.../gryffnet/TopLevelDefs.lean` (`boot`, `system`, `gryffKitAddrs`), `Addrs.lean` (`clientAddrs`) | gone: the definitions in the statement file; the proof-side abbreviations (`orchProg`, `clientProg`, `masterProg`, `replicaProg`, `machines_eq` by `rfl`) in `ProgsLinked.lean`; the address lists become functions of `d` in a defs module `Deployment.lean` (vr's `DeployDefs.lean`): `d.addrs`, `rpcAddrs d`, `lisAddrs d` (the seven wildcard listeners, today's `gryffLas`); the proofs take `d` from a class (`GryffCfg`: `cfgD : Deployment`, `cfgWF : cfgD.WF`, vr's `VsrWire.Cfg`) |
| `TopLevelWitness.lean` (`premise_sat%` (renamed 2026-12-05: `assumption_sat%`) of `DistDeploy gryffKitAddrs`) | gone (no premise) |
| `Mains.lean` (414, kitgen's eleven `wp_main`s), `cmd/<n>/{Base,Init,PkgTable,InitLinked,Boot}.lean` (48 generated files) | gone; `Proof/.../gryffnet/PkgTable.lean` generated by gen-init; one `Boot.lean` (above); `ProgsLinked.lean` (`wp_orchProg`, `wp_clientProg`, `wp_masterProg`, `wp_replicaProg` and their `_bad` variants) |
| `Code`/`GeneratedProof` `.../gryffnet/cmd/*` (22, goose's) | gone with the regeneration |
| `Kit.lean`, `KitOp.lean`, `KitProof.lean`, `KitSpecs.lean`, `KitServer.lean` | renamed by content: `ClientSpec.lean` (`Kit.lean`'s client specs), `OpProof.lean` (`KitOp`), `DriverProof.lean` (`KitProof`: `Orch`, `Client`, `Sys`, `connect`, `Op`, `Start`, `Gen`), `Specs.lean` (`KitSpecs`, the entry points' specs), `ServerProof.lean` (`KitServer`: `Master`, `Replica`); new `Deployment.lean`, `WellFormed.lean`, `AddrOk.lean`, `decimal.lean`, `Deployment__Addrs.lean`, `RPCAddr.lean` (with `host`, `port`, `itoa`), `DeploymentLit.lean`, `DeployRepr.lean` (vr's and epaxos's, adapted) |
| `Dsverify/{Code,GeneratedProof,Proof,Spec}/gryff/` (541 files; the proof 470 files, 135k lines) | `Gryff/{Code,GeneratedProof,Proof,Spec}/gryff/` (`git mv`, modules `Gryff.*`) |
| `etc/proph-patches/dsv-gryff/01-trace-prophecy.patch` | `etc/proph-patches/gryff/` (the project's new name); gen-init's `gryff` special names it |
| Lean names: `gryffKitAddrs`, `clientAddrs`, `portAddr`, `replicaAddrs`, `masterRpcAddr`/`Lis`, `replicaRpcAddr`/`Lis`, `ipOf`, `portNum`, `gryffLas`, "the kit" in docstrings; the links' namespace `EtcdGrove.dsvgryff` | the class's functions of `d` (§5); "gryff"/"the driver"; `EtcdGrove.gryff` |
| `notes/dsv-gryff.md` | stays as history; its header points here; `etc/dsv/README.md` drops gryff from the kit lists |
| `etc/tcb-collections/dsv-gryff.txt` | `gryff.txt`, roots `^Gryff/Proof/gryff/`; the axiom lines unchanged |
| `etc/tier-linking.txt:70-73` (`cmd/server{1..4}.Boot`) | one line, the new `Boot` module |
| `etc/exit-allow.txt:21-23` (the fork's `log.Fatal`s) | unchanged (the fork's code, unchanged) |

### What gryff shares with the other Dsverify examples, and where each piece must go

From the import lines of gryff's Lean (every module it imports outside `gryff/`; `git grep`,
2026-12-01) and `etc/importers.py`: **no module outside gryff's tree imports any of gryff's**, so the
conversion touches no other example's proof but through the shared moves below.

| piece | gryff uses | other users | home |
|---|---|---|---|
| `Dsverify/Proof/Bounds.lean` (`remoteStepBound`, `rpcThreadBound`) | the statement, the top level | craq, swiftpaxos, epaxos, paxos, rabia, quepaxa | `Net/Proof/.../examples/lib/remote/Bounds.lean` (exists, vr's; same names): re-point |
| **epaxos's deployment bridge** `robust_of_distProtoLisRBTT` (`Dsverify/Proof/.../swiftpaxos_epaxos/examples/epaxosnet/Bridge.lean`) | the top level (wildcard listeners `las`, the main thread's token for net/http's `Serve`) | epaxos, craq, hraft (`hraftnet`, `antithesis`) | `Net/Statement/DistBridgeLis.lean` (namespace `Net`; moved unchanged by the first conversion to need it, as craq's plan has it): re-point one import and one name |
| `Dsverify/Proof/math/rand/IntnPos.lean` | `Client/Op.lean`, `examples/gryffnet/KitProof.lean` (`Start`'s and `Orch`'s `rand.Intn`) | epaxos, paxos, craq, rabia, quepaxa, swiftpaxos | the main tree's `Proof/math/rand/IntnPos.lean` (exists, vr's): re-point |
| `Dsverify/Proof/math/rand/{Spec,Seed}.lean` (`math.rand.Seed.spec` and its trust-boundary axiom `Seed.wp_proof`) | `Lib/RandHyps.lean`, the top level (`gryff.NewReplica`'s `rand.Seed`, `tupaq.go:157`) | quepaxa (its own `RandHyp` until dsv-fix4, now this axiom) | the main tree's `Spec/math/rand/Seed.lean` + `Proof/math/rand/Seed.lean` (with swiftpaxos's math/rand move, one shared step); the axiom keeps its name `Perennial.math.rand.Seed.wp_proof` |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` (the part's `ExternalInit` registrations) | `src/{masterlib,serverlib}/InitLinked.lean`, `examples/gryffnet/InitLinked.lean` (for Net's `net/rpc`, `net/http`) | every kit | nothing to move: Net's `Net/Proof/runtime/PkgInitNet.lean` registers net/rpc and net/http (craq's answer); gen-init's part machinery emits the import |
| `AddrOk`/`decimal` (vsrnet's, hraftnet's, etcd/dist's) and `host`/`port`/`itoa`/`RPCAddr`/`portAlone`/`WellFormed`'s shape (epaxosnet's, h7) | the driver (new) | vr, hraft (proved copies), rabia, craq, swiftpaxos, **epaxos (the same master/replica deployment, the same `RPCAddr` rule `port + 1000`, the same wildcard checks)** | copies in each part, as the round does (rabia's Q6: one shared Go package and proof is a separate item); epaxos's and gryff's `RPCAddr`/`portAlone` proofs should be written once and copied |
| the facts about the fork's address handling on an `AddrOk` address: `fmt.Sprintf("%s:%d", host, port) = a`, `fmt.Sprintf("%s:%d", host, port + 1000) = RPCAddr a`, `strings.Split(a, ":") = [host, port]`, `atoi port`, `a[strings.Index(a, ":"):] = ":" ++ port`, `fmt.Sprintf(":%d", port)` the same | gryff's master (`Register`'s rendering, `Run`'s dial), replica (`RegisterWithMaster`'s arguments, `waitForPeerConnections`'s listener), driver | **epaxos**: the SwiftPaxos master renders and dials the same way (`master.go`'s `fmt.Sprintf("%s:%d", …)`, `port+1000`) | one module of lemmas over `Net.addrOk` (Net's or the main tree's, beside the `AddrOk` proofs), shared by the two parts; today each part proves the twelve literal cases by `decide` (gryff: `Server/MasterRegister.lean:33` `render_addr`, `examples/gryffnet/StrIndexHolds.lean`) |
| `Proof/runtime/PkgInitFirst.lean`, `Proof/runtime/PkgInitExt`, `Proof/{bufio,path,net/url,crypto/tls,...}/Init`, porcupine's, lintest's and remote's specs, `txnwork.PendModel` (the register's pending model), Net's `net`, `net/rpc`, `net/http`, `context`, remote, `Net.Statement.DistBridge` | | | already common homes: unchanged |

So `Gryff/` holds the fork's and the driver's translation and gryff's own proofs, and imports the main
tree (`IntnPos`, `Seed`, `PkgInitFirst`, porcupine, lintest, `PendModel`), Net (remote, `net`, net/rpc,
net/http, `context`, `Bounds`, `DistBridge`, `DistBridgeLis`) and Perennial. No copy of `Dsverify/`;
nothing of gryff goes elsewhere (gryff has no translated library of its own besides the fork; its
`Lab/` and `Lib/` are its own).

## 5. The Lean proof work (phase 2) and its size

The protocol proof (Gryff's replicas, the EPaxos RMW handler, the wire protocols, the pure model and
its units `Pure*`, `Kahn`, `Model`, `Replica*`, the client's `Op`, the register model `ModelSet`/
`ModelProof`) keeps its logic **for three replicas** (Q1(a)). Three changes reach it:

1. **The addresses become the deployment's.** Today the servers' addresses are literals over
   `127.0.0.1` and ports 7501-7504, 8502-8504 (`Proto/Wire.lean:54` `portAddr k`, `:58` `portAddr_inj` by
   a case split and `decide`; `Rpc/Defs.lean:112-157` `ipOf`, `portNum`, `addrOf`, `masterRpcAddr`,
   `masterRpcLis`, `replicaRpcAddr`, `replicaRpcLis`; `Start.lean:47` `gryffLas` and its facts by
   `decide`), and the clients' are `Addrs.lean`'s six. `git grep` of these names and the literals
   (2026-12-01): **369 lines in 33 files** (11.4k lines; 243 `decide`s in them): `Server/MasterRegister`
   32, `Start` 30, the top level 26, `Server/MasterNew` 23, `Server/Deploy` 22, `Rpc/Defs` 21,
   `KitServer` 17, `KitProof` 17, `Server/ServeProof` 17, `Server/SpecsReq` 16, `Server/MasterRun` 16,
   `N/WaitPeers` 15, `B/Registry` 12, `N/ConnLaws` 11, `Server/MasterDefs` 10, `N/Connect` 10,
   `Server/RegisterProof` 9, `Mains` 8 (goes), `Proto/Wire` 8, and 14 more with 1-6. Proposed (vr's
   `VsrWire.Cfg`): a class `GryffCfg` (`cfgD`, `cfgWF`), `portAddr k := cfgD.replicas.getD k ""`,
   `masterRpcAddr := cfgD.master`, `replicaRpcAddr k := RPCAddr (portAddr k)`, the listeners `":" ++
   port`, `portAddr_inj` from `Nodup`, the listeners' facts (`gryffLas_pairwise`, `_disj`,
   `listenOk`) from `portAlone`, and the shared address lemmas (§4) in place of the `decide`s;
   `Proto/Wire.lean` and `Rpc/Defs.lean` rebuild 161 modules (53k lines). The registry
   (`Server/Deploy`, `B/Registry`) is keyed by replica index `k < 3` and is otherwise unchanged.
2. **The client count** (Q2(b)). The budget 24 and its consequences become a parameter `B = K * nc`
   with `B <= 2 ^ 20`: `Names.lean:40`, `StartInit.lean:126-127` (`budget0`), `Start.lean:205-307`
   (`List.range 24`), `Proto2/InvDefs.lean:206-215` (`budgetKeys`, `reqBudget`: `nReqs < 24`),
   `Proto2/Laws.lean:216-245`, `Proto2P/Model.lean:131-164`, `Proto2P/Facts.lean:54-476`,
   `PureLa/{Inv,Post,Steps2}.lean` (`nReqs <= 24`, `Tc <= 72`, `TB_succ`'s `T <= 72`: `3B`; the `rmwc`
   bound `E < 9 * 2^21` is the instance box's and stays), `Shares.lean:72-77` (`gid c g = c + 6g` →
   `c + nc * g`), `Start.lean:176` (`idPairs_turn_nodup`), `KitProof.lean` (`NC`, `c < 6`); and the
   model's box argument (`Model/StepEpaxos.lean:37`, `StepBase.lean:118`, `StepRecovery.lean:23`:
   "below 2^21 (budget)") now needs `B < 2 ^ 21`. About 15 files; whether a pure unit used `24` or `72`
   by computation (`decide`, `omega` on the literal) is to check first (`etc/importers.py --uses
   budget0`, a `git grep -w 24` of `Pure*`). Q2(a) (6 clients) skips this item.
3. **The client machines' shares** over `d.clients` (`List.range nc`) in place of six literal cases.

New or rewritten proofs:

| piece | today | phase 2 | estimate |
|---|---|---|---|
| part move (`Dsverify.*` → `Gryff.*`, 541 files), the bridge's move (`Net/Statement/DistBridgeLis.lean`), re-pointed imports (`Bounds`, `IntnPos`, `Seed`, `PkgInitDsv`) | `Dsverify/` | `Gryff/`, Net, main tree | mechanical (a script, vr's); the whole gryff tree rebuilt once (the largest Dsverify proof: plan the VM build) |
| the address class (item 1), the shared address lemmas | literals, `decide` | `GryffCfg`, lemmas over `addrOk` | 600-1000 changed |
| the client budget (item 2) | 24, 72, `c + 6g` | `B = K * nc` | 200-400 changed (0 under Q2(a)) |
| driver: `WellFormed`, `AddrOk`, `decimal`, `host`/`port`/`itoa`/`RPCAddr`/`portAlone`, `Deployment.Addrs`, `deploymentLit`, `DeployRepr` | none (`Addrs.lean`'s literals) | vr's `WellFormed.lean` (less `InOrder`), `AddrOk.lean` (317), `decimal.lean` (145), `Deployment__Addrs.lean` (263), `DeploymentLit.lean`, `DeployRepr.lean` adapted; `RPCAddr`/`portAlone` shared with epaxos | 900-1300 (mostly adapted copies) |
| `KitProof.lean` (742: `Orch`, `Client`, `newSys`, `connect`, `Op`, `Start`, `gens`), `KitServer.lean` (426: `Server`, `serve`), `KitSpecs`/`Kit` | `ClientAddrs()`, `ServerAddrs()[1 + c mod 3]`, `NC`, `serve(id, addrs)`'s two branches | `WellFormed` first and the index check, `d.Clients`, `sys.reps[c mod len]`, `nc`, `Master(d)`, `Replica(d, i)` | 300-500 changed |
| boot: `_gryff_boot.py` → one `Boot.lean` | four `cmd/server*/Boot.lean` | one, over `gryffnet`'s `PkgTable` | script ~50 lines; Lean regenerated |
| start and top level: `Start.lean` (gryff_start, 500+), `Shares.lean`, `TopLevelRobustness.lean` (438), `ProgsLinked.lean` (new) | eleven literal machines, `robust_of_distProtoLisRBTT gryffKitAddrs gryffLas` under `DistDeploy` | vr's: `by_cases hD : d.WF`; well formed: the bridge at `d.clients` and `lisAddrs d` (`Nodup`/`addrOk` and the listeners' disjointness from `WF`), `gryff_start` over `GryffCfg`, remote's map at `d.clients`, four machine kinds over `List.range`; malformed: the bridge at no address, every machine's `wp_*Prog_bad` | 600-900 |

Total: about 2.6-4.1k lines new or changed (of which 1-1.5k new proof, mostly adapted driver proofs and
the address lemmas), plus the mechanical move; deleted about 2.5k lines (`Mains`, `TopLevelDefs`,
`Addrs`, `TopLevelWitness`, the 48 generated `cmd` files, the 22 translated ones). Order: the shared
bridge and math/rand moves first, then the part move (no logic change), Q2's budget if (b), the
address class and its lemmas, the driver's `WellFormed`, the entry points, the start and the top
level. Under Q1(b) (every replica count), add the pure model and the handlers over `Fin n` (below):
an order of magnitude more.

**What `DistDeploy gryffKitAddrs` gave, and where it comes from now** (vr's answer): its four fields
are `addrs.Nodup`, `∀ a ∈ addrs, addrOk a`, the network's initial global state and each machine's
initial local state. `Robust` gives the last two (`extsInitGlobal g`, `∀ m, extsInitLocal m.2 g`); a
well-formed `d` the first two (over `d.clients`), and with them what the bridge's listener arguments
need (`lisAddrs d` pairwise disjoint and disjoint from `d.clients`: `portAlone`), and what the
protocol's start needs of the replicas' addresses (`Nodup`, rendering back).

## 6. Kitgen, the gates and the other kits

Who imports gryff's Lean: nobody (`git grep 'Dsverify\.\(Proof\|Spec\)\.gryff'` outside gryff's tree
finds no module). So the conversion touches no other example's proof, but for the shared moves (§4).

- `etc/goose.py`'s `dsv_kits()` and `etc/gen-init.py`'s kit parts: with `etc/dsv/gryff.py` gone, gryff
  is not loaded; its `Project` and `PLAIN_PARTS` entry take its place.
- `etc/dsv/kitgen.py --check` (in `etc/gates.sh`): iterates the kit files with `KITGEN`; gryff is no
  longer among them. Its generated files (the statement, `TopLevelDefs`, `Addrs`, `Mains`) are deleted
  or replaced in the same commit. On this branch (phase 1) `kitgen --check --no-codecs gryff` passes
  (no Go mains generated); `goose --check` fails on the 24 translation files until phase 2.
- `etc/dsv/_gryff_boot.py`: retargeted (§4); its `--check` joins `etc/gates.sh` (today in no gate).
- `etc/gates.sh`: gryff's `rpc.toml` in the explicit `rpcgen.py --check` list (craq's plan); `gen-init
  --check`, `tier-check`, `exit-check` (reads the programs of a statement file holding an
  `initialize'`: the new one names `gryffnet.Orch`/`Client`/`Master`/`Replica`; the fork's
  `log.Fatal`s are already in `etc/exit-allow.txt`), `goose --check`, `tcb-report --check` read gryff
  through the ordinary entries. `etc/prophcheck` reads `etc/proph-patches/gryff/`.
- Comments naming the kit, to update: `etc/kitlibs-check.py:142` (gryff's `rpc_sem` binder, gone),
  `etc/tcb-collections/dsv-hraft.txt:12`, `etc/dsv/README.md`, `etc/dsv/check-env.sh:19,161`,
  `etc/dsv/statement/comparator-tools.sh:22`, `etc/theorem-loc.py:584` (a path example).
- **A gryff challenge export**: gryff is a challenge kit today (`KITGEN`'s `challenge_allow`,
  `allowed_axioms` (#47's allowlist: Net's two net/http init axioms), `prompt`). vr-plain-plan's §6
  options apply unchanged ((a) none, (b) a kit file with only the export's keys, (c) the export taking a
  plain example, (d) export from a commit before the change); and kitgen's `kit_files()` must learn
  the plain parts' roots so that another kit's export does not ship `Gryff/`. zeldovich-coordinator
  decides.

## 7. Risks and open questions

**Q1 (for the lead; not decided here). The number of replicas.** The round's rule "N = the number of
servers, every server machine runs the system" holds (the master and every replica machine run
Gryff), but the replica count is the proof's: 3.

- **(a) `WellFormed` requires exactly 3 replicas (done in the Go; recommended).** The statement covers
  every deployment of 3 replicas, any addresses, 1 to `MaxClients` clients; the protocol proof is
  unchanged. As epaxos's `NReplicas` (its proof's five). The code runs other counts (§1: N = 2, 4, 5
  measured; N = 1 answers no read).
- **(b) Generalize the proof to `n` replicas.** `Fin 3` in 224 files and 1636 lines (`PureA` 461,
  `PureT` 161, `Replica2` 151, `PureLb` 141, `Proto2P` 117, `N` 99, `H1` 86, `B` 82, `PureL` 77, `PureLc`
  32, ...), `[0, 1, 2]` in 29 files, the replicas' three rows of the instance box, the quorum
  arithmetic (`N/2 + 1`, EPaxos's fast quorum and recovery for `F = (n-1)/2`, whose general correctness
  is the delicate part of EPaxos), three-way case splits by `decide`/`fin_cases`. A re-proof of most of
  the 135k lines: not a conversion item.

**Q2 (for the lead). `MaxClients`.** The Go has `2 ^ 18` (§1). Options: **(a) `MaxClients = 6`**, today's
proof's budget (24 requests), no change to the pure model; the narrowest statement. **(b) `2 ^ 18`**
(the Go as committed): the budget a parameter `B = 4 nc <= 2 ^ 20` (§5, item 2: ~15 files), within the
instance box (`2 ^ 21`) and `int32` tags; recommended (as vr's `2 ^ 13`, the proof's message bound).
(c) A larger bound up to the code's (`3 * 2 ^ 21` clients by the instance rows, `2 ^ 29` by the client
ids) would need the box argument to count per replica (a replica coordinates only its own clients'
CASes) rather than the run's total: more proof for a bound no test can reach.

**Q3. The listening-port check.** `WellFormed` refuses an address on another machine that uses a
server's listening port (a client at `10.0.0.1:7501` when the master is at `127.0.0.1:7501`): on real
machines that is harmless, but the net extension's wildcard listener takes every valid address with
its port (D21), so the proof cannot have it; on one host (loopback, the test) it is a real conflict.
Accept (the theorem covers deployments whose servers' ports are their own), or extend the net
extension's wildcard to a machine's own IPs (a Net/Perennial change, separate)?

**Q4. Names**: `gryff_robust`, `gryff_dist`, the part `Gryff/`, the project `gryff`, the collection
`gryff.txt` (decided); also the prophecy patch directory `etc/proph-patches/gryff/` and the links'
namespace `EtcdGrove.gryff`; the entry points `Master`/`Replica` (epaxos's) rather than one
`Server(d, i)`.

**Q5. Copies of the deployment helpers** (rabia's Q6): `AddrOk`/`decimal` are a sixth copy, and
`host`/`port`/`itoa`/`RPCAddr`/`portAlone` a second (epaxos's). With epaxos converting at the same time,
the two parts' proofs of `RPCAddr`, `portAlone` and the fork-side address lemmas (§4) should be one
text, copied (or one shared module, if the round makes one).

**Q6. A corollary at `ExampleDeployment`**: none (decided, vr's Q3).

Trust reductions, later separate items (recorded, not this conversion's): `math.rand.Seed.wp_proof`
(Perennial translates `Seed` names only; proving it needs the `randseednop` GODEBUG model, or dropping
the call: `gryff.NewReplica`'s seed of the global generator, `tupaq.go:157`, which the driver cannot
avoid); the two `context` axioms and Net's net/http init axioms (#61, Net's).

Risks:
- **Q1** is the largest: anything but (a) is a new proof of the replica protocol.
- The address literals are decided by `decide` in many places (243 in the 33 files): a lemma that
  holds only by computation on `127.0.0.1:750x` (the rendering, the `":"`-split, the listener's port)
  surfaces late; the shared address lemmas (§4) are the first step, before the class.
- The budget (Q2(b)): a pure unit's arithmetic may lean on `72`/`24` as literals (`omega` with the
  literal in a hypothesis); `etc/importers.py --uses` on the budget's names lists them first.
- The whole gryff tree (135k lines, the largest Dsverify proof) is rebuilt by the part move and again
  by the class: two long VM builds.
- The branch is not landable until phase 2 regenerates the translation (`goose --check`) and retires
  the kit; phase 1 lands nothing.

**Observations on the verified code** (CLAUDE.md "Issues in the verified code"; none filed, for the
lead to judge):
- `gryffcommon.ShiftInts(a, b)` (`coordinator.go:219-221`) is `int64(a) << 32 | int64(b)` with `b` a
  sign-extended `int32` client id: a negative client id makes every request id of that client map to
  one key (`-1 | …` keeps only `b`), so two of its operations in flight at a replica collide in
  `coord.rops`. Our driver's ids are in `[0, 2^31)` (bounded by `MaxClients`); whether upstream Gryff's
  clients can send a negative id was not checked (the fork's translated packages have no client).
- Gryff with one replica (N = 1, outside `WellFormed`) answers writes but never reads or CASes in the
  test (liveness only; porcupine accepts). Not reachable in the verified deployments (3 replicas).
- `go vet` findings in the fork (`genericsmr.go:370` `log.Println` with `%v`; `epaxosrmwhandler.go:1582`
  `dlog.Printf` with an extra argument): logging only, as before.

## 8. Phase 2: the record (helper h33 of i76, branch `gryff-plain-a/2026-12-01`)

### Step A: the part move (done 2026-12-01)

- **Moved**: gryff's translation and proofs from `Dsverify/` to the part `Gryff/` (`git mv`, modules
  `Gryff.*`); `etc/dsv/gryff.py` deleted: its `GOOSE` is `etc/goose.py`'s project `gryff` (without the
  eleven `cmd/` packages), its `special` gen-init's `gryff_special` with a `PLAIN_PARTS` entry `gryff`
  (`main` as craq's: net/http's closure); the prophecy patch is `etc/proph-patches/gryff/`; the
  translation regenerated over phase 1's driver (24 files); lakefile `lean_lib Gryff` (a default
  target); `etc/tcb-collections/gryff.txt` (was `dsv-gryff.txt`, the same axioms); `etc/gates.sh` checks
  gryff's `rpc.toml` codec (`rpcgen.py --check`, craq's loop) and the boot (`gen-gryff-boot.py --check`);
  `etc/tier-linking.txt`'s four `cmd/server*/Boot` lines are the one `examples/gryffnet/Boot`; CLAUDE.md
  layout bullet; `notes/dsv-gryff.md` points here.
- **The boot**: `etc/dsv/_gryff_boot.py` is `etc/gen-gryff-boot.py`, over one program, `gryffnet`'s
  `PkgTable.lean`, writing `examples/gryffnet/Boot.lean` (`wp_initialize'_own`: `gryffGlobals`,
  `bootProph`, `serverBoot`, for every machine: the orchestrator and the clients drop them);
  `Boot/Defs.lean`'s `noPkgs` is `gryff` and `gryffnet` (no commands).
- **Deleted**: the kit's statement `gryff_remote_robust`, `TopLevelDefs`, `TopLevelWitness`, `Mains`,
  the commands' `cmd/<n>/{Base,Init,PkgTable,InitLinked,Boot}.lean` and their translations.
- **Set aside** (`old/gryff-driver/`, its README says why): `KitProof`, `KitServer`, `ServerSpec`,
  `KitOp`, `Client/Conn`, `Client/Op` (the old entry points and `Sys`), `Link`, the old top-level proof.
  `Addrs.lean` (the six client addresses) stays until the deployment class replaces it.
- `lake build Gryff` green on the VM but for those (set aside before the commit).

### The request budget: `2 ^ 20` (done 2026-12-01)

Q2(b), as a constant rather than a parameter: the model's budget (`nReqs < B`, the invariant's
`budgetKeys`/`reqBudget`, the units at the start) is `B = 2 ^ 20 = 1048576` (`K` = 4 operations for
each of at most `MaxClients` = `2 ^ 18` clients) in place of 24, and the tags' bound `3 B = 3145728` in
place of 72 (`PureLa`), in 28 files of `Model`, `Pure*`, `Proto2*` (literals only: no proof used 24 or
72 by computation). A budget is an upper bound on the run's requests, so one constant serves every
client count: each client machine gets its 4 units, the units of absent clients are never handed out.
`B < 2 ^ 21` keeps every replica's instances in its row of the box (`Model/StepEpaxos.lean`,
`StepBase.lean`), and `3 B < 2 ^ 31` the tags' timestamps in an `int32`. `budget0` (the units' map at the
start, `StartInit.lean`) is defined by its lookup, `u < 2 ^ 20`: a fold of `2 ^ 20` inserts (its old
form) sent the elaborator and the kernel into evaluating `List.range 1048576`. `Start.lean` (the start's
split of the units, per client) is redone with the deployment.

### B1, the deployment class, the driver, the top level (done 2026-12-01)

- **The statement** `Gryff/Spec/gryff/examples/gryffnet/TopLevelRobustness.lean`: §3's draft as written.
- **The deployment's functions** (copied from epaxos's, `notes/epaxos-plain-plan.md`; the Go is the same
  but `WellFormed`'s wildcard list): `DeployDefs` (`Deployment.WF`: 3 replicas, 1 to `2 ^ 18` clients,
  `allAddrs` distinct and valid, every `wildAddrs` address's port its own), `AddrFacts` (+ `hostOf_ne_nil`,
  the wildcard lemmas over any `wildAddrs` address), `DeployRepr`, `DeploymentLit`, specs and proofs of
  `AddrOk`, `decimal`, `host`, `port`, `itoa`, `RPCAddr`, `portAlone`, `Deployment.Addrs`, `WellFormed`
  (with the loop over `wild`), `atoi` (`AtoiDefs`: `decVal (decimalNat n) = n`).
- **`GryffCfg`** (`Gryff/Proof/gryff/Cfg.lean`): `cfgD`, `cfgWF`; the protocol's address names are its
  functions (`portAddr k = d.Replicas[k]`, `ipOf`, `portNum`, `addrOf`, `masterRpcAddr = d.Master`,
  `masterRpcLis`, `replicaRpcAddr = RPCAddr`, `replicaRpcLis`, `clientAddrs`, `nClients`, `masterPort`)
  and the facts the literals gave by `decide` (validity, distinctness, the renderings
  `Sprintf("%s:%d", ...)`, the wildcards). `[Perennial.gryff.GryffCfg]` is appended to every `variable`
  line with `[GooseExts]` in the 152 modules importing `Proto/Wire` or `Rpc/Defs` (mechanical); the
  literal proofs replaced in `Proto/Wire`, `Rpc/Defs` (`encRegArgs_ipOf_inj`: the registration
  arguments' injectivity, which `decide` gave), `B/Registry`, `B/BootLem`, `N/WaitPeers`, `N/Connect`,
  `Server/{Deploy,MasterRegister,MasterNew,MasterRun,ServeProof,SpecsReq}`, `Start`.
- **Clients' ids** `c + nc * g` (`Shares.gid`, `Start.idPairs` over `nClients`, `gidNat_inj`); the start
  hands each of `nClients` machines 4 of the `2 ^ 20` budget units (`budget_range`, `rangeMap`).
- **The driver**: `KitSpecs` (`Orch.spec`/`Client.spec` over `deployRepr v cfgD`, `.specBad`), `ServerSpec`
  (`Master.spec`, `Replica.spec`, `.specBad`), `ServerProof` (from the kit's `serve`), `KitProof`
  (`Orch`, `Client`, `newSys(reps, nc, c)`), `Client/{Defs,Conn,Op}` (`Sys` with `reps`, `nc`; `connect`
  dials `reps[c mod 3]`), `Link` (namespace `EtcdGrove.gryff`), `ProgsLinked`, `TopLevelRobustness`
  (`gryff_robust`, epaxos's proof shape).
- **Result**: `lake build Gryff` green on the VM (4244 jobs), no `sorry`; `gryff_robust` depends on
  Lean's three axioms and `context.WithCancel.wp_proofValBg`, `context.WithValue.wp_proofPtr`,
  `net.http.wp_init_first`, `net.http.wp_initialize'`, `math.rand.Seed.wp_proof` (the collection's).
  `old/gryff-driver/` deleted. Two traps met: `simp` on a goal holding `gid c g` (now `W32 (c + nc *
  g)`, `nc` a variable) did not terminate (a `simp only` instead); `word` on `W64 c + W64 nc * gen`
  (a product of two words) needs the product generalized first (`w64_mul_nat`, `gid_eq`).
- `etc/tcb-report.py --collection etc/tcb-collections/gryff.txt --check`: matches (5 axioms, 0 sorries,
  1 opaque). Local checks: `gen-init --check`, `gen-gryff-boot --check`, `goose --check --project gryff`,
  `tier-check --check`, `exit-check` pass.
- **Landing prep** (2026-12-01): merged `lean`; the workload calls `scw.AddrOk` (notes/scw.md: gryffnet's
  copy of `AddrOk` and its spec and proof deleted, `decimal` kept for `port`; `WellFormed.wp_proof` takes
  `scw.AddrOk.spec`, the Link passes `EtcdGrove.scw.wp_AddrOk`; the boot runs scw's initializer); the
  kit-named files renamed by content, no statement changed: `Kit` -> `Store` (the far side's store
  `casR`), `KitSpecs` -> `WorkloadSpecs`, `KitProof` -> `WorkloadProof`, `KitOp` -> `OpProof`.
- **Left**: the `ShiftInts` nonissue is another helper's (lead).
