# rabia as a plain top-level example (2026-12-01; etcd-grove#76)

Branch `rabia-plain-h3/2026-12-01` (helper h3 of #76's lead), off `rabia-plain/2026-12-01` `a6b94d03b1`.
Template: vr (`notes/vr-plain-plan.md`, landed: `Vr/`, `examples/dsverify/vr/examples/vsrnet/`).

## State (2026-12-01): phase 1 done; phase 2 steps A, B2, B1, D1, D2 and B3c (the links and the top level) done (§8); §7 Q1 decided and applied: `rabia_robust` closed (§7, "Q1 decided")

Phase 1 changes only our driver, `examples/dsverify/rabia/examples/rabianet/` (§2); Rabia's own packages
(`internal/`, `roles/`) are unchanged. No Lean file is touched, so the branch is **not landable** until
phase 2: `etc/goose.py --check` (the translation of `rabianet` and of the deleted `cmd/`) and
`etc/dsv/kitgen.py --check` (the deleted `cmd/*/main.go`, which kitgen still generates from
`etc/dsv/rabia.py`'s `KITGEN`) fail until phase 2 regenerates the translation and retires the kit, as on
vr's branch after its phase 1.

Decided before this plan (coordinator-E, #76, 2026-12-01): rabia's axioms (gogo's `proto`/`gogoproto`
initializers and the three `Register*`, `runtime.initFuncsOk`, the five zerolog `Event` methods,
`os.signal.Notify.wp_proofQuietSigs`) stay named axioms for the conversion. **Later, separate item:**
drop `message.pb.go`'s two registration `init()`s (`internal/message/message.pb.go:279-286`, gogo's
reflection registry, which rabia's own `Marshal`/`Unmarshal` never read) under #76's rule 5, in the
fork's source or its generator, not by hand in the generated file; gogo's initializers, the three
`Register*` axioms and possibly `runtime.initFuncsOk` would then leave the closure. Not part of this
conversion. The new statement has no premise, so go-redis's `InitHyp` premise must go: §7 Q1 (for the
lead; not decided here).

## 1. The deployment's bounds (from the Go)

What Rabia and the driver support, and so what `WellFormed` checks
(`examples/dsverify/rabia/examples/rabianet/deployment.go`):

| check | why | where |
|---|---|---|
| 1 to `MaxServers` = 255 servers | the configuration carries its number of servers `N` (`len(d.Servers)`) in one byte (`byte(c.N)`); Rabia itself has no bound of its own below `int` (`Conf.NServers`, server ids `uint32`) | `rabianet.go:141` (`Conf.encode`), `:146` (`decode`) |
| at least 1 server | `choose` makes `N = len(d.Servers)`, `F` in `0..(N-1)/2`; Rabia runs with `N = 1` (`NMinusF = 1`, every round decided by the server's own message) and `N = 2`: the test runs them (§2) | `rabianet.go:135` |
| 1 to `MaxClients` = 2^27 clients | **the code's** (corrected 2026-12-01, B1: was 2^32; D2: was 2^29): a proxy numbers all its clients' requests' batches with one `uint32` (`ConsensusObj.ProSeq`) and a batch holds at least one request; each client makes at most 16 requests (`K` = 8 operations, a get retried up to remote's `ReadTries` = 3 times), and the proof counts 24 per client (remote's call budget: 8 operations of up to 3 attempts, `budUnits a 24`), so a proxy (of one server, `N = 1`) gets up to `24 * len(d.Clients)` requests, which must fit in 2^32 (`24 * 2^27 < 2^32`); below that, each proxy's `WaitGroup` counts two routines per client in Go's `int32` counter, and Rabia's client ids are `uint32`s. The proof's `opBudget = 2^32 / nC` (`Core/Proto.lean`, `≥ 24`: `opBudget_ge`) and `nC_lt_wg` | `deployment.go:46` |
| every address `AddrOk` (the net extension's `addrOk`: canonical `a.b.c.d:p`, first octet 1-223, port outside Linux's ephemeral range) | Rabia parses no address (`net.Listen`/`net.Dial` take the strings); the check is the network model's (`DistDeploy`'s `∀ a ∈ addrs, addrOk a` today): it tells configured addresses from the ephemeral sources of accepted connections | hraftnet's/vsrnet's `AddrOk` and `decimal`, copied (`deployment.go:85-128`) |
| every address distinct from the others | one listener per address: each server's proxy (`tcp.ProxyTcpInit`), network layer (`tcp.NetTCPInit`) and configuration listener (`awaitConf`); each client's `remote.ServeClient` and configuration listener | `deployment.go:69-82` |

No order check (vr's `InOrder`): Rabia does not sort its peers; server `i`'s id is its index in
`Conf.Peers` (`netAddrs(d)`), as `ServerInit(uint32(i), …)` gets it (`rabianet.go:723-728`).

Configuration (chosen by the orchestrator, checked by each machine's `decode`): `N = len(d.Servers)`
(vr's Q6 answer: every server runs Rabia; today 3 or 5 of 5 server machines, the others idle);
`F` at random with `2F < N` (Rabia's `NFaulty < NServers/2`, `internal/config/config.go:69`; today `F` was
1 for `N = 3`, 1 or 2 for `N = 5`): **`F = 0` is new** (open question Q2); the batch size, batch
timeout and phase arrays' length as today. Per client: 1 to `K` = 8 operations (`Orch` draws it), as
today. Values: `Gen(c, j)`'s put values are now `"v<c>-<j>"` (`c`, `j` in decimal), distinct between
clients for every `c` (they were `"v<c%10><j%10>"`, distinct for `c, j < 10` only).

## 2. The Go change (done)

`examples/dsverify/rabia/examples/rabianet/` (our driver; Rabia's `internal/` and `roles/` unchanged):

- `deployment.go` (new): `ServerAddrs{Proxy, Net, Conf}`, `ClientAddrs{Serve, Conf}` (a client's Rabia
  endpoint only dials, so it has no third address, unlike vr's), `Deployment{Servers, Clients}`,
  `MaxServers`, `MaxClients`, `Deployment.Addrs()`, `WellFormed`, `AddrOk` and `decimal` (vsrnet's,
  itself hraftnet's, copied byte for byte so that their proofs are reused), `ExampleDeployment()` (the
  old fixed addresses, `127.0.0.1:76xx`).
- `rabianet.go` (was `kit.go`): a package header in vsrnet's style (the machines, the workload, exactly
  what porcupine accepts); `Orch(d)`, `Client(d, c)`, `Server(d, i)` (0-based), each first `WellFormed(d)`
  and an index check, returning at once if either fails; `choose(ns)` (`N = ns`, `F` at random with
  `2F < N`), `decode(b, ns)` accepts exactly what `choose(ns)` can pick; `configure(peers, conf, nc)`
  (`Conf.NClients = nc`), `Configure(d, conf)` (to every client machine, then every server), `awaitConf`/
  `waitConf(addr, ns)`, `netAddrs(d)`, `serveAddrs(d)`, `mkClient(d, conf, c)` (proxy of server
  `c mod N`), `runClient`, `runServer(d, conf, i)`; `gens(nc)`; `Gen`'s values as above. Gone: `NC`,
  `MaxServers` (now the deployment's bound), the five address functions, `send`, `New`, `newClient`,
  `serveAt`, and the idle-server branch.
- `cmd/` (the twelve per-machine mains, kitgen's) deleted: the programs are the entry points applied to
  the deployment's Go value, as vr's and hraft's.
- `rabianet_test.go` (was `kit_test.go`): `TestWellFormed` (random deployments of 1 to 255 servers and 1
  to 1000 clients, the corners, `ExampleDeployment`; each kind of malformed one refused: sizes, repeated
  addresses within and across roles, ephemeral port, no port, host name, leading zero, port 0, empty,
  octet 256, class E; `MaxClients` itself is beyond what a test can build), `TestBadDeployment` (every
  program returns at once on a malformed deployment, an empty one, or an index that is no machine's),
  `TestDeployment` (non-vacuity: `RABIANET_RUNS` runs, default 8, `RABIANET_PAR` at once, default 2; run
  `i` a random well-formed deployment of `1 + i % 7` servers and 1-6 clients on loopback addresses
  (127.0.0.0/8, no namespace needed), every machine a process of its own (this test binary re-executed
  with the deployment as JSON and its role, since Rabia's `config.Conf` is a process global) running the
  real `Server(d, i)`/`Client(d, c)`, then `Orch`'s steps with `remote.Run` in place of `remote.Check`:
  porcupine must accept every history, every run must answer some operation (no machine stuck at its
  start), puts and gets answered and gets finding values over the runs, and runs with `N = 1`, `N = 2`,
  `N > 2`, `F = 0` and `F > 0`), and the old `TestControlPhantom`, `TestModel`, `TestGen` (values
  distinct over 300 clients), `TestCodec`, `TestConfig` (per `ns`: every `choose(ns)` configuration
  crosses the wire, a machine of another size refuses it, `configure` sets `Conf`).

Results (go1.27.3, `GOTOOLCHAIN` as `etc/goose.py` pins): `go build ./...`, `go vet ./...`, `gofmt` clean;
`go test ./...` passes (the module, 13 s for `rabianet`). `RABIANET_RUNS=48 RABIANET_PAR=6`: 48 runs, 26 s,
porcupine `Ok` in every one, 644 puts and 644 gets answered (every operation of every run: each get reads
its client's own put's key, so all 644 found a value), `N = 1` in 7 runs, `N = 2` in 7, `N > 2` in 34
(up to 7), `F = 0` in 24, `F > 0` in 24 (up to `F = 3` of 7), 30 distinct (servers, clients) shapes.

`etc/goose.py --check --project dsv-rabia`, with `etc/dsv/rabia.py`'s package list without
`./examples/rabianet/cmd/*` (a local edit, not committed): translates without error; it reports the
expected 26 differing files (`Code` and `GeneratedProof` of `rabianet`, and the 24 of the removed
commands). The regenerated translation is not in the tree (phase 2).

## 3. The statement (draft)

Name: `rabia_robust` (the strongest theorem, the plain name; `rabia_remote_robust` retires with the
user's approval of the new one). Its form is vr's: every deployment, no premise, the machines from
`rabia_dist.machines d σ`, the thread bound universally quantified (`threads`: the proof needs no cap,
as today's statement, "with any number of threads": no net/http, no `RWMutex` reader pools), no
`go.BasicIntoValInj` binder (an instance of `go.Semantics`), one `Assumptions` class (`rabianet`'s, in
place of the twelve commands'). The definitions are in the statement file (vr's: no `TopLevelDefs.lean`),
and there is no `TopLevelWitness.lean` (#76 rule 6).

`Rabia/Spec/rabia/examples/rabianet/TopLevelRobustness.lean`, draft:

```lean
/- Lean-first (no Rocq counterpart).

**rabia: a key-value store replicated by Rabia's randomized consensus over Go's net** (dsverify-lab's
fork of Rabia and our driver, `examples/dsverify/rabia`), **over every deployment** `d`
(`rabia_dist.Deployment`, Go's `rabianet.Deployment`: each server machine's proxy, network and
configuration addresses, each client machine's serve and configuration addresses), passed to every
machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d` (Go's
`rabianet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 32` clients, every address valid and distinct from
the others) and returns at once if the check fails, so the statement takes no premise on `d`: on a
malformed deployment every machine stops after its check. The bounds are the code's: the configuration
carries its number of servers in one byte; Rabia's client ids are `uint32`s. The machines
(`rabia_dist.machines d σ`, from the local states `σ k`), none of which crashes:

* the orchestrator (`σ 0`, `rabianet.Orch(d)`): chooses a configuration (the number of servers `N`, the
  number of servers; at random, the number of faulty servers tolerated `F`, `2F < N`, the proxies'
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
Go's `rabianet.WellFormed`: 1 to 255 servers, 1 to `2 ^ 32` clients, every address valid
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

end rabia.examples.rabianet
end Perennial
```

(The machine order is today's, vr's and hraft's. `rabianet.initialize'` runs every package's first
initialization on the machine, as each command's did; the boot is §4's `ProgsLinked.lean`. The Go
package `rabia/examples/rabianet` is translated at the root `Rabia`, namespace `rabia.examples.rabianet`
as today.)

## 4. What each kit concept becomes, file by file

| today | becomes |
|---|---|
| `etc/dsv/rabia.py` `GOOSE` | an ordinary `Project` in `etc/goose.py` (as vr's: name `rabia` (Q5), `root="Rabia"`, `local=examples/dsverify/rabia`), packages without `cmd/`; `lean_roots`: `rabia=Rabia`, `github.com/rs/zerolog=Rabia`, `github.com/gogo/protobuf=Rabia`, `os/signal=` and `io/ioutil=` (the main tree's, below), go-redis per Q1, the rest as today; `owned`: `rabia`, `github_com/rs`, `github_com/gogo` (go-redis per Q1) |
| `etc/dsv/rabia.py` `PKGS`/`PROGRAMS`/`MAIN`/`HYP_INITS`/`special(g)` | a `Part(name='rabia', root='Rabia', …)` in `etc/gen-init.py`'s `PLAIN_PARTS` (the shared step `plain-parts/2026-12-01`, h1's `18a4aa7bd1`): `pkgs` without the twelve `cmd.*`; `programs={'rabia.examples.rabianet': 'Proof/rabia/examples/rabianet/PkgTable.lean'}`; `main` = today's `MAIN` (+ `os.signal`, `io.ioutil` once main-tree); `hyp_inits` = gogo's `proto`, `gogoproto` (+ go-redis's two per Q1); `special=rabia_special` (today's `special`, moved) |
| `etc/dsv/rabia.py` `KITGEN` | gone (no codec generation for rabia; `boot`, `challenge_allow`, `prompt`, `proof_roots`: §6) |
| `Spec/.../rabianet/TopLevelRobustness.lean` (kitgen's) | `Rabia/Spec/rabia/examples/rabianet/TopLevelRobustness.lean`, hand-written (§3) |
| `Proof/.../rabianet/TopLevelDefs.lean` (kitgen's: `boot`, `system`, `rabiaKitAddrs`, `heapAt`), `Addrs.lean` (kitgen's `addrs_module`: `maxS`, `nC`, `kitAddr`, `proxyAddr`, ...) | gone: the deployment's structures, `deploymentLit`, `machines` in the statement file; the address functions become the deployment's (`d.servers[k].proxy`, ...) through a class (§5) |
| `TopLevelWitness.lean`, `NonVacuityLinked.lean` | gone (no premise; #76 rule 6: no witness) |
| `BootTable.lean`, `BootCmdsLinked.lean` (kitgen's) | `BootTable.lean` from `etc/gen-driver-boottable.py` (a `DRIVERS` entry for rabia, as vr's); the twelve command boots replaced by one hand-written `ProgsLinked.lean` (vr's: `rabianet`'s first-run boot, the deployment's literal, `wp_orchProg`/`wp_clientProg`/`wp_serverProg` and their `_bad` variants) |
| `Proof/.../rabianet/cmd/<node>/{Base,Init,PkgTable}.lean` (36, gen-init's), `Code`/`GeneratedProof` `.../rabianet/cmd/*` (24, goose's) | gone with the regeneration; `Proof/.../rabianet/PkgTable.lean` generated instead |
| `Mains.lean` (twelve `wp_main`s, kitgen's) | gone (`ProgsLinked.lean`) |
| `Kit.lean`, `KitSpecs.lean`, `KitModel.lean` | renamed by content: `ClientSpec.lean` (`Op`/`op1`), `Specs.lean` (the entry points' specs), `ModelSpecs.lean` (`Model`/`Codec`/`gens`); new `Deployment.lean`/`WellFormed.lean`/`AddrOk.lean`/`decimal.lean`/`DeploymentLit.lean` (vr's names, adapted) |
| `Dsverify/{Code,GeneratedProof,Proof,Spec}/rabia/` | `Rabia/{Code,GeneratedProof,Proof,Spec}/rabia/` (`git mv`, modules `Rabia.*`) |
| `Dsverify/{Code,GeneratedProof,Proof}/github_com/{rs,gogo}/` (rabia's only) | `Rabia/…/github_com/{rs,gogo}/` (with `etc/kitlibs-check-test`'s imports re-pointed or the fixtures retired: §6) |
| shared with other examples (go-redis, `os/signal`, `io/ioutil`, math/rand's specs, `ConnRead`, `Bounds`, `PkgInitDsv`) | common homes, below |
| Lean names: `rabiaKitAddrs`, `kitAddr`, `maxS`, `nC`, "the rabia kit" in docstrings; the links' namespace | `d.addrs`/`Deployment.addrs`, the class's fields (§5), "rabia"/"the driver"; `EtcdGrove.dsvrabia` (if any) → `EtcdGrove.rabia` |
| `notes/dsv-rabia.md` | stays as history; its header points here; `etc/dsv/README.md` drops rabia from the kit lists |
| `etc/tcb-collections/dsv-rabia.txt` | `etc/tcb-collections/rabia.txt` (vr's Q4), roots `^Rabia/Proof/`; the same twelve axioms (± go-redis per Q1) |
| `etc/iris-premise-baseline.txt:10` (rabia's anonymous `InitHyp` premise) | the line goes (no premise) |
| `etc/errorf-wrap-check.py:87` (`Dsverify/Proof/rabia/internal/message/Init.lean`) | the path becomes `Rabia/…` |

**What rabia shares with the rest of `Dsverify/`, and where each must go so that `Rabia/` holds no copy**
(importers from `git grep` and `etc/importers.py`, 2026-12-01):

| piece | rabia uses | other users | home |
|---|---|---|---|
| `Dsverify/Proof/Bounds.lean` (`remoteStepBound`) | the statement | craq, swiftpaxos, epaxos, paxos, gryff, quepaxa | `Net/Proof/.../examples/lib/remote/Bounds.lean` (exists, vr's; same names): just re-point |
| `Dsverify/Proof/math/rand/{IntnPos,Spec,RandsLinked,HypsLinked,New,NewSource,Seed,rngSource__Int63,RngDefs}.lean` (`math.rand.Hyps`, proved from Perennial's code: no axiom) | consensus's coin (`rand.New(rand.NewSource(…))`, `Intn`), `choose`, `Orch` | swiftpaxos (373 modules import `Spec`), gryff, quepaxa, craq, paxos, epaxos, uuid | the main tree's `Proof/math/rand/` (where `IntnPos.lean` already is, vr's; `Spec.lean` to `Spec/math/rand/`); the Dsverify copies then go (vr-plain-plan's follow-up). **One move for every example**: the same as swiftpaxos's (helper h2) |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` (generated: the part's `ExternalInit` registrations) | gogo, go-redis registrations | every Dsverify kit | generated per part by `PLAIN_PARTS` (`Rabia/`'s own registration module, as vr's), nothing to move |
| `os/signal` (`Dsverify/{Code,GeneratedProof}/os/signal.lean`, `Dsverify/Proof/os/signal/{Base,Init,Spec,Notify,HypsLinked}.lean`; translated by both dsv-rabia and dsv-swiftpaxos, owned by both) | `internal/system.SigListen`, `Notify.wp_proofQuietSigs` | swiftpaxos (`wp_proofUsr1Sigs`, 468 modules) | the main tree (a project `signal` like vr's `slog`, `Code/os/signal.lean`, `Proof/os/signal/`, `Spec/os/signal/`); the two axioms keep their names (`Perennial.os.signal.Notify.*`); one owner |
| `io/ioutil` (`Dsverify/Code/io/ioutil.lean`, `Dsverify/Proof/io/ioutil/`; owned by dsv-quepaxa, translated by dsv-rabia too) | zerolog imports it | quepaxa | the main tree (project of its own, or a main project's `owned`) |
| go-redis (`Dsverify/{Code,GeneratedProof,Proof}/github_com/go_redis/`, owned by dsv-rabia) | `roles/server/layers/proxy` (names only; `InitHyp` premise) | quepaxa's replica (28 modules) | **Q1**: under (b)/(c) it leaves rabia's closure and moves to dsv-quepaxa's `owned`; under (a) a common home (the main tree, a project `goredis`) |
| `Dsverify/Proof/rabia/examples/rabianet/{ConnRead,ConnReadFull}.lean` (`io.ReadFull.specLt`, an alias of Perennial's `io.ReadFull.spec`, and `wp_connReadFull`) | the configuration hand-off | **swiftpaxos imports them** (`swiftnet/KitDeps.lean:13`, `Link.lean:68`, 9 modules) | `Net/Proof/net/ConnReadFull.lean` (it is about `net` connections; it imports only Perennial and `Net/`), names out of `rabia.examples.rabianet` |
| `Proof/runtime/PkgInitExt`, `Proof/{os,bufio,path,container/heap,syscall,net}/Init`, `encoding/json`, `Net/` (net, remote, lintest, porcupine, `DistBridge`) | | | already common homes: unchanged |
| `etc/kitlibs-check-test/lean/KitLibsCheckTest/rabia{,bad,self}/` | — | kitgen's kitlibs-check test, with rabia as its reference | §6 |

No lemma is imported from another example's proof tree (rabia imports nothing of craq, paxos, vr, ...);
the one import the other way is swiftpaxos's of `ConnRead`/`ConnReadFull`. The math/rand, `os/signal`,
`io/ioutil` and `ConnRead` moves serve rabia and swiftpaxos alike and should be **one shared step** (as
`plain-parts` was), not done twice by the two conversions.

## 5. The Lean proof work (phase 2) and its size

The per-machine protocol proofs (Rabia's consensus layer, the network and proxy layers, `tcp`, the
ledger, `message`'s codec, `Core/Protocol.lean`'s and `Core/Ghost.lean`'s model of the randomized
consensus, the porcupine model `ModelSet`/`ModelProof`) keep their logic. Three changes reach them:

1. **The addresses become the deployment's.** Today the address vocabulary is fixed: `Addrs.lean`
   (`maxS = 5`, `nC = 6`, `kitAddr n = "127.0.0.1:76" ++ digits2 n`, `proxyAddr k = kitAddr (1 + k)`,
   `netAddr`, `cfgAddr`, `cliAddr`, `cliCfgAddr`), `TopLevelDefs.rabiaKitAddrs`, and `Core/Proto.lean`'s
   `addrP`/`addrQ` (a fold over `List.range maxS`/`range nC` of `if a = proxyAddr k then …`). The places
   that decide facts on the literals (`git grep`, 2026-12-01):
   - `Core/Proto.lean:332-357` (`digits2_inj`, `kitAddr_inj`/`_ne`, `maxS_cases'`, `nC_cases`,
     `range_maxS'`, `range_nC`), `:360-460` (the `addr_pick` macro, `decide` on whole addresses, and
     the twelve `addrP_*`/`addrQ_*`/`protoAddrs_*`/`shared_*Proto` table lemmas by five- and six-way
     case splits);
   - `internal/tcp/ProtoLemmas.lean:121` (`maxS_cases`), `ProxyTCP__Connect.lean` (33 uses),
     `NetTCP__Connect.lean` (19), `ClientTCP__Connect.lean` (13), `NetTCPInit`, `ProxyTcpInit`,
     `NetLemmas`, `ProxyLemmas`, `Spec`, `Hub`, `Defs`;
   - `examples/rabianet/ConfProof.lean:111`, `:160`, `:213-228`, `:606-640` (`send`'s loops over `NC`
     and `1..N`, `n = 3 ∨ n = 5`), `ClientProof.lean:73`, `:348`, `:481` (`have hc6 : c < 6`),
     `ServerProof.lean` (15 uses; the idle-server branch), `OrchProof.lean`, `CodecProof.lean:608`
     (`simp only [NC]`), `Kit.lean`, `KitSpecs.lean`;
   - `Core/Start.lean` (24 uses), `Core/StartAlloc.lean` (7), `Core/Chans.lean:171`;
   - `TopLevelRobustness.lean:124-172` (`robust_of_distProtoRB rabiaKitAddrs`, six `bigSepL_cons` for
     the clients and five for the servers, `[0, 1, 2, 3, 4, 5]`), `Mains.lean`, `TopLevelWitness.lean:36`
     (`decide +kernel` on `rabiaKitAddrs`).
   Proposed (vr's `VsrWire.Cfg`): a class `RabiaWire.Cfg` (fields: the server and client address lists,
   or `d` itself, with `addrs.Nodup` and `∀ a ∈ addrs, Net.addrOk a`); `proxyAddr k`, `netAddr k`,
   `cfgAddr k`, `cliAddr c`, `cliCfgAddr c` become lookups into it, `maxS`/`nC` its lengths; `addrP`/
   `addrQ` become a lookup by role (each address has one role, by `Nodup`), and the table lemmas are
   proved once from `Nodup` (`List.Nodup` + index), replacing the case splits and `addr_pick`. The
   hubs' and proofs' `variable` lines take `[RabiaWire.Cfg]`; the start instantiates it from a
   well-formed `d`.
2. **The configuration.** `RCfg.Ok` (`Core/Model.lean:183`: `(n,f) ∈ {(3,1),(5,1),(5,2)}`) becomes
   `n = ns ∧ 2f < n ∧ …` with `ns` the number of servers (`1 ≤ ns ≤ 255`); `RCfg.dec` takes `ns`;
   `RCfg.Ok.nf` (`:241`, `1 ≤ f ∧ 2f + 1 ≤ n`) loses `1 ≤ f`. Its uses: `Core/Protocol.lean:348`
   (`RCfg.Ok.nums`, whose eleven inequalities hold for `f = 0` too given `2f + 1 ≤ n`, checked by hand),
   `Core/Ghost.lean:1873` (`0 < n`), `consensus/Spec.lean:399` (`0 < q`): none needs `f ≥ 1` (to
   confirm in phase 2; Q2). The other `cf.Ok` uses (consensus `ExecBefore`, `ExecFind`, `Handler`,
   `MsgHandler`, `CmdReceiver:290`'s `bms` cases) carry it unchanged.
3. **The client count and `Gen`.** `nC` becomes `d.clients.length` (`c < nC` and `c < 2 ^ 32` from
   `MaxClients`, so that `BitVec.ofNat 32 c` is injective, `Core/Proto.lean:56`, `:138`); `Gen`'s values
   `"v" ++ digits c ++ "-" ++ digits j` (vr's `KitProofDefs.lean` `wp_digit`/`wp_digits` and their
   injectivity, adapted: a third copy unless a common home is made, Q6).

New or rewritten proofs:

| piece | today | phase 2 | estimate |
|---|---|---|---|
| `Core/Proto.lean`'s address tables, `Addrs.lean` | literal addresses, case splits, `decide` | `RabiaWire.Cfg`, role lookup, table lemmas from `Nodup` | 300-450 changed |
| `internal/tcp/*` Connect/Init/lemmas (13 files, ~3.1k lines) | `k < maxS` with `maxS_cases`, literal tables | over the class (`k < servers.length`); mostly binders and the table lemmas' new names | 300-500 changed |
| `ConfProof.lean` (944), `Core/Model.lean` | `n = 3 ∨ n = 5`, `NC`, `send` to servers `1..N` | `choose(ns)`/`decode(b, ns)`, `Configure`'s two loops over `d`, `waitConf(addr, ns)` | 250-400 changed |
| driver: `WellFormed`, `AddrOk`, `decimal`, `Deployment.Addrs`, `netAddrs`, `serveAddrs`, `deploymentLit` | `Addrs.lean`, `rabiaKitAddrs` | vr's `WellFormed.lean` (397, less `InOrder`), `AddrOk.lean` (317), `decimal.lean` (145), `Deployment__Addrs.lean` (263), `DeploymentLit` adapted; `netAddrs`/`serveAddrs` new (small loops) | 900-1200 (mostly adapted copies) |
| `OrchProof`, `ClientProof`, `ServerProof`, `CodecProof` (`gens(nc)`, `Gen`), `Kit*` | constants, `c < 6`, idle servers, one-digit values | over `d` (an index check, `WellFormed` first), `mkClient`, `runServer`; `Gen`'s `digits` | 400-600 changed |
| `Core/Start.lean`, `Core/StartAlloc.lean` (422) | twelve machines' shares, `range 6`/`range 5` | over `d`'s lists (vr's `Start.lean`) | 250-400 |
| `TopLevelRobustness.lean` (384), `Mains.lean` (424), `BootCmdsLinked`, `ProgsLinked`, `BootLinked` | twelve literal cases, `robust_of_distProtoRB rabiaKitAddrs` under `DistDeploy` and `InitHyp` | vr's: `by_cases hD : d.WF`, the bridge at `d.addrs` (well formed) or at no address (malformed: `wp_*Prog_bad`), three machine kinds; no `InitHyp` (Q1) | 600-900 |
| the shared moves (§4: math/rand, `os/signal`, `io/ioutil`, `ConnRead`, gogo/zerolog to `Rabia/`) | | `git mv` and import rewrites; one shared step with swiftpaxos | mechanical, ~100 files touched |

Total: about 3-4.5k lines new or changed, of which 1.5-2.5k new proof (the size of vr's); deleted:
about 1.9k lines (`Mains`, `BootCmdsLinked`, `TopLevelDefs`, `Addrs`, `TopLevelWitness`,
`NonVacuityLinked`, the 36 generated `cmd` files and the 24 translated ones). Order: the shared moves
and the go-redis decision first, then the address class and the table lemmas (the bulk), the
configuration, the driver's `WellFormed`, the start and the top level.

**What `DistDeploy rabiaKitAddrs` and `InitHyp` gave, and where they come from now.** `DistDeploy`'s four
fields (`addrs.Nodup`, `∀ a ∈ addrs, addrOk a`, the network's initial global state, each machine's initial
local state): the last two from `Robust`'s premises (`extsInitGlobal g`, `∀ m, extsInitLocal m.2 g`), the
first two from a well-formed `d` (vr's answer). `InitHyp` (go-redis's initializer): Q1.

## 6. Kitgen, the gates and the other kits

The other kits (craq, epaxos, gryff, hraft, paxos, quepaxa, swiftpaxos) stay untouched by this
conversion, but for the shared moves of §4. What reads `etc/dsv/rabia.py`:

- `etc/goose.py`'s `dsv_kits()` and `etc/gen-init.py`'s kit parts: with `rabia.py` gone, rabia is not
  loaded; its `Project` and `PLAIN_PARTS` entry take its place.
- `etc/dsv/kitgen.py --check` (in `etc/gates.sh:224`): iterates the files with `KITGEN`; rabia is no
  longer among them. Its generated files (the statement, `TopLevelDefs`, `Addrs`, `BootTable`,
  `BootCmdsLinked`, `Mains`, `NonVacuityLinked`, the twelve `cmd/*/main.go`) are deleted or replaced in
  the same commit. **On this branch (phase 1) the check fails** on the twelve deleted mains.
- **`etc/kitlibs-check-test/`** (kitgen's tests of the challenge export's `KitLibs` check): its fixtures
  `KitLibsCheckTest/rabia{,bad,self}/` are rabia's reference `KitLibs` and statement and import rabia's
  `Dsverify/` modules (gogo, go-redis, zerolog `Init`); `etc/dsv/README.md:155` names them. When rabia
  stops being a kit they need either another kit as reference (quepaxa or swiftpaxos, while those are
  kits) or a frozen standalone copy, or retire with the kit export (decide with kitgen's owner; Q7).
- **A rabia challenge export** (#76: section 5's challenges use these examples, and rabia's runs are
  blocked until the new form): vr-plain-plan's §6 options apply unchanged ((a) none, (b) a kit file with
  only the export's keys, (c) the export taking a plain example, (d) export from a commit before the
  change); kitgen's `kit_files()` must also learn the plain parts' roots so that another kit's export
  does not ship `Rabia/` (vr-plain-plan §6, "about 15 lines"). zeldovich-coordinator decides.
- `etc/gates.sh`: `gen-init --check`, `tier-check`, `exit-check` (reads the programs of a statement file
  holding an `initialize'`: the new one names `rabianet.Orch`/`Client`/`Server`, whose code has no exit),
  `goose --check` read rabia through the ordinary entries. No jsongen input for rabia.

## 7. Risks and open questions

**Q1 decided (2026-12-01, Upamanyu, #76 comment 7326991675; applied on branch `rabia-fips/2026-12-01`).**
The fips140 setting is a condition on how the machines start: `rabia_robust.spec` takes
`(crypto.fips140.godebugFips140 = "" ∨ crypto.fips140.godebugFips140 = "off") →` before `Robust`, written
plainly (no intermediate definition, no change to `Robust`); go-redis's initializer is the per-package
trust-boundary axiom `github_com.go_redis.redis.v8.wp_initialize'` taking the same condition
(`notes/axiom-review/go-redis-init-fips.md`, independent review pending); `rabia_robust_of.spec` is gone
and `rabia_robust` is proved; the class `InitHyp` stays only as quepaxa's premise until quepaxa's
statement takes the same form. The question as it was posed:

**Q1 (for the lead; not decided here). go-redis's initializer, the statement's last premise.**

*Why go-redis is in the closure.* Only Rabia's proxy imports it (`roles/server/layers/proxy/proxy.go:27`,
`redis.go:19`), for two storage modes the deployment never uses: `ProxyInit` calls `RedisInit(svrId)`
(`proxy.go:87`), which makes a client only if `Conf.StorageMode` is 1 or 2 (`redis.go:23-31`), and
`proxy.go:98-109` installs the redis executors only then; the driver's `configure` sets `StorageMode = 0`
(`rabianet.go:164-186`), so no go-redis function is ever called, in Go or in the proof (`ProxyInit`'s proof
takes `RedisInit`'s `nil` branch; go-redis is translated names only). **But every machine runs its
initializer**: every program is `rabianet`'s, which imports `roles/server` -> `proxy` -> go-redis, so Go
initializes go-redis and its imports at every process start, orchestrator and clients included. Its
imports reach `crypto/sha1` and `crypto/tls`, hence `crypto/internal/fips140`, whose `init` panics on an
unknown `GODEBUG=fips140=…` value (the review, `notes/axiom-review/dsv-inits/github-com-go-redis-redis-v8.md`).
`go list -deps` of `rabianet` (go1.27.3): **go-redis is the only package of the closure reaching
`crypto/internal/fips140`** (via `crypto/sha1` and `crypto/tls`); nothing else of rabia, zerolog, gogo,
`os/signal`, remote, lintest or porcupine does.

Options:

- **(a) A narrowed named axiom with an environment claim** (#76 rule 6). `github_com.go_redis.redis.v8.
  wp_initialize'` becomes a trust-boundary axiom again, its docstring stating the claim that excludes the
  refuting environment: every machine's process runs with `GODEBUG`'s `fips140` setting unset or one of
  `off`, `on`, `only`, `debug` (the values Go accepts). The form of `os.signal.Notify.wp_proofQuietSigs`
  ("nobody sends SIGINT or SIGTERM"), already in rabia's trust base. Variant **(a')**: the review's own
  restatement, made rule-6: the claim is its own named axiom `fips140Off : crypto.fips140.GodebugFips140Off`
  (over Perennial's opaque `godebugFips140`, `TrustedCode/crypto/fips140.lean`), and the initializer axiom
  takes `GodebugFips140Off` as a hypothesis: two axioms, but the environment claim is one explicit fact
  every example can share (etcd/dist and k8s/dist take the same `GodebugFips140Off` as a statement
  premise today; quepaxa's grpc initializer has the same gap). Either needs a fresh `axiom` review. Proof
  cost: none (the statement's premise becomes the axiom; `NonVacuityLinked` goes). go-redis then needs a
  common home shared with quepaxa (the main tree). Behaviour: unchanged.
- **(b) go-redis leaves the closure: the fork drops its two redis storage modes.** Delete `redis.go`, the
  `RedisClient`/`RedisCtx` fields (`proxy.go:54-55`, `:87-88`) and the cases 1 and 2 (`proxy.go:102-107`,
  which then fall to the existing `panic("storage mode … not supported")`), and go-redis from `go.mod`.
  The deployment's behaviour (`StorageMode = 0`) is unchanged: the same executor, the same replies; what
  no longer runs is go-redis's initializer and those of its imports (`crypto/tls`, `crypto/internal/
  fips140`, ...), unobservable but for the panic above. No axiom, no premise; the proof gets smaller
  (`ProxyInit` without `RedisInit`; 28 generated `Init.lean` lose an import; `InitInstancesLinked`/
  `NonVacuityLinked` go); go-redis's translation stays for quepaxa (`owned` moves to dsv-quepaxa).
  **But** it rewrites the system under test, which #76 rule 5 allows only for a bug or for Go semantics
  Perennial lacks; this is neither (it removes an unused, environment-dependent dependency).
- **(c) (b) behind a build tag.** The fork keeps the redis modes under `//go:build rabia_redis` (`redis.go`,
  and a small file holding the proxy's redis fields and the two cases), with a default-build stub
  (`RedisInit` returning `nil`); Goose translates the default build, as `RaftTla/` translates raft
  with and without `with_tla`. Upstream's redis modes still build with the tag; the verified program is
  the default build. Same proof effect as (b), and the same rule-5 question, with less code removed.
- **(d) Translate go-redis's initializer with bodies.** Its imports' initializers reach `crypto/
  internal/fips140`'s, which Perennial models with the opaque `godebugFips140`: the proof would need
  `GodebugFips140Off` anyway, so (d) is (a') with much more work. Not recommended.
- **(e) Keep a premise** (`InitHyp`, or `GodebugFips140Off` as etcd/dist has it): excluded by the target
  form (no premise).

Trade-off: (a)/(a') keep the system as is and add one or two environment axioms (the claim is true of
every deployment run without a malformed `GODEBUG`); (b)/(c) remove the trust entirely but change the
system's code for a reason rule 5 does not list. Whatever is chosen, quepaxa's replica keeps go-redis in
its closure (its own conversion decides there; (a') would serve both).

**Q2. `F = 0`.** (Decided: kept; done in §8 B2, needing nothing but the general bounds.) `choose` now draws `F` in `0..(N-1)/2` (Rabia's `NFaulty < NServers/2`, no lower bound
in the code; 24 of 48 test runs had `F = 0`, all accepted). The proof's `RCfg.Ok.nf` states `1 ≤ f`, but
by hand its uses need only `2f + 1 ≤ n` (§5, item 2). Keep `F = 0` (the code's range, and the only `F`
for 1 or 2 servers), or exclude it (then `WellFormed` must refuse 1 and 2 servers, or `F` is forced to
`max(1, …)`)?

**Q3. `N = len(d.Servers)`** (vr's Q6 answer: every server runs Rabia), instead of today's `N` drawn among
the server machines with the others idle. Both cover every cluster size over all deployments; the idle
branch of `Server` and its proof go.

**Q4. `MaxClients = 2 ^ 32`**, the code's (Rabia's `uint32` client ids). A test cannot build such a
deployment (`TestWellFormed` covers up to 1000 clients; the bound is checked by reading); the proof
needs `c < 2 ^ 32` exactly there (`Core/Proto.lean:56`, `:138`). Keep?

**Q5. Names**: `rabia_robust`, `rabia_dist`, the part `Rabia/`, the goose project `rabia` (vr's `dsv-vr`
became `vr`), the collection `rabia.txt`.

**Q6. Copies of `AddrOk`/`decimal`.** The Go functions are copied into each driver (hraftnet, vsrnet,
rabianet; etcd/dist's original), and so are their proofs (vr's `AddrOk.lean` 317 + `decimal.lean` 145
lines; rabia's would be the third copy, swiftpaxos's the fourth). A common home needs a shared Go package
(e.g. `examples/lib/deploy`, with one proof in `Net/`), which each example's Go module would `replace`
as it does remote: a separate item, not this conversion's?
Decided (2026-12-01): the shared package `scw` (`notes/scw.md`); rabianet's copy and its proofs are deleted,
`WellFormed` calls `scw.AddrOk` and its proof takes `scw.AddrOk.spec` (linked: `EtcdGrove.scw.wp_AddrOk`).

**Q7. `etc/kitlibs-check-test`'s rabia fixtures** (§6): re-point to another kit, freeze, or retire.

**Q8. A corollary at `ExampleDeployment`** (the old twelve machines): none, as vr (its Q3)?

Risks:
- The address tables are the bulk of the change: `Core/Proto.lean`'s and `tcp`'s proofs were closed by
  case splits on five servers and six clients (`maxS_cases`, `addr_pick`, `decide`); a lemma that only
  holds by computation on the literals would surface late. `etc/importers.py --uses maxS_cases` (and
  `range_nC`, `addr_pick`, `kitAddr_ne`) lists them before phase 2 starts.
- `F = 0` and `N ∈ {1, 2}` in the consensus proof (Q2): `nums` holds by hand; a hidden use of `n ≥ 3`
  (a `decide` on `cf.n`, a `rcases` on `n = 3 ∨ n = 5`) would need rework (ConfProof's `:213` is one).
- The shared moves (§4) touch swiftpaxos's tree (ConnRead, os/signal, math/rand) while helper h2
  converts swiftpaxos: do them once, as a shared step, before either conversion's phase 2.
- The branch is not landable until phase 2 regenerates the translation (`goose --check`) and retires the
  kit (`kitgen --check`); phase 1 lands nothing.

## 8. Phase 2

### Step A: the part move (done 2026-12-01, helper h20 of i76)

Branch `rabia-plain-a/2026-12-01` (off `rabia-plain/2026-12-01` `3697789b09`). Decided (#76): names
`rabia_robust`/`rabia_dist`, project `rabia`, collection `rabia.txt`, part `Rabia/` (Q5); `F = 0` kept
(Q2); kitlibs-check's rabia fixtures frozen (Q7). Model: swiftpaxos's step A (its plan's §8).

- **Moved** to the part `Rabia/` (`git mv`, modules `Rabia.*`): rabia's translation and proofs
  (`{Code,GeneratedProof,Proof}/rabia/`), zerolog's and gogo/protobuf's (`.../github_com/{rs,gogo}/`).
  **To the main tree** (common homes, shared with quepaxa, which re-points: its translation's and
  generated files' import lines, its kit statement's one import line): go-redis (new project
  `goredis`, names only, from rabia's Go module; `Proof/github_com/go_redis/**`: `Base`, `Init` (still the
  class `InitHyp`, `DSV_PREMISE_INITS`: Q1 open), `InitInstancesLinked` (quepaxa's test-only instance,
  its imports re-pointed by hand: `etc/dsv/tools/inithyp-instances.py` writes `Dsverify/` paths)) and
  io/ioutil (project `dist-std`, names only but `Discard`; `Proof/io/ioutil/`, its `Init.lean` generated
  from the main tree's `ROOTS`/`SPECIAL`, the configuration moved from `etc/dsv/quepaxa.py`). A part
  cannot import `Dsverify/` (nothing outside it does), so go-redis could not stay there.
- **Plumbing**: `etc/goose.py` projects `rabia` (from `etc/dsv/rabia.py`'s `GOOSE` without the twelve
  `cmd` packages and go-redis; the kit file removed) and `goredis`, `io/ioutil` in `dist-std`;
  gen-init's `PLAIN_PARTS` entry `rabia` (`rabia_special`, the kit's `special` unchanged; `main` adds
  go-redis and io/ioutil; `hyp_inits` gogo's two and go-redis's two), `ROOTS += io.ioutil`;
  `etc/gen-driver-boottable.py`'s `rabia` (`Rabia/Proof/rabia/examples/rabianet/BootTable.lean`, owned
  packages none but `rabianet`: every initialization is a `wp_initialize'`); generated
  `Rabia/Proof/rabia/examples/rabianet/PkgTable.lean` and `Rabia/Proof/runtime/PkgInitDsv.lean`; lakefile
  `Rabia` (a default target); `etc/tcb-collections/rabia.txt` (was `dsv-rabia.txt`, roots
  `^Rabia/Proof/rabia/`); kitgen's export leaves `Rabia/` out; `etc/iris-premise-baseline.txt`'s
  rabia line removed (no statement); `etc/errorf-wrap-check.py`'s path; CLAUDE.md layout bullet;
  `etc/dsv/README.md`; `notes/dsv-rabia.md`'s header.
- **kitlibs-check's fixtures frozen** (Q7): the old kit's `TopLevelDefs`, `Addrs`, statement and the
  twelve `cmd` translations copied to `etc/kitlibs-check-test/lean/KitLibsCheckTest/rabiakit/` (marked
  frozen, never regenerated); the fixtures and `selftest.modules` import them, the libraries at their
  new paths. `KitLibsCheckTest.rabiakit.TopLevelRobustness` builds. The fixtures' `KitLibs` modules
  do not, and did not before this step: they name `InitHyp` classes retired by dsv-retire-1/-3 and
  dsv-fix3 (`github_com.rs.zerolog.InitHyp`, `gogo.protobuf.{proto,gogoproto}.InitHyp`,
  `os.signal.InitHyp`); not repaired here.
- **Deleted**: the kit's statement `rabia_remote_robust` (`Spec/.../rabianet/TopLevelRobustness.lean`)
  and its proof, `TopLevelDefs`, `Mains`, `TopLevelWitness`, `NonVacuityLinked`, the twelve commands'
  `cmd/<n>/{Base,Init,PkgTable}.lean` (36) and their translations (24). **Kept**: `Addrs.lean` (the
  literal addresses; `Core/Proto.lean` imports it, so the protocol proofs need it until §5 item 1),
  now hand-written (its kitgen header replaced).
- **Set aside** (`old/rabia-driver/`, its README says why): `Kit` (`New`, `newClient` gone),
  `CodecProof` (`gens(nc)`, `Gen`'s digits) and their importers `KitSpecs`, `ConfProof`,
  `ClientProof`, `ServerProof`, `OrchProof`, `Linked`. Everything else of rabia builds (the `Rabia`
  lib), including `ModelSet`/`ModelProof`/`KitModel`, `Core/`, the server's `Link`.
- Checks: `etc/goose.py --check`, `etc/gen-init.py --check` (308 files), `etc/gen-driver-boottable.py
  --check`, `etc/dsv/kitgen.py --check` (7 kits), `etc/tier-check.py --check` ok. VM: `lake build Rabia
  Dsverify` green, then the full `lake build` green; `tcb-report --check`: the eleven axioms only the
  old top level reached (gogo's five, zerolog's five `Event` methods, `os.signal.Notify.wp_proofQuietSigs`)
  left `etc/tcb-baseline.txt` (now 344 axioms, 0 sorries, 86 opaques), and `rabia.txt`'s baseline is
  empty (those and `runtime.initFuncsOk`; phase 2's top level brings them back); every other
  collection matches (74 collections checked, all match after the update).

### B2: the configuration, any number of servers, `F = 0` included (done 2026-12-01, helper h23 of i76)

Branch `rabia-plain-rb2/2026-12-01` (off `rabia-plain/2026-12-01` `ef042f4fb2`). `lake build Rabia` green
(no `sorry`, no axiom added); `etc/tier-check.py --check`, `etc/gen-init.py --check` ok.

- **The number of servers is a class**, `RabiaNs` (`ns`, `1 ≤ ns`, `ns ≤ 255`; `Core/Model.lean`), for the
  reason swiftpaxos's B2 made `SwCounts` one: `RCfg.Ok` is inside the protocol's ghost state (`cfgIs`,
  `Valid`, hence `isRabia`, `shared`, and every predicate built on them), so an explicit `ns` would be an
  extra argument of all of them. Every module importing `Core/Model` (138) has one more
  `variable [Perennial.rabia.model.RabiaNs]` (39 modules; the 99 that import `Core/Proto`, `Proto` included:
  `[Perennial.rabia.RabiaSlots]`, next item) after its `@[expose] public section`; nothing else in their statements changed. The deployment's
  proof provides the instance (`ns := d.servers.length`, from a well-formed `d`).
- **`RCfg.Ok`** is `(c.n = RabiaNs.ns ∧ 2 * c.f < c.n) ∧ c.batch < 4 ∧ c.bms < 5 ∧ c.blocks < 4` (the
  four-conjunct shape kept, so the `obtain ⟨-, hb, -, -⟩` of the batch/timeout/blocks bounds,
  `CmdReceiver`'s `bms` cases included, are unchanged). **`RCfg.dec ns b`** takes `ns` as Go's
  `decode(b, ns)` does and checks exactly its condition (`c.N == ns && 2*c.F < c.N && …`);
  `RCfg.dec_enc : c.Ok → RCfg.dec RabiaNs.ns c.enc = some c`, new `RCfg.dec_ok : RCfg.dec RabiaNs.ns b =
  some c → c.Ok`. **`RCfg.Ok.nf`** is `2 * c.f + 1 ≤ c.n` (lost `1 ≤ f`); new `RCfg.Ok.n_bounds` (`1 ≤ n ≤
  255`), `RCfg.Ok.n_eq` (`n = ns`).
- **`F = 0` (and `N = 1`, `N = 2`) needed nothing but the bounds below.** `RCfg.Ok.nums` (its eleven
  inequalities), `Ghost`'s `0 < n`, `consensus/Spec`'s `0 < q` hold from `2f + 1 ≤ n` alone, unchanged.
  The one use of `n ≥ 3` was `ExecFind.cf_bounds`'s `2 ≤ q`, whose only consumer (`objsOf_ne`) needs `0 < q`.
  The fixed-size bounds became the general ones: `cf_bounds` is `2f+1 ≤ n ∧ n ≤ 255 ∧ 1 ≤ q ∧ q ≤ n ∧ maj
  ≤ n ∧ mpf ≤ n ∧ fp1 ≤ n ∧ maj ≤ q` (was `1 ≤ f ∧ n ≤ 5 ∧ 2 ≤ q ∧ … ∧ maj ≤ 3 ∧ mpf ≤ 5 ∧ fp1 ≤ 3`);
  `ledger.q_ok` is `q ≤ 255` (was `≤ 4`); `Handler.pure_before`, `MsgHandler`'s round-0 quorum,
  `network/MsgSerializer` and `MsgRouter`'s word arithmetic use `n ≤ 255` (new `cfgIs_n_le255`, in place of
  `cfgIs_n_le`'s `n ≤ maxS` with `maxS` unfolded to 5). Elaboration unchanged (the slowest modules,
  `ConsensusObj__Marshal` 96 s, `ExecWait` 18 s, `CmdReceiver` 13 s, `ExecBefore` 11 s, `Handler` 10 s, as at
  step A); `lake build Rabia` after the change 147 s on the VM (140 modules rebuilt).
- **Interim, address-bound (for h22): `RabiaSlots`** (`Core/Slots.lean`, imported by `Core/Proto.lean`):
  `class RabiaSlots extends RabiaNs where ns_le_maxS : ns ≤ maxS`, and `RCfg.Ok.n_le_maxS : c.Ok → c.n ≤
  maxS`, its only use. While `maxS` is `Addrs.lean`'s literal 5, a server index `< n` must be `< maxS` to
  look up (a) its address in the tables (`internal/tcp`: `ProtoLemmas.RCfg.n_le_maxS`, `NetTCPInit`,
  `NetTCP__{Connect,RecvHandler,SendHandler}`, `NetLemmas`, `ProxyTCP__Connect`, `ProxyTcpInit`,
  `ClientTCP__Connect`, `Hub`) and (b) its broadcast log's invariant in `shared`'s `[∗list] X ∈ List.range
  maxS, inv (bcastN X) …` (`network/Basics.cfgIs_n_le`/`bcast_append`, `consensus/ExecBefore.cfOk_maxS`,
  `MsgHandler.mh_cf_n_le`/`shared_bcast`/`prevWit_of`, `Handler.cf_n_le`, `HandlerSlot`). Outside h22's files
  `maxS` is never unfolded any more (checked: no `unfold maxS`, `range_maxS`, `maxS_cases` there). When the
  address class makes `maxS` the deployment's number of servers, it provides `RabiaNs` (or replaces
  `RabiaSlots` token for token in the `variable` lines) and `ns_le_maxS` is `le_refl`; `Slots.lean` goes.
  `shared`'s broadcast list should then be over the servers (`List.range ns`), not the address slots.
  Touched in h22's files only mechanically: the `variable` line, `Proto.lean`'s import of `Slots`,
  `ProtoLemmas`' `RCfg.n_le_maxS`/`RCfg.n_pos` (now `h.n_le_maxS`/`h.n_bounds.1`), `NetTCPInit:42`.
- **Shapes the driver proofs will see** (`old/rabia-driver/`, to redo): the configuration is
  `RCfg.Ok` under `[RabiaNs]`; `decode(b, ns)`'s proof targets `RCfg.dec ns b` (`ConfProof`'s
  `n = 3 ∨ n = 5` key lemma, `:213`, becomes `n = ns ∧ 2f < n`, and its `hn5 : cf.n ≤ 5`, `:633`, and
  `ClientProof:369`/`ServerProof:58,121`'s `cf.n ≤ maxS` by unfolding go: `Hok.n_eq`/`n_le_maxS`);
  `choose(ns)`'s result is `Ok` from `ns = len(d.Servers)`, `F < (ns-1)/2 + 1`; a server gets `i < cf.n`
  from `cf.n = ns` (`RCfg.Ok.n_eq`). Still fixed, not server-bound (§5 item 3, for the client count):
  `nC` in `proxy/{Spec,CmdReceiver,singleExecuteAndReply}`, `server/Alloc`, `Core/Chans:173`
  (`c < nC`, the receipts `List.range nC × opBudget`, `q < 2 ^ 32` from `nC * opBudget`).

### B1: the statement, the deployment, the address class (done 2026-12-01, helper h22 of i76)

Branch `rabia-plain-rb1/2026-12-01` (off step A; B2 `38c25d136d` merged in). `lake build Rabia` green
(3451 jobs), no `sorry`, no axiom; `etc/tier-check.py --check`, `etc/goose.py --check --project rabia`,
`etc/gen-init.py --check`, `etc/gen-driver-boottable.py --check` ok; `go test ./examples/rabianet/` passes.

- **The statement** `Rabia/Spec/rabia/examples/rabianet/TopLevelRobustness.lean`: §3's draft as written
  (`rabia_dist.{ServerAddrs,ClientAddrs,Deployment}`, `deploymentLit`, `machines`, `rabia_robust.spec`), but
  the bound sentence (below). The draft's "[, and go-redis's initializer …: §7 Q1]" is still in its header.
- **`MaxClients` = 2^29** (was 2^32; agreed with the lead): §1's table. Go: `deployment.go`'s constant and
  comment, `rabianet_test.go`'s comment; translation regenerated; statement header says why.
- **Defs** `Proof/.../rabianet/DeployDefs.lean`: `Deployment.{proxyAddrs,netAddrs,cfgAddrs,serveAddrs,
  cliCfgAddrs,addrs}` (Go's `Addrs()` order), `ns`, `nc`, `maxServers` 255, `maxClients` 2^29, **`WF`**
  (decidable), `length_*`.
- **Specs and proofs** (vsrnet's, the Go being byte for byte the same but the loops' fields and the
  constant): `Spec/.../{AddrOk,decimal,WellFormed,Deployment__Addrs}.lean` and their proofs;
  `DeployRepr.lean` (`deployRepr v D`), `DeploymentLit.lean` (`wp_deploymentLit`). In no `Link` yet.
- **The class** `Proof/.../rabianet/RbCfg.lean`, namespace `Perennial.rabia`:

```lean
class RbCfg where
  cfgD : rabia_dist.Deployment
  cfgWF : cfgD.WF
-- [RbCfg]:
abbrev maxS : Nat := RbCfg.cfgD.ns          abbrev nC : Nat := RbCfg.cfgD.nc
def proxyAddr k := cfgD.proxyAddrs.getD k []   -- netAddr, cfgAddr, cliAddr (serve), cliCfgAddr likewise
abbrev protoAddrs := proxyAddrs ++ netAddrs ++ cfgAddrs ++ cliCfgAddrs
abbrev startAddrs := protoAddrs ++ cfgD.serveAddrs
instance RbCfg.toRabiaNs : model.RabiaNs := ⟨maxS, maxS_pos, maxS_le⟩   -- B2's class
theorem model.RCfg.Ok.n_le_maxS (h : c.Ok) : c.n ≤ maxS
-- facts: maxS_pos, maxS_le (255), nC_pos, nC_le29, nC_le (2^32), nC_lt_wg (2^30), lt_w32_of_lt_{nC,maxS},
--   count_le (each address has one role), *_nodup, protoAddrs_nodup, startAddrs_nodup,
--   startAddrs_perm (~ cfgD.addrs), startAddrs_ok, not_mem_of_count, *_mem, proxyAddr_idx/netAddr_idx,
--   proxyAddr_inj/netAddr_inj, {proxy,net,cfg,serve,cliCfg}Addrs_eq (= (List.range _).map _)
```

  Every module importing `Core/Proto` has `variable [Perennial.rabia.RbCfg]` (in place of B2's
  `[RabiaSlots]`/`[RabiaNs]`); `Core/Slots.lean` and `Addrs.lean` deleted. `Ghost` keeps `[RabiaNs]`.
- **`Core/Proto.lean`**: `addrP`/`addrQ` a lookup by role (`if a ∈ proxyAddrs then proxyP γ (idxOf a)
  else if a ∈ netAddrs …`); the eight table lemmas (`addrP_proxy`, …, `addrQ_cliCfg`, same statements) from
  `count_le`; `shared_proto` (any address of `protoAddrs`) for the four `shared_*Proto`; `addr_pick`,
  `kitAddr*`, `digits2*`, `maxS_cases*`, `range_*`, `protoAddrs_*` gone. `shared`'s broadcast logs are over
  `List.range maxS`, the servers. `opBudget := 2 ^ 32 / nC` (`nC_mul_opBudget`, `opBudget_le`,
  `opBudget_ge : 8 ≤ opBudget`).
- **The client count**: `confVal`'s `NClients` is `W64 nC`; `CmdReceiver`'s `reqBox_length` by
  `pairs_length`, its `q < 2 ^ 32` from `nC_mul_opBudget`; the handshake lemmas (`hsCmd_enc_len`,
  `hsBytes_inj`, `hs_prefix`, `hs_prefix'`) for ids `< 2 ^ 32` (were `< 128`); `wgMax` is `2 ^ 31 - 1`
  (Go's `int32` counter; was 64), the proxy's `2 * nC` from `nC_lt_wg`, the network's `2 * n` from
  `n ≤ 255`; `ProxyTCP__Connect`/`ClientSendChan` over `nC`.
- **`Core/Start.lean`** (what the driver proofs build on):

```lean
-- variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
--   {GF} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS] [RbCfg]
theorem start :
    ⊢ regCtx (Gg := G) -∗ ([∗list] a ∈ startAddrs, addrUnset (Gg := G) a) ={⊤}=∗
      ∃ γ : Names, orchCore (G := G) γ ∗ ([∗list] c ∈ List.range nC, cliCore (G := G) γ c) ∗
        ([∗list] k ∈ List.range maxS, serverShare (G := G) γ k) ∗
        kvState (G := G) γ.rab (model.kv GoString GoString).init ∗
        [∗list] a ∈ RbCfg.cfgD.serveAddrs, addrUnset (Gg := G) a
```

  (`startAddrs_perm` reorders the top level's `[∗list] a ∈ d.addrs`; `estabKeys_nodup`/`allWriters_nodup`
  proved, no `decide`.)
- **For the driver step**: `RbCfg` from `deployRepr v d` and `WellFormed`'s `decide d.WF`; the
  configuration's `n = maxS` is `RCfg.Ok.n_eq` (`RabiaNs.ns` is `maxS`); a client's operations within
  `opBudget` (`opBudget_ge`); `ServerInit.spec` and `ProxyInit.spec` unchanged in form (`k < cf.n`).

### B3c: the links and the top level (done 2026-12-01, helper h26 of i76)

Branch `rabia-plain-top/2026-12-01` (off D1 + D2, `f10363fcd9`). VM: full `lake build` green, no `sorry`,
no axiom added; `etc/tier-check.py --check`, `etc/gen-init.py --check` ok. Model: vr's and swiftpaxos's
linking layer.

- **`Link.lean`** (`EtcdGrove.rabia`, hand-written): `wp_WellFormed` (over `Deployment.Addrs`, `AddrOk`,
  `decimal`), `wp_Orch_bad`/`wp_Client_bad`/`wp_Server_bad` (from `EntryBad`), `confNetDeps` (net's proofs,
  `CalcConstants`, `log.Println`), `wp_configure`/`wp_waitConf`/`wp_Configure`/`wp_mkClient` (over the
  server Link's `ClientTcpInit`/`ClientTCP.Connect`), **`wp_Orch`**, **`wp_Client`** (`Op.wp_proof`,
  remote's `ServeClient`), **`wp_Server`** (the server Link's `ServerInit`/`Prologue`/`ServerMain`; it
  takes `zerolog.Hyps` and `os.signal.NoSignals quietSigs` as instances). `attempt.lean`:
  `attempt.wp_proof` (was missing since step A).
- **`ProgsLinked.lean`**: `rabia_dist.{orchProg,clientProg,serverProg}`, `machines_eq`,
  `machines_getElem?`; the shares `orchShare`, `clientPers` (persistent: the serve addresses' remote
  protocols and `mapCtx`), `clientShare`, `rbPs`, `rbPs_split`; `wp_orchProg`/`wp_clientProg`/
  `wp_serverProg` (boot, `wp_deploymentLit`, the entry point's spec) and their `_bad`s (the `specBad`s).
  The boot (`BootLinked.wp_boot`) takes go-redis's `InitHyp` and gogo's `proto.Hyps` as instances.
- **`TopLevelRobustness.lean`**: `by_cases hD : d.WF`; well formed: `RbCfg := ⟨d, hD⟩`,
  `robust_of_distProtoRB` at `d.addrs` (`hD.nodup`, `hD.ok`, the network's initial state from `Robust`'s
  premises), the addresses reordered to `startAddrs` (`startAddrs_perm`), `start`, `mapCtx_alloc` over
  `serveAddrs` with 24 units each (its `ρ.bud` fact gives `Client.spec`'s `ρ.bud (cliAddr c) = some 24`),
  the serve addresses' protocols, `pend_alloc`, the three machine kinds; malformed: the bridge at no
  address, the `_bad`s. **Q1 still open, so the theorem is `rabia_robust_of (hri : ∀ [GoGlobalContext]
  [HeapGS .hasLC remoteGF] [go.Semantics], github_com.go_redis.redis.v8.InitHyp remoteGF) :
  rabia_robust.spec`**, not `rabia_robust`: no axiom added. Once Q1 is decided ((a'): the two named
  axioms make `InitHyp` an instance, or the generated `Init` an axiom), `rabia_robust :
  rabia_robust.spec := rabia_robust_of <instance>` closes it.
- `#print axioms rabia_robust_of`: gogo's five (`proto.wp_initialize'`, `gogoproto.wp_initialize'`,
  `proto.RegisterEnum.wp_proofMsgType`, `RegisterFile.wp_proof`, `RegisterType.wp_proof`), zerolog's
  five (`Event.{Bool,Float64,Int,Msg,Uint32}.wp_proof`), `os.signal.Notify.wp_proofQuietSigs`,
  `runtime.initFuncsOk` (and Lean's three); `etc/tcb-collections/rabia.txt` and `etc/tcb-baseline.txt`
  updated to them.
- Fixed on the way: `Core/Start.lean`'s `nodup_pairs` renamed `start_nodup_pairs` (it clashed with
  `roles/server/Alloc.lean`'s once both were imported).

### D2: the boot, the client and server machines (done 2026-12-01, helper h25 of i76)

Branch `rabia-plain-d2/2026-12-01` (off B1 `fe9046b858`, D1's first commit `62ca5fe952` merged). VM:
`lake build` of the three modules green, no `sorry`, no axiom; `etc/tier-check.py --check` ok.

- **`BootLinked.lean`** (`Rabia/Proof/rabia/examples/rabianet/`): no package of `rabianet`'s closure hands
  its first run's state to the entry points (vr's encoding/json, swiftpaxos's `client`/`swift`), so the
  boot is `rabianet`'s generated `wp_initialize'` at the table `G` (`BootG G`; the table's owned packages,
  `rabianet` alone, fit: `ownedPkgs` is only used through `gOff_le`). `boot_rabianet hk : {{
  ownInitializing (gOff ownedPkgs G) }} initialize' #() {{ isPkgInit rabianet ∗ ∃ σ, ownGoState σ }}`
  (the package state after it, with which a client and a server claim `config.Conf`), `wp_boot` (from
  `ownGoState ∅` at `getIsPkgInit`), `bootG_own`, `ownInitializing_of_empty`, `ownInitializing_goState`.
  Its variables carry go-redis's `InitHyp` and gogo's `proto.Hyps` (the generated `Init`'s: Q1).
- **`ServerProof.lean`**: `runServer.wp_proof` (`configure(netAddrs(d), conf, len(d.Clients))` with `Conf`
  claimed, `ServerInit(uint32(i), d.Servers[i].Proxy, d.Servers[i].Net)` through `deployRepr`'s slice,
  `Prologue`, `ServerMain`) and **`Server.wp_proof`** (`Server.spec`; `WellFormed` true, the index check
  false by `deployRepr_lens`, `waitConf(d.Servers[i].Conf, len(d.Servers))`, `i < cf.n` from
  `RCfg.Ok.n_eq`: every server runs Rabia, no idle branch). Callees: `WellFormed`, `waitConf`,
  `netAddrs`, `configure`, `ServerInit`, `Prologue`, `ServerMain`.
- **`ClientProof.lean`**: `mkClient.wp_proof` (`mkClient.spec`; `configure` as the server's, the proxy
  `d.Servers[c % conf.N].Proxy` = `proxyAddr (c % cf.n)`, `ClientTcpInit`, `Connect`, the mutex over
  `clientAt`), `runClient.wp_proof` (`waitConf(d.Clients[c].Conf, len(d.Servers))`, `mkClient`, then
  `remote.ServeClient` at `d.Clients[c].Serve` = `cliAddr c` with `Op`), **`Client.wp_proof`**
  (`Client.spec`; callees `WellFormed`, `Codec`, `ServeClient`, `waitConf`, `mkClient`, `Op`, `attempt`).
  Pure: `client_val_get`, `cl_server_val_get` (a deployment entry as its Go value).
- **Not done: `op1`/`Op.wp_proof`** (still in `old/rabia-driver/.../ClientProof.lean`). **Blocked on the
  Go**: `op1` refuses a request when `x.next >= SeqBudget`, the constant `1 << 29`, but since B1 the
  proof's budget is `opBudget = 2 ^ 32 / nC` (`clientAt`'s `n ≤ opBudget`, the proxy protocol's
  `cliSeq < opBudget`, from `nC * opBudget ≤ 2 ^ 32`: a proxy's batches, numbered by a `uint32`
  `ProSeq`, must not wrap), which is below `2 ^ 29` once `nC > 8`. Then a client may send a request
  numbered past `opBudget`, and `clientAt` cannot be re-established: `remote.ServeClient`'s contract
  allows any number of operations, so with `nC > 8` clients of one proxy the batches can exceed `2 ^ 32`.
  Fix (a driver change, not made): the budget per deployment, e.g. `Sys.budget = uint32((1 << 32) /
  uint64(len(d.Clients)))` set by `mkClient` and `op1` testing `x.next >= x.budget` (then `clientAt`'s
  bound is met exactly).
- **The lead's route for `op1`/`Op` (remote's call budget, no driver change) checked, 2026-12-01:** the
  far side's `svcOp` hands each call one unit (`budUnit a`), and `budUsed_add` bounds the calls served
  by `ρ.bud a = some N`; with the units `Orch.spec` takes (`budUnits a 24`: `K = 8` operations,
  `readTries = 3` attempts each; the Go makes at most 16: 4 puts of 1 attempt, 4 gets of 3) a client
  machine serves up to 24 `Op`s, each taking a sequence number. `clientAt` needs them `≤ opBudget =
  2 ^ 32 / nC`, so `24 * nC ≤ 2 ^ 32`, i.e. `nC ≤ 178956970`; `MaxClients = 2 ^ 29` (536870912) is above
  it (`opBudget_ge` gives only 8). And not only the proof: with `N = 1` and `2 ^ 29` clients of 16 calls
  each, the proxy's `uint32` `ProSeq` can wrap. So either `MaxClients ≤ 2 ^ 32 / 24` (e.g. `2 ^ 27`:
  `deployment.go`, the statement's header, `DeployDefs.maxClients`, `RbCfg.nC_le29` and its users) and
  the budget route goes through (`clientAt` gains `budUsed (cliAddr c) n`, `Op.spec`/`is_sys` the
  address's budget fact `ρ.bud (cliAddr c) = some 24`), or the per-deployment `SeqBudget` above. Not
  done; waiting for the lead's decision.
- `Specs.lean`: the `conf` section's `[math.rand.Hyps GF] [io.Assumptions] [net.Assumptions]
  [go.BasicIntoValInj]` moved below `netAddrs`/`serveAddrs`/`choose`/`attempt.spec` (they no longer take
  them). `cfgIs_ok'` (below them) still does, so `ServerProof`/`ClientProof` keep those variables.
- **Decided (lead, 2026-12-01): `MaxClients = 2 ^ 27`, and `op1`/`Op` by the budget route; done.**
  `deployment.go`'s constant and comment (a proxy numbers all its clients' requests with one `uint32`
  `ProSeq`; at most 16 requests per client in Go, 24 in the proof), `rabianet_test.go`'s comment, the
  translation regenerated; the statement's header (`1 to 2 ^ 27 clients` and the bound sentence);
  `DeployDefs.maxClients`; `RbCfg.nC_le27` (was `nC_le29`) and its users; `opBudget_ge : 24 ≤ opBudget`
  (was 8). The budget threaded (edits to D1's files, minimal): `clientAt [RemoteGS]` gains remote's count
  `budUsed (cliAddr c) n`; `is_sys [RemoteGS]` gains `⌜ρ.bud (cliAddr c) = some 24⌝`; `Op.spec` takes the
  call's unit `budUnit (cliAddr c)`; `mkClient.spec` and `Client.spec` take `ρ.bud (cliAddr c) = some 24`
  (the top level's `mapCtx_alloc … serveAddrs 24`, as vr's `Start.lean`). `op1.wp_proof` (`budUsed_add`:
  `n + 1 ≤ 24 ≤ opBudget`; the Go's `x.next >= SeqBudget` test is never what stops it), `Op.wp_proof`,
  `command.wp_proof` back in `ClientProof.lean`; `mkClient` starts the count (`budUsed_zero`);
  `runClient` passes the unit `svcOp` hands it. `old/rabia-driver/.../ClientProof.lean` deleted.
  `WellFormed.lean`'s literal `2 ^ 27` (`h8`) updated.

### D1: the driver's specs, the configuration hand-off and the orchestrator (done 2026-12-01, helper h24 of i76)

Branch `rabia-plain-d1/2026-12-01` (off B1 `fe9046b858`). `lake build Rabia` green (VM), no `sorry`, no
axiom; `etc/tier-check.py --check` ok. First commit (`62ca5fe952`, for h25's `ClientProof`/`ServerProof`/boot):

- **Renamed by content** (no kit names): `Kit.lean` -> `ClientSpec.lean` (`confV`, `kvInV`/`kvOutV`,
  `clientAt`, `is_sys`; the specs of `configure(ps, conf, nc)` (`nc` = `W64 nC`), `awaitConf(a, ns, ch)`,
  `waitConf(a, ns)` (`ns` = `W64 maxS`), `Configure(d, conf)` (from `shared` and the recorded `cfgIs`; the
  orchestrator records it itself, `setCfg`), `mkClient(d, conf, c)` (from `cliCore`, its package state and
  the recorded configuration: `is_sys`), `Op`), `KitSpecs.lean` -> `Specs.lean` (`netAddrs(d)`/`serveAddrs(d)`
  over any `deployRepr v D`: `D.netAddrs`/`D.serveAddrs`; `choose(ns)`, `attempt()`, `ConfNetDeps` (was
  `KitNetDeps`), `peerStrs_eq` (`peerStrs cf = cfgD.netAddrs` for an `Ok` `cf`), `conf_claim`),
  `KitModel.lean` -> `ModelSpecs.lean` (`gens.spec` takes `nc`, `0 ≤ sint.Z nc`). `deployRepr_lens`
  (`DeployRepr.lean`).
- **The entry points' specs**, `Rabia/Spec/rabia/examples/rabianet/{Orch,Client,Server}.lean`: `.spec` under
  `[RbCfg]` from `deployRepr v RbCfg.cfgD` and the machine's share (`orchCore` and remote's resources over
  `cfgD.serveAddrs`; `cliCore γ c`, its package state, `remoteAddr (kvR γ) (cliAddr c)`, `mapCtx`;
  `serverShare γ i`, its package state), `c < nC`/`i < maxS`, `Client`/`Server` with `False` post; `.specBad`
  (`¬ D.WF`, or an index `≥ D.nc`/`D.ns`): returns at once from `isPkgInit ∗ deployRepr v D`. Proved
  in `EntryBad.lean` from `WellFormed.spec` (swiftpaxos's).

Second commit:

- `Digits.lean` (defs): `wp_digit`, `wp_digits` (non-empty, at most 20 bytes; vr's without the characters),
  shared by `CodecProof` and `ConfProof`.
- `CodecProof.lean`: `Gen`'s put values `"v<c>-<j>"` (at most 42 bytes, in `inB`), `gens(nc)` over `nc`
  counters.
- `ConfProof.lean`: `confVal_eq` for any `n ≤ 255`, `2f < n` (`sdiv2_eq`), `choose(ns)` (`F` from
  `Intn((ns-1)/2+1)`), `decode(b, ns)` (on the recorded encoding), `encode`, `String` (`wp_digits`),
  `netAddrs`/`serveAddrs` (range loops, `Deployment.Addrs`'s), `Configure` (two range loops, each element
  `sendConf` until acknowledged; `cliCfgAddr_of`/`cfgAddr_of`), `awaitConf`/`waitConf` with `ns`; the five
  address functions, `send`, `New` gone.
- `OrchProof.lean`: `Orch.wp_proof` against `Orch.spec`, its callees' specs hypotheses (`WellFormed`,
  `choose`, `Configure`, `Model`, `serveAddrs`, `Codec`, `gens`, remote's `Check`, `attempt`); the
  configuration recorded between `choose` and `Configure`.

Left (h25 and the linking step): `ClientProof` (`mkClient`, `runClient`, `Client`, `attempt.wp_proof`),
`ServerProof` (`runServer`, `Server`), the links (none of these proofs is in a `Link` yet).

