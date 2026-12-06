# vr as a plain top-level example (2026-12-01; etcd-grove#70)

Branch `vr-plain/2026-12-01`, off `origin/lean` `dafd6c14e8`.

## State (2026-12-01): done, `vr_robust` proved

`vr_robust` (`Vr/Spec/github_com/tangledbytes/go_vsr/examples/vsrnet/TopLevelRobustness.lean`, proved in
`Vr/Proof/.../examples/vsrnet/TopLevelRobustness.lean`) holds for every deployment `d` with no premise, on
Lean's three axioms (`etc/tcb-collections/vr.txt`: no axiom, no `sorry`). The old `vr_remote_robust`, its 13
`cmd` packages, `Mains.lean`, `BootCmdsLinked.lean` and kitgen's vr files are gone; `etc/dsv/vr.py` is gone
(kitgen sees eight kits). The user's decisions on §7's questions: `MaxClients = 2 ^ 13` (Q1); `InOrder`'s
order check kept, the nonissue kept (Q2; superseded the same day: `InOrder` dropped by fixing `Less`,
"Conventions to revisit", the member order); no corollary at the old deployment (Q3); names `vr_robust`,
`vr_dist`, project `vr`, collection `vr.txt`, vr's Lean in a part of its own, `Vr/` (Q4); all three client
addresses kept (Q5); every server a replica, `N` the number of servers (Q6); no `go.BasicIntoValInj` binder
(an instance of `go.Semantics`). What differs from the plan below:

* **`AddrOk` implies go-vsr's parse** (the user's, 2026-12-01: the driver's design is not changed to ease
  the proof, `WellFormed` as permissive as it can be): `WellFormed` is milestone 2's (`InOrder` then,
  dropped since; no parse-back check, the reads `d.Clients[c].VSR` and the like, not through local variables), and
  `Proof/ipv4port/AddrOk.lean` proves that on every `AddrOk` address `FromHostPort` succeeds and `String()`
  gives the address back (`ipv4port.fhp_of_addrOk`, `parsesBack_of_addrOk`; `VsrWire.addrs_back` from
  `WF.ok`). A check briefly added for it (`VsrOk`, `parsesBack`) was reverted.
* **The deployment is a class in the proof**, `VsrWire.Cfg` (`Wire/Addrs.lean`: `cfgD`, `cfgWF`), in the
  sections that need it (network, client, replica, the driver's machines; not the boot, the events, the JSON
  codec, which the malformed deployments' machines run too).
* **`FromHostPort` over every string** (`Proof/ipv4port/FromHostPort.lean`, against the model `fhp`), `Less`
  over two parses (`Less.lean`), the sorter by the members' rank (`Sorter.lean`, `lessAddr_rank`).
* **The statement file holds the deployment and the programs** (the user's: everything to trust in one
  file), the derived lists and `WF` in `DeployDefs.lean`, `deployRepr` in `DeployRepr.lean`.
* **Common homes**: `log/slog` (project `slog`), `Proof/math/rand/IntnPos.lean`, Net's remote `Bounds.lean`,
  `Proof/runtime/PkgInitFirst.lean`; `Vr/` holds no copy (no `etc/copy-part.py` part).
* **The driver binds slice elements before reading their fields** (`me := d.Clients[c]`), which the proofs
  read through `wp_load_slice_index`.
* **The boot table** is `etc/gen-driver-boottable.py`'s (its `vr` entry).
* **The programs are written inline in `machines`** with GooseLang's coercions (`(@! vsrnet.Client)
  (deploymentLit d) #(W64 c)`, the user's review); the only annotation needed is the binder type of the two
  lambdas (`fun (c : Nat) =>`: without it the lambda's binder is elaborated at `Int`, from `W64 c`). Equal
  to the earlier `App`/`Val` definitions by `rfl`, and the elaborated term has no `Coe`; the proofs keep
  the three as proof-side abbreviations (`ProgsLinked.lean`, `machines_eq` by `rfl`).

Built in full on the VM (32526 jobs; `vr_robust` on `propext`, `Classical.choice`, `Quot.sound`), `etc/gates.sh`
all passed on the VM (2026-12-01; run in the VM's sync directory with a scratch git index, since the
sync carries no `.git`). Helpers proved `FromHostPort`/`Less` (h1), `WellFormed`/`AddrOk`/`decimal`/`Deployment.Addrs` (h2) and the
configuration protocol (h3).

The sections below are the phase-1 plan, kept as written then (§3's draft statement is superseded by the
statement file).

## 1. The deployment's bounds (from the Go)

What go-vsr and the driver support, and so what `WellFormed` checks
(`examples/dsverify/vr/examples/vsrnet/deployment.go`):

| check | why | where |
|---|---|---|
| 1 to `MaxServers` = 255 servers | the configuration carries its number of replicas `N` in one byte (`byte(c.N)`) | `vsrnet.go`, `Conf.encode`; `decode` |
| at least 1 server | `choose` draws `N` in `1..len(d.Servers)`; go-vsr has no lower bound of its own: `N = 1` commits on the primary's own `PrepareOK` (quorum `len(Responses) > len(members)/2`, `pkg/replica/replica.go:522`, `:686`, `:735`), and the test runs it | `replica.go:368-381` (the primary's internal PrepareOK) |
| 1 to `MaxClients` = 255 clients | **the proof's, not the code's**: the code has no client bound below 2^63 (go-vsr's client IDs are `uint64`, `pkg/client/client.go:16`; its replicas' client table a map, `replica.go:88`; remote's client list a slice). The proof bounds every view's log by `clients * 2^28` entries (`Model/Basic.lean:1941-1975`, `RegBound c n i := 1 ≤ c ∧ c ≤ 6 ∧ n < 2^28 ∧ …`, `:220`) and every message line, which may carry a log, below `2^60` bytes (`Wire/Basic.lean:49`, `Wire/LineBound.lean:108`: entries `≤ op.length + 100`, operations below `2^18`): `255 * 2^28 * (2^18 + 100) < 2^55`, a wide margin (up to about `2^13` clients would fit) | `deployment.go`, `MaxClients` |
| every address `AddrOk` (net extension's `addrOk`: canonical `a.b.c.d:p`, first octet 1-223, port outside Linux's ephemeral range) | go-vsr's `FromHostPort` (`pkg/ipv4port/ipv4port.go:46-90`) rebuilds the string in canonical decimal, and `network.TCP` keys its connections by that string (`pkg/network/tcp.go:83-96`): on a canonical address it is the address itself; `NewTCP` asserts the parse (`tcp.go:34-36`: `assert.Assert`, a panic in the default build, the one translated); the ephemeral range is where accepted connections' sources live, which `network.TCP.Send` tells from configured addresses (`tcp.go:88-95`, `ErrNoConn`) | hraftnet's `AddrOk`, copied with `decimal` |
| every address distinct from the others | one listener per address (servers' go-vsr and configuration listeners, clients' remote and configuration listeners); the clients' go-vsr addresses are parsed only, but kept distinct so that every address has one role | `deployment.go`, `WellFormed` |
| the servers' go-vsr addresses pairwise increasing under go-vsr's `Less` (`InOrder`) | `replica.New` and `client.New` sort their members (`replica.go:166-173`, `client.go:62-70`: `sort.Sort(ipv4port.ByLess)`), and a replica's `ID` is meant to be its address's index there (`replica.go:74`; the primary of view `v` is member `v mod n`, `client.go:207-211`; a replica skips member `ID` when it sends a `Prepare`, `replica.go:351-354`, and names member `ID` as its own `PrepareOK`'s source, `:367`). `Less` compares only the first two bytes of different IPs (`ipv4port.go:120-133`; `nonissues/go-vsr-ipv4port-less-16bit.md`), so it is not a strict weak order in general (Perennial's `sort.Sort` spec needs one); on increasing members it is a strict order and the sort keeps them in place | `deployment.go`, `InOrder` |

`InOrder` excludes deployments with one replica per host on hosts that share a /16
(`10.77.1.1`, `10.77.2.1`, ...: `examples/lib/robust`'s machine addresses); the deployments it accepts
put the replicas on one IP at increasing ports, or on IPs whose first two bytes increase
(`10.1.0.1`, `10.2.0.1`, ...). Open question Q2.

Per client: 1 to `Ops` = 8 operations (`Orch` draws it), as today. Values: `Gen(c)`'s values are
now `"v<c>-<r>"` (`c` in decimal), distinct between clients for every `c` (they were `"v<c%10><r>"`,
distinct for `c < 10` only).

## 2. The Go change (done)

`examples/dsverify/vr/examples/vsrnet/` (our driver; go-vsr's `pkg/` unchanged):

- `deployment.go` (new): `ServerAddrs{VSR, Conf}`, `ClientAddrs{Serve, Conf, VSR}`,
  `Deployment{Servers, Clients}`, `MaxServers`, `MaxClients`, `Deployment.Addrs()`, `WellFormed`,
  `InOrder` (over go-vsr's `FromHostPort` and `Less`), `AddrOk` and `decimal` (hraftnet's, copied
  so that their proofs are reused), `ExampleDeployment()` (the old fixed addresses, less the
  orchestrator's unused two).
- `vsrnet.go` (was `kit.go`): a package header in hraftnet's style (the machines, the workload,
  exactly what porcupine accepts); `Orch(d)`, `Client(d, c)`, `Server(d, i)` (0-based, as hraftnet's),
  each first `WellFormed(d)` and an index check, returning at once if either fails; `choose(ns)` draws
  `N` in `1..ns` (was 3 or 5) and `decode(b, ns)` accepts it; `Configure(d, conf)`, `waitConf(addr, ns)`,
  `replicas(d, conf)`, `mkClient(d, conf, c)` over `d`; `Sys.nc` for `Op`'s stagger; `Gen`'s values as
  above. Gone: `NC`, `MaxReplicas`, `Addrs()`, `CfgAddrs()`, `ClientAddrs()`.
- `cmd/` (the twelve per-machine mains) deleted: the programs are the entry points applied to the
  deployment's Go value, as hraft's (and etcd/dist's "trusted gap": a binary would parse the
  deployment; none is translated).
- `vsrnet_test.go` (was `kit_test.go`): `TestWellFormed` (random deployments of every size within
  the bounds, the four corners, `ExampleDeployment`; each kind of malformed one refused: sizes,
  repeated addresses within and across roles, ephemeral port, no port, host name, leading zero, port
  0, servers out of order, servers on IPs go-vsr does not order), `TestBadDeployment` (every program
  returns at once on a malformed deployment or an index that is no machine's), `TestDeployment`
  (non-vacuity: `VSRNET_RUNS` runs, default 8, each a child process running one random well-formed
  deployment of 1-7 servers and 1-6 clients on loopback addresses (127.0.0.0/8, no namespace needed)
  and a random configuration, the real `Server`/`Client` programs and `Orch`'s steps with `remote.Run`
  in place of `remote.Check`: porcupine accepts every history, puts and gets are answered, gets find
  values, and configurations of 1 and of more than 2 replicas run), and the old `TestControlPhantom`,
  `TestModel`, `TestCodec`.

Results (go1.27.3): `go build ./...`, `go vet ./examples/vsrnet/` clean; `go test ./...` passes;
`VSRNET_RUNS=48 VSRNET_PAR=6`: 48 runs, porcupine `Ok` in every one, 640 puts and 632 gets answered
(539 found a value), `N = 1` in 37 runs, `N = 2` in 4, `N > 2` in 7, 1-7 servers and 1-6 clients.
`etc/goose.py --check --project dsv-vr` (with `etc/dsv/vr.py`'s package list without `cmd/`)
translates the new package without error (it reports the expected 26 differing files: `vsrnet` and
the removed commands).

## 3. The statement (draft; superseded by the statement file)

Name: `vr_robust` (the strongest theorem, the plain name; `vr_remote_robust` retires). Its form is
hraft's: every deployment, no premise, the machines from `vr_dist.machines d σ`. It differs from
hraft's in one place: the thread bound is universally quantified (`threads`), as today's vr statement
has it, since vr's proof needs no thread cap (no net/rpc, no `RWMutex` reader pools); hraft fixes
`hraftThreadBound` because its proof needs one. It differs from etcd/dist's and kvraft's in having
no start-state premise (no machine has files) and no environment premise. A corollary at
`ExampleDeployment` (as hraft's `_kit` corollaries) is optional (Q3).

`Dsverify/Spec/github_com/tangledbytes/go_vsr/examples/vsrnet/TopLevelRobustness.lean`, draft:

```lean
/-
**vr: a key-value store replicated by go-vsr (Viewstamped Replication) over Go's net** (go-vsr's
fork, `examples/dsverify/vr`), **over every deployment** `d` (`vr_dist.Deployment`, Go's
`vsrnet.Deployment`: each server machine's go-vsr and configuration addresses, each client machine's
serve, configuration and go-vsr addresses), passed to every machine's program as a Go value
(`deploymentLit d`, `TopLevelDefs.lean`). Every program first checks `d` (Go's `vsrnet.WellFormed`:
1 to 255 servers, 1 to 255 clients, every address valid and distinct from the others, and the
servers' go-vsr addresses increasing in go-vsr's member order) and returns at once if the check
fails, so the statement takes no premise on `d`: on a malformed deployment every machine stops after
its check. The bounds: the configuration carries its number of replicas in one byte; the proof bounds
every message by the number of clients; go-vsr's replicas and clients sort their members with
`ipv4port.Less`, which orders different IPs by their first two bytes only, and a replica's ID is its
address's place in that order. The machines (`vr_dist.machines d σ`, from the local states `σ k`),
none of which crashes:

* the orchestrator (`σ 0`, `vsrnet.Orch(d)`): chooses a configuration at random (the number of
  replicas `N`, 1 to the number of servers, and the replicas' heartbeat and the clients' request
  timeouts) and sends it to every client machine and to servers `0 .. N-1`, each until it
  acknowledges it; then `remote.Check` of the clients' operations, a number drawn at random from 1 to
  `Ops` (8) each, against the key-value map with pending puts (porcupine over `vsrnet.go`'s
  `Model()`, run to completion; below);
* client `c`'s machine (`σ (1 + c)`, `vsrnet.Client(d, c)`): waits for the configuration, makes its
  go-vsr client (ID `c + 1`, the configuration's replicas as its members), then `remote.ServeClient`
  at its serve address, an operation one request through that client, polled until its reply or a
  bound on the polls;
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `vsrnet.Server(d, i)`): waits
  for the configuration and, if `i < N`, runs go-vsr replica `i` (members: servers `0 .. N-1`'s go-vsr
  addresses) serving the key-value store `vsrkv`, its event loop forever; otherwise only waits.

**What porcupine is asked to accept.** An operation is a put of a value at one of two keys, or a get
of a key; a put's value names its client (`"v<c>-<r>"`), so two clients never put the same value. A
put is the replicated operation `SET k v`, a get `GET k`, both through go-vsr's log; the store
answers a get with the key's value. An operation that gets no reply within its polls, or whose
request could not be sent, is unknown, and so is every later operation of its client (go-vsr's client
keeps the request pending). The model (`Model()`) accepts a history only if its operations can be put
in one order, consistent with real time (an operation that returned before another was called comes
first), in which every answered put sets its key to its value, every answered get returns its key's
value at its point (nothing if it has none), and every put of unknown outcome takes effect once, at
some point after its call, or never. So a get that returns a value no put of its key wrote, a value
overwritten before the get was called, or nothing after an answered put of its key, is rejected. A
get of unknown outcome constrains nothing.

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `threads` live threads, for every `threads`, no thread of any machine is stuck and none
has a top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); the replicas' and
clients' own panics (go-vsr's assertions, an index out of range) are excluded too.

**The bounds** are the proof's. Steps: remote's clock hands out one receipt per step and its
counters must not wrap (`remoteStepBound`, `Dsverify/Proof/Bounds.lean`). Threads: none.

**Premises**: none. The deployment is checked by the programs (above); the configuration is chosen
by the orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to
be a fresh Go process and the machines and the network to start in their extensions' initial states
(no listener, no connection). The classes are the translation's package assumptions
(`vsrnet.Assumptions`, `go.BasicIntoValInj`); the extension is the net extension (`netExts`), closed
world (only the deployment's machines use the network). Trusted besides: the Goose translation of the
fork and the driver (`Dsverify/Code/github_com/tangledbytes/`), the `encoding/json` model
(`models/encoding/json`) with the codec generated from `examples/vsrnet/json.toml`
(`models/json/jsongen.py`), the `log/slog` model (translated with its bodies); the axioms the proof
rests on are listed in `etc/tcb-collections/dsv-vr.txt` (none).
-/
module

public import Dsverify.Proof.Bounds
public import Dsverify.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.TopLevelDefs

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Net

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

/-- See the file header. -/
def vr_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [vsrnet_sem : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
    [go.BasicIntoValInj]
    (d : vr_dist.Deployment) (σ : Nat → state) (g : GlobalState) (threads : Nat),
    Robustness.Robust [] (vr_dist.machines d σ) g threads remoteStepBound

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
```

`Dsverify/Proof/github_com/tangledbytes/go_vsr/examples/vsrnet/TopLevelDefs.lean`, draft (hraft's
pattern, hand-written; it needs the regenerated translation, so it is not on the branch yet):

```lean
namespace Perennial
namespace vr_dist

/-- Go's `vsrnet.ServerAddrs`: a server machine's go-vsr address and its configuration listener's. -/
structure ServerAddrs where
  vsr : GoString
  conf : GoString

/-- Go's `vsrnet.ClientAddrs`: a client machine's serve, configuration and go-vsr addresses. -/
structure ClientAddrs where
  serve : GoString
  conf : GoString
  vsr : GoString

/-- Go's `vsrnet.Deployment`. Which deployments the programs run is Go's `vsrnet.WellFormed`. -/
structure Deployment where
  servers : List ServerAddrs
  clients : List ClientAddrs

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
/-- **The orchestrator's machine's program**: `vsrnet`'s initialization, then `vsrnet.Orch(d)`. -/
def orchProg (d : Deployment) : Expr :=
  vsrnet.initialize' #() ;; App (Val (@! vsrnet.Orch)) (deploymentLit d)

open github_com.tangledbytes.go_vsr.examples in
/-- **Client `c`'s machine's program**: `vsrnet`'s initialization, then `vsrnet.Client(d, c)`. -/
def clientProg (d : Deployment) (c : Nat) : Expr :=
  vsrnet.initialize' #() ;; App (App (Val (@! vsrnet.Client)) (deploymentLit d)) (Val #(W64 c))

open github_com.tangledbytes.go_vsr.examples in
/-- **Server `i`'s machine's program**: `vsrnet`'s initialization, then `vsrnet.Server(d, i)`. -/
def serverProg (d : Deployment) (i : Nat) : Expr :=
  vsrnet.initialize' #() ;; App (App (Val (@! vsrnet.Server)) (deploymentLit d)) (Val #(W64 i))

/-- **Every machine of the deployment, none of which crashes**: the orchestrator (`σ 0`), client
`c`'s machine (`σ (1 + c)`), server `i`'s machine (`σ (1 + d.clients.length + i)`). -/
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (orchProg d, σ 0) ::
    ((List.range d.clients.length).map (fun c => (clientProg d c, σ (1 + c))) ++
     (List.range d.servers.length).map (fun i => (serverProg d i, σ (1 + d.clients.length + i))))

end programs
end vr_dist
end Perennial
```

(The machine order is today's and hraft's. `vsrnet.initialize'` runs `encoding/json`'s first
initialization on the machine, as each command's did: the boot below.)

## 4. What each kit concept becomes, file by file

| today | becomes |
|---|---|
| `etc/dsv/vr.py` `GOOSE` | an ordinary `Project(name="dsv-vr", ...)` in `etc/goose.py`'s `PROJECTS`, where the kits are inserted (before `models-net`, after the kits, keeping today's order), packages without `cmd/` (done on the branch in `vr.py` itself, for the translation check) |
| `etc/dsv/vr.py` `PKGS`/`PROGRAMS`/`MAIN`/`MAIN_GEN`/`HYP_INITS`/`INIT_CLASS_HYPS`/`special(g)` | an entry of `etc/gen-init.py`: a `types.SimpleNamespace(KIT='vr', PKGS=…, PROGRAMS=…, MAIN=…, MAIN_GEN=…, INIT_CLASS_HYPS=…, special=vr_special)` appended to `DSV_KITS` (`DSV_KITS = _goose.DSV_KITS + [DSV_VR]`), so that `dsv_kit_raw`, `dsv_special`, `dsv_class_hyps` run unchanged; `vr_special` the function `special` is now. `PROGRAMS` becomes vsrnet's own table, `{f'{VR}.examples.vsrnet': 'Proof/.../examples/vsrnet/PkgTable.lean'}` (hraft's); the twelve `cmd.*` packages leave `PKGS`. (Renaming `DSV_KITS` to a neutral name is cosmetic; not needed.) |
| `etc/dsv/vr.py` `KITGEN` | gone. Its statement keys: the statement is hand-written (above); `codecs` (jsongen of `json.toml`): already checked by `etc/gates.sh`'s `jsoninputs` (`examples/dsverify/vr/examples/vsrnet/json.toml`), so nothing is lost; `boot`, `challenge_allow`, `prompt`, `proof_roots`: below |
| `Spec/.../vsrnet/TopLevelRobustness.lean` (kitgen's) | hand-written, `vr_robust.spec` (above) |
| `Proof/.../vsrnet/BootTable.lean` (kitgen's, from `cmd/server1`'s `PkgTable`) | generated by an ordinary script from vsrnet's `PkgTable.lean`: `etc/gen-driver-boottable.py` (which already does exactly this for `Net/`'s drivers, "as the dsverify kits'") gets a `DRIVERS`-like entry for vr (owned: `vsrnet`, `replica`, `network`, `encoding.json`), with its part and paths as parameters (today it hard-codes `Net/`); `--check` is in the gates already. (Hand-writing it would break at every Perennial bump that changes the standard library's package graph, which is why the drivers' is generated.) |
| `Proof/.../vsrnet/BootCmdsLinked.lean` (kitgen's: twelve command boots) | gone: one boot of vsrnet's program, hand-written in `ProgsLinked.lean` (hraft's: `hraftnet`'s first-run boot, the deployment's literal, each entry point's spec over the links; `wp_orchProg`, `wp_clientProg`, `wp_serverProg`, `wp_*Prog_bad`) |
| `Proof/.../vsrnet/cmd/<node>/{Base,Init,PkgTable}.lean` (gen-init's, 36 files) | gone (gen-init stops generating them once `PKGS`/`PROGRAMS` drop them); `Proof/.../vsrnet/PkgTable.lean` generated instead |
| `Code`/`GeneratedProof` `.../vsrnet/cmd/*` (goose's) | gone with the regeneration |
| `Mains.lean` (twelve `wp_main`s) | gone (`ProgsLinked.lean`) |
| `TopLevelDefs.lean` (`boot`, `system`, `vrKitAddrs`, `heapAt`) | rewritten (above). `heapAt` was for kitgen's challenge `KitLibs` variant: gone |
| `TopLevelWitness.lean` (`premise_sat%` (renamed 2026-12-05: `assumption_sat%`)) | kept, trivial (no premise), as hraft's; deleted 2026-12-01 (no premise witnesses: CLAUDE.md, "Top-level results and trust") |
| `Kit.lean`, `KitLib.lean`, `KitProof.lean`, `KitProofDefs.lean` | renamed by content: `Kit.lean` (the client spec) `ClientSpec.lean`; `KitLib.lean` (`wp_Addrs`, ...) replaced by `Deployment.lean`/`WellFormed.lean`/`AddrOk.lean`/`decimal.lean` (hraft's names); `KitProof*` (Gen, digits) `GenProof*.lean` |
| Lean names: `vrKitAddrs`, `kitPs`, `kitG`/`KitG` (boot), `cfgAddrs`/`clientAddrs` (Wire/Addrs), "the vr kit" in docstrings | `d.addrs`/`Deployment.addrs`, `vrPs`, the boot table's names as `gen-driver-boottable.py` writes them, docstrings "vr" / "the driver". `EtcdGrove.dsvvr` (the links' namespace) can stay (it names the part's project, `dsv-vr`) or become `EtcdGrove.vr` (Q4) |
| `notes/dsv-vr.md` | stays as history; its header points here; `etc/dsv/README.md`, `.claude/skills/dsverify` (if it names vr as a kit) drop vr from the kit lists |
| `etc/tcb-collections/dsv-vr.txt` | unchanged (roots `^Dsverify/Proof/github_com/tangledbytes/`); its comment names `vr_robust` |

## 5. The Lean proof work (phase 2) and its size

The per-machine protocol proofs (go-vsr's replica handlers, the client's `Run`, `events`, the JSON
codec and stream, `Model/Basic.lean`'s VR model) keep their logic. Two changes reach them, both
mechanical:

1. **The addresses become the deployment's.** Today the go-vsr addresses are one constant list,
   `VsrWire.addrs` (`Wire/Addrs.lean`, a hand copy of `Addrs()`), which `Spec/{ipv4port,network,
   client,replica}.lean`, `Wire/Basic.lean` (`protos γ`), `Proof/network/{Defs,Ghost,NewTCP,Send,
   Serve}.lean`, `Proof/{client,replica}/New.lean`, `Proof/replica/Results.lean` and
   `Proof/ipv4port/*` name. Proposed: a class `VsrWire.Cfg` (fields `addrs : List GoString`,
   `addrs.Nodup`, `∀ a ∈ addrs, Net.addrOk a`, and the servers' order), every use of
   `VsrWire.addrs` becomes `VsrWire.Cfg.addrs`, and the hubs' and proofs' `variable` lines take
   `[VsrWire.Cfg]`; the start instantiates it from `d` (a well-formed `d` gives its fields). About 20
   files, a binder each, plus the places that decided facts on the literal list.
2. **The client count.** `RegBound`'s `c ≤ 6` and the `6 * 2 ^ 28` log bound (`Model/Basic.lean`,
   `Wire/LineBound.lean`, nine `ghost_pure_rep'` calls in `Proof/replica/*.lean`) become
   `maxClients` (255) and `maxClients * 2 ^ 28`: a constant's name.

New or rewritten proofs:

| piece | today | phase 2 | estimate |
|---|---|---|---|
| `Proof/ipv4port/FromHostPort.lean` | the parser's runs unrolled on the twelve literal inputs (106 lines) | a general proof over `addrOk` strings: the octet and port loops with invariants, and `String()` equal to the input (the canonical decimal round trip) | 400-600 lines, the riskiest |
| `Spec/ipv4port.lean`, `Proof/ipv4port/Sorter.lean` | `ipCfgDef` with the exact bytes of `127.0.0.1`; `ByLess` sorts by `portLt` (one IP) | `ipCfgDef` with the parsed bytes; `ByLess` sorts by the rank in the servers' list (members in order, others after), a strict weak order, which `Less` implements on the members by `InOrder` | 200-300 |
| `Proof/network/Ghost.lean:475` and the `s ∈ VsrWire.addrs ∨ srcMark` split (`Defs.lean:171`) | decided on literals where it does | from `addrOk` (no configured address is ephemeral) | 50-100 |
| `ConfDefs.lean`/`Conf.lean` (906 lines) | `ConfOk n := n = 3 ∨ n = 5`, machines `1 .. NC + n`, `confProtos` over twelve literal addresses | `1 ≤ n ≤ ns`, the clients' and servers' configuration addresses of `d`, `Configure`'s two loops | 250-400 changed |
| driver: `WellFormed`, `InOrder`, `AddrOk`, `decimal`, `Deployment.Addrs`, `serveAddrs`, `replicas`, `deploymentLit` | `KitLib.lean` (`wp_Addrs`, ...) | hraft's `WellFormed.lean` (195), `AddrOk.lean` (316), `decimal.lean` (145), `Deployment__Addrs.lean` (179), `DeploymentLit.lean` (94) adapted; `InOrder` new (over the ipv4port specs) | 900-1200 |
| `OrchProof`, `ClientProof`, `MkClientProof`, `ServerProof`, `OpProof`, `KitProof` (Gen) | over the constant lists, `NC`, `MaxReplicas`, `Gen`'s one digit | over `d` (an index check, `WellFormed` first, `nc`), `Gen`'s `digits c ++ "-"` | 300-500 changed |
| `Start.lean` (`vr_start`, 118) | twelve machines' shares, `List.range 6`/`range 5` | over `d`'s lists (hraft's `Start.lean`/`StartAt.lean`) | 300-400 |
| `TopLevelRobustness.lean` (399), `Machines.lean`, `ProgsLinked.lean`, `BootLinked.lean` | twelve literal cases, `robust_of_distProtoRB vrKitAddrs` | hraft's: `by_cases hD : d.WF`, the bridge at `d.addrs` (well formed: `⟨hD.nodup, hD.ok, hnetG, hnetL⟩`, the network's start from `Robust`'s `extsInitGlobal`/`extsInitLocal`) or at no address (malformed: `wp_*Prog_bad`), three machine kinds | 600-900 |

Total: about 3-4.5k lines new or changed, of which 1.5-2.5k new proof; the size of hraft's change to a
deployment value (`8c699df439`, which also carried the crash variant). Deleted: about 1.7k lines
(`Mains`, `BootCmdsLinked`, the 36 generated `cmd` files, `KitLib`). Order: the address class and
`FromHostPort` first (the riskiest), then the conf protocol, the driver's `WellFormed`, the start and
the top level.

**What `DistDeploy vrKitAddrs` gave, and where it comes from now** (hraft's answer, which vr
reuses): its four fields are `addrs.Nodup`, `∀ a ∈ addrs, addrOk a`, the network's initial global
state and each machine's initial local state. `Robust` already gives the last two (its premises
`extsInitGlobal g` and `∀ m, extsInitLocal m.2 g`, Perennial's net extension `initGlobal`/`initLocal`:
no listener, no connection); a well-formed `d` gives the first two (`WellFormed`'s distinctness and
`AddrOk`). So the statement needs no premise; the bridge is called with `d.addrs` (hraft calls
epaxos's `robust_of_distProtoLisRBTT`; vr's own `robust_of_distProtoRB` takes `DistDeploy` the same
way).

## 6. Kitgen, the gates and the other eight kits

The other kits (craq, epaxos, gryff, hraft, paxos, quepaxa, rabia, swiftpaxos) stay untouched. What
reads `etc/dsv/*.py`:

- `etc/goose.py`'s `dsv_kits()` (every `etc/dsv/*.py` but the scripts) and `etc/gen-init.py`'s
  `DSV_KITS` (from it): with `vr.py` gone, vr is simply not loaded; its explicit entries (above) take
  its place. No change for the others.
- `etc/dsv/kitgen.py --check` (in `etc/gates.sh`): iterates the files with `KITGEN` (`load_kits`):
  vr is not among them, so it skips vr with no change. vr's three files that today carry kitgen's
  "Generated by" line are replaced in the same commit (hand-written or generated by
  `gen-driver-boottable.py`), so nothing is left stale.
- `kitgen --export-challenge` / `--leak-check` of **another** kit: `challenge_plan` takes
  `other_roots` (the other kits' Lean trees, which the export leaves out as "another kit's proof")
  and `gen_all` (every kit's gen-init outputs, exported because the challenge's `gen-init --check`
  reads them) from `kit_files()`, which would no longer see vr. Then an exported challenge would ship
  vr's whole proof tree (no longer excluded) and still pass, or, if vr's tree were excluded by other
  means, miss vr's generated `Init`/`PkgTable` files its `gen-init --check` regenerates. Minimal
  change: kitgen's `kit_files()` (or `challenge_plan`) also takes the part's non-kit projects from
  `etc/goose.py` (`Project`s with `root="Dsverify"` and no kit file: their `owned` give the roots) and
  their generated outputs from `etc/gen-init.py`'s explicit entries (gen-init is import-safe: its
  `main` is guarded; or the entries move to a small data dict kitgen can read). About 15 lines. Not a
  gate: no gate exports a challenge, so nothing fails if this is left for later, but an export after
  the change would leak vr's proofs.
- `etc/kitlibs-check.py`: per exported challenge; not run on vr; unaffected.
- `etc/gates.sh`: the jsongen check of vr's `json.toml` stays (it is not kitgen's); `gen-init
  --check`, `tier-check`, `exit-check` (which reads the programs a `TopLevelDefs.lean` boots: the new
  one names `vsrnet.Orch`/`Client`/`Server`, whose own code has no exit), `goose --check` all read vr
  through the ordinary entries.

**A vr challenge export after the change** (zeldovich-coordinator decides; options only):
(a) none: vr is an ordinary example, not a challenge; (b) a kit file for vr kept beside the plain
example, holding only the export's keys (`challenge_allow`, `prompt`, `proof_roots`, and a pointer to
the hand-written statement) and no generation: kitgen's export already reads the landed statement
(`spec_file`) and derives the `KitLibs` variant from it, but needs `KITGEN`, which the user's rule
forbids for vr; (c) the export learns to take a plain example (statement path, allow-list, prompt as
arguments or a `challenges/vr.toml`), not a kit file: the cleanest if vr should remain exportable;
(d) export from a commit before the change. The `KitLibs` variant needs `heapAt` and a `KitLibs`
premise, which the plain statement does not have; (c) would have to generate those itself.

## 7. Risks and open questions

Risks:
- `FromHostPort` over every `addrOk` string is new proof work (today's proof runs the parser on
  literals); its loops' arithmetic (`port > (1<<31)/10` check, `int` octets) is the riskiest step.
- `Sorter`'s new order: the rank order must agree with `Less` on the members (`InOrder`) and be a
  strict weak order everywhere; `Less` reads both addresses' IP bytes through `ipCfg`, which then
  holds the parsed bytes, not literals.
- Hidden constants: other places may decide facts on the literal lists (`decide`, `simp
  [VsrWire.addrs]`); `etc/importers.py --uses VsrWire.addrs` lists them before phase 2 starts.
- `N` now ranges over `1..ns` (was 3 or 5): `MkClientProof`'s `rcases hn with rfl | rfl <;> decide`
  becomes arithmetic; nothing in `Model/Basic.lean` assumes `n` odd or above 2 (`init_inv` takes
  `0 < n`).
- The branch is not landable until phase 2 regenerates the translation (`goose --check`) and adapts
  the proof; phase 1 lands nothing.

Open questions for the user:
- **Q1. `MaxClients = 255`** is the proof's bound, not the code's (the code has none). Keep 255, or
  choose another (the line bound allows about `2 ^ 13`)? hraft's bounds are the code's; vr's client
  bound cannot be.
- **Q2. `InOrder`** excludes one replica per host on hosts that share a /16 (`examples/lib/robust`'s
  `10.77.k.1`): accept (the theorem covers what go-vsr orders), or should vr's multi-process tests use
  hosts with distinct first two bytes?
- **Q3. A corollary at `ExampleDeployment`** (as hraft's `_kit` corollaries, the old twelve
  machines): wanted, or only `vr_robust`?
- **Q4. Names**: `vr_robust` and `vr_dist`; the goose project `dsv-vr` and the collection
  `dsv-vr.txt` kept ("dsv" is the part, not the kit)?
- **Q5. Clients' go-vsr address**: kept as a third address per client (go-vsr's client needs a
  `network.TCP` of its own, which only parses it). Dropping it (the TCP at the serve address) would
  save a field but give one address two protocols in the proof (remote's and go-vsr's).
- **Q6. `N` random in `1..len(d.Servers)`**, with the servers beyond `N` idle (today's shape: 3 or 5
  of 5), or `N = len(d.Servers)` always (simpler: every server a replica; the deployment then decides
  the cluster)? Both cover every cluster size over all deployments.

## Conventions to revisit before merging

Places where vr departs from a repository convention (the user revisits them after vr, before it
merges into `lean`; kept current):

- **The statement file holds the definitions** (the convention since the user's review of
  2026-12-01: CLAUDE.md, "Top-level results and trust"). CLAUDE.md's Layout put a top-level result's
  program and definitions in `Proof/<example>/TopLevelDefs.lean`; vr's are in its statement file,
  `Vr/Spec/github_com/tangledbytes/go_vsr/examples/vsrnet/TopLevelRobustness.lean` (the deployment's
  structures, `deploymentLit`, the three programs, `machines`, then `vr_robust.spec`), so that
  everything a reader must trust beyond the translated Go and the framework is in one file. There is
  no `TopLevelDefs.lean`; the proofs import the Spec file; lemmas about the definitions stay on the
  Proof side.
- **The boot table generator** (generic since 2026-12-01). vr's `BootTable.lean` is written by
  `etc/gen-driver-boottable.py`, one generator over a table `DRIVERS` (a `Driver` per program: part
  root, program package, its `PkgTable.lean`, owned packages, the header's texts, and the optional
  `gOff_le` and owned libraries' `wfX_*` lemmas); `Net/`'s library drivers and vr are entries, and a
  later example adds one. The structure is `BootG` (was `KitG`; `kitG`/`kitG_own` are `bootG`/
  `bootG_own` in `Net/` and `Vr/`; `Dsverify/`'s kitgen files keep `KitG`).
- **gen-init's part machinery** (generic since 2026-12-01). vr's initializers are generated by
  `etc/gen-init.py`'s part machinery (`part_raw`, `part_inits`, `part_special`, `part_class_hyps`,
  `part_hyp_fix`) from its entry in `PLAIN_PARTS` (a `Part`: name, root, packages, programs, `main`,
  `main_gen`, `hyp_inits`, `init_class_hyps`, `special`, ...), passed its root (no global swap); a
  later example adds an entry. `Dsverify/`'s kits go through the same functions, each kit file turned
  into a `Part` by `kit_part`.
- **The member order is no longer a deployment check** (branch `vr-less/2026-12-01`; was `InOrder`).
  go-vsr's `ipv4port.Less` compared only the first two bytes of different IPs, which is not a strict
  weak order (`issues/go-vsr-ipv4port-less-16bit.md`: shown on upstream, the sorted members depend on
  their input order). Our copy compares all four bytes, then the port (system code changed because it
  is buggy, the user's rule): a strict total order on distinct addresses (`Model.lean`'s
  `lessP_iff`, `Proof/ipv4port/Rank.lean`'s `lessAddr_total`). `WellFormed` checks only the sizes and
  that every address is valid and distinct. The driver no longer passes server `i` the ID `i`: it
  computes go-vsr's ID contract, its address's position among the members sorted by go-vsr's own
  `sort.Sort(ipv4port.ByLess)` (`replicaID`, its only other change). The proof: `ByLess` sorts by
  `rank` (the number of members below, in `Less`), a strict weak order on every value
  (`ByLess.swo`, unchanged); on the members `Less` is the order of their ranks (`lessAddr_rank`), and
  `sort.Sort`'s spec (a sorted permutation, Perennial's, unchanged) leaves the one sorted list, the
  member at `j` of rank `j` (`rank_sorted`), so `replicaID(d, i)` returns `VsrWire.rid i`, the rank of
  server `i`'s address, which every machine computes alike; the boot gives server `i`
  `repOwn γ (rid i)` (`srvShare`), a permutation of the ghost layer's replicas (`rid_perm`). No
  determinism spec of `sort.Sort` for an arbitrary `Less` was needed, and no Perennial change.
- **`MaxClients` is the proof's bound** (`2 ^ 13`, the message-line bound), where hraft's bounds are
  the code's.
- **Common homes, moved for vr only** (the user's, 2026-12-01: `Vr/` holds no copy of `Dsverify/`):
  `log/slog` is the main tree's (project `slog`, `Code/log/slog.lean` with `slog.toml`,
  `Proof/log/slog/`, `Spec/log/slog/`; it was translated into `Dsverify/` for vr only, and no other
  project translates it); `math.rand.wp_Intn_pos` is `Proof/math/rand/IntnPos.lean` (main tree; it
  belongs in Perennial, `notes/perennial-changes.md`); the bounds `remoteStepBound`/`rpcThreadBound`
  are `Net/Proof/.../examples/lib/remote/Bounds.lean`; the first-run lemma is the main tree's
  `Proof/runtime/PkgInitFirst.lean` (`EtcdGrove.wp_package_init_first`), not swiftnet's copy.
  **Follow-up:** the other dsverify examples still import their `Dsverify/` copies
  (`Dsverify/Proof/Bounds.lean`, `Dsverify/Proof/math/rand/IntnPos.lean`, swiftnet's `InitFirst`),
  which declare the same names as the new homes (no closure imports both); every example moves to
  the common homes and the copies go.
- **`etc/exit-check.py` reads statement files too**: with no `TopLevelDefs.lean`, vr's programs are found
  in its statement file (`<part>/Spec/.../TopLevelRobustness.lean` holding an `initialize'`).
