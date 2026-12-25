/- Lean-first (no Rocq counterpart).

**quepaxa: a key-value store replicated by QuePaxa over Go's net and gRPC** (dsverify-lab's
quepaxa-bump-1 fork and our driver, `examples/dsverify/quepaxa`), **over every deployment** `d`
(`quepaxa_dist.Deployment`, Go's `quepaxanet.Deployment`: each server machine's proxy, recorder and
configuration addresses, each client machine's QuePaxa, configuration and serve addresses), passed to
every machine's program as a Go value (`deploymentLit d`, below). Every program first checks `d`
(Go's `quepaxanet.WellFormed`: 1 to 255 servers, at least one client, servers × clients × 20 below
10^6; every address valid and distinct from the others; each server's recorder on its proxy's host;
and each proxy's and recorder's port the port of no other address) and returns at once if the check
fails, so the statement takes no premise on `d`: on a malformed deployment every machine stops after
its check. The bounds: the configuration carries its number of replicas in one byte; a proxy keeps a timer per slot in a slice
of 10^6, and the proof bounds the slots by one ticket per replica, client and request (20 per
client); QuePaxa's proxies and recorders listen at the wildcard `0.0.0.0:<port>`, which in the net
extension takes every address with that port, on any machine: the port rule is the model's, stricter
than Linux's when the machines are on several hosts (a deployment with every proxy at one port, one
per host, is malformed here, though it runs on Linux). The recorders serve gRPC at their wildcards
(`grpc.Server.Serve` on a listener at `0.0.0.0:<port>`, the trust-boundary axiom's wildcard form).
The machines (`quepaxa_dist.machines d σ`, from the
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
* server `i`'s machine (`σ (1 + m + i)`, `m` the number of clients, `quepaxanet.Server(d, i)`): **returns
  at once if its environment sets `HTTP_PROXY`, `http_proxy`, `HTTPS_PROXY` or `https_proxy`** (not to
  `""`; `proxyEnvSet`, #102, 2026-12-25: grpc-go would send the replica's dials to that proxy, starting
  with a `CONNECT`), so the theorem says nothing of a replica behind a proxy: such a server is one that
  never starts. The other two programs make no gRPC connection and do not look. Otherwise it waits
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
after its call, or never. A get of unknown outcome constrains nothing. (Nothing is said of
liveness: with epochs of one slot, from slot `2N` on every slot is an epoch's first and only epoch
summaries are proposed, so few operations are answered; their outcome is then unknown.)

In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, along which every machine keeps
fewer than `quepaxaThreads` (`2 ^ 30`, `TopLevelDefs.lean`) live threads, no thread of any machine is stuck and none has
a top-level panic (`Robust`, `Robustness/Statement.lean`). Since the orchestrator panics unless
porcupine accepts the history, this says porcupine accepts every history, under every fault the net
extension allows (connections cut at any read or write, any delay, a dial refused); QuePaxa's own
panics (`panic("should not happen")`, an index out of range) are excluded too.

**The bounds** are the proof's. Steps: remote's clock hands out one receipt per step and its
counters must not wrap (`remoteStepBound`). Threads: fewer than `2 ^ 30` per machine
(`quepaxaThreads`), what gRPC's `Server.Serve` (the recorders') needs: its `sync.WaitGroup`s count up to
`threadBound + 2` connections and `2 * threadBound` streams in an `int32` (`grpc.Server.Serve.spec`;
`notes/specs-only/ledger.md`, 2026-12-03). Since `Robust` at a bound covers every execution with
fewer threads, this is the statement for every bound up to `2 ^ 30`.

**The machines' initial state.** Every process is launched with `GODEBUG`'s `fips140` setting
unset or `off` (`crypto.fips140.godebugFips140`, Perennial's opaque text of the setting, `""` or
`"off"`). The model has one `godebugFips140` for all machines, which is the same
condition on each of them. Go reads the setting once, at `crypto/internal/fips140`'s `init` (which
every machine's program runs: go-redis, which QuePaxa's replica imports, and grpc reach it through
`crypto/tls`), and it cannot change afterwards. Any value other than `on`, `only`, `debug`, `off` or
`""` makes that `init` panic; `on`, `only` and `debug` turn on FIPS mode, which the models do not
describe. The deployment is checked by the programs (above); the configuration is chosen by the
orchestrator and checked by each machine on receipt. `Robust` itself requires every machine to
be a fresh Go process and the machines and the network to start in their extensions' initial states
(no listener, no connection). The class is the translation's package assumptions
(`quepaxanet.Assumptions`); the extensions are the net extension's and the Linux file extension's
(`NetFs.kvraftExts`, with reflect, which grpc's initialization needs; #80: the environment, which grpc's
initialization reads, is the file extension's, so each machine's files start as `Fs.FsInit` says, `Robust`'s
initial-state premise), closed world. Trusted besides: the Goose translation of the fork and the
driver (`QuePaxa/Code/raxos/`), of protobuf-go and of grpc's model (`models/grpc`, the main tree's
`Code/google_golang_org/grpc`), and the axioms the proof rests on, listed in
`etc/tcb-collections/quepaxa.txt`: protobuf's and gRPC's trust boundary (`proto.MarshalPb`/
`UnmarshalPb`, `grpc.ClientConn.Invoke`, `grpc.Server.Serve`, `grpc.Dial` and their opaque
predicates), the registrations of QuePaxa's messages, `sync.Map`'s, the initializers of yaml.v2,
encoding/gob and go-redis (`github_com.go_redis.redis.v8.wp_initialize'`, for a process launched
with `fips140` unset or `off`), `math/rand.Seed`, `fmt.Println`.
-/
module

public import GooseLang.Ext.Net.Adequacy
public import GooseLang.Ext.NetFs.Adequacy
public import QuePaxa.GeneratedProof.raxos.examples.quepaxanet
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds
public import Robustness.Statement
public import Perennial.TrustedCode.crypto.fips140
public import QuePaxa.Proof.raxos.examples.quepaxanet.TopLevelDefs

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

attribute [local instance] NetFs.kvraftExts NetFs.kvraftExtsSemantics NetFs.kvraftExtsInterp
  NetFs.kvraftExts_hasNet NetFs.kvraftExts_hasFs NetFs.kvraftExts_hasClock

/-- See the file header. -/
def quepaxa_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [quepaxanet_sem : raxos.examples.quepaxanet.Assumptions]
    (d : quepaxa_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    -- initial-state assumption: on every machine, the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (∀ m ∈ quepaxa_dist.machines d σ, (extLocal Fs.fsExt m.2.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") →
    Robustness.Robust [] (quepaxa_dist.machines d σ) g quepaxaThreads remoteStepBound

end raxos.examples.quepaxanet
end Perennial
