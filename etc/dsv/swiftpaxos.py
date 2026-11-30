"""The swiftpaxos kit (notes/dsv-swiftpaxos.md): its etc/goose.py project and etc/gen-init.py
configuration (format: etc/dsv/README.md)."""
import os

# etc/goose.py's project dsv-swiftpaxos (the fields of goose.py's `Project`)
GOOSE = dict(
    name="dsv-swiftpaxos",
    # dsverify-lab's swiftpaxos kit (notes/dsv-swiftpaxos.md; notes/dsverify-net-port-plan.md,
    # phase 6): the lab's fork of imdea-software/swiftpaxos (examples/swiftpaxos/fork/swiftpaxos
    # at lab master 915f964, fork 66dfc21, run swift-n2nofast-1), the system's packages with its
    # kit ported onto examples/lib/remote, `examples/dsverify/swiftpaxos` (a Go module of its
    # own, module path the fork's). Into the part `Dsverify/`, with remote, `net` and the
    # net/rpc and net/http models the part `Net/`'s (std_models), lintest, porcupine, bufio and
    # encoding/hex and encoding/json (its model's names, J1 of mit-pdos/etcd-grove#24) the main
    # tree's. Names and types only, in the part (no model yet: their
    # specs are the proof's hypotheses): encoding/gob, os/signal, github.com/google/uuid,
    # github.com/orcaman/concurrent-map (`Dsverify/Code/**.toml`). gods v1.18.1 translated as
    # project dsv-epaxos translates it (the same files: the red-black tree's iterator Next/Prev
    # names only); its treemap's specs are hypotheses here too.
    repo=None,
    rev=None,
    local=os.path.join("examples", "dsverify", "swiftpaxos"),
    root="Dsverify",
    lean_roots=["github.com/imdea-software/swiftpaxos=Dsverify",
                "github.com/mit-pdos/etcd-grove/examples/lib/remote=Net",
                "github.com/mit-pdos/etcd-grove=", "github.com/anishathalye/porcupine=",
                "github.com/emirpasic/gods=Dsverify", "github.com/google/uuid=Dsverify",
                "github.com/orcaman/concurrent-map=Dsverify", "encoding/gob=Dsverify",
                "os/signal=Dsverify",
                "net=Net", "os=", "syscall=", "io/fs=", "internal/poll=", "internal/syscall=",
                "bufio=", "encoding/hex=", "encoding/json=", "net/url=", "path=", "crypto/tls=", "vendor=Net",
                "golang.org/x/net/http/httpguts=Net", "go/token=Net"],
    packages=["github.com/emirpasic/gods/utils", "github.com/emirpasic/gods/containers",
              "github.com/emirpasic/gods/maps", "github.com/emirpasic/gods/trees",
              "github.com/emirpasic/gods/trees/redblacktree",
              "github.com/emirpasic/gods/maps/treemap", "github.com/google/uuid", "github.com/orcaman/concurrent-map", "encoding/gob",
              "os/signal",
              "./rpc", "./dlog", "./config", "./state", "./hook", "./replica/defs", "./replica",
              "./client", "./swift", "./master", "./examples/swiftnet",
              "./examples/swiftnet/cmd/orch"]
             + ["./examples/swiftnet/cmd/client%d" % c for c in range(6)]
             + ["./examples/swiftnet/cmd/server%d" % s for s in range(1, 7)],
    owned=[os.path.join("github_com", "imdea_software"), os.path.join("github_com", "emirpasic"),
           os.path.join("github_com", "google", "uuid"), os.path.join("github_com", "orcaman"),
           os.path.join("encoding", "gob"), os.path.join("os", "signal")],
    std_models=["net/rpc", "net/http", "encoding/json"],
    # gods v1.18.1 from its model, models/gods (gods' code but the red-black tree iterator's
    # Next/Prev, rewritten without goto: models/README.md), so that the iterator is translated
    # and gods' treemap specs are proved (notes/gods-verified.md)
    module_models={"github.com/emirpasic/gods": "models/gods",
                   # (dsv-retire-2, 2026-11-25, #49 step 2) google/uuid v1.3.1 from its model,
                   # models/uuid (v1.3.1's code, `NewRandom` over goose's `primitive.RandomUint64`:
                   # models/README.md), so that `New`, `UUID.ID` and its initializer are proved
                   "github.com/google/uuid": "models/uuid"},
)

# etc/gen-init.py: gods' packages and the fork's packages whose initializers keep nothing for the
# node (generated `Init.lean`, over each package's hand-written `Base.lean`). Not here: `client`,
# `swift`, `concurrent-map`, the kit and its programs, whose first initialization hands the node's
# boot thread owned resources (the mutable globals `swift.MaxDescRoutines`, `useFastAckPool`,
# `concurrent-map`'s `SHARD_COUNT`, and `client`'s node ghost: `swift.mutGlobalsInit`,
# `client.freshAt`), which Perennial's `wp_initialize'` cannot return: their initializations are
# the lab's hand-written first-run proofs (`examples/swiftnet/InitFirst.lean`; notes/dsv-swiftpaxos.md).
SWIFT = 'github_com.imdea_software.swiftpaxos'
SWIFT_NODES = ['orch'] + [f'client{c}' for c in range(6)] + [f'server{s}' for s in range(1, 7)]
# the 13 commands' package tables (`PkgTable.lean`: the `GetIsPkgInitProp` facts their boots use;
# notes/dsv-swiftpaxos.md, "State (twelfth session)", the boot); each imports the command's
# hand-written `Init.lean`
PROGRAMS = {f'{SWIFT}.examples.swiftnet.cmd.{n}':
            f'Proof/github_com/imdea_software/swiftpaxos/examples/swiftnet/cmd/{n}/PkgTable.lean'
            for n in SWIFT_NODES}
PKGS = [f'github_com.emirpasic.gods.{p}' for p in
        ['utils', 'containers', 'maps', 'trees', 'trees.redblacktree', 'maps.treemap']] + \
    ['github_com.google.uuid'] + \
    [f'{SWIFT}.{p}' for p in ['rpc', 'dlog', 'config', 'state', 'hook', 'replica.defs', 'replica',
                              'master']]
# the main tree's packages the part's closure adds to `NET_MAIN` (bufio, encoding/hex,
# encoding/json, and net/http's); encoding/json's `wp_initialize'` is proved (J1,
# mit-pdos/etcd-grove#24), no longer an `InitHyp`
MAIN = ['bufio', 'encoding.hex', 'encoding.json', 'path', 'internal.bytealg', 'net.url', 'crypto.tls']
MAIN_GEN = ['bufio', 'encoding.hex', 'encoding.json']
# initializers whose `wp_initialize'` is a trust-boundary axiom (their hand-written `Init.lean`;
# dsv-fix3, #8 2026-11-25T02:20:53Z: until then the class `InitHyp`, a premise of the statement): the
# names-only encoding/gob, github.com/google/uuid. Their imports: all (the default). Not
# net/rpc's and net/http's: `Net/`'s (external; their `wp_initialize'` and first-run
# `wp_init_first` Net's interim axioms, `etc/gen-init.py`'s `NET_AXIOM_INITS`), whose
# well-formedness conditions are `build_get_is_pkg_init_wf`, over every package their initializers
# reach, so the programs' tables hold that closure. Not math/rand: the boot uses Perennial's proved `math.rand.wp_initialize'`
# by hand (until math-rand-isinit, 2026-11-24, `Dsverify/Proof/math/rand/Init.lean`'s `InitHyp`, a
# premise of the statement).
# Not os/signal (dsv-retire-1-inits, 2026-11-25): its `wp_initialize'` is proved (its `Init.lean`
# generated, kit rabia's `PKGS`).
# Not github.com/google/uuid (dsv-retire-2, 2026-11-25, #49 step 2): translated from its model
# (models/uuid) with its variable `xvalues`, its `Init.lean` generated with a proved `wp_initialize'`
HYP_INITS = ['encoding.gob']


def special(g):
    """Configurations of the kit's packages (`g`: etc/gen-init.py's globals)."""
    SPECIAL, newvars_cfg, FIN_PRE = {}, g.newvars_cfg, g.FIN_PRE
    # (dsv-retire-2, 2026-11-25) google/uuid's model: its one variable, the array literal `xvalues`
    SPECIAL['github_com.google.uuid'] = dict(
        doc='''Its fact is `True`. Its initializer allocates `xvalues`, initializes its imports
(`encoding/binary`, goose's `primitive`) and stores `xvalues`' array literal (the model's, models/uuid,
v1.3.1's `util.go`; dsv-retire-2, 2026-11-25: until then names only, its `wp_initialize'` a
trust-boundary axiom).''',
        alloc_types={'xvalues': 'GoArray w8 256'},
        before={'xvalues': ['try wp_auto']},
        # the literal's 256 nested `Let`s
        rec_depth=100000, heavy=True)
    SPECIAL[f'{SWIFT}.dlog'] = dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates `DLOG` and stores
`false`.''',
        alloc_types={'DLOG': 'Bool'})
    SPECIAL[f'{SWIFT}.replica.defs'] = dict(
        doc='''Its fact is `LatencyConf ↦□ ""` (no code writes it). Its initializer initializes its
imports, allocates `LatencyConf`, `Storage` and `StoreFilname` and stores their string constants.''',
        alloc_types={'LatencyConf': 'GoString', 'Storage': 'GoString', 'StoreFilname': 'GoString'},
        finish=['ipersist HLatencyConf', 'iframe Hown', 'is_pkg_init_finish'])
    SPECIAL[f'{SWIFT}.replica'] = newvars_cfg(dict(
        doc='''Its fact (`Base.lean`): its two error variables hold their `errors.New` errors for
good (`errors.newVar`; `NewQuorumSystem` compares with them). Its initializer initializes its
imports, allocates them and runs their translated initializers (`quorum.go`: `errors.New`
calls).''',
        finish=['ipersist HNO_QUORUM_FILE', 'ipersist HTHREE_QUARTERS'] + FIN_PRE + [
            'iunfold _root_.Perennial.errors.newVar',
            'isplitl []', '· iexists _; iframe #', '· iexists _; iframe #']),
        ['NO_QUORUM_FILE', 'THREE_QUARTERS'])
    for x in ['NO_QUORUM_FILE', 'THREE_QUARTERS']:
        SPECIAL[f'{SWIFT}.replica']['before'][x] = [
            'try wp_auto',
            f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨#F{x}, #M{x}⟩']
    return SPECIAL

# etc/dsv/kitgen.py (notes/dsv-kitgen.md): the first-run boot's tables, `BootTable.lean` and
# `BootCmdsLinked.lean` (formerly etc/dsv/_swiftpaxos_boot.py's); the machines are listed for their
# order only (the commands' mains stay as they are: server1's doc is its own)
KITGEN = dict(
    name='swiftpaxos',
    title='SwiftPaxos',
    go_mains=False,
    go_module_dir=os.path.join('examples', 'dsverify', 'swiftpaxos'),
    go_pkg_dir=os.path.join('examples', 'swiftnet'),
    lean_pkg=f'{SWIFT}.examples.swiftnet',
    proof_roots=[SWIFT],  # the kit's own Lean trees (kitgen --export-challenge)
    # the net/rpc model's codec (models/net/rpc/rpcgen.py; examples/swiftnet/gen-rpc.sh)
    codecs=[('rpc', 'examples/dsverify/swiftpaxos/examples/swiftnet/rpc.toml',
             'examples/dsverify/swiftpaxos/examples/swiftnet', 'swiftnet')],
    # the statement (`Dsverify/Spec/.../swiftnet/TopLevelRobustness.lean`; its text as landed: the
    # extension list `netShaExts`, the SHA-256 extension excluding collisions, `Dsv`'s; the thread
    # bound `rpcThreadBound` in place of a bound variable; no premise, the binder lines as written)
    statement=dict(
        theorem='swiftpaxos_remote_robust',
        doc='''**The SwiftPaxos kit, closed** (dsverify-lab's swiftpaxos kit, run swift-n2nofast-1, on
examples/lib/remote; notes/dsv-swiftpaxos.md): thirteen machines, none of which crashes -- the
orchestrator (the configuration and leader-change protocol, then `remote.Check` of six clients'
operations against the key-value store with pending writes, porcupine over kit.go's `Model()`),
six client machines (each `remote.ServeClient`, an operation a SwiftPaxos client's `Write`/`Read`)
and six servers (server 1 the master, `master.Run`, net/rpc over HTTP on the wildcard `":7001"`;
servers 2..6 the SwiftPaxos replicas, each registering with the master, then `swift.New`) --
deployed at `swAddrs` (`DistDeploy`: the addresses distinct and valid, no connection, no
listener). In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps along which every machine keeps fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any machine is stuck and none has a top-level panic
(`Robust`). Since the orchestrator
panics unless porcupine accepts the history, this says porcupine accepts every history, under
every fault the net extension allows.

**The bounds**: `2 ^ 63` steps (remote's clock, `receiptBound ≤ 2 ^ 63`) and fewer than `2 ^ 30`
live threads per machine: Net's net/rpc server (`Server.ServeCodec.spec`, run under net/http's
`Serve` by the master and the replicas) needs the machine's thread bound `threadBound ≤ 2 ^ 31`
(its `sync.WaitGroup`'s counter is an `int32`), and net/http's first initialization (Net's
`net.http.wp_init_first`) `threadBound ≤ 2 ^ 30` (the reader-slot pools of `DefaultServeMux`'s
`RWMutex`), which the deployment bridge (`Bridge.lean`, `robust_of_distProtoLisRBTT_sha`, over
Perennial's `goose_dist_adequacy_below`) takes along the execution at hand, `Robust`'s `threads`,
independent of the step bound. An execution in which a machine reaches `2 ^ 30` live threads is
covered up to the configuration before.

**The start message narrows the deployment**: the kit's orchestrator sends each client node its
start (the configuration again, on the node's start port, `conf.startP`) only after every node has
acknowledged its configuration (every predicted replica registered with the master), and a client
node connects (`swift.NewClient`) only after its start. So clients connect only once every node is
configured; a deployment whose clients connect earlier is not covered.

gods' treemap, which `state` keeps its store in, is not a premise: its specs are proved of gods'
own code (`github_com.emirpasic.gods.maps.treemap.hyps_true`, notes/gods-verified.md).

**No premise** but the translation's `Assumptions`, `net.FieldAssumptions` and
`go.BasicIntoValInj`. gob's wire format and its encoder's and decoder's specs (over the fixed
vocabulary of `Dsverify/Proof/encoding/gob/Vocab.lean`), uuid's `New` and `ID`, math/rand's
`NewSource`/`New`/`(*rngSource).Int63`, and the environment claim that nobody sends SIGUSR1 to the
deployment's processes (`signal.Notify(c, SIGUSR1)` registers a channel that never receives) are
per-function trust-boundary axioms, and so are the package initializers without a proof here
(encoding/gob's, os/signal's, google/uuid's: their `wp_initialize'`, `etc/dsv/README.md`);
encoding/json's is the main tree's proved `wp_initialize'`, math/rand's is Perennial's.

net/rpc and net/http (the client over HTTP, the server, `DefaultServeMux`, the packages' first
initializations) are `Net/`'s proved specs, over the interim trust-boundary axioms listed in
`etc/tcb-collections/dsv-swiftpaxos.txt` (net/http's first-run initializer, its `Handle` and
`Serve`, net/rpc's and net/http's `wp_initialize'`). The kit's own packages' first initializations
are proved (`BootLinked.lean`, `BootCmdsLinked.lean`).
Proved in `Dsverify/Proof/github_com/imdea_software/swiftpaxos/examples/swiftnet/TopLevelRobustness.lean`.''',
        import_list=['public import Dsverify.Proof.Bounds',
                     f'public import Dsverify.Proof.{SWIFT}.examples.swiftnet.TopLevelDefs',
                     'public import Net.Statement.DistDeploy', 'public import Robustness.Statement'],
        open='open Iris Iris.BI Net Dsv',
        opens=[f'open {SWIFT}'],
        instances=['attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has'],
        binders=['     [go.BasicIntoValInj],', '    ∀ (σ : Nat → state) (g : GlobalState),'],
        addrs='swAddrs', steps='remoteStepBound', threads='rpcThreadBound',
        # `heapAt` (over `netDistGF`) is the statement's definitions': the KitLibs variant uses it
        heap_at='defs',
    ),
    # the deployment's addresses, in a module importing no kit spec (the statement's definitions then
    # say only what runs where; names, namespace and bodies as they were in the Spec's `swiftnet/Base.lean`
    # and in `Start.lean`, which import it)
    addrs_module=dict(
        doc='''The SwiftPaxos kit's addresses (kit.go's `Addrs()` and its offsets) and the deployment's address
lists: the statement's `swAddrs` (`TopLevelDefs.lean`); the kit's vocabulary (the Spec's
`swiftnet/Base.lean`) and the start (`Start.lean`) import them.''',
        defs=[(SWIFT, '''/-! ## The addresses

Node 0 is the orchestrator, nodes 1..6 the client nodes (client `c` on node `1 + c`), node 7 the
master (server node 1), nodes 8..12 the replicas (server node `k + 2` on node `8 + k`). All on
loopback (`127.0.0.1`), told apart by port (kit.go's `Addrs()`; the server nodes keep the lab's ports). -/

/-- The orchestrator's address (`Addrs()[0]`): nobody listens on it or dials it. -/
def orchAddr : GoString := go!"127.0.0.1:6100"
/-- The client nodes' first addresses (`Addrs()[1 + c]`, ports 6101..6106): their clients only dial. -/
def clientNodeAddrs : List GoString :=
  [go!"127.0.0.1:6101", go!"127.0.0.1:6102", go!"127.0.0.1:6103", go!"127.0.0.1:6104",
   go!"127.0.0.1:6105", go!"127.0.0.1:6106"]
/-- The client nodes' configuration ports (`ConfOff` above node `1 + c`'s first: 8101..8106). -/
def clientConfAddrs : List GoString :=
  [go!"127.0.0.1:8101", go!"127.0.0.1:8102", go!"127.0.0.1:8103", go!"127.0.0.1:8104",
   go!"127.0.0.1:8105", go!"127.0.0.1:8106"]
/-- The client nodes' start ports (`StartOff` above node `1 + c`'s first: 9101..9106): the
orchestrator's second message, once every node acknowledged its configuration. -/
def clientStartAddrs : List GoString :=
  [go!"127.0.0.1:9101", go!"127.0.0.1:9102", go!"127.0.0.1:9103", go!"127.0.0.1:9104",
   go!"127.0.0.1:9105", go!"127.0.0.1:9106"]
/-- The client nodes' request addresses (`ClientAddrs()`, remote's: `RPCOff` above node
`1 + c`'s first, 7101..7106). -/
def clientAddrs : List GoString :=
  [go!"127.0.0.1:7101", go!"127.0.0.1:7102", go!"127.0.0.1:7103", go!"127.0.0.1:7104",
   go!"127.0.0.1:7105", go!"127.0.0.1:7106"]
/-- The master's rpc address (`Addrs()[7]`). -/
def masterAddr : GoString := go!"127.0.0.1:7001"
/-- The server nodes' configuration ports (`9000 + i`, server node i = 1..6). -/
def confAddrs : List GoString :=
  [go!"127.0.0.1:9001", go!"127.0.0.1:9002", go!"127.0.0.1:9003", go!"127.0.0.1:9004",
   go!"127.0.0.1:9005", go!"127.0.0.1:9006"]
/-- The replicas' rpc ports (`8000 + i`, server node i = 2..6). -/
def replicaRpcAddrs : List GoString :=
  [go!"127.0.0.1:8002", go!"127.0.0.1:8003", go!"127.0.0.1:8004", go!"127.0.0.1:8005",
   go!"127.0.0.1:8006"]
/-- The replicas' peer and client ports (`7000 + i`, server node i = 2..6): SwiftPaxos's wire
format. Server node `k + 2` is "node `k`" of the SwiftPaxos slot (`k < 5`). -/
def replicaAddrs : List GoString :=
  [go!"127.0.0.1:7002", go!"127.0.0.1:7003", go!"127.0.0.1:7004", go!"127.0.0.1:7005",
   go!"127.0.0.1:7006"]
/-- Every node's first address (`Addrs()`), by node id. -/
def addrs : List GoString :=
  [go!"127.0.0.1:6100", go!"127.0.0.1:6101", go!"127.0.0.1:6102", go!"127.0.0.1:6103",
   go!"127.0.0.1:6104", go!"127.0.0.1:6105", go!"127.0.0.1:6106", go!"127.0.0.1:7001",
   go!"127.0.0.1:7002", go!"127.0.0.1:7003", go!"127.0.0.1:7004", go!"127.0.0.1:7005",
   go!"127.0.0.1:7006"]
/-- The replicas' peer listeners (`waitForPeerConnections`' wildcards, `replica.wildOf` of
`replicaAddrs`: `0.0.0.0` with each replica's port). -/
def replicaLis : List GoString :=
  [go!"0.0.0.0:7002", go!"0.0.0.0:7003", go!"0.0.0.0:7004", go!"0.0.0.0:7005",
   go!"0.0.0.0:7006"]
/-- The rpc listeners: the master's wildcard `":7001"` (the fork's `master.Run`) and the
replicas' rpc ports (exact). -/
def rpcLis : List GoString := go!":7001" :: replicaRpcAddrs
/-- The rpc addresses (the rpc world's: `rpcAddr_set`). -/
def rpcAddrs : List GoString := masterAddr :: replicaRpcAddrs
/-- The other addresses the run sets (`addrs_set_proto`): all but the rpc addresses, the
replicas' peer addresses (their wildcard listeners `replicaLis` take them) and the client nodes'
request addresses (`ClientAddrs()`, 7101..7106, remote's). -/
def plainAddrs : List GoString :=
  orchAddr :: clientNodeAddrs ++ clientConfAddrs ++ clientStartAddrs ++ confAddrs

/-- The addresses the start takes, unset: the plain addresses and the replicas' rpc ports. -/
def swStartAddrs : List GoString := plainAddrs ++ replicaRpcAddrs

/-- The deployment's exact addresses (`DistDeploy`'s): the start's and the client machines'
request addresses (remote's). -/
def swAddrs : List GoString := swStartAddrs ++ clientAddrs''')],
    ),
    # the challenge's KitLibs variant and stub (kitgen --export-challenge): the machines' ghost state
    # `netDistGF` (its `heapAt`: `statement.heap_at`); the stub's extension list `netShaExts`
    kitlibs_check=dict(
        gf='netDistGF',
        stub_instances='Dsv.netShaExts Dsv.netShaExtsSemantics Dsv.netShaExtsInterp Dsv.netShaExts_has'),
    # what a challenge (kitgen --export-challenge) gives of the kit's Lean: the statement, its
    # definitions (`TopLevelDefs`), the addresses, the extension list (`Exts`), the package facts
    # (`Base`) and gen-init's generated files with the commands' `Init`s they import; never the kit's
    # vocabulary (`Spec/.../swiftnet/Base`, `Interface`), the protocol's specs, invariants or proofs
    challenge_allow=['Dsverify.Spec.{pkg}.TopLevelRobustness', 'Dsverify.Proof.{pkg}.TopLevelDefs',
                     'Dsverify.Proof.{pkg}.Addrs', f'Dsverify.Proof.{SWIFT}.Exts',
                     f'Dsverify.Proof.{SWIFT}.*.Base', f'Dsverify.Proof.{SWIFT}.*.Init',
                     f'Dsverify.Proof.{SWIFT}.replica.defs.Base', f'Dsverify.Proof.{SWIFT}.replica.defs.Init',
                     'Dsverify.Proof.{pkg}.Base',
                     'Dsverify.Proof.{pkg}.cmd.*.Base', 'Dsverify.Proof.{pkg}.cmd.*.Init',
                     'Dsverify.Proof.{pkg}.cmd.*.PkgTable'],
    # (2026-11-30, the user's decision on #47: an axiom allowlist) the goal's proof may rest, besides
    # Lean's three axioms, on Net's two interim axioms of net/http's package initializer, which every
    # machine runs and no premise can state (notes/dsv-kitgen.md, "The axiom allowlist")
    allowed_axioms=[
        ("Perennial.net.http.wp_initialize'",
         "Net's interim spec of net/http's package initializer (`Net/Proof/net/http/Init.lean`): it\n"
         "  establishes net/http's package fact. Every machine of the deployment runs that initializer,\n"
         "  which calls initializers not translated yet; to be retired when it is proved (#61)."),
        ("Perennial.net.http.wp_init_first",
         "Net's interim spec of net/http's first initialization on a machine\n"
         "  (`Net/Proof/net/http/InitFirst.lean`): it also returns the zero `DefaultServeMux`, which\n"
         "  `rpc.HandleHTTP` registers on, and the variables it sets once (#61)."),
    ],
    # the challenge's opening prompt (etc/dsv/challenge-prompt.txt)
    prompt=dict(system="a SwiftPaxos deployment (a master and five replicas, net/rpc over HTTP and TCP) over Go's net",
                check="whose driver runs a linearizability check of the clients' history"),
    roles=[dict(cmd='orch'), dict(cmd='client{id}', ids=list(range(6))),
           dict(cmd='server{id}', ids=list(range(1, 7)))],
    boot=dict(
        # the table: server2's chain (etc/gen-init.py's cmd/server2/PkgTable.lean)
        table='server2',
        owned=[f'{SWIFT}.examples.swiftnet', f'{SWIFT}.swift', 'github_com.orcaman.concurrent_map',
               f'{SWIFT}.client', 'net.rpc', 'net.http'],
        table_doc='''The package facts of the SwiftPaxos kit's boot (notes/dsv-swiftpaxos.md, "State (thirteenth
session)", the boot): generic in a program's table `G` that gives every package of `swiftnet`'s
import closure its `isPkgInit` (`KitG G`), the facts at `G` (`wf_*`) and, for the packages whose
closure avoids the kit's owned packages (`ownedPkgs`: those whose first initialization the boot
proves, and net/rpc's and net/http's, `RpcFirstInit`), at `gOff S G` for `S` a sub-list of
`ownedPkgs` (`wfO_*`): the table in which the packages of `S` are not initialized yet.''',
        cmds_doc='''The SwiftPaxos kit's thirteen commands' boots (notes/dsv-swiftpaxos.md, "State (thirteenth
session)", the boot): each command's initialization from the machine's empty package state, its
first, through `swiftnet`'s (`BootLinked.lean`, `boot_swiftnet`), at the command's table
(`getIsPkgInit`, its `PkgTable.lean`; `kitG`).''',
        opens=['open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv',
               f'open {SWIFT} {SWIFT}.examples.swiftnet'],
        attributes=['attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp',
                    '  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256'],
        gf='netDistGF',
        variables='''variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF]
variable [package_sem : cmd.{n}.Assumptions] [net.rpc.Assumptions]
variable [log.Assumptions] [net.http.Assumptions]
variable [RpcHttpAddr netDistGF] [H : RpcHttpHyp netDistGF] [RpcFirstInit (GF := netDistGF)]''',
        returns="returns the machine's boot resources.",
        q='bootRes',
        post='        isPkgInit (PROP := IProp netDistGF) pkg_id.{pkg}.cmd.{n} ∗ bootRes',
    ),
)
