"""The EPaxos kit (notes/dsv-epaxos.md): its etc/goose.py project and etc/gen-init.py
configuration (format: etc/dsv/README.md)."""
import os

# etc/goose.py's project dsv-epaxos (the fields of goose.py's `Project`)
GOOSE = dict(
    name="dsv-epaxos",
    # dsverify-lab's EPaxos kit (notes/dsv-epaxos.md; notes/dsverify-net-port-plan.md, phase 6):
    # the lab's fork of imdea-software/swiftpaxos (epaxos-e1nogs-1, fork commit 71d99d4), the
    # packages the kit runs, with its kit ported onto examples/lib/remote,
    # `examples/dsverify/epaxos` (a Go module of its own, module path the fork's with
    # "-epaxos": the swiftpaxos kit translates the same repository). Into the part `Dsverify/`,
    # with gods (the real v1.18.1) translated into it too; remote, `net`, net/rpc and net/http
    # the part `Net/`'s, lintest, porcupine, bufio and encoding/json (its model's names, J1 of
    # mit-pdos/etcd-grove#24) the main tree's.
    repo=None,
    rev=None,
    local=os.path.join("examples", "dsverify", "epaxos"),
    root="Dsverify",
    lean_roots=["github.com/imdea-software/swiftpaxos-epaxos=Dsverify",
                "github.com/emirpasic/gods=Dsverify",
                "github.com/mit-pdos/etcd-grove/examples/lib/remote=Net",
                "github.com/mit-pdos/etcd-grove=", "github.com/anishathalye/porcupine=",
                "net=Net", "os=", "syscall=", "io/fs=", "internal/poll=", "internal/syscall=",
                "bufio=", "encoding/json=", "net/url=", "path=", "crypto/tls=",
                "golang.org/x/net/http/httpguts=Net", "vendor=Net", "go/token=Net"],
    packages=["github.com/emirpasic/gods/utils", "github.com/emirpasic/gods/containers",
              "github.com/emirpasic/gods/maps", "github.com/emirpasic/gods/trees",
              "github.com/emirpasic/gods/trees/redblacktree",
              "github.com/emirpasic/gods/maps/treemap",
              "./rpc", "./dlog", "./config", "./state", "./replica/defs", "./replica",
              "./epaxos", "./master", "./examples/epaxosnet", "./examples/epaxosnet/cmd/orch"]
             + ["./examples/epaxosnet/cmd/client%d" % c for c in range(10)]
             + ["./examples/epaxosnet/cmd/server%d" % s for s in range(1, 7)],
    owned=[os.path.join("github_com", "imdea_software", "swiftpaxos_epaxos"),
           os.path.join("github_com", "emirpasic")],
    std_models=["net/rpc", "net/http", "encoding/json"],
    # gods v1.18.1 from its model, models/gods (gods' code but the red-black tree iterator's
    # Next/Prev, rewritten without goto: models/README.md), so that the iterator is translated
    # and gods' treemap specs are proved (notes/gods-verified.md)
    module_models={"github.com/emirpasic/gods": "models/gods"},
)

# etc/gen-init.py: gods' packages, the fork's, the kit's and its 17 programs
EPAXOS = 'github_com.imdea_software.swiftpaxos_epaxos'
EPAXOS_NODES = ['orch'] + [f'client{c}' for c in range(10)] + [f'server{s}' for s in range(1, 7)]
PKGS = [f'github_com.emirpasic.gods.{p}' for p in
        ['utils', 'containers', 'maps', 'trees', 'trees.redblacktree', 'maps.treemap']] + \
    [f'{EPAXOS}.{p}' for p in ['rpc', 'dlog', 'config', 'state', 'replica.defs', 'replica',
                               'epaxos', 'master', 'examples.epaxosnet']] + \
    [f'{EPAXOS}.examples.epaxosnet.cmd.{n}' for n in EPAXOS_NODES]
PROGRAMS = {f'{EPAXOS}.examples.epaxosnet.cmd.{n}':
            f'Proof/{EPAXOS.replace(".", "/")}/examples/epaxosnet/cmd/{n}/PkgTable.lean'
            for n in EPAXOS_NODES}
# the main tree's packages the part's closure adds to `NET_MAIN` (EPaxos: bufio, encoding/json
# and net/http's)
MAIN = ['bufio', 'encoding.json', 'path', 'internal.bytealg', 'net.url', 'crypto.tls']
# of which the part generates the `Init.lean` (the main tree's, `shared_inits`, L1, 2026-11-24):
# encoding/json's `wp_initialize'` is proved (J1, mit-pdos/etcd-grove#24), no longer an `InitHyp`
MAIN_GEN = ['bufio', 'encoding.json']
# initializers that are hypotheses: none.
# net/rpc's and net/http's initializers are `Net/`'s (external; their `wp_initialize'` and
# first-run `wp_init_first` Net's interim axioms, `etc/gen-init.py`'s `NET_AXIOM_INITS`)
# whose well-formedness conditions are `build_get_is_pkg_init_wf`, over every package their
# initializers reach, so the programs' tables hold that closure
HYP_INITS = []


def special(g):
    """Configurations of the kit's packages (`g`: etc/gen-init.py's globals)."""
    SPECIAL, newvars_cfg, DSV_EPAXOS = {}, g.newvars_cfg, EPAXOS
    SPECIAL[f'{DSV_EPAXOS}.dlog'] = dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates `DLOG` and stores
`false`.''',
        alloc_types={'DLOG': 'Bool'})
    SPECIAL[f'{DSV_EPAXOS}.replica.defs'] = dict(
        doc='''Its fact is `LatencyConf ↦□ ""` (no code writes it). Its initializer initializes its
imports, allocates `LatencyConf`, `Storage` and `StoreFilname` and stores their string constants.''',
        alloc_types={'LatencyConf': 'GoString', 'Storage': 'GoString', 'StoreFilname': 'GoString'},
        finish=['ipersist HLatencyConf', 'iframe Hown', 'is_pkg_init_finish'])
    SPECIAL[f'{DSV_EPAXOS}.replica'] = newvars_cfg(dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates its two error
variables and runs their translated initializers (`quorum.go`: `errors.New` calls).'''),
        ['NO_QUORUM_FILE', 'THREE_QUARTERS'])
    SPECIAL[f'{DSV_EPAXOS}.epaxos'] = newvars_cfg(dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates
`errVarintOverflow` (an `errors.New` call, `varint.go`) and `deferMap` (`make(map[uint64]uint64)`,
`epaxos.go`) and runs their translated initializers.''',
        alloc_types={'deferMap': 'GoMap'}), ['errVarintOverflow'])
    SPECIAL[f'{DSV_EPAXOS}.epaxos']['before']['errVarintOverflow'] = [
        'try wp_auto', 'wp_apply (wp_map_make1 (K := w64) (V := w64) go.uint64 go.uint64) as %mdm Hdm',
        'try wp_auto'] + SPECIAL[f'{DSV_EPAXOS}.epaxos']['before']['errVarintOverflow']
    return SPECIAL


# etc/dsv/kitgen.py (notes/dsv-kitgen.md): the server commands' first-run boot's tables,
# `BootTable.lean` and `BootCmdsLinked.lean` (as dsv-swiftpaxos's); the machines are the six
# servers only (the orchestrator's and the clients' boots are their generated initializer specs)
KITGEN = dict(
    name='epaxos',
    title='EPaxos',
    go_mains=False,
    go_module_dir=os.path.join('examples', 'dsverify', 'epaxos'),
    go_pkg_dir=os.path.join('examples', 'epaxosnet'),
    lean_pkg=f'{EPAXOS}.examples.epaxosnet',
    # the kit's own Lean (Dsverify/{Proof,Spec}/<root>/): never exported (--export-challenge); gods'
    # trees (its proved treemap specs) are a library's
    proof_roots=[EPAXOS],
    # the opening prompt's sentences about the system (etc/dsv/challenge-prompt.txt)
    prompt=dict(system="an EPaxos deployment over Go's net (swiftpaxos's EPaxos replicas and its master, "
                       "net/rpc over HTTP)",
                check="whose driver runs a linearizability check of the clients' history"),
    roles=[dict(cmd='orch'), dict(cmd='client{id}', ids=list(range(10))),
           dict(cmd='server{id}', ids=list(range(1, 7)))],
    statement=dict(
        theorem='epaxos_remote_robust',
        doc='''**The EPaxos kit, closed** (dsverify-lab's epaxos-net kit on examples/lib/remote; notes/dsv-epaxos.md):
seventeen machines, none of which crashes -- the orchestrator (`remote.Check` of ten clients'
operations against the key-value store with pending writes, porcupine over kit.go's `Model()`),
ten client machines (each `remote.ServeClient`, an operation a `Propose` to a replica over TCP,
`Op`) and six servers (server 1 the master, `master.Run`, net/rpc over HTTP on the wildcard
`":7501"`; servers 2..6 the EPaxos replicas of swiftpaxos, each registering with the master, then
`epaxos.New` and its net/rpc service over HTTP) -- deployed at `epAddrs` (`DistDeploy`: the
addresses distinct and valid, no connection, no listener). In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps along which every machine keeps fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any
machine is stuck and none has a top-level panic (`Robust`, `Robustness/Statement.lean`). Since
the orchestrator panics unless porcupine accepts the history, this says porcupine accepts every
history, under every fault the net extension allows.

The bounds: `2 ^ 63` steps (remote's clock, `receiptBound ≤ 2 ^ 63`) and fewer than `2 ^ 30` live
threads per machine: Net's net/rpc server (`Server.ServeCodec.spec`, run under net/http's `Serve` by
the master and the replicas) needs the machine's thread bound `threadBound GF ≤ 2 ^ 31` (its wait
group's counter is an `int32`), and net/http's first initialization (Net's `net.http.wp_init_first`)
`threadBound GF ≤ 2 ^ 30` (the reader-slot pools of `DefaultServeMux`'s `RWMutex`), which the
deployment bridge (`Bridge.lean`, `robust_of_distProtoLisRBTT`, over Perennial's
`goose_dist_adequacy_below`) takes along the execution at hand, `Robust`'s `threads`.

gods' treemap, which `state` keeps its store in, is not a premise: its specs are proved of gods'
own code (`github_com.emirpasic.gods.maps.treemap.hyps_true`, notes/gods-verified.md).

**Premises**: none beyond the deployment. net/rpc and net/http (the client over HTTP, the server,
`DefaultServeMux`, the packages' first initializations on the server machines) are `Net/`'s proved
specs, over the interim trust-boundary axioms listed in `etc/tcb-collections/dsv-epaxos.txt`
(net/http's first-run initializer, its `Handle` and `Serve`, net/rpc's and net/http's
`wp_initialize'`); the server machines' own packages' first initializations are proved
(`BootLinked.lean`, `BootCmdsLinked.lean`).
Proved in `Dsverify/Proof/github_com/imdea_software/swiftpaxos_epaxos/examples/epaxosnet/TopLevelRobustness.lean`.''',
        # the landed statement's imports, in its order (Bounds first; gods' treemap interface, remote's
        # `remoteGF`)
        import_list=['public import Dsverify.Proof.Bounds',
                     f'public import Dsverify.Proof.{EPAXOS}.examples.epaxosnet.TopLevelDefs',
                     f'public import Dsverify.Proof.{EPAXOS}.Interface.Treemap',
                     'public import Net.Statement.DistDeploy', 'public import Robustness.Statement',
                     'public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared'],
        opens=[f'open {EPAXOS}',
               'open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)'],
        # `heapAt` is TopLevelDefs's (not generated here): the challenge's KitLibs variant uses it
        heap_at='defs',
        # no premises; the thread bound `rpcThreadBound` (no `threads` binder), the landed text's
        # binder lines as written
        binders=['     [go.BasicIntoValInj],', '    ∀ (σ : Nat → state) (g : GlobalState),'],
        addrs='epAddrs', steps='remoteStepBound', threads='rpcThreadBound',
        premises=[],  # none: the statement rests on Lean's three axioms
    ),
    # the deployment's address lists, in a module importing no kit spec (the statement's definitions
    # then say only what runs where; the definitions' names, namespaces, docs and bodies as they were
    # in Interface/Client.lean, Interface/Registry.lean and Start.lean)
    addrs_module=dict(
        doc='''The EPaxos kit's addresses: the servers' (`ServerAddrs()`), the replicas' peer and rpc
addresses and the client machines' (`ClientAddrs()`), the lists the statement's `epAddrs` joins;
the kit's interfaces (`Interface/Client.lean`, `Interface/Registry.lean`) and its start
(`Start.lean`) import them.''',
        imports=['public import Perennial.Std.ByteString', 'public import Perennial.Proof.fmt.Base'],
        defs=[(EPAXOS, '''/-- The servers' addresses (`ServerAddrs()`, `examples/epaxosnet/kit.go`): server id `1 + j` at
`j`; the master is server 1. -/
def serverAddrs : List GoString :=
  [go!"127.0.0.1:7501", go!"127.0.0.1:7502", go!"127.0.0.1:7503", go!"127.0.0.1:7504",
   go!"127.0.0.1:7505", go!"127.0.0.1:7506"]

/-- The replica peer/client addresses: servers 2..6 (`Op` dials `ServerAddrs()[1 + c mod
NReplicas]` for client `c`). -/
def replicaAddrs : List GoString := serverAddrs.drop 1

/-- The replica servers (`Server(k)`). -/
def replicaNodes : List Nat := [2, 3, 4, 5, 6]

/-- Replica `k`'s IP (`host(addrs[k-1])`). -/
def replicaIp (_k : Nat) : GoString := go!"127.0.0.1"

/-- Replica `k`'s rpc address (`ip:(port + 1000)`, `serve`). -/
def rpcAddrOf (k : Nat) : GoString := replicaIp k ++ go!":" ++ fmt.decimal (8500 + k)

/-- The replicas' rpc addresses. -/
def replicaRpcAddrs : List GoString := replicaNodes.map rpcAddrOf'''),
              (f'{EPAXOS}.examples.epaxosnet', '''/-- The client machines' addresses (`ClientAddrs()`, `kit.go`). -/
def epClientAddrs : List GoString :=
  [go!"127.0.0.1:7511", go!"127.0.0.1:7512", go!"127.0.0.1:7513", go!"127.0.0.1:7514",
   go!"127.0.0.1:7515", go!"127.0.0.1:7516", go!"127.0.0.1:7517", go!"127.0.0.1:7518",
   go!"127.0.0.1:7519", go!"127.0.0.1:7520"]

/-- The addresses the start takes (`ep_start`): the replicas' peer addresses and rpc addresses. -/
def epStartAddrs : List GoString := replicaAddrs ++ replicaRpcAddrs

/-- The deployment's exact addresses (`DistDeploy`'s, `robust_of_distProtoLisRB`'s `addrs`): the
start's and the client machines'. The master's `127.0.0.1:7501` is not one: its wildcard
listener `":7501"` takes it (`epLas`). -/
def epAddrs : List GoString := epStartAddrs ++ epClientAddrs''')],
    ),
    # what a challenge (kitgen --export-challenge) gives of the kit's Lean: the statement, its
    # definitions, the addresses, the package facts and gen-init's generated files; never the kit's specs, the
    # protocol's specs, invariants or proofs
    challenge_allow=['Dsverify.Spec.{pkg}.TopLevelRobustness', 'Dsverify.Proof.{pkg}.TopLevelDefs',
                     'Dsverify.Proof.{pkg}.Addrs',
                     f'Dsverify.Proof.{EPAXOS}.*.Base', f'Dsverify.Proof.{EPAXOS}.*.Init',
                     f'Dsverify.Proof.{EPAXOS}.replica.defs.Base', f'Dsverify.Proof.{EPAXOS}.replica.defs.Init',
                     'Dsverify.Proof.{pkg}.Base', 'Dsverify.Proof.{pkg}.Init',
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
    boot=dict(
        # the table: server1's chain (etc/gen-init.py's cmd/server1/PkgTable.lean)
        table='server1',
        # the six servers' boots (the statement's `roles` are all seventeen machines)
        cmds=[f'server{s}' for s in range(1, 7)],
        owned=[f'{EPAXOS}.examples.epaxosnet', f'{EPAXOS}.master', 'net.rpc', 'net.http'],
        table_doc='''The package facts of the EPaxos kit's server boot (notes/dsv-epaxos.md, the boot): generic in a
program's table `G` that gives every package of `epaxosnet`'s import closure its `isPkgInit`
(`KitG G`), the facts at `G` (`wf_*`) and, for the packages whose closure avoids the kit's owned
packages (`ownedPkgs`: those whose first initialization the boot proves, and net/rpc's and
net/http's, `RpcFirstInit`), at `gOff S G` for `S` a sub-list of `ownedPkgs` (`wfO_*`): the table
in which the packages of `S` are not initialized yet.''',
        cmds_doc='''The EPaxos kit's six server commands' boots (notes/dsv-epaxos.md, the boot): each command's
initialization from the machine's empty package state, its first, through `epaxosnet`'s
(`BootLinked.lean`, `boot_epaxosnet`), at the command's table (`getIsPkgInit`, its
`PkgTable.lean`; `kitG`).''',
        opens=['open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net',
               f'open {EPAXOS} {EPAXOS}.examples.epaxosnet',
               'open EtcdGrove (wp_package_init_first)'],
        attributes=['attribute [local instance] GooseGlobalGS.gooseInvGS'],
        variables='''variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : cmd.{n}.Assumptions] [π : NetProtoGS]
variable [net.rpc.Assumptions] [log.Assumptions] [net.http.Assumptions]
variable [RpcFirstInit (GF := GF)]''',
        returns="returns the machine's net/rpc boot resources.",
        q='rpcBootRes',
        post='        isPkgInit (PROP := IProp GF) pkg_id.{pkg}.cmd.{n} ∗ rpcBootRes',
    ),
)
