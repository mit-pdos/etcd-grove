"""The craq kit (notes/dsv-craq.md): its etc/goose.py project and etc/gen-init.py
configuration (format: etc/dsv/README.md)."""
import os

# etc/goose.py's project dsv-craq (the fields of goose.py's `Project`)
GOOSE = dict(
    name="dsv-craq",
    # dsverify-lab's craq kit (notes/dsv-craq.md; notes/dsverify-net-port-plan.md, phase 6):
    # the lab's fork of despreston/go-craq (examples/craq/fork/go-craq at lab master 915f964,
    # fork a0238ac) with its kit ported onto examples/lib/remote, `examples/dsverify/craq` (a
    # Go module of its own, module path the fork's). Into the part `Dsverify/`, with remote,
    # `net`, `net/rpc` and `net/http` the part `Net/`'s (the models: std_models), lintest and
    # porcupine the main tree's.
    repo=None,
    rev=None,
    local=os.path.join("examples", "dsverify", "craq"),
    root="Dsverify",
    lean_roots=["github.com/despreston/go-craq=Dsverify",
                "github.com/mit-pdos/etcd-grove/examples/lib/remote=Net",
                "github.com/mit-pdos/etcd-grove=", "github.com/anishathalye/porcupine=",
                "net=Net", "os=", "syscall=", "io/fs=", "internal/poll=", "internal/syscall=",
                "bufio=", "net/url=", "path=", "crypto/tls=", "vendor=Net",
                "golang.org/x/net/http/httpguts=Net", "go/token=Net"],
    packages=["./transport", "./transport/netrpc", "./store", "./store/kv", "./node",
              "./coordinator", "./examples/craqnet", "./examples/craqnet/cmd/orch"]
             + ["./examples/craqnet/cmd/client%d" % c for c in range(5)]
             + ["./examples/craqnet/cmd/server%d" % s for s in range(1, 7)],
    owned=[os.path.join("github_com", "despreston")],
    std_models=["net/rpc", "net/http"],
)

# etc/gen-init.py: go-craq's packages, the kit and its twelve machines' commands.
# net/rpc's and net/http's initializers are `Net/`'s (external; their `wp_initialize'` and
# first-run `wp_init_first` Net's interim axioms, `etc/gen-init.py`'s `NET_AXIOM_INITS`)
CRAQ = 'github_com.despreston.go_craq'
CRAQ_NODES = ['orch'] + [f'client{c}' for c in range(5)] + [f'server{s}' for s in range(1, 7)]
PKGS = [f'{CRAQ}.{p}' for p in ['transport', 'store', 'store.kv', 'node', 'coordinator',
                                'transport.netrpc', 'examples.craqnet']] + \
    [f'{CRAQ}.examples.craqnet.cmd.{n}' for n in CRAQ_NODES]
# the twelve commands' package tables (the deployment's boots)
PROGRAMS = {f'{CRAQ}.examples.craqnet.cmd.{n}':
            f'Proof/{CRAQ.replace(".", "/")}/examples/craqnet/cmd/{n}/PkgTable.lean'
            for n in CRAQ_NODES}
HYP_INITS = []
# the main tree's packages net/http's closure needs, added to `NET_MAIN` (as EPaxos)
MAIN = ['bufio', 'path', 'internal.bytealg', 'net.url', 'crypto.tls']
MAIN_GEN = ['bufio']


def special(g):
    """Configurations of the kit's packages (`g`: etc/gen-init.py's globals)."""
    SPECIAL, FIN_PRE, DSV_CRAQ = {}, g.FIN_PRE, CRAQ
    # go-craq's `errors.New` package variables: each package's fact (its `Base.lean`) is their
    # `errors.newVar`s (as the lab's `PkgState.lean`)
    _CRAQ_ERRS = {'store': ['ErrNotFound', 'ErrDirtyItem'],
                  'node': ['errNoSuccessor', 'errNoTail', 'errNotTail', 'errTailVersion'],
                  'coordinator': ['ErrEmptyChain', 'errLastNode', 'errDisconnected', 'ErrVersions']}
    for _p, _xs in _CRAQ_ERRS.items():
        SPECIAL[f'{DSV_CRAQ}.{_p}'] = dict(
            doc=f'''Its fact (`Base.lean`): its error variables ({", ".join("`" + x + "`" for x in _xs)}, translated
`errors.New` calls) each hold `errors.New` of their message (`errors.newVar`). Its initializer
allocates them, initializes its imports and runs their translated initializers.''',
            imports=['Perennial.Proof.errors.NewVar'],
            alloc_types={x: 'GoInterface' for x in _xs},
            before=dict({x: ['try wp_auto', f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨#S{x}, #M{x}⟩']
                         for x in _xs}, **{'$end': ['try wp_auto']}),
            finish=[f'ipersist H{x}' for x in _xs] + FIN_PRE[:6] + ['imodintro',
                   'unfold _root_.Perennial.errors.newVar'] +
                   [l for x in _xs[:-1] for l in ['isplitr', f'· iexists _; iframe H{x} S{x} M{x}']] +
                   [f'iexists _; iframe H{_xs[-1]} S{_xs[-1]} M{_xs[-1]}'])
    return SPECIAL


# etc/dsv/kitgen.py (notes/dsv-kitgen.md): the machines' first-run boot's tables, `BootTable.lean`
# and `BootCmdsLinked.lean` (as dsv-epaxos's); the machines are the five clients and the six
# servers, each importing `craqnet` only (the orchestrator's boot is its generated initializer spec)
KITGEN = dict(
    name='craq',
    title='CRAQ',
    go_mains=False,
    go_module_dir=os.path.join('examples', 'dsverify', 'craq'),
    go_pkg_dir=os.path.join('examples', 'craqnet'),
    go_import='github.com/despreston/go-craq/examples/craqnet',
    go_pkg='craqnet',
    # the kit's own Lean (Dsverify/{Proof,Spec}/<root>/): never exported (--export-challenge)
    proof_roots=[CRAQ],
    # the opening prompt's sentences about the system (etc/dsv/challenge-prompt.txt)
    prompt=dict(system="a CRAQ deployment (go-craq's coordinator and chain nodes over net/rpc over HTTP) over Go's net",
                check="whose driver runs a linearizability check of the clients' history"),
    lean_pkg=f'{CRAQ}.examples.craqnet',
    # the twelve machines, in `system`'s order (the statement's `Assumptions` binders)
    roles=[dict(cmd='orch'), dict(cmd='client{id}', ids=list(range(5))),
           dict(cmd='server{id}', ids=list(range(1, 7)))],
    boot=dict(
        # the first-run boots: the eleven client and server commands (not the orchestrator)
        cmds=[f'client{c}' for c in range(5)] + [f'server{s}' for s in range(1, 7)],
        # the table: server1's chain (etc/gen-init.py's cmd/server1/PkgTable.lean)
        table='server1',
        owned=[f'{CRAQ}.examples.craqnet', f'{CRAQ}.transport.netrpc', 'net.rpc', 'net.http'],
        table_doc='''The package facts of the CRAQ kit's boot (notes/dsv-craq.md, the boot): generic in a program's
table `G` that gives every package of `craqnet`'s import closure its `isPkgInit` (`KitG G`), the
facts at `G` (`wf_*`) and, for the packages whose closure avoids the kit's owned packages
(`ownedPkgs`: `craqnet` and `transport/netrpc`, whose first initializations the boot proves, and
net/rpc's and net/http's, Net's first runs), at `gOff S G` for `S` a sub-list of `ownedPkgs` (`wfO_*`): the table in which
the packages of `S` are not initialized yet.''',
        cmds_doc='''The CRAQ kit's eleven client and server commands' boots (notes/dsv-craq.md, the boot): each
command's initialization from the machine's empty package state, its first, through `craqnet`'s
(`BootLinked.lean`, `boot_craqnet`), at the command's table (`getIsPkgInit`, its `PkgTable.lean`;
`kitG`).''',
        opens=['open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net',
               f'open {CRAQ} {CRAQ}.examples.craqnet',
               'open EtcdGrove (wp_package_init_first)'],
        attributes=['attribute [local instance] GooseGlobalGS.gooseInvGS'],
        variables='''variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : cmd.{n}.Assumptions] [π : NetProtoGS]
variable [net.rpc.Assumptions] [log.Assumptions] [net.http.Assumptions]
variable [Threads30 (GF := GF)]''',
        returns="returns the machine's net/rpc boot resources.",
        q='rpcBootRes',
        post='        isPkgInit (PROP := IProp GF) pkg_id.{pkg}.cmd.{n} ∗ rpcBootRes',
    ),
    # what a challenge (kitgen --export-challenge) gives of the kit's Lean: the statement, its
    # definitions, the addresses, the package facts and gen-init's generated files; never the kit's
    # specs (`Kit.lean`), the protocol's specs, invariants or proofs, nor the landed premise
    # (`Craq/HttpRpc.lean`: the reference solution)
    challenge_allow=['Dsverify.Spec.{pkg}.TopLevelRobustness', 'Dsverify.Proof.{pkg}.TopLevelDefs',
                     'Dsverify.Proof.{pkg}.Addrs',
                     f'Dsverify.Proof.{CRAQ}.*.Base', f'Dsverify.Proof.{CRAQ}.*.Init',
                     f'Dsverify.Proof.{CRAQ}.*.*.Base', f'Dsverify.Proof.{CRAQ}.*.*.Init',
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
    # the statement (etc/dsv/kitgen.py's `spec_file`): its text as landed (dsv-fix6); its imports in
    # their landed order (`import_list`), `Robust`'s thread bound the constant `rpcThreadBound`
    statement=dict(
        theorem='craq_remote_robust',
        doc='''**The craq kit, closed** (dsverify-lab's craq-bump-1 on examples/lib/remote; notes/dsv-craq.md):
twelve machines, none of which crashes -- the orchestrator (chooses a configuration at random,
sends it to the client and chain machines, then `remote.Check` of five clients' operations
against the key-value map with pending puts, porcupine over kit.go's `Model()`), five client
machines (each waits for the configuration, registers the codec, then `remote.ServeClient`; a put
is the coordinator's `Write`, a get a chain node's `Read`), the coordinator's machine and five
chain machines (go-craq's `coordinator` and `node` over net/rpc over HTTP) -- deployed at
`craqKitAddrs` (`DistDeploy`). In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps along which every
machine keeps fewer than `rpcThreadBound` (`2 ^ 30`) live threads, no thread of any machine is stuck and none has a
top-level panic (`Robust`). Since the orchestrator panics unless porcupine accepts the history,
this says porcupine accepts every history, under every fault the net extension allows.

**The bounds**: `2 ^ 63` steps (remote's clock, `receiptBound ≤ 2 ^ 63`) and fewer than `2 ^ 30`
live threads per machine: net/rpc's server (Net's `Server.ServeHTTP.spec`/`ServeCodec.spec`, run
under `HandleHTTP`'s handler by the coordinator's and the chain machines) needs the machine's
thread bound `threadBound ≤ 2 ^ 31` (its `sync.WaitGroup`'s counter is an `int32`), and net/http's
first initialization (Net's `net.http.wp_init_first`) `threadBound ≤ 2 ^ 30` (the reader-slot pools
of `DefaultServeMux`'s `RWMutex`), which the deployment bridge (dsv-epaxos's
`robust_of_distProtoLisRBT`, here with no wildcard listener, over Perennial's
`goose_dist_adequacy_below`) takes along the execution at hand, `Robust`'s `threads`.

**Premise** (at the bundle `remoteGF`, for every machine's heap `heapAt G L` and the start's
`NetProtoGS`):
* `RpcHttpServe` (`Craq/HttpRpc.lean`): `http.ListenAndServe(a, nil)` serves `a`'s connections with
  `DefaultServeMux`, over Net's `muxRpc` and models-rpc-http's `RpcWorld` and `rpcAddrP` (Net proves
  `http.Serve` on a listener, not `ListenAndServe`).
Not premises: `log.Default` and `*Logger`'s `Printf`/`Println` (trust-boundary axioms since dsv-fix6,
`Craq/LogAx.lean`, on the operands craq logs), net/rpc's server side but `ListenAndServe` (`rpc.HandleHTTP`, `rpc.RegisterName` of a
fresh name), net/rpc's client over HTTP (`rpc.DialHTTP`), each machine's boot (the codec registry,
net/rpc's and net/http's package variables) and the allocation of the net/rpc world at the server
addresses are proved, over `Net/`'s specs. The trust-boundary axioms the proof rests on are listed
in `etc/tcb-collections/dsv-craq.txt`.
Proved in `Dsverify/Proof/github_com/despreston/go_craq/examples/craqnet/TopLevelRobustness.lean`.''',
        import_list=['public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds',
                     f'public import Dsverify.Proof.{CRAQ}.examples.craqnet.TopLevelDefs',
                     f'public import Dsverify.Proof.{CRAQ}.Craq.HttpRpc',
                     'public import Net.Statement.DistDeploy', 'public import Robustness.Statement',
                     'public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared'],
        opens=[f'open {CRAQ}',
               'open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)'],
        # the extension list's instances, and the invariant ghost state's
        instances=['attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet',
                   '  GooseGlobalGS.gooseInvGS'],
        heap_at='spec',
        heap_at_doc="A machine's heap over `remoteGF` at the deployment's Go local context `lctx` (rabia's).",
        addrs='craqKitAddrs', steps='remoteStepBound', threads='rpcThreadBound',
        # the one premise, of raw form (its class under `∀ π : NetProtoGS`)
        premises=[('hrpc', dict(raw='    (∀ G L, letI := heapAt G L; ∀ π : NetProtoGS, RpcHttpServe remoteGF) →',
                                classes=[f'{CRAQ}.RpcHttpServe']))],
    ),
    # the deployment's address lists, in a module importing no kit spec (the statement's definitions
    # then say only what runs where; the definitions' names, namespace and bodies as they were in
    # Kit.lean)
    addrs_module=dict(
        doc='''The craq kit's addresses: the server machines' (`ServerAddrs()`), the client machines'
(`ClientAddrs()`) and the configuration addresses (`ConfAddrs()`), the lists the statement's
`craqKitAddrs` joins (`TopLevelDefs.lean`); the kit's specs (`Kit.lean`) import them.''',
        defs=[(f'{CRAQ}.examples.craqnet', '''/-- The server machines' net/rpc addresses (`ServerAddrs()`): the coordinator's, then chain
machines 2..6's. -/
def serverAddrs : List GoString :=
  [go!"127.0.0.1:7501", go!"127.0.0.1:7502", go!"127.0.0.1:7503", go!"127.0.0.1:7504",
   go!"127.0.0.1:7505", go!"127.0.0.1:7506"]

/-- The client machines' addresses (`ClientAddrs()`), for the orchestrator's calls. -/
def clientAddrs : List GoString :=
  [go!"127.0.0.1:7511", go!"127.0.0.1:7512", go!"127.0.0.1:7513", go!"127.0.0.1:7514",
   go!"127.0.0.1:7515"]

/-- The configuration addresses (`ConfAddrs()`): client machines 0..4's, then the coordinator's
(unused) and chain machines 2..6's. -/
def confAddrs : List GoString :=
  [go!"127.0.0.1:7521", go!"127.0.0.1:7522", go!"127.0.0.1:7523", go!"127.0.0.1:7524",
   go!"127.0.0.1:7525", go!"127.0.0.1:7530", go!"127.0.0.1:7531", go!"127.0.0.1:7532",
   go!"127.0.0.1:7533", go!"127.0.0.1:7534", go!"127.0.0.1:7535"]''')],
    ),
    defs=dict(
        doc='''The craq kit's deployment (notes/dsv-craq.md): its twelve machines' boot programs and addresses,
the definitions its top-level statement (`Spec/github_com/despreston/go_craq/examples/craqnet/TopLevelRobustness.lean`)
names (as paxos's `TopLevelDefs.lean`).''',
        imports=[f'public import Dsverify.Proof.{CRAQ}.examples.craqnet.Addrs'],
        options=[],
        system_doc='''The system: the twelve machines, from the local states `σ i`: the orchestrator, client
machines 0..4, server machines 1..6 (each a command of `examples/craqnet/cmd`).''',
        addrs_def='''/-- The deployment's addresses: the server machines' net/rpc addresses (`ServerAddrs()`), the
client machines' (`ClientAddrs()`), the configuration addresses (`ConfAddrs()`). -/
def craqKitAddrs : List GoString := serverAddrs ++ clientAddrs ++ confAddrs''',
    ),
)
