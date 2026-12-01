"""The gryff kit (notes/dsv-gryff.md): its etc/goose.py project (format: etc/dsv/README.md; no
etc/gen-init.py configuration yet)."""
import os

# etc/goose.py's project dsv-gryff (the fields of goose.py's `Project`)
GOOSE = dict(
    name="dsv-gryff",
    # dsverify-lab's gryff kit (notes/dsv-gryff.md; notes/dsverify-net-port-plan.md, phase 6):
    # the lab's fork of Gryff (examples/gryff/fork/gryff, commit ef17c2d, run gryff-bump-1, at
    # lab master 915f964) with its kit ported onto examples/lib/remote, `examples/dsverify/gryff`
    # (a Go module of its own, module path the fork's, `gryff`). Into the part `Dsverify/`
    # (modules `Dsverify.*`), with remote, `net` and the net/rpc and net/http models the part
    # `Net/`'s (std_models, as project models-net), lintest and porcupine the main tree's.
    repo=None,
    rev=None,
    local=os.path.join("examples", "dsverify", "gryff"),
    root="Dsverify",
    lean_roots=["gryff=Dsverify",
                "github.com/mit-pdos/etcd-grove/examples/lib/remote=Net",
                "github.com/mit-pdos/etcd-grove=", "github.com/anishathalye/porcupine=",
                "net=Net", "os=", "syscall=", "io/fs=", "internal/poll=", "internal/syscall=",
                "bufio=", "net/url=", "path=", "crypto/tls=", "vendor=Net",
                "golang.org/x/net/http/httpguts=Net", "go/token=Net"],
    packages=["./src/fastrpc", "./src/dlog", "./src/state", "./src/stats", "./src/clientproto",
              "./src/genericsmrproto", "./src/masterproto", "./src/epaxosproto",
              "./src/gryffproto", "./src/bitvec", "./src/bloomfilter", "./src/genericsmr",
              "./src/gryffcommon", "./src/gryff", "./src/masterlib", "./src/serverlib",
              "./examples/gryffnet", "./examples/gryffnet/cmd/orch"]
             + ["./examples/gryffnet/cmd/client%d" % c for c in range(6)]
             + ["./examples/gryffnet/cmd/server%d" % s for s in range(1, 5)],
    owned=["gryff"],
    std_models=["net/rpc", "net/http"],
)

# etc/gen-init.py: the fork's packages, the kit's and its eleven programs (notes/dsv-gryff.md,
# "Package initializers")
GRYFF = 'gryff'
GRYFF_SRC = ['fastrpc', 'dlog', 'state', 'stats', 'clientproto', 'genericsmrproto', 'masterproto',
             'epaxosproto', 'gryffproto', 'bitvec', 'bloomfilter', 'genericsmr', 'gryffcommon',
             'gryff', 'masterlib', 'serverlib']
GRYFF_NODES = ['orch'] + [f'client{c}' for c in range(6)] + [f'server{s}' for s in range(1, 5)]
PKGS = [f'{GRYFF}.src.{p}' for p in GRYFF_SRC] + [f'{GRYFF}.examples.gryffnet'] + \
    [f'{GRYFF}.examples.gryffnet.cmd.{n}' for n in GRYFF_NODES]
PROGRAMS = {f'{GRYFF}.examples.gryffnet.cmd.{n}':
            f'Proof/{GRYFF}/examples/gryffnet/cmd/{n}/PkgTable.lean' for n in GRYFF_NODES}
# the main tree's packages the part's closure adds to `NET_MAIN` (bufio and net/http's), as EPaxos
MAIN = ['bufio', 'path', 'internal.bytealg', 'net.url', 'crypto.tls']
MAIN_GEN = ['bufio']
# initializers that are hypotheses: none; math/rand's is Perennial's; net/rpc's and net/http's
# are `Net/`'s (external; their `wp_initialize'` and first-run `wp_init_first` Net's interim
# axioms, `etc/gen-init.py`'s `NET_AXIOM_INITS`)
HYP_INITS = []


def special(g):
    """Configurations of the kit's packages (`g`: etc/gen-init.py's globals)."""
    SPECIAL = {}
    SPECIAL[f'{GRYFF}.src.dlog'] = dict(
        doc='''Its fact (`dlog/Base.lean`): `DLOG` holds `false`, read-only for good (no code writes it; what
`dlog.Printf`'s no-op needs, the lab's `dlog_init_access`). Its initializer initializes its imports,
allocates `DLOG` (`false`, its zero value).''',
        alloc_types={'DLOG': 'Bool'},
        finish=['ipersist HDLOG'] + g.FIN_PRE[:6])
    SPECIAL[f'{GRYFF}.src.gryff'] = dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables, stores
`stack` (`make([]*Instance, 0, 100)`), `cpcounter` (0) and `deferMap` (`make(map[uint64]uint64)`), and
runs its `init()` (the trace prophecy, `traceProph` from `primitive.NewProph()`: prophecy-only code
of the prophecy patch `etc/proph-patches/dsv-gryff/01-trace-prophecy.patch`, notes/dsv-gryff.md). The variables and the prophecy are dropped here: a replica node keeps them
from its own boot (`Dsverify/Proof/gryff/Boot/Defs.lean`, `cmd/server{2,3,4}/Boot.lean`; notes/dsv-gryff.md, "Package
initializers").''',
        alloc_types={'traceProph': 'github_com.goose_lang.primitive.ProphId', 'deferMap': 'GoMap',
                     'aokr': 'src.gryffproto.AcceptOKReply',
                     'paokr': 'src.gryffproto.PreAcceptOKReply',
                     'ecs': 'src.epaxosproto.CommitShort', 'ec': 'src.gryffproto.ECommit',
                     'ea': 'src.gryffproto.EAccept', 'tpa': 'src.gryffproto.TryPreAccept',
                     'pa': 'src.gryffproto.PreAccept', 'happy': 'w64', 'slow': 'w64',
                     'weird': 'w64', 'conflicted': 'w64', 'cpcounter': 'w64',
                     'cpMarker': 'GoSlice', 'bf_PT': 'w32', 'stack': 'GoSlice'},
        before={'stack': ['try wp_auto',
                          'wp_apply (wp_slice_make3 (V := Loc) (W64 0) (W64 100) (by decide)) as %stk -',
                          'try wp_auto'],
                'deferMap': ['try wp_auto',
                             'wp_apply (wp_map_make1 (K := w64) (V := w64) go.uint64 go.uint64) as %dm -',
                             'try wp_auto']},
        after={'init.«0»': ['wp_apply github_com.goose_lang.primitive.wp_NewProph as %pvs %p -',
                            'try wp_auto']})
    return SPECIAL


# etc/dsv/kitgen.py: the kit's generated plumbing (notes/dsv-kitgen.md): the statement, its
# definitions, the addresses, the commands' `wp_main`s. Retrofitted with every file byte-identical
# to the landed one (`header=False`: no generator's header line). Not generated (hand-written, or
# another generator's): the commands' Go mains (the servers' doc differs from kitgen's), the top-level
# proof (its first-run server boots, the listeners' bridge), the server boots (`_gryff_boot.py`).
# Templates: `{n}` a machine's command, `{id}` its Go id, `{k}` its index in its role, `{pkg}` the kit
# package's namespace.
_MAINS_VARS = '''variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : cmd.{n}.Assumptions]
variable [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS'''

_KP = '''  ihave #Hkp : (isPkgInit (PROP := IProp GF) pkg_id.{pkg}) $$ []
  · iPkgInit'''

KITGEN = dict(
    name='gryff',
    title='Gryff',
    go_module_dir=os.path.join('examples', 'dsverify', 'gryff'),
    go_pkg_dir=os.path.join('examples', 'gryffnet'),
    go_import='gryff/examples/gryffnet',
    go_pkg='gryffnet',
    go_mains=False,
    lean_pkg=f'{GRYFF}.examples.gryffnet',
    # the kit's own Lean (Dsverify/{Proof,Spec}/gryff/): never exported (--export-challenge)
    proof_roots=[GRYFF],
    # the opening prompt's sentences about the system (etc/dsv/challenge-prompt.txt)
    prompt=dict(system="a Gryff deployment (a master and three replicas) over Go's net",
                check="whose driver runs a linearizability check of the clients' history"),
    roles=[
        dict(cmd='orch',
             wp_main='''theorem wp_main [ρ : RemoteGS] [AllG GF] (wp_Orch : gryffnet.Orch.spec (GF := GF) (hG := hG))
    (γ : ProtoNames) (γp : PendNames) (hrb : receiptBound GF ≤ 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.{pkg}.cmd.{n} ∗
        ([∗list] a ∈ clientAddrs, remoteAddr (Gg := hG.goose_globalGS) (casR γ) a) ∗
        mapCtx (Gg := hG.goose_globalGS) (I := In) ∗
        pendCtx (Gg := hG.goose_globalGS) (casR γ) (casS0 (GF := GF)) γp ∗
        pendLib (Gg := hG.goose_globalGS) (casS0 (GF := GF)) γp (casS0 (GF := GF)).M.init ∗
        [∗list] a ∈ clientAddrs, budUnits (Gg := hG.goose_globalGS) a 12 }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Has, #Hmap, #Hpend, Hlib, Hbud⟩
''' + _KP + '''
  (try wp_auto)
  wp_apply wp_Orch γ γp hrb $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
  iapply HΦ
  itrivial'''),
        dict(cmd='client{id}', ids=list(range(6)),
             wp_main='''theorem wp_main [ρ : RemoteGS] [AllG GF] (wp_Client : gryffnet.Client.spec (GF := GF) (hG := hG))
    (γ : GryffNames GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.{pkg}.cmd.{n} ∗ □ protoInvs γ ∗
        replicaLises γ ∗ clientStartRes γ {id} ∗
        remoteAddr (Gg := hG.goose_globalGS) (casR γ.proto) (clientAddrs.getD {id} []) ∗
        mapCtx (Gg := hG.goose_globalGS) (I := In) }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hpi, #Hrl, Hst, #Hra, #Hmap⟩
''' + _KP + '''
  (try wp_auto)
  wp_apply wp_Client γ {id} (by decide) $$ [Hst] as %hf
  · iframe #
    iframe Hst
  exact hf.elim'''),
        # server 1 is the master, 2..4 the replicas; `{k}` (0..3) is the server's index
        dict(cmd='server{id}', ids=list(range(1, 5)),
             wp_main='''theorem wp_main [net.rpc.Assumptions] [RA : RpcHttpAddr GF] [net.http.Assumptions]
    (wp_Server : gryffnet.Server.spec (GF := GF) (hG := hG)) (γ : GryffNames GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.{pkg}.cmd.{n} ∗
        serverBoot (GF := GF) ∗ ⌜threadBound GF ≤ 2 ^ 31 ∧ receiptBound GF ≤ 2 ^ 64⌝ ∗
        serverShare γ {k} ∗ (if {k} = 0 then iprop(True) else iprop(gryff.boot.gryffGlobals ∗ gryff.boot.bootProph)) ∗
        threadTok }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨Hboot, %Hb, Hsh, Hx, Htok⟩
''' + _KP + '''
  ihave #Hrpc : (isPkgInit (PROP := IProp GF) pkg_id.net.rpc) $$ []
  · iPkgInit
  ihave #Hhttp : (isPkgInit (PROP := IProp GF) pkg_id.net.http) $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_Server γ {k} (by decide) $$ [Hboot Hsh Hx Htok]
  · iframe #
    iframe Hboot Hsh Hx Htok
    ipureintro; exact Hb
  iapply HΦ
  itrivial'''),
    ],
    statement=dict(
        theorem='gryff_remote_robust',
        doc='''**The gryff kit, closed** (dsverify-lab's gryff-bump-1 on examples/lib/remote; notes/dsv-gryff.md):
eleven machines, none of which crashes -- the orchestrator (`remote.Check` of six clients'
operations against the register with compare-and-swap and pending operations), six client machines
(each `remote.ServeClient`, its operations Gryff client requests to its replica in proxy mode), the
master and three Gryff replicas (net/rpc over HTTP for registration, Gryff's wire protocol between
replicas and with clients) -- deployed with the client machines at `gryffKitAddrs` (`DistDeploy`:
those addresses distinct and valid, no connection, no listener; the servers listen at wildcards).
In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps along which every machine keeps fewer than `rpcThreadBound` (`2 ^ 30`)
live threads, no thread of any machine is stuck and none has a top-level panic (`Robust`). Since the orchestrator panics unless porcupine
accepts the history, this says porcupine accepts every history, under every fault the net
extension allows.

**The bounds:** `2 ^ 63` steps (remote's clock, `receiptBound ≤ 2 ^ 63`) and fewer than `2 ^ 30`
live threads per machine: Net's net/rpc server (`Server.ServeCodec.spec`, run under net/http's
`Serve` by the master and the replicas) needs the machine's thread bound `threadBound GF ≤ 2 ^ 31`
(its `sync.WaitGroup`'s counter is an `int32`), and net/http's first initialization (Net's
`net.http.wp_init_first`) `threadBound GF ≤ 2 ^ 30` (the reader-slot pools of `DefaultServeMux`'s
`RWMutex`), which the deployment bridge (dsv-epaxos's `examples/epaxosnet/Bridge.lean`,
`robust_of_distProtoLisRBTT`, over Perennial's `goose_dist_adequacy_below`) takes along the
execution at hand, `Robust`'s `threads`.

**The deployment** is not narrowed beyond `DistDeploy`: a client's operation that cannot reach its
replica (its dial fails or times out, a read fails) is answered unknown, so no ordering of the
machines' starts is assumed (the clients' start wait, `kit.go`'s `Start(c)`, is for performance
only). A client answers at most `K` = 4 operations, later ones unknown (remote's `Check` calls each client
`K` times, with `K · readTries` = 12 of remote's per-client budget units, `budUnits`), and its
operations run under its `Sys` lock.

**Premises**: none beyond the deployment. The library functions the proof uses without a proof here
are per-function trust-boundary axioms, not premises: `math/rand.Seed` (`math.rand.Seed.wp_proof`)
(`math.Pow` is proved: Perennial's `math.wp_Pow`, through the main tree's `math.Pow.wp_proof`); net/rpc and net/http (the client over HTTP, the server,
`DefaultServeMux`, the packages' initializations) are `Net/`'s proved specs, over the interim
trust-boundary axioms (their first-run initializers, net/http's `Handle` and `Serve`); every axiom
the result rests on is listed in `etc/tcb-collections/dsv-gryff.txt`. `encoding/binary`'s varint
functions are Perennial's.''',
        # the landed statement's imports, in its order (Bounds first)
        import_list=['public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds',
                     f'public import Dsverify.Proof.{GRYFF}.examples.gryffnet.TopLevelDefs',
                     'public import Net.Statement.DistDeploy', 'public import Robustness.Statement',
                     'public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared'],
        opens=['open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)'],
        # net/rpc's semantics as an instance binder, the `∀ (σ ...)` form; the thread bound fixed
        binders=['    [go.BasicIntoValInj] [rpc_sem : net.rpc.Assumptions],',
                 '    ∀ (σ : Nat → state) (g : GlobalState),'],
        threads='rpcThreadBound',
        addrs='gryffKitAddrs', steps='remoteStepBound',
        premises=[],  # none: the statement rests on Lean's three axioms
    ),
    # the client machines' addresses, in a module importing no kit spec (`clientAddrs`, its name,
    # namespace and body as they were in KitSpecs.lean), so that the statement's definitions say only
    # what runs where
    addrs_module=dict(
        doc='''The gryff kit's addresses: the client machines' (`ClientAddrs()`), the list the statement's
`gryffKitAddrs` is (`TopLevelDefs.lean`); the kit's specs (`KitSpecs.lean`) import it.''',
        defs=[(f'{GRYFF}.examples.gryffnet', '''/-- The client machines' addresses (`ClientAddrs()`). -/
def clientAddrs : List GoString :=
  [go!"127.0.0.1:7511", go!"127.0.0.1:7512", go!"127.0.0.1:7513", go!"127.0.0.1:7514",
   go!"127.0.0.1:7515", go!"127.0.0.1:7516"]''')],
    ),
    # what a challenge (kitgen --export-challenge) gives of the kit's Lean: the statement, its
    # definitions, the addresses, the package facts and gen-init's generated files; never the kit's
    # specs (`KitSpecs.lean`, `ServerSpec.lean`), the protocol's specs, invariants or proofs
    challenge_allow=['Dsverify.Spec.{pkg}.TopLevelRobustness', 'Dsverify.Proof.{pkg}.TopLevelDefs',
                     'Dsverify.Proof.{pkg}.Addrs',
                     f'Dsverify.Proof.{GRYFF}.src.*.Base', f'Dsverify.Proof.{GRYFF}.src.*.Init',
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
    defs=dict(
        doc='''The gryff kit's deployment (notes/dsv-gryff.md): its eleven machines' boot programs and the addresses
`DistDeploy` lists, the definitions its top-level statement
(`Dsverify/Spec/gryff/examples/gryffnet/TopLevelRobustness.lean`) names. The master and the replicas
listen at wildcards (`":7501"`, `":7502".."7504"`, `":8502".."8504"`), not at listed addresses: only
the client machines' addresses (`ClientAddrs()`) are `DistDeploy`'s.''',
        imports=[f'public import Dsverify.Proof.{GRYFF}.examples.gryffnet.Addrs',
                 'public import Net.Statement.DistDeploy', 'public import Robustness.Statement'],
        system_doc='''The system: the eleven machines, from the local states `σ i`: the orchestrator, client
machines 0..5, server 1 (the master) and servers 2..4 (the replicas), each a command of
`examples/gryffnet/cmd`.''',
        addrs_def='''/-- The deployment's listed addresses: the client machines' (`ClientAddrs()`). -/
def gryffKitAddrs : List GoString := clientAddrs''',
    ),
    mains=dict(
        doc='''The gryff kit's eleven commands' `main`s (`examples/gryffnet/cmd/*`), each its kit function on its
constant (`Orch()`, `Client(c)`, `Server(id)`), from the kit functions' specs (`KitSpecs.lean`,
`KitServer.lean`), as dsv-epaxos's and paxos's `Mains.lean`.''',
        imports=[f'public import Dsverify.Proof.{GRYFF}.examples.gryffnet.KitSpecs',
                 f'public import Dsverify.Proof.{GRYFF}.examples.gryffnet.ServerSpec'],
        opens=['open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net',
               'open github_com.mit_pdos.etcd_grove.examples.lib.remote Perennial.gryff'],
        variables=_MAINS_VARS,
    ),
)
