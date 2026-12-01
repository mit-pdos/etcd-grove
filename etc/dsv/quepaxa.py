"""The QuePaxa kit (notes/dsv-quepaxa.md): its etc/goose.py project and etc/gen-init.py
configuration (format: etc/dsv/README.md)."""
import os

# etc/goose.py's project dsv-quepaxa (the fields of goose.py's `Project`)
GOOSE = dict(
    name="dsv-quepaxa",
    # dsverify-lab's QuePaxa kit (notes/dsv-quepaxa.md; notes/dsverify-net-port-plan.md, phase 6):
    # the lab's fork of QuePaxa (examples/quepaxa/fork/quepaxa at lab master 915f964, run
    # quepaxa-bump-1, fork 77b5258) with its kit ported onto examples/lib/remote,
    # `examples/dsverify/quepaxa` (a Go module of its own, module path the fork's, `raxos`). Into
    # the part `Dsverify/` (modules `Dsverify.*`), with remote and `net` the part `Net/`'s;
    # protobuf, lintest, porcupine, bufio and os the main tree's; grpc (from its model,
    # models/grpc), grpc/codes, grpc/status types and names only into the part (the main tree's
    # grpc imports the main tree's `net`); yaml.v2, go-redis and io/ioutil names
    # only into the part, encoding/gob's names the main tree's (project dist-std, 2026-12-01) (the lab's cut-down model of go-redis is not brought over). go-redis's
    # translation is project dsv-rabia's (v8.11.5, names and types only; it owns
    # `github_com/go_redis`): both kits' go.mod pin v8.11.5 (dsv-goredis), so the translation is
    # of the version that runs (notes/dsv-quepaxa.md, "go-redis").
    repo=None,
    rev=None,
    local=os.path.join("examples", "dsverify", "quepaxa"),
    root="Dsverify",
    module_models={"google.golang.org/grpc": "models/grpc"},
    lean_roots=["raxos=Dsverify", "gopkg.in/yaml.v2=Dsverify",
                "github.com/go-redis/redis/v8=Dsverify", "io/ioutil=Dsverify",
                "encoding/gob=", "google.golang.org/grpc=Dsverify",
                "github.com/mit-pdos/etcd-grove/examples/lib/remote=Net",
                "github.com/mit-pdos/etcd-grove=", "github.com/anishathalye/porcupine=",
                "google.golang.org=", "bufio=",
                "net=Net", "os=", "syscall=", "io/fs=", "internal/poll=", "internal/syscall="],
    packages=["gopkg.in/yaml.v2", "io/ioutil",
              "google.golang.org/grpc", "google.golang.org/grpc/codes",
              "google.golang.org/grpc/status", "google.golang.org/grpc/internal",
              "./common", "./configuration", "./proto", "./proto/client", "./replica/src",
              "./examples/quepaxanet", "./examples/quepaxanet/cmd/orch"]
             + ["./examples/quepaxanet/cmd/client%d" % c for c in range(6)]
             + ["./examples/quepaxanet/cmd/server%d" % s for s in range(1, 6)],
    owned=["raxos", os.path.join("gopkg_in", "yaml_v2"), os.path.join("io", "ioutil"),
           os.path.join("google_golang_org", "grpc")],
    expand_comment_tabs=True,
)

# etc/gen-init.py: QuePaxa's packages, its kit's and its names-only libraries
QP = 'raxos'
QP_NODES = ['orch'] + [f'client{c}' for c in range(6)] + [f'server{s}' for s in range(1, 6)]
PKGS = ['gopkg_in.yaml_v2', 'github_com.go_redis.redis.v8', 'io.ioutil',
        'google_golang_org.grpc', 'google_golang_org.grpc.codes', 'google_golang_org.grpc.status',
        'google_golang_org.grpc.internal', f'{QP}.common', f'{QP}.configuration', f'{QP}.proto', f'{QP}.proto.client',
        f'{QP}.replica.src', f'{QP}.examples.quepaxanet'] + \
    [f'{QP}.examples.quepaxanet.cmd.{n}' for n in QP_NODES]
PROGRAMS = {f'{QP}.examples.quepaxanet.cmd.{n}':
            f'Proof/{QP}/examples/quepaxanet/cmd/{n}/PkgTable.lean' for n in QP_NODES}
# the main tree's packages they import beside `NET_MAIN`'s (their `Init.lean` the main tree's where
# it generates the same, etc/gen-init.py's `shared_inits` (L1, 2026-11-24: all but `proto`'s, which
# the main tree takes from raft's); protobuf's facts: `Proof/google_golang_org/protobuf/PkgInit.lean`)
MAIN = ['bufio', 'google_golang_org.protobuf.proto',
        'google_golang_org.protobuf.reflect.protoreflect',
        'google_golang_org.protobuf.runtime.protoimpl', 'google_golang_org.protobuf.internal.impl',
        'google_golang_org.protobuf.internal.pragma',
        # (2026-12-01) encoding/gob's names, the main tree's (its `wp_initialize'` the main tree's
        # trust-boundary axiom, `Proof/encoding/gob/Init.lean`: `HYP_INITS`)
        'encoding.gob']
# the packages whose `wp_initialize'` is a trust-boundary axiom (`Dsverify/Proof/<pkg>/Init.lean`;
# dsv-fix3, #8 2026-11-25T02:20:53Z: until then the class `InitHyp`, a premise of the statement; go-redis's
# and grpc's still are, gen-init's `DSV_PREMISE_INITS`: their axiom reviews refuted them): the names-only libraries, whose variables' initializers are untranslated. Not
# math/rand (math-rand-isinit, 2026-11-24): Perennial proves its `wp_initialize'`
# (`Perennial.Proof.math.rand.Link`), external like Perennial's other packages, so neither here nor
# in `MAIN`
# Not io/ioutil (dsv-retire-1-inits, 2026-11-25): its `Discard` is translated, its `Init.lean`
# generated with a proved `wp_initialize'`
# Not grpc/codes (dsv-retire-2, 2026-11-25, mit-pdos/etcd-grove#49 step 2): translated as the main
# tree's, with grpc's `internal` (`CanonicalString`, which its `init` sets), both `Init.lean` generated
# with a proved `wp_initialize'` (`special` below)
HYP_INITS = ['gopkg_in.yaml_v2', 'github_com.go_redis.redis.v8', 'encoding.gob',
             'google_golang_org.grpc']
# the part's own names-only translations of packages the main tree translates otherwise (grpc's):
# the main tree's configurations (`SPECIAL`) do not apply
OWN = {'google_golang_org.grpc', 'google_golang_org.grpc.codes', 'google_golang_org.grpc.status',
       'google_golang_org.grpc.internal'}


def special(g):
    """Configurations of the kit's packages (`g`: etc/gen-init.py's globals)."""
    SPECIAL = {}
    # (dsv-retire-1-inits) io/ioutil: `var Discard io.Writer = io.Discard`, its only initializer
    SPECIAL['io.ioutil'] = dict(
        doc='''Its fact (`Base.lean`): `Discard` holds some writer, read-only for good (dsv-retire-3,
2026-11-26: zerolog's `New(nil)` reads it; until then `True`). Its initializer allocates `Discard`,
initializes its import `io` and copies `io.Discard` (which io's fact holds, read-only) into `Discard`.''',
        alloc_types={'Discard': 'GoInterface'},
        before={'Discard': ['ihave #IO := _root_.Perennial.io.isInit_access $$ {Hd:io}',
                            'icases IO with ⟨⟨%wd, #Hiod⟩, -⟩',
                            'wp_auto']},
        finish=['ipersist HDiscard'] + g.FIN_PRE[:6] + ['try imodintro', 'try iexists _', 'try iexact HDiscard'])
    # (dsv-retire-2, 2026-11-25) grpc's `internal` and `codes`, the part's own translations (`OWN`), as
    # the main tree's (etc/gen-init.py's `SPECIAL` for them) but over the part's one hook cell
    GI, GC = 'google_golang_org.grpc.internal', 'google_golang_org.grpc.codes'
    SPECIAL[GI] = dict(
        doc='''Its fact (`internalInit`, `Base.lean`): the invariant of its hook cell `CanonicalString`
(`hookCell`, `Proof/runtime/InitInv.lean`), which `codes`' initializer, holding its package state, opens
for a plain store. Its initializer initializes its import `time`, allocates its translated variables
(`CanonicalString`, no initializer, so `nil`; the others with their initializers: constants, a constant
product and function literals), stores their initial values and puts `CanonicalString`'s cell in its
invariant (dsv-retire-2, 2026-11-25; until then names only, its `wp_initialize'` a trust-boundary
axiom); its other variables are names only.''',
        alloc_types={'CanonicalString': 'GoInterface', 'KeepaliveMinPingTime': 'w64',
                     'KeepaliveMinServerPingTime': 'w64', 'GRPCResolverSchemeExtraMetadata': 'GoString',
                     'UserSetDefaultScheme': 'Bool', 'TimeAfterFunc': 'GoFunc',
                     'NewStreamWaitingForResolver': 'GoFunc', 'AsyncReporterCleanupDelegate': 'GoFunc'},
        finish=['imod (EtcdGrove.grpcInternal.hookCell_alloc (hG := hG) (V := GoInterface) ⊤ _ _) '
                '$$ HCanonicalString with #CCanonicalString']
        + g.FIN_PRE[:6] + ['try imodintro', f'unfold _root_.Perennial.{GI}.internalInit',
                           'iexact CCanonicalString'],
    )
    SPECIAL[GC] = dict(
        doc='''Its fact is `True`. Its initializer allocates `strToCode`, initializes its import (grpc's
`internal`), runs its translated initializer, a map literal, and its translated `init` function, which
stores `canonicalString`, converted to `any`, in `internal.CanonicalString`, another package's variable:
through `internal`'s invariant, lending the initializer's package state (`EtcdGrove.grpcInternal.
wp_store_hook`). (dsv-retire-2, 2026-11-25: until then names only, its `wp_initialize'` a trust-boundary
axiom.)''',
        alloc_types={'strToCode': 'Loc'},
        before={'strToCode': g.map_lit_steps('Hsc', 'GoString', 'w32', 'go.string', f'{GC}.Code.ty', 17)},
        after={'init.«0»': [
            f'ihave #Hfi : (_root_.Perennial.{GI}.internalInit (hG := hG) : IProp GF) $$ []',
            '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.internal}',
            'try wp_auto',
            'wp_apply (EtcdGrove.grpcInternal.wp_store_hook (hG := hG) (V := GoInterface) (t := go.any) '
            '_ _ _ _) $$ [Hfi Hown] as Hown',
            f'· iframe Hown; unfold _root_.Perennial.{GI}.internalInit; iexact Hfi',
            'try wp_auto']},
    )
    # (dsv-quepaxa) QuePaxa's replica: its translated gRPC service descriptor (the fact keeps nothing yet;
    # the lab's `srcState` is the descriptor's points-to, for the recorder's `RegisterService`)
    # (dsv-quepaxa) QuePaxa's replica: its translated gRPC service descriptor; the fact `srcState`
    # (`Dsverify/Proof/raxos/replica/src/Base.lean`, the lab's `PkgState.lean`) is the descriptor's
    # points-to, for the recorder's `RegisterService` (`descOk`)
    SPECIAL['raxos.replica.src'] = dict(
        doc='''Its fact (`srcState`, `Base.lean`): `Consensus_ServiceDesc` holds, read-only for good,
the descriptor of service `Consensus` (its three methods with their generated handlers, no
streams, its `HandlerType` the typed nil `(*ConsensusServer)(nil)`). Its initializer allocates
and sets the translated gRPC service descriptor (a `grpc.ServiceDesc` literal), initializes its
imports and runs the trusted initializers of protoc-gen-go's descriptor tables and `init` (models
in `TrustedCode/` that do nothing).''',
        alloc_types={'Consensus_ServiceDesc': 'google_golang_org.grpc.ServiceDesc'},
        before={'$inits': ['try wp_auto',
                           'wp_apply (wp_slice_literal (V := google_golang_org.grpc.MethodDesc) '
                           '(t := google_golang_org.grpc.MethodDesc.ty) '
                           '[⟨go!"ESP", functions _Consensus_ESP_Handler []⟩, '
                           '⟨go!"FetchBatches", functions _Consensus_FetchBatches_Handler []⟩, '
                           '⟨go!"InformDecision", functions _Consensus_InformDecision_Handler []⟩])',
                           'isplitr', '· ipureintro; rfl', 'iintro %ml ⟨Hml, -⟩',
                           'try wp_auto',
                           'wp_apply (wp_slice_literal (V := google_golang_org.grpc.StreamDesc) '
                           '(t := google_golang_org.grpc.StreamDesc.ty) [])',
                           'isplitr', '· ipureintro; rfl', 'iintro %sl ⟨-, -⟩',
                           'try wp_auto',
                           'ipersist HConsensus_ServiceDesc', 'ipersist Hml']},
        finish=['iframe Hown', 'imodintro', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
                'is_pkg_init_finish', 'unfold srcState', 'imodintro', 'iexists _',
                'iframe HConsensus_ServiceDesc', 'isplitr', '· ipureintro; exact ⟨rfl, rfl, rfl⟩',
                'iexact Hml'],
    )
    return SPECIAL


# etc/dsv/kitgen.py (notes/dsv-kitgen.md; 2026-11-30, dsv-rabia-quepaxa): the statement (the landed text,
# kitgen's header line added), the addresses, what a challenge gives; the Go mains, `TopLevelDefs`, the
# proof and `Mains` stay hand-written
QP = 'raxos.examples.quepaxanet'
KITGEN = dict(
    name='quepaxa',
    title='QuePaxa',
    go_mains=False,
    go_module_dir=os.path.join('examples', 'dsverify', 'quepaxa'),
    go_pkg_dir=os.path.join('examples', 'quepaxanet'),
    go_import='raxos/examples/quepaxanet',
    go_pkg='quepaxanet',
    lean_pkg=QP,
    # the kit's own Lean (Dsverify/{Proof,Spec}/raxos/): never exported
    proof_roots=['raxos'],
    prompt=dict(system="a QuePaxa deployment (five replicas: proxies over TCP, recorders over gRPC, proposers; six client machines) over Go's net",
                check="whose driver runs a linearizability check of the clients' history"),
    # the twelve machines, in `system`'s order
    roles=[dict(cmd='orch'), dict(cmd='client{id}', ids=list(range(6))),
           dict(cmd='server{id}', ids=list(range(1, 6)))],
    # what a challenge (kitgen --export-challenge) gives of the kit's Lean: the statement, its
    # definitions, the addresses, the package facts and gen-init's generated files; never the kit's
    # vocabulary (`Hyp.lean`, `Msg.lean`), the protocol's specs, invariants or proofs
    challenge_allow=['Dsverify.Spec.{pkg}.TopLevelRobustness', 'Dsverify.Proof.{pkg}.TopLevelDefs',
                     'Dsverify.Proof.{pkg}.Addrs',
                     'Dsverify.Proof.raxos.*.Base', 'Dsverify.Proof.raxos.*.Init',
                     'Dsverify.Proof.raxos.*.*.Base', 'Dsverify.Proof.raxos.*.*.Init',
                     'Dsverify.Proof.{pkg}.Base', 'Dsverify.Proof.{pkg}.Init',
                     'Dsverify.Proof.{pkg}.cmd.*.Base', 'Dsverify.Proof.{pkg}.cmd.*.Init',
                     'Dsverify.Proof.{pkg}.cmd.*.PkgTable'],
    # the statement as landed: its imports in their order, its binders as written (the `qv` vocabulary
    # bound between its premises), `Robust` over a bound `threads`
    statement=dict(
        theorem='quepaxa_remote_robust',
        doc='''**The QuePaxa kit, closed** (dsverify-lab's quepaxa-bump-1 on examples/lib/remote;
notes/dsv-quepaxa.md): twelve machines, none of which crashes -- the orchestrator (`remote.Check`
of six clients' operations against the key-value map with pending puts), six client machines (each
makes its QuePaxa client, which connects to the five replicas' proxies, then `remote.ServeClient`)
and five server machines (each a QuePaxa replica: its proxy, its recorder served over gRPC, its
proposers; QuePaxa over TCP) -- deployed at `quepaxaKitAddrs` (`DistDeploy`: the listed addresses
distinct and valid, no connection, no listener; the servers' wildcard listeners `0.0.0.0:port` are
the proof's business, dsv-epaxos's
`epaxosnet/Bridge.lean`). In every execution of fewer than `remoteStepBound` (`2 ^ 63`) steps, with
any number of threads, no thread of any machine is stuck and none has a top-level panic (`Robust`,
`Robustness/Statement.lean`). Since the orchestrator panics unless porcupine accepts the history,
this says porcupine accepts every history, under every fault the net extension allows.

**Premises** (visible; each a hypothesis class of the proof at the bundle `remoteGF`, for every
machine's heap `heapAt G L`, or for the global ghost state `G`; notes/dsv-quepaxa.md, "Hypotheses"):
* the initializers of go-redis v8 and grpc (`InitHyp`: each runs without panicking), with no
  translation or model here; kept premises because their `axiom`-skill reviews refuted them as
  axioms (`notes/axiom-review/dsv-inits/github-com-go-redis-redis-v8.md`, `google-golang-org-grpc.md`);
* `qv : hyp.QpVocab remoteGF`, the abstract vocabulary of the gRPC and `sync.Map` hypotheses (any:
  the premises below are about it);
* gRPC's unary path over `qv.grpc` and the codec `hyp.qpCodec` (`hyp.grpc.GrpcHyp`, for every heap
  and every protocol registry `NetProtoGS`), a gRPC world's registry can be allocated
  (`hyp.grpc.GrpcWorldHyp`, over the global ghost state), and `sync.Map` over `qv.map`
  (`hyp.sync.MapHyp`);
* the translation's `Assumptions` of the twelve commands (with, by their instances, those of every
  package they import) and `go.BasicIntoValInj`, as paxos's statement.
Not premises: protobuf's `Marshal`/`Unmarshal` of QuePaxa's messages, math/rand's `Seed`,
`time.Time.UTC`, `sort.Ints` and `fmt.Println` are per-function trust-boundary axioms, and so are
the initializers of the other libraries with no translation or model here (yaml.v2, io/ioutil,
encoding/gob, grpc/codes; their `wp_initialize'`); every axiom the result rests on is listed in
`etc/tcb-collections/dsv-quepaxa.txt`. math/rand's initializer and package-level `Intn` are
Perennial's proofs.
Proved in `Dsverify/Proof/raxos/examples/quepaxanet/TopLevelRobustness.lean`.''',
        import_list=['public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds', 'public import Dsverify.Proof.raxos.examples.quepaxanet.TopLevelDefs', 'public import Net.Statement.DistDeploy', 'public import Robustness.Statement', 'public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.Shared', 'public import Dsverify.Proof.raxos.Hyp', 'public import Dsverify.Proof.github_com.go_redis.redis.v8.Init', 'public import Dsverify.Proof.google_golang_org.grpc.Init'],
        opens=['open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)'],
        heap_at='spec',
        heap_at_doc='''A machine's heap over `remoteGF` at the deployment's Go local context `lctx` (the heaps the
proof makes, one per machine): the global ghost state `G` and the local `L`, its local context
`lctx`. The heap premises below hold of every such heap.''',
        addrs='quepaxaKitAddrs', steps='remoteStepBound',
        binders=['     [go.BasicIntoValInj],', '    (∀ G L, letI := heapAt G L; github_com.go_redis.redis.v8.InitHyp remoteGF) →', '    (∀ G L, letI := heapAt G L; google_golang_org.grpc.InitHyp remoteGF) →', '    ∀ (qv : raxos.hyp.QpVocab remoteGF),', '    (∀ G L (π : NetProtoGS), letI := heapAt G L;', '      raxos.hyp.grpc.GrpcHyp (cd := raxos.hyp.qpCodec) qv.grpc) →', '    (∀ G : GooseGlobalGS HasLC.hasLC remoteGF, raxos.hyp.grpc.GrpcWorldHyp (Gg := G) qv.grpc) →', '    (∀ G L, letI := heapAt G L; raxos.hyp.sync.MapHyp qv.map) →', '    ∀ (σ : Nat → state) (g : GlobalState) (threads : Nat),'],
        premises=[('hredis', dict(raw='    (∀ G L, letI := heapAt G L; github_com.go_redis.redis.v8.InitHyp remoteGF) →',
                                  classes=['github_com.go_redis.redis.v8.InitHyp'])),
                  ('hgrpcinit', dict(raw='    (∀ G L, letI := heapAt G L; google_golang_org.grpc.InitHyp remoteGF) →',
                                     classes=['google_golang_org.grpc.InitHyp'])),
                  ('hgrpc', dict(raw='''    (∀ G L (π : NetProtoGS), letI := heapAt G L;
      raxos.hyp.grpc.GrpcHyp (cd := raxos.hyp.qpCodec) qv.grpc) →''', classes=['raxos.hyp.grpc.GrpcHyp'])),
                  ('hworld', dict(raw='    (∀ G : GooseGlobalGS HasLC.hasLC remoteGF, raxos.hyp.grpc.GrpcWorldHyp (Gg := G) qv.grpc) →',
                                  classes=['raxos.hyp.grpc.GrpcWorldHyp'])),
                  ('hmap', dict(raw='    (∀ G L, letI := heapAt G L; raxos.hyp.sync.MapHyp qv.map) →',
                                classes=['raxos.hyp.sync.MapHyp']))],
    ),
    # the deployment's address lists, in a module importing no kit spec (names, namespaces, docs and
    # bodies as they were in `Ghost.lean`, `Proto.lean`, `Kit.lean` and `StartAddr.lean`, which import it)
    addrs_module=dict(
        doc='''The QuePaxa kit's addresses: every machine's listed address (kit.go's lists) and the replicas'
wildcard listeners, and `kitAddrs`, the list the statement's `quepaxaKitAddrs` is (`TopLevelDefs.lean`);
the protocol's vocabulary (`Ghost.lean`, `Proto.lean`) and the kit's specs import them.''',
        defs=[('raxos', '''/-- The decimal digits of `n` (`kit.go`'s `digits`, `strconv.Itoa`). -/
def decStr (n : Nat) : GoString := (toString n).toUTF8.toList.map (fun b => BitVec.ofNat 8 b.toNat)

/-- The address `127.0.0.1:p` (`kit.go`'s address lists: every machine's ports are distinct ports
of `127.0.0.1`, in place of the lab's hosts `10.77.0.(10+n)` with the same ports on each). -/
def portAddr (p : Nat) : GoString := go!"127.0.0.1:" ++ decStr p

/-- Node 0's port (`Addrs()[0]`, 7600): the orchestrator holds no QuePaxa client; nobody listens
or dials there. -/
def orchAddr : GoString := portAddr 7600

/-- Client `c`'s address (node `1 + c`, `Addrs()[1+c]`): its listener for the replicas'
connections back. -/
def clientAddr (c : Nat) : GoString := portAddr (7601 + c)

/-- Client node `c`'s configuration address (`CfgAddrs()[1+c]`). -/
def cconfAddr (c : Nat) : GoString := portAddr (7641 + c)

/-- Replica `k`'s proxy address (server node `k`, node `6 + k`; `Addrs()[6+k]`). -/
def proxyAddr (k : Nat) : GoString := portAddr (7606 + k)

/-- Replica `r`'s recorder address (`RecAddrs()[6+r]`). -/
def recAddr (r : Nat) : GoString := portAddr (7626 + r)

/-- Replica `r`'s recorder's listening address (`recorder.go`: `"0.0.0.0:" + RECORDERPORT`, the
wildcard with `recAddr r`'s port, D21). -/
def recLis (r : Nat) : GoString := go!"0.0.0.0:" ++ decStr (7626 + r)

/-- Proxy `k`'s listening address (`proxy.go`'s `serverAddress`, `"0.0.0.0:" + port`: the
wildcard with `proxyAddr k`'s port, D21). -/
def proxyLis (k : Nat) : GoString := go!"0.0.0.0:" ++ decStr (7606 + k)

/-- Server node `k`'s configuration address (`CfgAddrs()[6+k]`). -/
def confAddr (k : Nat) : GoString := portAddr (7646 + k)

/-- The addresses of the lists nobody uses (the orchestrator's and the client nodes' recorder
ports, the orchestrator's configuration port): silent. -/
def unusedAddrs : List GoString :=
  portAddr 7640 :: (List.range 7).map (fun n => portAddr (7620 + n))'''),
              (QP, '''/-- The client machines' request addresses (`ClientAddrs()`), for the orchestrator's calls. -/
def clientAddrs : List GoString :=
  [go!"127.0.0.1:7661", go!"127.0.0.1:7662", go!"127.0.0.1:7663", go!"127.0.0.1:7664",
    go!"127.0.0.1:7665", go!"127.0.0.1:7666"]

/-- The listed addresses, in `netProtos`' order: node 0's, the unused ones, the clients' (the
replicas' connections back), the client machines' and the server machines' configuration
addresses, and remote's request addresses of the client machines (`clientAddrs`). -/
def kitAddrs : List GoString :=
  [orchAddr] ++ unusedAddrs ++ (List.range 6).map clientAddr ++ (List.range 6).map cconfAddr ++
    ([1, 2, 3, 4, 5] : List Nat).map confAddr ++ clientAddrs''')],
    ),
)
