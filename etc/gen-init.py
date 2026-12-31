#!/usr/bin/env python3
"""Generate the package initialization proofs `Proof/<pkg>/Init.lean` (item 8).

Each file proves `<pkg>.wp_initialize'`: running the package's Goose `initialize'` from
`ownInitializing` gives its `isPkgInit`. The proof follows the translation's `initialize'` in
execution order (the `GlobalAlloc`s of the translated variables, the imports' `initialize'`, the
variables' initializers); an untranslated initializer (`X.init`, an axiom of the translation)
gets a trust-boundary axiom of the file: `opaqueInitsOk` (it runs), `errorsNewVarsInit` (it is
`errors.New(msg)`) or `<X>_init` (what a fact reads of it); then its `func init()`s, `init.<k>` (as
gc names them): a translated one is stepped into, an untranslated one (no `FuncUnfold`) gets the
trust-boundary axiom `initFuncsOk` (it returns), and a trusted one whose model is an `opaque` body
(`opaque_initfn`, `opaque_initfn_cfg`, etcd-grove#94, 2026-12-15) gets a trust-boundary axiom about that body, with
the theorem that a witness body satisfies it; so does a trusted variable whose initializer's model is an
`opaque` body `X.init` (`opaque_varinit`, `opaque_varinit_cfg`, etcd-grove#94). The packages are the import closure
of `ROOTS`, but Perennial's (with a `Link`), raft's (`Proof/go_etcd_io/raft/v3/Init.lean`), the
B-tree's (`initialize.lean`) and `NOT_YET`; a package whose fact is not `True` or whose
initializer runs translated code needs an entry in `SPECIAL` (the per-package doc, axioms, the
hand-written steps `before` an item, `$inits` (before the `init` functions) and `$end`, those
`after` a translated `init` function's call, and the `finish`).

Each theorem is proved in a form that keeps what is initialized (decision D19e,
`Proof/runtime/PkgInit.lean`): `wp_initialize'_lb` (from `ownInitLb g σ0`, for every `σ0`) or,
for a package whose import closure contains `PRE_RES` packages, `wp_initialize'_res` (from
`ownInitResL g L`, `Proof/runtime/PkgInitRes.lean`: for each `(q, R)` of `L`, `R` held unless `q`
is initialized; mustreg, 2026-11-20, until then one `(q, R)`, `ownInitRes g q R`);
`wp_initialize'` (Perennial's form, with the rights to register the closure's metric names,
`namesFree initNames`, for the latter) follows. The other packages' (Perennial's, raft's, the B-tree's) `_lb` forms
come from their `wp_initialize'` by `EtcdGrove.initLb_of_spec` (Perennial's
`initLb_of_initSpec`), over the initializers registered as `ExternalInit` in the generated
`Proof/runtime/PkgInitExt.lean` (Perennial's packages: one module for every tree) and, for the
others, in a tree's own registrations module (`EXT_LOCAL_MOD`: the main tree's
`Proof/runtime/PkgInitExtRaft.lean`, raft's, protobuf's `proto` and the B-tree's; `Dsverify/`'s
`PkgInitDsv.lean`; L1, 2026-11-24).

The parts `Net/` and `Dsverify/` import the main tree's `Init.lean` of every package for which the
main tree generates the same file (`shared_inits`): one per Go package. The parallel trees
`RaftWitness/` and `RaftNoAx/` get copies of the files they import that reached raft until L1
(`PARTS`: `PART_INITS`), and of `PkgInitExtRaft` over their raft, at `<part>/<path>`.
The part `PorcupineDag/` (porcupine PR #46) gets its own package's `Init.lean`, from its own
translation, and `Closures.lean`, the func literals its package fact names (`DAG_*`).

  etc/gen-init.py            regenerate every file
  etc/gen-init.py --check    exit 1 if a file differs from what would be generated
  etc/gen-init.py PKG...     regenerate these packages (Lean names, `go_etcd_io.etcd.pkg.v3.wait`)
  etc/gen-init.py --list     print the paths of every file it generates (writes nothing)

In an exported proving challenge (`etc/dsv/kitgen.py --export-challenge`, `etc/challenge-export.py`),
the generated files the export leaves out, which its `CHALLENGE.txt` lists as `left-gen-init: PATH`,
are neither written nor checked while absent; the examples it leaves out whole (every other one: their
Lean is not shipped, notes/plain-export.md), which it lists as `left-kit: NAME` (a kit of `Dsverify/`)
and `left-part: NAME` (a `PLAIN_PARTS` entry), are not generated at all, and a registrations module
(`PkgInitExt`, a part's `PkgInitDsv`) is then checked to hold at least the registrations the shipped
examples' files name (the left-out examples' stay in it); every other generated file is, as here.
"""
import dataclasses, glob, json, os, re, sys, types

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
# Perennial's checkout: the shared package's, or `$PERENNIAL_DIR` (a checkout at the manifest's pin, as
# `lake build --packages=<file>` builds against, when the shared one lags behind it)
PERENNIAL_CODE = os.path.join(os.environ.get('PERENNIAL_DIR', '.lake/packages/perennial'),
                              'Perennial', 'Code')
if not os.path.isdir(PERENNIAL_CODE):
    sys.exit(f'gen-init: no Perennial translations at {PERENNIAL_CODE}: fetch the pinned '
             'dependencies first (`lake env true`), or set PERENNIAL_DIR')

# (real start-up's initializers, 2026-12-24) otel's SDK and OTLP trace exporter, which `embed` imports
OTEL_ROOTS = ['go_opentelemetry_io.otel.' + _q for _q in (
    'sdk', 'sdk.instrumentation', 'sdk.internal.attrnorm', 'sdk.internal.x', 'sdk.resource', 'sdk.trace',
    'sdk.trace.internal.env', 'sdk.trace.internal.observ', 'semconv.v1_40_0', 'semconv.v1_43_0.otelconv',
    'exporters.otlp.otlptrace', 'exporters.otlp.otlptrace.internal.tracetransform',
    'exporters.otlp.otlptrace.otlptracegrpc', 'exporters.otlp.otlptrace.otlptracegrpc.internal',
    'exporters.otlp.otlptrace.otlptracegrpc.internal.counter',
    'exporters.otlp.otlptrace.otlptracegrpc.internal.envconfig',
    'exporters.otlp.otlptrace.otlptracegrpc.internal.observ',
    'exporters.otlp.otlptrace.otlptracegrpc.internal.otlpconfig',
    'exporters.otlp.otlptrace.otlptracegrpc.internal.retry',
    'exporters.otlp.otlptrace.otlptracegrpc.internal.x')] + ['github_com.cenkalti.backoff.v5']
ROOTS = OTEL_ROOTS + ['go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc',
         # the auth plan's A3c (2026-10-24): the Lock and Election services' servers
         'go_etcd_io.etcd.server.v3.etcdserver.api.v3lock',
         'go_etcd_io.etcd.server.v3.etcdserver.api.v3election', 'go_etcd_io.etcd.server.v3.etcdserver',
         'go_etcd_io.etcd.client.v3', 'go_etcd_io.etcd.server.v3.etcdserver.read',
         'go_etcd_io.etcd.client.v3.experimental.recipes', 'go_etcd_io.etcd.client.v3.leasing',
         'github_com.mit_pdos.etcd_grove.examples.etcd.putget',
         # putget_safe (2026-11-23, notes/putget-dist-plan.md): the member and client machines' package
         'github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget',
         # etcd_safe (2026-11-24, notes/etcd-dist-plan.md D2): the member machines' and the client machines'
         'github_com.mit_pdos.etcd_grove.examples.etcd.dist.server',
         'github_com.mit_pdos.etcd_grove.examples.etcd.dist.client',
         'github_com.mit_pdos.etcd_grove.examples.etcd.dist.releasecheck',
         'github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck',
         'github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch',
         # putgetK_safe (2026-11-24, notes/putget-dist-plan.md §13): the k members' and the client's package
         'github_com.mit_pdos.etcd_grove.examples.etcd.dist.putgetk',
         # gRPC's robustness driver (notes/library-drivers.md): its two machines' commands
         'github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.cmd.server',
         'github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.cmd.client',
         # M2 (2026-10-27, notes/m2-plan.md): putget with the auto-compactor on
         'github_com.mit_pdos.etcd_grove.examples.etcd.compacted',
         # the client's `kv.Compact` (2026-11-01): putgetc under compaction pressure
         'github_com.mit_pdos.etcd_grove.examples.etcd.compactwatch',
         # the closed lease example (2026-11-02, notes/lease-ex-plan.md)
         'github_com.mit_pdos.etcd_grove.examples.etcd.lease',
         # the closed lease-grant example (2026-11-02, notes/lease-grant-plan.md)
         # the closed lease-expiry example (2026-11-04, notes/lease-expiry-plan.md, Part E)
         'github_com.mit_pdos.etcd_grove.examples.etcd.leaseexpiry',
         # the multi-member lease example (2026-11-06, notes/lease-mono3-plan.md)
         'github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup',
         'github_com.mit_pdos.etcd_grove.examples.etcd.putget3',
         # the clusterN Scope (2026-11-15): putget3 with any number of members
         'github_com.mit_pdos.etcd_grove.examples.etcd.putgetN',
         # leaseN (2026-11-16, notes/leaseN-plan.md): the lease examples with any number of members
         'github_com.mit_pdos.etcd_grove.examples.etcd.leaseN',
         # txnlinfaultsN (2026-11-15, notes/txnlinfaultsN-plan.md): partition with any number of members
         'github_com.mit_pdos.etcd_grove.examples.etcd.txnlinfaultsN',
         # the restart plan (2026-11-02, notes/restart-plan.md): putget3 with a member restarted
         'github_com.mit_pdos.etcd_grove.examples.etcd.restart',
         # restartN (2026-11-15, notes/restartN-plan.md): restart3 with any number of members
         'github_com.mit_pdos.etcd_grove.examples.etcd.restartN',
         # restart S7 (2026-11-14, notes/restart-s7-scope.md): one member stopped and restarted
         'github_com.mit_pdos.etcd_grove.examples.etcd.restart1',
         'github_com.mit_pdos.etcd_grove.examples.lib.lintest.counter',
         # (2026-11-22, notes/remote-port-plan.md) lintest's driver with an apply told the client id
         'github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient',
         # the scalable-proof experiment's log-applied register and its variants
         'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkv',
         'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvcompact',
         'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvsnap',
         'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvrw',
         'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvappend',
         # gokv's trusted_proph (kvraft's checker's prophecy; KvRaft copies its `Init.lean`), reached
         # from kvreconf's root until kvreconf's proofs retired (2026-11-24)
         'github_com.mit_pdos.gokv.trusted_proph',
         'github_com.mit_pdos.etcd_grove.examples.etcd.partition',
         'github_com.mit_pdos.etcd_grove.examples.etcd.txnlin',
         # (2026-11-27) its workload and model, moved out of the driver
         'github_com.mit_pdos.etcd_grove.examples.lib.txnwork',
         'github_com.mit_pdos.etcd_grove.examples.etcd.watch',
         'github_com.mit_pdos.etcd_grove.examples.etcd.cache',
         # the auth plan's E2b (2026-10-25): the authentication example
         'github_com.mit_pdos.etcd_grove.examples.etcd.auth',
         # (2026-11-27) its set-up, workload and checks, moved out of the driver
         'github_com.mit_pdos.etcd_grove.examples.lib.authwork',
         # the auth3 Scope's A1 (2026-11-14): authkv with three members
         'github_com.mit_pdos.etcd_grove.examples.etcd.auth3',
         # authN (2026-11-15, notes/authN-plan.md): auth3 with any number of members
         'github_com.mit_pdos.etcd_grove.examples.etcd.authN',
         # (real start-up, 2026-12-24) the multiplexer of `embed`'s ports
         'github_com.soheilhy.cmux',
         # auth-lease S4 (2026-11-17, notes/auth-lease-s4-draft.md): authN's start with the lease rows
         'github_com.mit_pdos.etcd_grove.examples.etcd.authlease',
         # (2026-11-03) GetAny's logically atomic spec over a prophecy patch
         'github_com.mit_pdos.etcd_grove.examples.goose.prophkv',
         'go_etcd_io.etcd.client.v3.kubernetes',
         'github_com.mit_pdos.etcd_grove.examples.k8s.etcd3',
         # K4 of notes/k8s-compactor-plan.md (2026-11-04): Kubernetes' compactor example
         'github_com.mit_pdos.etcd_grove.examples.k8s.compactor',
         # (2026-11-20, notes/k8s-unified-scope.md) the one closed Kubernetes theorem's program: the two
         # drivers at once; no package variable, its fact `True` (`Base.lean`), so no `SPECIAL`
         'github_com.mit_pdos.etcd_grove.examples.k8s.all',
         # (2026-11-29, notes/k8s-dist-k12-scope.md S3) k8s_robust_nocrash's orchestrator and client
         # machines' package; no package variable, its fact `True` (`Base.lean`), so no `SPECIAL`
         'github_com.mit_pdos.etcd_grove.examples.k8s.dist',
         # (2026-11-21, notes/etcd-unified-scope.md) the one closed etcd theorem's program: eleven
         # drivers at once; no package variable, its fact `True` (`Base.lean`), so no `SPECIAL`
         'github_com.mit_pdos.etcd_grove.examples.etcd.all',
         # KEP-6404 (2026-10-26): the watch cache and its store
         'k8s_io.apiserver.pkg.storage.cacher',
         # client-go's leaf libraries (2026-10-26, notes/k8s-clientgo-goose.md; `util/flowcontrol`
         # not yet: its `math/rand` instance is the gRPC server's, `Proof/k8s_io/client_go/Base.lean`)
         'k8s_io.client_go.util.workqueue', 'k8s_io.client_go.util.consistency',
         'k8s_io.client_go.util.retry', 'k8s_io.client_go.listers.apps.v1',
         'k8s_io.client_go.listers.core.v1',
         # the trace checker (2026-11-09, layer C of notes/trace-validation-plan.md): its fact says
         # what `Invariants` holds (`Violated`'s proof reads it)
         'github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.etcdraft']
# (the closed trace-check program, `examples/raft/tracecheck`, was a root from 2026-11-11, S7 of
# notes/trace-validation-plan.md; it runs raft's `with_tla` build and is in the tree `RaftTla/`
# since the split of raft's two builds, so its `Init.lean` and `PkgTable.lean` are no longer
# generated here)
# (R10, 2026-11-07 to 2026-11-25) mvcc's randomized tester (examples/mvccrand), retired (#49)
# (F1 Draft, 2026-11-09) mvcc's full tester (examples/mvccfull): no package variables, its fact
# `True` (`Base.lean`), so no `SPECIAL`; its `PkgTable.lean` (`PROGRAMS`) is Prove's, for the closed
# theorem
ROOTS.append('github_com.mit_pdos.etcd_grove.examples.mvccfull')
# (#101 item 8, 2026-12-21) the ordering KV (`client/v3/ordering`), until a root's program imports it
# (etcd_safe's kv workload, examples/etcd/dist/kvremote's `Ordered`)
ROOTS.append('go_etcd_io.etcd.client.v3.ordering')
# Standalone snapshot library proofs (#102 item 2).
ROOTS.append('go_etcd_io.etcd.client.v3.snapshot')
ROOTS.append('go_etcd_io.etcd.etcdutl.v3.snapshot')
ROOTS.append('github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup')
# (2026-11-19) Kubernetes' conditional authorization's driver (examples/k8s/authz), for its closed
# theorem: it brings in `authorization/{authorizer,union}` (`SPECIAL` below), `authentication/user`
# and `util/validation` (names only, facts `True`, `authorizer/Base.lean`)
ROOTS.append('github_com.mit_pdos.etcd_grove.examples.k8s.authz')
# (#33 S4) the Antithesis harness (examples/raft/antithesis) and its checker (`check`), for the
# closed theorem: no package variables, their facts `True` (`Base.lean`, `check/Base.lean`), so no
# `SPECIAL`; its `PkgTable.lean` (`PROGRAMS`) is for the adequacy proof
ROOTS.append('github_com.mit_pdos.etcd_grove.examples.raft.antithesis')
# (fmt1-errno, 2026-11-24, #9 decision (B) 7127751995) the osfs examples (crashlog, walfs, bboltfs),
# whose closed theorems took their initializer as a hypothesis (`Hinit_wp`; bboltfs: its spec with
# `pkgFacts` as its post): now `os`'s path specs take `isPkgInit os`, and their `wp_initialize'` is
# generated (facts in their `PkgInit.lean`; bboltfs's `SPECIAL` below), with their package tables
ROOTS += ['github_com.mit_pdos.etcd_grove.examples.osfs.crashlog',
          'github_com.mit_pdos.etcd_grove.examples.osfs.walfs',
          'github_com.mit_pdos.etcd_grove.examples.osfs.bboltfs']
# (2026-12-03) bbolt's self-checking workload over the network (examples/bbolt/netscw): its server
# and checker machines' package (no package variable: fact `True`)
ROOTS.append('github_com.mit_pdos.etcd_grove.examples.bbolt.netscw')
# (2026-12-04) bbolt's workload restricted to etcd's API (examples/bbolt/etcdapi, etcd-grove#88): its
# server and checker machines' package (no package variable: fact `True`)
ROOTS.append('github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi')
# (WAL W4c, 2026-11-12, until 2026-11-15) the WAL robustness tester was a root here; it is the part
# `WalTester/`'s now (`wt_inits`), and the WAL reaches the closure through the server
# The forwarding proxy and its cache (#102 item 1).
ROOTS.append('go_etcd_io.etcd.server.v3.proxy.grpcproxy')
# (real start-up, 2026-12-24, notes/real-startup-plan.md) packages of etcdmain's Go import closure, in the model
# for their initializers only
ROOTS += ['go_etcd_io.etcd.client.v3.leasing', 'go_etcd_io.etcd.client.v3.«namespace»',
          'go_etcd_io.etcd.client.v3.naming.endpoints',
          'go_etcd_io.etcd.client.pkg.v3.systemd', 'go_etcd_io.etcd.server.v3.proxy.tcpproxy',
          'github_com.coreos.go_systemd.v22.journal', 'github_com.google.uuid', 'golang_org.x.net.context',
          'github_com.gorilla.websocket', 'github_com.sirupsen.logrus', 'sigs_k8s_io.yaml',
          'runtime.trace', 'internal.profile', 'os.user']
# Packages of the closure still without a `wp_initialize'` (their facts are assumed: notes/STATUS.md,
# "Item 8: package initialization"); see also `ASSUMED`.
NOT_YET = set()
# Packages whose `wp_initialize'` is not proved: the packages importing them take their
# `initialize'.spec` (a `Spec/<pkg>/initialize.lean`) as a hypothesis `wp_<name>`.
# (2026-10-17: none; `read`'s was until its `MustRegister` had a spec, decision D16.)
ASSUMED = {}
# Packages whose initializer needs a resource besides `ownInitializing` (decision D16): its
# theorem's precondition is `ownInitializing get_is_pkg_init ∗ R`, and so is that of every package
# whose import closure contains it. They are proved in the `_res` form (decision D19e): `R` is held
# unless the package is initialized, so it is spent once, by the first initializer that runs the
# package, however many imports lead there.
# (mustreg, 2026-11-20) Every `PRE_RES` package's resource is the rights to register the metric
# names its translated `init()` registers (`prometheus.MustRegister`, D16): `namesFree` of its
# generated `regNames`; any number of them may be in a closure (`ownInitResL`'s list). The value:
# the registrations in `init()`'s order, `(x, collector, collectorName fact, (ns, sub, name))`
# (`reg_scalar`/`reg_vec` below build them from the metric's variable; filled in with the packages'
# configurations). Until then one package, read, its resource `EtcdGrove.read.readRegPerm`.
# (etcdstorage, 2026-11-20, the user's decision) auth, lease, backend and mvcc too: the closed
# theorems of mvccrand and mvccfull now take the premise `namesUnclaimed` (mustreg had left them out).
PRE_RES = {}
# (prom-registry, 2026-11-22) A `PRE_RES` package's IDs besides its names' (`regKeys`, `[]` by default):
# rights its initializer stores for a later registration of a collector of several descriptors (`v3rpc`:
# grpc-prometheus's server metrics, which `getServerMetrics` registers, their rights in `metricsP`). The
# entry's resource is `idToks γ (regNames.map descId ++ regKeys)` (`regRes`); `HK` in the initializer's
# steps.
REG_KEYS = {'go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc': 'EtcdGrove.grpc_prometheus.grpcKeys'}

def reg_scalar(x, ns, sub, name, c=None, n=None):
    """A registration of the metric `x` (a `GoInterface`: `c<x>`, its `collectorName` fact `N<x>`,
    from `metric_steps`)."""
    return (x, f'GoInterface.ok {c or "c" + x}', n or f'N{x}', (ns, sub, name))


def reg_vec(x, kind, ns, sub, name):
    """A registration of the metric vector `x` (a `*<kind>Vec` `v<x>`, `N<x>`: `vec_steps`)."""
    ty = f'_root_.Perennial.github_com.prometheus.client_golang.prometheus.{kind}Vec.ty'
    return (x, f'GoInterface.ok (interface.mk (go.GoType.PointerType {ty}) #v{x})', f'N{x}',
            (ns, sub, name))


def reg_steps(p, regs):
    """The steps registering `p`'s metrics `regs` (its `PRE_RES` entry) in its translated `init()`,
    from its rights `HR : idToks γ (regNames.map descId ++ regKeys)` (`$end`; prom-registry, route (b),
    2026-11-22: the rights keyed by ID, one `idToks γ [descId n]` per registration, taken from the
    front; until then `namesFree regNames`). Each registration is `prometheus.MustRegister`'s proof
    over `(*Registry).MustRegister`'s and `Register`'s, given the collector's `collectorName` (`#N<x>`,
    persistent) and prometheus's fact (an import's)."""
    L = []
    P = 'EtcdGrove.prometheus'
    for i, (x, c, n, (a, b, cc)) in enumerate(regs, 1):
        fq = f'({P}.fqName go!"{a}" go!"{b}" go!"{cc}")'
        if n.startswith('('):
            # a `NewGaugeFunc` gauge's `collectorName` is conditional on its name's validity (`N<x> :
            # ⌜nameOk ...⌝ → collectorName ...`): decided here
            L += [f'ihave #G{x} := (BI.pure_imp_elim (φ := {P}.nameOk {fq}) (by decide)) $$ N{x}']
            n = f'G{x}'
        L += [f'icases ({P}.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR{i}, HR⟩',
              f'wp_apply wp_slice_literal (l := [{c}])', 'isplitr', '· ipureintro; rfl',
              f'iintro %s{i} ⟨S{i}, -⟩', 'try wp_auto',
              f'wp_apply ({P}.MustRegister.wp_proof ({P}.Registry.MustRegister.wp_proof'
              f' {P}.Registry.Register.wp_proof))',
              f'    _ _ _ {fq} (by decide +kernel) $$ [S{i} HR{i}] as S{i}',
              f'· iframe S{i} HR{i} {n}', '  try iframe #', '  try iPkgInit']
    return L


def register(cfg, p, regs, steps=True):
    """`p` registers the metrics `regs` in its translated `init()` (`PRE_RES`, `reg_steps`): its
    metrics' constructor steps (`metric_steps`, `vec_steps`) keep their `collectorName` facts.
    (#94, 2026-12-15) `steps=False`: its `init()` is a trusted opaque body whose axiom consumes the
    rights `HR` (etcdserver's `init.0`: `opaque_initfn` with `apply`), so no `reg_steps`."""
    PRE_RES[p] = regs
    b = cfg.setdefault('before', {})
    for (x, _, n, _) in regs:
        if x not in b:
            continue
        for i, l in enumerate(b[x]):
            for a, z in [(f'⟨#C{x}, -⟩', f'⟨#C{x}, #{n}⟩'), (f'⟨#C{x}, -, %T{x}⟩', f'⟨#C{x}, #{n}, %T{x}⟩'), (f'⟨#C{x}, -, -⟩', f'⟨#C{x}, #{n}, -⟩'), (f'⟨#C{x}, #D{x}, -⟩', f'⟨#C{x}, #D{x}, #{n}⟩'),
                         (f'⟨#R{x}, -⟩', f'⟨#R{x}, #{n}⟩'), (f'⟨#L{x}, -⟩', f'⟨#L{x}, #{n}⟩')]:
                l = l.replace(a, z)
            b[x][i] = l
    if steps:
        b['$end'] = b.get('$end', []) + reg_steps(p, regs)


# Perennial packages without Perennial's `wp_initialize'` (names-only there): generated here.
PERENNIAL_HERE = {'runtime', 'internal.runtime.atomic', 'internal.runtime.sys'}
# (Go model overlays, 2026-11-24) the overlay-added `internal/gomodel` of the standard-library models
# is Perennial's at the pin (`Perennial.Proof.internal.gomodel.Link`: its `isPkgInit`, `wp_initialize'`).
# The `IsPkgInit` instances of `PERENNIAL_HERE` packages that are Perennial's (2026-11-03: `runtime`
# and its imports, which bbolt imports and whose `wp_initialize'` Perennial does not prove).
PERENNIAL_INST = {'runtime': 'Perennial.Proof.runtime.Base',
                  'internal.runtime.atomic': 'Perennial.Proof.internal.runtime.atomic.Base',
                  'internal.runtime.sys': 'Perennial.Proof.internal.runtime.sys.Base'}


def read_translation(path):
    """The text of a package's translation `<pkg>.lean`, with its chunks (`<pkg>/chunk<k>.lean`, in
    order) when goose split it: a declaration may be in any of them."""
    t = open(path).read()
    d = path[:-len('.lean')]
    ks = sorted(int(m.group(1)) for n in (os.listdir(d) if os.path.isdir(d) else [])
                for m in [re.fullmatch(r'chunk(\d+)\.lean', n)] if m)
    return t + ''.join(open(f'{d}/chunk{k}.lean').read() for k in ks)


def inventory(code='Code'):
    """Every translated package: its file, imports, untranslated initializers, translated vars
    (of the translation under `code`: `Code`, or a part's `<root>/Code`)."""
    out = {}
    files = sorted(glob.glob(code + '/**/*.lean', recursive=True)) + \
        sorted(glob.glob(PERENNIAL_CODE + '/**/*.lean', recursive=True))
    for f in files:
        t = open(f).read()
        m = re.search(r"instance info' : PkgInfo pkg_id\.(\S+) where", t)
        if not m:
            continue
        # a package this repository translates itself (`os`, project bboltfs's, 2026-11-03) is not
        # Perennial's, which no module here imports
        if m.group(1) in out and f.startswith(PERENNIAL_CODE):
            continue
        i = t.find("noncomputable def initialize'")
        body = t[i:t.find("\n\n", i)]
        out[m.group(1)] = dict(
            file=f, perennial=f.startswith(PERENNIAL_CODE),
            imports=re.findall(r"\(Val _root_\.Perennial\.(\S+)\.initialize'\)", body))
    return out


def instances(proof='Proof/'):
    """Where each package's `IsPkgInit` instance is (first in path order) and its fact (in the
    proofs under `proof`: `Proof/`, or a part's `<root>/Proof/`)."""
    loc = {}
    for f in sorted(glob.glob(proof + '**/*.lean', recursive=True)):
        t = open(f).read()
        for m in re.finditer(r"IsPkgInit \(IProp GF\) pkg_id\.(\S+?) :=\s*\n?\s*define_is_pkg_init\s+(\S+)", t):
            loc.setdefault(m.group(1).replace('«attribute»', 'attribute'), []).append(
                (f[len(proof):-len('.lean')], m.group(2)))
    return loc


inv = inventory()
inst = instances()
# (prom-registry, route (b), Option 4, 2026-11-22) Packages whose `IsPkgInit` instance is hand-written (not
# `define_is_pkg_init X`, which `instances()` finds): its module and fact. prometheus's fact takes a
# parameter (`IsPkgInitParam`, the run's registry ghost name `PromRegGS`).
INST_HAND = {'github_com.prometheus.client_golang.prometheus':
             ('github_com/prometheus/client_golang/prometheus/PkgInit', 'promInit')}
for _p, _m in INST_HAND.items():
    inst.setdefault(_p, [_m])
# The section variable of the parameter, in every generated file whose closure has prometheus (its
# `vars`/`table_vars`): the initializers' and tables' well-formedness instances take it.
PROMREG_VAR = '[promreg_gs : EtcdGrove.prometheus.PromRegGS GF]'
# (net-swap, etcd-dist D2, 2026-11-22) the main tree's `net` is the part `Net/`'s translation (over the
# net extension; `etc/goose.py`'s `net=Net`), with its `IsPkgInit` instance in `Net/Proof/net/Base.lean`
# (`isInit`); its `Init.lean` is generated here over the main tree's imports (`Net/`'s own imports the
# part's copies of `os`'s initializers). `@` marks a full module name.
inv['net'] = inventory('Net/Code')['net']
inst['net'] = [('@Net.Proof.net.Base', 'isInit')]
# (#37 stage S3, 2026-11-23) the protobuf model's methods in walpb (`pbmodel_gen.go`, `etc/goose.py`'s
# overlay) call `models.lab/pbcodec`, the part `Net/`'s translation (`models.lab=Net`), with its
# `IsPkgInit` instance in `Net/Proof/models_lab/pbcodec/Base.lean` (`True`); its `Init.lean` is
# generated here over the main tree's imports, as `net`'s.
inv['models_lab.pbcodec'] = inventory('Net/Code')['models_lab.pbcodec']
inst['models_lab.pbcodec'] = [('@Net.Proof.models_lab.pbcodec.Base', 'iprop(True)')]
# (2026-12-28) so do the text methods (`pbtext_gen.go`, pbtext_roots) `models.lab/pbtext`
inv['models_lab.pbtext'] = inventory('Net/Code')['models_lab.pbtext']
inst['models_lab.pbtext'] = [('@Net.Proof.models_lab.pbtext.Base', 'iprop(True)')]
# (#24 J3, 2026-11-23) the encoding/json model's same-package methods in membership
# (`json_model_gen.go`, `etc/goose.py`'s overlay) call `models.lab/jsoncodec`, the part `Net/`'s
# translation (`models.lab=Net`), with its `IsPkgInit` instance in
# `Net/Proof/models_lab/jsoncodec/Base.lean` (`True`); its main-tree `Init.lean` is generated here
# over the main tree's imports, as `net`'s (and as #37's `models_lab.pbcodec`).
inv['models_lab.jsoncodec'] = inventory('Net/Code')['models_lab.jsoncodec']
inst['models_lab.jsoncodec'] = [('@Net.Proof.models_lab.jsoncodec.Base', 'iprop(True)')]
# (etcd-dist D2, 2026-11-24) etcd_safe's client machines call `examples/lib/remote`, the part `Net/`'s
# translation, with its `IsPkgInit` instance in `Net/`'s `Base.lean` (`True`); its main-tree `Init.lean` is
# generated here over the main tree's imports (Net's own imports the part's copies), as `net`'s.
inv['github_com.mit_pdos.etcd_grove.examples.lib.remote'] = \
    inventory('Net/Code')['github_com.mit_pdos.etcd_grove.examples.lib.remote']
inst['github_com.mit_pdos.etcd_grove.examples.lib.remote'] = \
    [('@Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Base', 'iprop(True)')]
# (2026-12-03) bbolt's network workload (`examples/bbolt/netscw`, a main-tree package) calls
# `examples/lib/scw`, the part `Net/`'s translation, with its `IsPkgInit` instance in `Net/`'s
# `Base.lean` (`True`); its main-tree `Init.lean` is generated here over the main tree's imports, as
# remote's.
inv['github_com.mit_pdos.etcd_grove.examples.lib.scw'] = \
    inventory('Net/Code')['github_com.mit_pdos.etcd_grove.examples.lib.scw']
inst['github_com.mit_pdos.etcd_grove.examples.lib.scw'] = \
    [('@Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.Base', 'iprop(True)')]

# Per-package configuration of the packages with facts or translated initializers.
SPECIAL = {}

# (prove-errinits, 2026-11-19) translated `errors.New` / verb-less `fmt.Errorf` package variables:
# the steps of the initializer of `x`, Perennial's `errors.wp_New_errorString` (`%x<x> #M<x>`) or, with
# the message cell, `EtcdGrove.errors.New.wp_proofErrorStringCell` (`%x<x> ⟨#M<x>, #C<x>⟩`); a `fmt.Errorf`
# without `%` goes through `EtcdGrove.fmt.wp_Errorf_noPct` (Perennial's `fmt.wp_Errorf`: Go's `Errorf`
# without verbs returns `errors.New(format)`; fmtmodel, 2026-11-20: until then it unfolded the model).
NEWVAR_IMPORTS = ['Perennial.Proof.errors.NewVar']
NEWVAR_CELL_IMPORTS = ['Proof.errors.NewVarCell']

def newvar_steps(x, cell=False, errorf=None):
    # `errorf`: the format of a `fmt.Errorf(format)` call (no argument); the step into `Errorf`'s
    # model is true of Go only for a format without `%` (no verb, so no `%w`: Go's `Errorf` returns
    # `errors.New(format)`, as the model does; `etc/errorf-wrap-check.py`)
    if errorf is not None:
        assert '%' not in errorf, (x, errorf)
    if errorf is not None:
        # (fmtmodel, 2026-11-20) through Perennial's `fmt.wp_Errorf` (`EtcdGrove.fmt.wp_Errorf_noPct`)
        pat = f'⟨#M{x}, #C{x}⟩' if cell else f'⟨#M{x}, -⟩'
        return ['try wp_auto',
                f'-- `fmt.Errorf({json.dumps(errorf)})`: no verb, Go returns `errors.New` of the format',
                f'wp_apply (EtcdGrove.fmt.wp_Errorf_noPct _ _ (by decide)) $$ [] as %x{x} {pat}',
                '· iframe #; iapply ownSlice_nil']
    pre = ['try wp_auto']
    if cell:
        return pre + [f'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %x{x} ⟨#M{x}, #C{x}⟩']
    return pre + [f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨#_, #M{x}⟩']

def newvars_cfg(cfg, names, cell=False, errorf={}):
    """Add the translated `errors.New` variables `names` to the package config `cfg` (those in
    `errorf`, a map to their formats, are `fmt.Errorf` calls without arguments or `%`)."""
    cfg.setdefault('alloc_types', {}).update({x: 'GoInterface' for x in names})
    cfg.setdefault('before', {}).update(
        {x: newvar_steps(x, cell, errorf.get(x)) for x in names})
    imps = cfg.setdefault('imports', [])
    imps += [m for m in NEWVAR_IMPORTS + (NEWVAR_CELL_IMPORTS if cell else []) +
             (['Proof.fmt.OutLemmas'] if errorf else []) if m not in imps]
    return cfg


def opaque_initfn_cfg(cfg, p, what, why, x='init.«0»', tc=None):
    """(#94, 2026-12-15) The package config `cfg` of package `p` gets its trusted `init` function `x`
    (goose `trusted`) whose `TrustedCode` model is the `opaque` body `x.impl`, instance-independent,
    to which goose's `Assumptions` pin the function table (`FuncUnfold`): the trust-boundary axiom
    `init_<k>_implOk` about that body (it returns) and its witness theorem. `what` is the Go code
    (for the doc), `why` why it returns; `tc` the `TrustedCode` file (default the main tree's)."""
    k = x[len('init.«'):-1]
    name = f'init_{k}_implOk'
    tc = tc or 'TrustedCode/' + p.replace('.«', '/').replace('».', '/').replace('.', '/') + '.lean'
    cfg.setdefault('opaque_initfn', {})[x] = dict(
        name=name,
        doc=f'''/-- **The trust boundary: `{p}`'s `init` (`{x}`) returns.** Its body is the
`opaque` `{x}.impl` (`{tc}`: {what}, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`{x}_unfold`).
{why} The axiom mentions no table entry, so no instance can refute it by binding `{x}` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `{name}_witness` is its model. -/''',
        witness='λ: <>, #()',
        witness_proof=['wp_start', 'iapply HΦ', 'itrivial'])
    return cfg

def opaque_varinit_cfg(cfg, p, x, what, why):
    """(#94, 2026-12-15) The package config `cfg` of package `p` gets its trusted variable `x` (goose
    `trusted`) whose initializer's `TrustedCode` model is the `opaque` body `x.init`, instance-independent
    and called directly by `initialize'` (no function-table entry, so nothing for `Assumptions` to pin):
    the trust-boundary axiom `<x>_initOk` about that body (it returns) and its witness theorem. `what`
    is the Go code (for the doc), `why` why it returns."""
    name = f'{x}_initOk'
    tc = 'TrustedCode/' + p.replace('.«', '/').replace('».', '/').replace('.', '/') + '.lean'
    cfg.setdefault('opaque_varinit', {})[x] = dict(
        name=name,
        doc=f'''/-- **The trust boundary: `{p}`'s variable `{x}`'s initializer returns.** Its body is the
`opaque` `{x}.init` (`{tc}`: {what}, untranslated), an uninterpreted constant the same in every
semantics instance, which `initialize'` calls directly (no function-table entry). {why}
`{name}_witness` is its model. (Until 2026-12-15 one axiom, `opaqueInitsOk`, listed the package's
untranslated initializers, goose's names-only `opaque`s: etcd-grove#94.) -/''',
        witness='λ: <>, #()',
        witness_proof=['wp_start', 'iapply HΦ', 'itrivial'])
    return cfg

_ETCD_ERRMSGS = dict(ErrUnknownMethod="etcdserver: unknown method",
        ErrStopped="etcdserver: server stopped",
        ErrCanceled="etcdserver: request cancelled",
        ErrTimeout="etcdserver: request timed out",
        ErrTimeoutDueToLeaderFail="etcdserver: request timed out, possibly due to previous leader failure",
        ErrTimeoutDueToConnectionLost="etcdserver: request timed out, possibly due to connection lost",
        ErrTimeoutLeaderTransfer="etcdserver: request timed out, leader transfer took too long",
        ErrTimeoutWaitAppliedIndex="etcdserver: request timed out, waiting for the applied index took too long",
        ErrLeaderChanged="etcdserver: leader changed",
        ErrNotEnoughStartedMembers="etcdserver: re-configuration failed due to not enough started members",
        ErrLearnerNotReady="etcdserver: can only promote a learner member which is in sync with leader",
        ErrNoLeader="etcdserver: no leader",
        ErrNotLeader="etcdserver: not leader",
        ErrRequestTooLarge="etcdserver: request is too large",
        ErrNoSpace="etcdserver: no space",
        ErrTooManyRequests="etcdserver: too many requests",
        ErrUnhealthy="etcdserver: unhealthy cluster",
        ErrCorrupt="etcdserver: corrupt cluster",
        ErrBadLeaderTransferee="etcdserver: bad leader transferee",
        ErrClusterVersionUnavailable="etcdserver: cluster version not found during downgrade",
        ErrWrongDowngradeVersionFormat="etcdserver: wrong downgrade target version format",
        ErrKeyNotFound="etcdserver: key not found")
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.errors'] = newvars_cfg(dict(
    doc='''Its fact (`errorsInit`, `errors/Base.lean`): `ErrNoSpace` holds a pointer error. Its
initializer allocates its variables and runs their translated initializers, `errors.New` calls
(`errors.go`; until 2026-11-19 the trust-boundary axiom `errorsNewVarsInit`).''',
    finish=['ipersist HErrNoSpace', 'iframe Hown', 'imodintro', 'isplitr',
            '· ipureintro', '  exact isPanic_intoVal _', 'is_pkg_init_finish', 'try (isplitl []; · (imodintro; itrivial))', 'imodintro', 'iexists _',
            'iframe HErrNoSpace', 'ipureintro', 'exact ⟨_, _, rfl, rfl⟩'],
), list(_ETCD_ERRMSGS), cell=True)


def raft_subpath(seg, tag):
    """(2026-10-24, rafthttp stage 6d) `X = path.Join(RaftPrefix, seg)` (`http.go`): the slice
    literal, `path.Join`'s proof (over `path.Clean`'s and `lazybuf`'s), its model's value."""
    es = f'[go!"/raft", go!"{seg}"]'
    return ['try wp_auto',
            f'wp_apply (wp_slice_literal (l := {es})); isplitr; (· ipureintro; rfl); iintro %pj{tag} ⟨Sj{tag}, -⟩',
            'try wp_auto',
            'wp_apply (EtcdGrove.path.Join.wp_proof (EtcdGrove.path.Clean.wp_proof '
            'EtcdGrove.path.lazybuf.index.wp_proof EtcdGrove.path.lazybuf.append.wp_proof '
            f'EtcdGrove.path.lazybuf.string.wp_proof)) _ {es} _ (by decide) $$ [$Sj{tag}] as %rj{tag} ⟨%Hj{tag}, -⟩',
            f'subst Hj{tag}',
            f'rw [show EtcdGrove.path.joinModel {es} = go!"/raft/{seg}" from by decide]',
            'try wp_auto']

SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'] = dict(
    doc='''Its fact (`rafthttpInit`, `etcdserver/BaseApply.lean`): `ErrExceedSizeLimit` holds a non-nil
error, `linkHeartbeatMessage` a heartbeat message without unknown fields, read-only for good. Its
initializer runs its variables' initializers: (prove-errinits, 2026-11-19) its errors' are translated,
`errors.New` calls and verb-less `fmt.Errorf` calls (`msg_codec.go`, `http.go`, `peer.go`,
`stream.go`; `fmt.Errorf`'s trusted model is `errors.New(format)`), until then the trust-boundary axiom
`errorsNewVarsInit`; (prove-misc, 2026-11-20) `linkHeartbeatSize = proto.Size(&linkHeartbeatMessage)`
(`stream.go`) is translated, over `proto.SizePb`'s spec at the registered `raftpb.Message` (until then
the trust-boundary axiom `linkHeartbeatSize_init`).
(const-inits, 2026-11-19) The timeouts and intervals (`snapResponseReadTimeout`, `ConnWriteTimeout`,
`proberInterval`, `statusMonitoringInterval`, `statusErrorInterval`), `errMemberNotFound`
(`fmt.Errorf`, its proof) and `supportedStream` (a map literal of slice literals) are translated
and set (until then the trust-boundary axioms `<X>_init` and `opaqueInitsOk`).
`RaftPrefix` (`"/raft"`), its subpaths `ProbingPrefix`, `RaftStreamPrefix` and `RaftSnapshotPrefix`
(`path.Join`, proved), `ConnReadTimeout` (`DefaultConnReadTimeout`, five seconds), `readBytesLimit`
(512 MiB) and (raft-entsize, route H1, 2026-11-10) `linkHeartbeatMessage`
(`raftpb.Message{Type: raftpb.MsgHeartbeat.Enum()}`, `stream.go`: `Enum`'s proof inlined, the
literal frozen by `hbMsg_init`) are translated and set. (metric-vecs, 2026-11-19) So are its metric
vectors (`metrics.go`: `sentBytes`, `activePeers`, `rttSec`, the snapshot metrics, ...), over
prometheus's `New<Kind>Vec` specs, each with its label names (`vecLabels`; until then the
trust-boundary axioms `<X>_init`).''',
    alloc_types={'RaftPrefix': 'GoString', 'ConnReadTimeout': 'w64', 'readBytesLimit': 'w64',
                 'ProbingPrefix': 'GoString', 'RaftStreamPrefix': 'GoString',
                 'RaftSnapshotPrefix': 'GoString',
                 'linkHeartbeatMessage': '_root_.Perennial.go_etcd_io.raft.v3.raftpb.Message',
                 'snapResponseReadTimeout': 'w64', 'errMemberNotFound': 'GoInterface',
                 'ConnWriteTimeout': 'w64', 'proberInterval': 'w64', 'statusMonitoringInterval': 'w64',
                 'statusErrorInterval': 'w64', 'supportedStream': 'Loc', 'linkHeartbeatSize': 'w64'},
    # `ConnReadTimeout = DefaultConnReadTimeout`: the constant's value, for the store to step;
    # (2026-10-24, rafthttp stage 6d) the three subpaths of `RaftPrefix`: `path.Join` (proved)
    before={'ConnReadTimeout': ['simp only [DefaultConnReadTimeout]', 'try wp_auto'],
            'ConnWriteTimeout': ['simp only [DefaultConnWriteTimeout]', 'try wp_auto'],
            'ProbingPrefix': raft_subpath('probing', 'P'),
            'RaftStreamPrefix': raft_subpath('stream', 'S'),
            'RaftSnapshotPrefix': raft_subpath('snapshot', 'N'),
            # (const-inits, 2026-11-19) the stream types each version supports (`stream.go`): a
            # `map[string][]streamType` literal of 13 slice literals, each slice made then inserted
            'supportedStream': ['try wp_auto',
                'wp_apply (wp_map_make1 (K := GoString) (V := GoSlice) go.string (go.GoType.SliceType streamType.ty)) as %mss Hss',
                'try wp_auto'] + [l for i in range(13) for l in [
                f'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sss{i} ⟨Sss{i}, -⟩',
                'try wp_auto',
                'wp_apply (wp_mapInsert (K := GoString) (V := GoSlice) go.string) $$ Hss as Hss', 'try wp_auto']],
            # (const-inits, 2026-11-19) `errMemberNotFound = fmt.Errorf("member not found")`, translated
            'errMemberNotFound': ['wp_apply (_root_.Perennial.fmt.wp_Errorf_argsWf go!"member not found" slice.nil [] _root_.Perennial.fmt.ArgsWf.nil) $$ [] as %emnf -',
                                  '· iframe #; iapply ownSlice_nil', 'try wp_auto'],
            # (raft-entsize, route H1, 2026-11-10) `Message{Type: MsgHeartbeat.Enum()}`, translated:
            # `Enum`'s proof, the literal stored, frozen at its content `hbC` (`hbMsg_init`)
            'linkHeartbeatMessage': ['try wp_auto',
                'haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩',
                'wp_apply (show EtcdGrove.raftpb.MessageType.Enum.spec (GF := GF) (hG := hG) from by '
                'intro x; wp_start; wp_auto; iapply HΦ; iframe) (W32 8) as %phb Hphb',
                'try wp_auto',
                'imod (EtcdGrove.hbMsg_init _ _ ⊤) $$ [HlinkHeartbeatMessage Hphb] with #HlinkHeartbeatMessage',
                '· iframe HlinkHeartbeatMessage Hphb'],
            # (prove-misc, 2026-11-20) `proto.Size(&linkHeartbeatMessage)`: `SizePb` at `raftpb.Message`'s instance
            # and its proved `PbCodecOk` (#37 S5; until then the registration), the heartbeat read-only at a content of bounded size (`hbMsg_msgRoC`)
            'linkHeartbeatSize': ['try wp_auto',
                'icases (EtcdGrove.hbMsg_msgRoC _) $$ [HlinkHeartbeatMessage] with ⟨%chb, #Hchb, %Hchb⟩',
                '· iexact HlinkHeartbeatMessage',
                'have wpShb := EtcdGrove.proto.SizePb.wp_proof (GF := GF) (hG := hG) EtcdGrove.pbMessageC EtcdGrove.pbMessageC_codecOk_linked (globalAddr linkHeartbeatMessage) chb',
                'simp only [EtcdGrove.pbMessageC_ty, EtcdGrove.pbMessageC_roC, EtcdGrove.pbMessageC_size] at wpShb',
                'wp_apply wpShb $$ [$Hchb] as %nlinkHeartbeatSize %HnlinkHeartbeatSize',
                'have BlinkHeartbeatSize : 0 ≤ sint.Z nlinkHeartbeatSize ∧ sint.Z nlinkHeartbeatSize < 2 ^ 50 := by',
                '  have hlt := EtcdGrove.msgSize_lt_of_ok chb Hchb.2.2.2',
                '  have he := HnlinkHeartbeatSize (by omega)',
                '  omega',
                'try wp_auto']},
    # (const-inits, 2026-11-19) a lookup in a map literal finds one of its values
    pre=['/-- A lookup in `<[k := v]> m` finds `v` or one of `m`\'s values. -/',
         'theorem EtcdGrove.lookup_insert_some {K V : Type} [DecidableEq K] (m : GMap K V) (k k\' : K) (v w : V)',
         '    (h : (<[k := v]> m) !! k\' = some w) : w = v ∨ m !! k\' = some w := by',
         '  rw [GMap.lookup_insert_eq_iff] at h',
         '  by_cases hk : k = k\' <;> simp [hk] at h <;> simp [h]', ''],
    imports=['Proof.path.Join', 'Proof.path.Clean', 'Proof.path.lazybuf__index',
             'Proof.path.lazybuf__append', 'Proof.path.lazybuf__string',
             'Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum',
             'Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MsgAppV2',
             'Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PerTypeMessage',
             'Proof.google_golang_org.protobuf.proto.SizePb',
             'Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PbMessageCodecOkLinked'],
    finish=['ipersist HErrExceedSizeLimit', 'ipersist HerrIncompatibleVersion',
            'ipersist HErrClusterIDMismatch', 'ipersist HerrStopped', 'ipersist HerrMemberRemoved',
            'ipersist HRaftPrefix', 'ipersist HProbingPrefix', 'ipersist HRaftStreamPrefix',
            'ipersist HRaftSnapshotPrefix', 
            # (2026-12-24, start-up variables) `main` sets them before it starts: `startCell`
            'imod (EtcdGrove.startCell_alloc ⊤ _ _) $$ HConnReadTimeout with #HConnReadTimeout',
            'imod (EtcdGrove.startCell_alloc ⊤ _ _) $$ HConnWriteTimeout with #HConnWriteTimeout',
            'ipersist HlinkHeartbeatSize',
            'ipersist HreadBytesLimit', 'ipersist HerrUnsupportedStreamType', 'ipersist HerrReceivesStopped',
            'ipersist HsupportedStream', 'ipersist HsnapResponseReadTimeout', 'ipersist HerrMemberNotFound',
            'ipersist Hss'] + [f'ipersist Sss{i}' for i in range(13)] + [
            'iframe Hown', 'imodintro', 'isplitr',
            '· ipureintro', '  exact isPanic_intoVal _', 'is_pkg_init_finish',
            'try (isplitl []; · (imodintro; itrivial))', 'imodintro', 'isplitr',
            '· simp only [EtcdGrove.errorsNewVar]; iframe #',
            'isplitr', '· iexact HlinkHeartbeatMessage',
            'isplitr', '· iexact HRaftPrefix',
            'isplitr', '· iexact HProbingPrefix', 'isplitr', '· iexact HRaftStreamPrefix',
            'isplitr', '· iexact HRaftSnapshotPrefix',
            'simp only [EtcdGrove.errorsNewVar, EtcdGrove.errVarCells, EtcdGrove.errVarCell]',
            'iframe #',
            # `supportedStream`'s slices: each entry one of the 13 literals
            'isplitl []', '· ipureintro; exact BlinkHeartbeatSize',
            'imodintro', 'iintro %k %sl %Hk',
            'repeat\' (rcases EtcdGrove.lookup_insert_some _ _ _ _ _ Hk with rfl | Hk)',
            'all_goals (first | (iexists _; iassumption) | simp at Hk)'],
)


FIN_PRE = ['iframe Hown', 'imodintro', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
           'is_pkg_init_finish', 'try (isplitl []; · (imodintro; itrivial))', 'imodintro']

# (phase 7 S5, 2026-11-24) net/url's character-class table `table` (`encoding_table.go`), translated:
# an array literal of 86 keyed constants (what `shouldEscape`/`ishex` read, for the ServeMux's
# `EscapedPath`/`PathUnescape`); its value is `encTableList` (`Proof/net/url/Escape.lean`: Go's
# generator's reference functions), by evaluation
# (#85 T0, 2026-12-04) net/http's `ErrUseLastResponse` (`client.go`: `errors.New`), translated: etcd's
# `getClusterFromRemotePeers` returns it from its `CheckRedirect`
SPECIAL['net.http'] = newvars_cfg(dict(
    alloc_types={'DefaultTransport': 'GoInterface'},
    before={'DefaultTransport': ['wp_func_call', 'wp_call', 'wp_auto', 'wp_alloc_anon', 'wp_auto']},
    doc='''Its fact (`httpInit`, `http/Base.lean`): `ErrUseLastResponse` holds its `errors.New` error
(`errorsNewVar`). The package initializes its imports and runs both translated variable
initializers. `ErrUseLastResponse` calls `errors.New`. `DefaultTransport` allocates a dialer, binds its
`DialContext` method via `defaultTransportDialContext`, and stores the new transport. Neither the
dialer nor the proxy callback runs here. Its two trusted `init` functions have
models that are `opaque` bodies, `init.«0».impl` and `init.«1».impl` (`TrustedCode/net/http.lean`), which
the trust-boundary axioms `init_0_implOk` and `init_1_implOk` say return (etcd-grove#94, 2026-12-15; until
then names-only, the trust-boundary axiom `initFuncsOk`).''',
    finish=['ipersist HErrUseLastResponse'] + FIN_PRE + [
            'unfold net.http.httpInit EtcdGrove.errorsNewVar',
            'iexists _', 'iframe HErrUseLastResponse', 'iexact MErrUseLastResponse'],
), ['ErrUseLastResponse'])
# (#94, 2026-12-15) its two `init`s trusted, `opaque` bodies pinned by goose's `Assumptions`: the axioms
# about the bodies, with their witnesses (until then names-only, `initFuncsOk`)
opaque_initfn_cfg(SPECIAL['net.http'], 'net.http',
    '`http2.go`: `http2.LocalAddrContextKey = LocalAddrContextKey; http2.NoBody = NoBody`',
    '''Go runs it at program start, and etcd starts, so it returns without panicking: it stores two
values in `net/http/internal/http2`'s variables (untranslated).''', x='init.«0»')
opaque_initfn_cfg(SPECIAL['net.http'], 'net.http',
    '`servemux121.go`: `if httpmuxgo121.Value() == "1" { use121 = true; httpmuxgo121.IncNonDefault() }`',
    '''Go runs it at program start, and etcd starts, so it returns without panicking: it reads the
`httpmuxgo121` GODEBUG setting (`godebugHttpmuxgo121`, `Proof/net/http/Boundary.lean`) and may set the
names-only `use121` and count a non-default use.''', x='init.«1»')

SPECIAL['net.url'] = dict(
    doc='''Its fact (`urlInit`, `url/PkgInit.lean`): `table` holds `encTableList`, the entries
`gen_encoding_table.go` computes, read-only for good. Its initializer allocates `table`, initializes
`strings` and stores the table's literal (phase 7 S5, 2026-11-24: translated, with `shouldEscape`,
`unescape`, `escape`, `EscapedPath`) and the two settings `godebug.New` makes (#102 item 9, 2026-12-22).''',
    alloc_types={'table': 'GoArray w8 256', 'urlmaxqueryparams': 'Loc', 'urlstrictcolons': 'Loc'},
    before={'table': ['try wp_auto'],
            'urlstrictcolons': ['wp_func_call', 'wp_call', 'wp_auto', 'irename «$r0» => HcolonsSetting'],
            'urlmaxqueryparams': ['wp_func_call', 'wp_call', 'wp_auto', 'irename «$r0» => HmaxSetting']},
    finish=['ipersist Htable', 'ipersist Hurlmaxqueryparams', 'ipersist Hurlstrictcolons', 'ipersist HmaxSetting',
            'ipersist HcolonsSetting'] + FIN_PRE + ['unfold urlInit urlSetting', 'isplitl []',
            '· iexists _; iframe Htable', '  ipureintro', '  set_option maxRecDepth 100000 in decide',
            'isplitl []',
            '· iexists _; iframe Hurlmaxqueryparams; iStructNamed HmaxSetting; iexact name',
            '· iexists _; iframe Hurlstrictcolons; iStructNamed HcolonsSetting; iexact name'],
)


# (real start-up, 2026-12-24) `unique` from its model (models/unique) and `net/netip`'s handles (`net.ParseIP`)
SPECIAL['unique'] = dict(
    doc='''Its fact (`handlesInit`, `unique/PkgInit.lean`): `handles` holds a map for good, protected by
`handlesMu`. Its initializer makes the empty map.''',
    imports=['Perennial.Proof.sync.Link'],
    alloc_types={'handlesMu': 'sync.Mutex', 'handles': 'Loc'},
    before={'handles': ['try wp_auto', 'letI := unique.detailKeys',
                        'wp_apply (wp_map_make1 (K := GoInterface) (V := GoInterface) go.any go.any) as %mref Hm',
                        'try wp_auto']},
    finish=['ipersist Hhandles', 'ihave HI := handlesInv_empty mref $$ Hm',
            'imod _root_.Perennial.sync.init_Mutex (handlesInv mref) ⊤ (globalAddr handlesMu) $$ HhandlesMu [HI] with ⟨%γm, #HM⟩',
            '· inext; iexact HI'] + FIN_PRE + ['unfold handlesInit',
            'iexists mref, γm', 'iframe Hhandles', 'iexact HM'],
)
# `unique.Make(d)` for an `addrDetail`: the model's code run in the initializer (as `godebug.New` in net/url's), as a
# local fact that both variables' initializers apply
NETIP_MAKE = [
    'have hMake : ∀ d : addrDetail, {{ isPkgInit (PROP := IProp GF) pkg_id.unique }}',
    '      (App (Val #(functions unique.Make [addrDetail.ty])) (Val #d))',
    '    {{ (p : Loc), RET #(⟨p⟩ : unique.Handle addrDetail); unique.handleOf p d }} := by',
    '  letI := unique.detailKeys',
    '  intro d',
    '  wp_start as #Hpkg',
    '  ihave #Hi := unique.handlesInit_access $$ Hpkg',
    '  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []',
    '  · iPkgInit',
    '  unfold unique.handlesInit',
    '  icases Hi with ⟨%mref, %γ, #Hh, #Hmu⟩',
    '  try wp_auto',
    '  try wp_auto',
    '  wp_apply wp_with_defer as %defer defer',
    '  try wp_auto',
    '  wp_apply _root_.Perennial.sync.Mutex.wp_Lock _ _ _ $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩',
    '  ihave ⟨%m, Hm, #Hents⟩ := (unique.handlesInv_open mref).1 $$ Hinv',
    '  try wp_auto',
    '  haveI := unique.detailKey_safe (GF := GF) d',
    '  wp_apply wp_map_lookup2 go.any go.any mref m (unique.detailKey d) $$ Hm as Hm',
    '  try wp_auto',
    '  rcases hd : m !! (unique.detailKey d) with _ | v',
    '  · rw [show decide ((none : Option GoInterface).isSome = true) = false from rfl]',
    '    wp_auto',
    '    wp_apply wp_mapInsert go.any mref m (unique.detailKey d) $$ Hm as Hm',
    '    try wp_auto',
    '    irename «$r0» => Hp',
    '    ipersist Hp',
    '    wp_apply _root_.Perennial.sync.Mutex.wp_Unlock γ (globalAddr unique.handlesMu) (unique.handlesInv mref) $$ [$Hsync $Hmu $Hown Hm]',
    '    · iapply (unique.handlesInv_open mref).2',
    '      iexists _',
    '      iframe Hm',
    '      imodintro',
    "      iintro %d' %v %hv",
    "      by_cases he : unique.detailKey d = unique.detailKey d'",
    '      · rw [← he, GMap.lookup_insert] at hv',
    '        cases hv',
    "        have hd' := (unique.detailKey_inj (GF := GF) d d').1 he",
    "        subst hd'",
    '        iexists _',
    '        isplitr',
    '        · ipureintro; rfl',
    '        · unfold unique.handleOf; iexact Hp',
    '      · rw [GMap.lookup_insert_ne _ _ he] at hv',
    "        iapply Hents $$ %d' %v %hv",
    '    try wp_auto',
    '    iapply HΦ',
    '    unfold unique.handleOf; iexact Hp',
    '  · ihave ⟨%p, %hv, #Hp⟩ := Hents $$ %d %v %hd',
    '    subst hv',
    '    simp only [Option.isSome_some, _root_.decide_true, Option.getD_some]',
    '    wp_auto',
    '    wp_apply _root_.Perennial.sync.Mutex.wp_Unlock γ (globalAddr unique.handlesMu) (unique.handlesInv mref) $$ [$Hsync $Hmu $Hown Hm]',
    '    · iapply (unique.handlesInv_open mref).2',
    '      iexists m',
    '      iframe Hm',
    '      iexact Hents',
    '    try wp_auto',
    '    iapply HΦ $$ Hp',
]
SPECIAL['net.netip'] = dict(
    doc='''Its fact (`netipInit`, `netip/PkgInit.lean`): `z0` is the zero handle and `z4` a handle of the IPv4
detail, for good. Its initializer makes the handles of `z4` and `z6noz` (`unique.Make`: the local fact `hMake`,
over `netip/DetailKeys.lean`).''',
    imports=['Proof.net.netip.DetailKeys', 'Perennial.Proof.sync.Link'],
    alloc_types={v: 'unique.Handle addrDetail' for v in ('z0', 'z4', 'z6noz')},
    before={v: (NETIP_MAKE if v == 'z4' else []) + ['try wp_auto', f'wp_apply hMake _ as %p{v} #P{v}', 'try wp_auto']
            for v in ('z4', 'z6noz')},
    finish=['ipersist Hz0', 'ipersist Hz4'] + FIN_PRE + ['unfold netipInit',
            'isplitl []', '· iexact Hz0', 'iexists _', 'iframe Hz4', 'iexact Pz4'],
)


# (2026-11-19) Kubernetes' conditional authorization (KEP-5681, project k8s-authz)
SPECIAL['k8s_io.apiserver.pkg.authorization.authorizer'] = dict(
    doc='''Its fact (`authorizerInit`, `authorizer/Base.lean`): `ErrorConditionEvaluationNotSupported`
holds some error, read-only for good. Its initializer allocates it, initializes its imports and runs
its translated initializers: the interface assertions `var _ Condition = GenericCondition{}` and
`var _ Authorizer = AuthorizerFunc(nil)` (conversions to interfaces) and `errors.New(...)`
(Perennial's `errors.wp_New`, `interfaces.go`).''',
    imports=['Perennial.Proof.errors.Link'],
    alloc_types={'ErrorConditionEvaluationNotSupported': 'GoInterface'},
    before={'$end': ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New as %xE -',
                     'try wp_auto']},
    finish=['ipersist HErrorConditionEvaluationNotSupported'] + FIN_PRE[:6] +
           ['imodintro', 'unfold authorizerInit',
            'iexists _; iexact HErrorConditionEvaluationNotSupported'],
)
# (prove-k8s4, 2026-11-21) apimachinery's `fields`: its two variables with their initializers
SPECIAL['k8s_io.apimachinery.pkg.fields'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variables, initializes its imports and runs their
translated initializers (`selector.go`): `valueEscaper = strings.NewReplacer(...)` of three pairs
(Perennial's `strings.wp_NewReplacer`, translated since Perennial 60800ea5e) and `termOperators`, a slice
literal of the operator constants (prove-k8s4, 2026-11-21; until then the trust-boundary axiom
`opaqueInitsOk`).''',
    alloc_types={'valueEscaper': 'Loc', 'termOperators': 'GoSlice'},
    before={'$end': ['try wp_auto',
        'wp_apply (wp_slice_literal (l := [go!"\\\\", go!"\\\\\\\\", go!",", go!"\\\\,", go!"=", go!"\\\\="]));'
        ' isplitr; (· ipureintro; rfl); iintro %pEsc ⟨SEsc, -⟩',
        'try wp_auto',
        'wp_apply (_root_.Perennial.strings.wp_NewReplacer _',
        '    [go!"\\\\", go!"\\\\\\\\", go!",", go!"\\\\,", go!"=", go!"\\\\="] _ (by decide)) $$ [SEsc] as %r ⟨-, -⟩',
        '· iframe SEsc',
        'try wp_auto',
        'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %pOps ⟨-, -⟩',
        'try wp_auto']},
)
# (2026-11-19) apimachinery's `util/validation/field` (names only but `NewPath`,
# `ErrorList.ToAggregate` and `(*Error).Error`'s code, translated with bodies)
SPECIAL['k8s_io.apimachinery.pkg.util.validation.field'] = dict(
    doc='''Its fact (`fieldInit`, `storage/etcd3/Base.lean`): `omitValue`'s address is not `nil`
(`(*Error).ErrorBody` loads it). Its initializer allocates it (the allocation gives its points-to,
hence the address), initializes its imports, and runs its translated initializers: `omitValue`'s
(`OmitValueType{}`, `errors.go`) and `var _ error = &Error{}` (an allocation; prove-smallinits,
2026-11-20: until then `opaqueInitsOk`).''',
    alloc_types={'omitValue': 'k8s_io.apimachinery.pkg.util.validation.field.OmitValueType'},
    before={'$end': ['try wp_auto', 'repeat (wp_alloc_anon; try wp_auto)']},
    finish=['ihave %Hnn := typedPointsto_not_null _ _ _ $$ HomitValue'] + FIN_PRE[:6] +
           ['try (imodintro; ipureintro; exact Hnn)'],
)
SPECIAL['k8s_io.apiserver.pkg.authorization.union'] = dict(
    doc='''Its fact is `True`. Its initializer initializes its imports and runs its translated
initializer, the interface assertion `var _ = authorizer.Authorizer(unionAuthzHandler{})` (a
conversion to an interface, `union.go`).''',
    before={'$end': ['try wp_auto']},
)

# bbolt (project bbolt, translated with bodies, 2026-11-03; facts in
# `Proof/go_etcd_io/bbolt/PkgInit.lean`)
_BBOLT_ERRS = ['ErrDatabaseNotOpen', 'ErrInvalid', 'ErrInvalidMapping', 'ErrVersionMismatch', 'ErrChecksum', 'ErrTimeout', 'ErrTxNotWritable', 'ErrTxClosed', 'ErrDatabaseReadOnly', 'ErrFreePagesNotLoaded', 'ErrBucketNotFound', 'ErrBucketExists', 'ErrBucketNameRequired', 'ErrKeyRequired', 'ErrKeyTooLarge', 'ErrValueTooLarge', 'ErrMaxSizeReached', 'ErrIncompatibleValue', 'ErrSameBuckets', 'ErrDifferentDB']
_BBOLT_VARS = [x for x in _BBOLT_ERRS if x != 'ErrBucketNotFound']
# (maintainer 16) `bboltErrorsVars` ends with `ErrBucketNotFound`'s `bboltErrVar` (its `fmtErrorOk`,
# for `DeleteBucket`'s deferred log line)
_BBOLT_VARSX = _BBOLT_VARS + ['ErrBucketNotFound']
SPECIAL['go_etcd_io.bbolt.errors'] = dict(
    doc='''Its fact (`bboltErrorsInit`, `Proof/go_etcd_io/bbolt/PkgInit.lean`): `ErrBucketNotFound`
holds an `errors.New` error, a leaf pointer error without an `Is` method
(`EtcdGrove.ErrorStringLeaf`, of the method set goose emits). Its initializer allocates its
variables and runs their translated initializers, `errors.New` calls (`errors/errors.go`;
Perennial's `errors.wp_New_errorString`); the other variables' errors are `*errorString` pointer errors and
`fmtErrorOk` (`EtcdGrove.errorString_fmtErrorOk`, `Proof/errors/ErrorStringOk.lean`).''',
    imports=['Perennial.Proof.errors.NewVar', 'Proof.errors.NewVar', 'Proof.errors.ErrorStringOk'],
    alloc_types={x: 'GoInterface' for x in _BBOLT_ERRS},
    vars=['[_root_.Perennial.errors.Assumptions]'],
    before=dict({x: ['try wp_auto', f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨#_, #M{x}⟩']
                 for x in _BBOLT_ERRS}, **{'$end': ['try wp_auto']}),
    finish=[f'ipersist H{x}' for x in _BBOLT_ERRS] + FIN_PRE + ['iexists _', 'iframe HErrBucketNotFound',
            'isplitr', '· ipureintro',
            '  exact ⟨⟨_, _, rfl, rfl⟩, EtcdGrove.ErrorStringLeaf.leaf _, EtcdGrove.ErrorStringLeaf.noIs⟩',
            'unfold go_etcd_io.bbolt.errors.bboltErrorsVars go_etcd_io.bbolt.errors.bboltErrVar'] +
           # (batch 30) each other variable: an `errors.New` pointer error, `fmtErrorOk` by
           # `EtcdGrove.errorString_fmtErrorOk` of its method spec `M{x}`
           [l for x in _BBOLT_VARSX[:-1] for l in ['isplitr', f'· iexists _; iframe H{x}; isplitr',
                                                   '  · ipureintro; exact ⟨⟨_, _, rfl, rfl⟩, rfl⟩',
                                                   f'  iapply EtcdGrove.errorString_fmtErrorOk; iexact M{x}']] +
           [f'iexists _; iframe H{_BBOLT_VARSX[-1]}; isplitr', '· ipureintro; exact ⟨⟨_, _, rfl, rfl⟩, rfl⟩',
            f'iapply EtcdGrove.errorString_fmtErrorOk; iexact M{_BBOLT_VARSX[-1]}'],
)

SPECIAL['go_etcd_io.bbolt.internal.common'] = dict(
    doc='''Its fact (`bboltCommonInit`, `Proof/go_etcd_io/bbolt/PkgInit.lean`): `DefaultPageSize` holds
4096, for good. Its initializer allocates `DefaultPageSize`, initializes its imports and
runs its translated initializer, `DefaultPageSize = os.Getpagesize()` (`types.go`), whose callee is
names-only in Perennial: the trust-boundary axiom `os.Getpagesize.wp_proof` (4096 on linux/amd64).''',
    imports=['Proof.os.Getpagesize'],
    alloc_types={'DefaultPageSize': 'w64'},
    before={'DefaultPageSize': ['try wp_auto', 'wp_apply EtcdGrove.os.Getpagesize.wp_proof'],
            '$end': ['try wp_auto']},
    finish=['ipersist HDefaultPageSize'] + FIN_PRE[:6]
)

# the deprecated aliases of bbolt's root package (`errors.go`)
_BBOLT_ROOT_ERRS = ['ErrDatabaseNotOpen', 'ErrInvalid', 'ErrInvalidMapping', 'ErrVersionMismatch',
                    'ErrChecksum', 'ErrTimeout', 'ErrTxNotWritable', 'ErrTxClosed',
                    'ErrDatabaseReadOnly', 'ErrFreePagesNotLoaded', 'ErrBucketNotFound',
                    'ErrBucketExists', 'ErrBucketNameRequired', 'ErrKeyRequired', 'ErrKeyTooLarge',
                    'ErrValueTooLarge', 'ErrIncompatibleValue']
# (2026-11-04) the trust-boundary assumption that the program runs on linux/amd64: `runtime.GOOS`
# and `runtime.GOARCH` (constants, axiom `val`s of Perennial's names-only `runtime`) are `"linux"`
# and `"amd64"`. Stated here, in
# `runtime`'s initialization, since it is a fact of the platform the program starts on; `runtime`'s
# `IsPkgInit` instance is Perennial's (its fact: `buildVersion` holds some string), so the fact is surfaced through bbolt's, the one
# package that branches on `GOOS` (`Proof/go_etcd_io/bbolt/PkgInit.lean`, `bboltRootInit`).
SPECIAL['runtime'] = dict(
    doc='''Its fact (Perennial's `runtime.isInit`, `Perennial/Proof/runtime/Base.lean`): `buildVersion`,
which `Version` returns, holds some string, read-only for good. Its initializer runs the trusted
model of `buildVersion`'s initialization (Perennial's `TrustedCode/runtime.lean`: it allocates the
variable and stores an arbitrary string, the linker's; Perennial's `runtime.wp_buildVersion_init`,
whose cell is made persistent here), initializes its imports, and runs its nine trusted `init`
functions, whose models are `opaque` bodies, `init.«k».impl` (Perennial's `TrustedCode/runtime.lean`),
which the trust-boundary axioms `init_k_implOk` say return (etcd-grove#94, 2026-12-15, Perennial
`884eceeb2`; until then names-only, the trust-boundary axiom `initFuncsOk`). Its other 94 initialized
variables are skipped (goose `[[skip]]`, Perennial's `Code/runtime.toml`: the runtime's own tables and
state, which no translated code reads), so its initializer does not run them. (Until Perennial
`160fcf12a`, 2026-11-23, its fact was `True` and `buildVersion` untranslated; until 2026-11-27 the
94 were names-only, run as `X.init`s that the trust-boundary axiom `opaqueInitsOk` said return.)

And the trust-boundary assumptions `GOOS_linux` and `GOARCH_amd64`: the program runs on
linux/amd64 (`runtime.GOOS` and `runtime.GOARCH`, constants that goose leaves axiom `val`s, are
`"linux"` and `"amd64"`), as the repository's other platform facts
assume linux/amd64 (`os.Getpagesize` returns 4096, `Spec/os/Getpagesize.lean`; the Linux file
extension `fsExt`). `runtime`'s `IsPkgInit` instance is Perennial's, whose fact says nothing of
`GOOS`/`GOARCH`, so the
packages that read `GOOS`/`GOARCH` state them in their own facts from these axioms (bbolt's root package,
`bboltRootInit`).''',
    # (pin bump 160fcf12a, 2026-11-23) Perennial's trusted model of `buildVersion`'s initialization
    trusted={'buildVersion': ['wp_apply _root_.Perennial.runtime.wp_buildVersion_init as Hbv']},
    # (Perennial 612f4641b) the model stores the fixed `buildVersionValue`
    finish=['ipersist Hbv'] + FIN_PRE[:6],
    pre=['namespace runtime', '',
         '/-- **The trust boundary: the program runs on Linux.** `runtime.GOOS` is the constant',
         '`"linux"` (Go\'s `GOOS` of the build; goose translates `runtime` names-only, so it is an',
         'axiom `val` with no value). Satisfiable: `GOOS` is an uninterpreted constant. -/',
         'axiom GOOS_linux [GooseExts] [GoGlobalContext] :',
         '    _root_.Perennial.runtime.GOOS = #(go!"linux")', '',
         '/-- **The trust boundary: the program runs on amd64.** `runtime.GOARCH` is the constant',
         '`"amd64"` (Go\'s `GOARCH` of the build; an axiom `val` with no value, as `GOOS`). Satisfiable:',
         '`GOARCH` is an uninterpreted constant. -/',
         'axiom GOARCH_amd64 [GooseExts] [GoGlobalContext] :',
         '    _root_.Perennial.runtime.GOARCH = #(go!"amd64")', '',
         # (#94, 2026-12-15) the witnesses the pin gate asks of an axiom over an `opaque` (here goose's
         # `opaque` `val`s `GOOS`, `GOARCH`)
         '/-- **`GOOS_linux` has a model.** The same equation, of the witness value `#(go!"linux")` in',
         'place of the `opaque` `runtime.GOOS`: interpreting the opaque as the witness turns the axiom into',
         'this theorem (etcd-grove#94). -/',
         'theorem GOOS_linux_witness [GooseExts] [GoGlobalContext] :',
         '    (#(go!"linux") : val) = #(go!"linux") := rfl', '',
         '/-- **`GOARCH_amd64` has a model.** The same equation, of the witness value `#(go!"amd64")` in',
         'place of the `opaque` `runtime.GOARCH` (etcd-grove#94). -/',
         'theorem GOARCH_amd64_witness [GooseExts] [GoGlobalContext] :',
         '    (#(go!"amd64") : val) = #(go!"amd64") := rfl', '',
         'end runtime', ''],
)
# (#94, 2026-12-15, Perennial 884eceeb2) its nine `init`s trusted in Perennial (`Code/runtime.toml`), `opaque`
# bodies pinned by goose's `Assumptions`: the axioms about the bodies, with their witnesses, here (Perennial
# proves no `runtime` initializer; until then names-only, `initFuncsOk`)
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    '`arena.go`: checks of the user-arena chunk size against the page and heap-arena sizes (`throw` on a mismatch), then `lockInit(&userArenaState.lock, ...)`',
    "Go runs it at program start, and etcd starts, so it returns without panicking: the checks compare the runtime's own constants (and `physPageSize`, the kernel's page size, which divides the 8 MiB chunk on linux/amd64), and `lockInit` is empty without the `staticlockranking` experiment.", x='init.«0»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    '`cpuflags_amd64.go`: `memmoveBits` set from `cpu.X86.HasAVX`, `HasERMS`, `HasFSRM`',
    'Go runs it at program start, and etcd starts, so it returns without panicking: it reads CPU feature flags and stores to a runtime variable.', x='init.«1»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    '`mgcstack.go`: `panic` unless `stackWorkBuf` and `stackObjectBuf` fit in a `workbuf`',
    "Go runs it at program start, and etcd starts, so it returns without panicking: the sizes are the runtime's own types', checked at every start.", x='init.«2»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    '`mgcwork.go`: `throw` unless `workbufAlloc` is a multiple of `pageSize` and `_WorkbufSize`',
    "Go runs it at program start, and etcd starts, so it returns without panicking: the operands are the runtime's constants.", x='init.«3»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    "`mstats.go`: `throw` unless `memstats.heapStats` is 8-byte aligned and `heapStatsDelta`'s size a multiple of 8",
    "Go runs it at program start, and etcd starts, so it returns without panicking: the layout is the runtime's own, checked at every start.", x='init.«4»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    '`preempt.go`: `asyncPreemptStack` computed from the frame sizes of `asyncPreempt`, `asyncPreempt2` and `xRegRestore`, `throw` if above `stackNosplit`',
    "Go runs it at program start, and etcd starts, so it returns without panicking: the frames are the runtime's own functions', fixed at build time.", x='init.«5»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    "`proc.go`: `internal/runtime/exithook`'s `Gosched`, `Goid` and `Throw` set",
    'Go runs it at program start, and etcd starts, so it returns without panicking: it stores three function values.', x='init.«6»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    '`proc.go`: `go forcegchelper()`',
    'Go runs it at program start, and etcd starts, so it returns without panicking: it starts a goroutine (which parks) and returns.', x='init.«7»')
opaque_initfn_cfg(SPECIAL['runtime'], 'runtime',
    '`signal_unix.go`: `throw` unless `len(sigtable) == _NSIG`',
    "Go runs it at program start, and etcd starts, so it returns without panicking: the table is the runtime's own constant array.", x='init.«8»')
for _c in SPECIAL['runtime']['opaque_initfn'].values():  # (its TrustedCode is Perennial's)
    _c['doc'] = _c['doc'].replace('(`TrustedCode/runtime.lean`', "(Perennial's `TrustedCode/runtime.lean`")

# (2026-11-19) `ErrLength` translated (an `errors.New` call; until then `opaqueInitsOk`)
SPECIAL['encoding.hex'] = dict(
    doc='''Its fact is `True`. Its initializer allocates `ErrLength`, initializes its imports and runs
its translated initializer (`hex.go`: `errors.New("encoding/hex: odd length hex string")`; Perennial's
`errors.wp_New_errorString`).''',
    imports=['Perennial.Proof.errors.NewVar'],
    alloc_types={'ErrLength': 'GoInterface'},
    before={'ErrLength': ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New_errorString as %_ ⟨#_, #_⟩',
                          'try wp_auto']},
    finish=FIN_PRE[:6],
)

SPECIAL['go_etcd_io.bbolt'] = dict(
    doc='''Its fact (`bboltRootInit`, `Proof/go_etcd_io/bbolt/PkgInit.lean`): `runtime.GOOS` is
`"linux"` and `runtime.GOARCH` `"amd64"` (the trust-boundary axioms `runtime.GOOS_linux` and
`runtime.GOARCH_amd64` of `runtime`'s `Init.lean`; bbolt compares `GOOS` with `"windows"` in
`DB.grow`, `DB.mmap` and `DB.allocate`, and its loggers format both). Its initializer allocates its variables, initializes its imports and
runs their translated initializers: `trySolo` (an `errors.New` call, `db.go`; Perennial's
`errors.wp_New_errorString`), the deprecated aliases of
`errors`' variables (loads of them), `discardLogger` (`&nopLogger{}`, the fork's no-op logger,
which the fact records: a `*nopLogger`), and `DefaultOptions` (`&Options{...}`, an allocation;
translated since 2026-11-17, `Code/go_etcd_io/bbolt.toml`).''',
    imports=['Perennial.Proof.errors.NewVar'],
    alloc_types=dict({x: 'GoInterface' for x in _BBOLT_ROOT_ERRS}, trySolo='GoInterface',
                     discardLogger='GoInterface', DefaultOptions='Loc'),
    before={'trySolo': ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New_errorString as %xS ⟨#_, #MS⟩'],
            # the deprecated aliases load `errors`' variables: its fact's `bboltErrorsVars`
            'ErrDatabaseNotOpen': ['try wp_auto',
                'ihave #Hev : (go_etcd_io.bbolt.errors.bboltErrorsInit : IProp GF) $$ []',
                '· iapply isPkgInit_access $$ {Hd:go_etcd_io.bbolt.errors}',
                'unfold go_etcd_io.bbolt.errors.bboltErrorsInit go_etcd_io.bbolt.errors.bboltErrorsVars go_etcd_io.bbolt.errors.bboltErrVar',
                'icases Hev with ⟨%_, #HvErrBucketNotFound, %_, ' + ', '.join(f'⟨%v{x}, #Hv{x}, %_, #-⟩' for x in _BBOLT_VARS) + ', -⟩'],
            # `&Options{...}`: a literal of the translated struct, allocated (2026-11-17)
            'DefaultOptions': ['try wp_auto'],
            # `&nopLogger{}`: an allocation (of a zero-size struct), which `wp_auto` leaves
            'discardLogger': ['try wp_auto', 'wp_alloc lg as Hlg', 'try wp_auto'],
            '$end': ['try wp_auto']},
    # (batch 34) the fact's `discardLogger` clause: the store of `&nopLogger{}`, persisted
    finish=['ipersist HdiscardLogger', 'iframe Hown', 'is_pkg_init_finish',
            'isplitr', '· ipureintro; exact isPanic_intoVal _', 'imodintro', 'imodintro', 'isplitr',
            '· ipureintro; exact ⟨runtime.GOOS_linux, runtime.GOARCH_amd64⟩',
            'iexists _', 'iexact HdiscardLogger'],
)

# (2026-11-03) `os` is this repository's (project bboltfs's), for every project: names only (its
# variables' initializers untranslated); until then Perennial's, raft's `Init.lean` by hand.
class _AnyType(dict):
    """`alloc_types` that leaves every variable's type to Lean (`V := _`)."""
    def get(self, k, d=None):
        return '_'


_ALLOC_ANY = _AnyType()

# (#24 J2, 2026-11-23) the encoding/json model's codec registry with its bodies: `codecMu` and
# `codec`, zero (the registry's mutex and its nil `*Codec`), left to the program: a deployment that
# registers a codec takes `codecMu`'s mutex and `codecUnset` (half of `codec` at nil) from its boot,
# as net/rpc's (`Proof/encoding/json/Registry.lean`).
SPECIAL['encoding.json'] = dict(
    doc='''Its fact is `True`. Its initializer allocates the codec registry's variables (`codecMu`, `codec`:
zero) and initializes its imports (`sync`, `io`); a program that registers a codec takes the
registry's mutex and the codec's nil cell from its boot (`Registry.lean`: `codecInv`, `codecUnset`).''',
    alloc_types=_ALLOC_ANY,
)

SPECIAL['os'] = dict(
    doc='''Its fact (`Proof/os/PkgInit.lean`): `Stderr` holds a fixed `*File`, which raft's
initializer loads (`defaultLogger`). `os` is this repository's translation (project bboltfs's): its
initializer initializes its imports and runs its variables' translated initializers (`errors.New`
errors, io/fs's and internal/poll's error variables, `sync.OnceValue`, function values) and the
trusted models of the standard streams' (`TrustedCode/os.lean`: `Stdin`, `Stdout` nothing, `Stderr`
an arbitrary in-range address with no cell, not reserved, `GoPrealloc`), then its translated `init`
function, which calls the trusted model of
`runtime_args` (an arbitrary `[]string`). (Until 2026-11-07 the trust-boundary axioms
`opaqueInitsOk`, `Stderr_init`, `initFuncsOk`; until 2026-11-03, over Perennial's `os`, in raft's
`Init.lean`.)''',
    imports=['Proof.os.Models', 'Perennial.Proof.sync.Link', 'Perennial.Proof.errors.NewVar'],
    alloc_types=_ALLOC_ANY,
    before={'dirBufPool': [
        'ihave #FS : (iprop((∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrInvalid) e DFrac.discard) ∗ (∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrPermission) e DFrac.discard) ∗ (∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrExist) e DFrac.discard) ∗ (∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrNotExist) e DFrac.discard) ∗ (∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrClosed) e DFrac.discard)) : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:io.fs}',
        'icases FS with ⟨⟨%fe1, #F1⟩, ⟨%fe2, #F2⟩, ⟨%fe3, #F3⟩, ⟨%fe4, #F4⟩, ⟨%fe5, #F5⟩⟩',
        'ihave #PL : (iprop((∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.internal.poll.ErrNoDeadline) e DFrac.discard) ∗ (∃ x : Loc, typedPointsto (globalAddr _root_.Perennial.internal.poll.ErrDeadlineExceeded) (interface.mkOk (go.GoType.PointerType _root_.Perennial.internal.poll.DeadlineExceededError.ty) #x) DFrac.discard) ∗ (∃ x : Loc, typedPointsto (globalAddr _root_.Perennial.internal.poll.ErrFileClosing) (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard)) : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:internal.poll}',
        'icases PL with ⟨⟨%pe1, #P1⟩, ⟨%pe2, #P2⟩, ⟨%pe3, #P3⟩⟩',
        'repeat (first',
        '  | wp_apply _root_.Perennial.errors.wp_New_errorString as %_ ⟨#_, #_⟩',
        '  | (wp_func_call; wp_call)',
        '  | (rw [recv_eq_func_mk BAnon BAnon]; wp_auto)',
        '  | wp_auto)']},
    trusted={'Stdin': ['try wp_call'], 'Stdout': ['try wp_call'],
             'Stderr': ['wp_apply wp_Stderr_init as ⟨%stderr, HStderr⟩',
                        'repeat (first',
                        '  | wp_apply _root_.Perennial.errors.wp_New_errorString as %_ ⟨#_, #_⟩',
                        '  | (set_option maxRecDepth 20000 in',
                        '     wp_apply _root_.Perennial.sync.wp_OnceValue as %_ -)',
                        '  | (rw [recv_eq_func_mk BAnon BAnon]; wp_auto)',
                        '  | wp_auto)']},
    after={'init.«0»': [
        'repeat (first',
        '  | wp_apply _root_.Perennial.errors.wp_New_errorString as %_ ⟨#_, #_⟩',
        '  | (set_option maxRecDepth 20000 in wp_apply _root_.Perennial.sync.wp_OnceValue as %_ -)',
        # (featuregate-3, 2026-11-23) named: the fact keeps `Args`' slice, read-only
        '  | (wp_func_call; wp_apply wp_runtime_args_impl as %argsl ⟨%argsxs, Hargs, -⟩)',
        '  | wp_auto)']},
    finish=['ipersist HStderr', 'iframe Hown', 'imodintro', 'isplitr',
            '· ipureintro', '  exact isPanic_intoVal _', 'is_pkg_init_finish'],
)

# (fmt1-errno, 2026-11-24) minibolt (examples/osfs/bboltfs): its three `errors.New` variables, non-nil
SPECIAL['github_com.mit_pdos.etcd_grove.examples.osfs.bboltfs'] = newvars_cfg(dict(
    doc='''Its fact (`bboltfsInit`, `PkgInit.lean`): `errFailed`, `errPageSize` and `errMapTooLarge` hold
non-nil errors, read-only for good. Its initializer allocates its variables (those and `envErrors`, zero),
initializes its imports and runs its variables' translated initializers (`errors.New` calls).''',
    alloc_types={'envErrors': 'w64'},
    finish=['ipersist HerrFailed', 'ipersist HerrPageSize', 'ipersist HerrMapTooLarge'] + FIN_PRE + [
            'unfold bboltfsInit', 'iexists _, _, _', 'iframe HerrFailed HerrPageSize HerrMapTooLarge',
            'ipureintro', 'exact ⟨nofun, nofun, nofun⟩'],
), ['errPageSize', 'errFailed', 'errMapTooLarge'])

# (2026-11-07) this repository's `syscall`, `io/fs`, `internal/poll` and `internal/syscall/unix`
# (project bboltfs's) translate their variables' initializers, as Perennial's (fix-semantics Case
# 33): the steps of Perennial's own proofs (`Perennial/Proof/{syscall,io/fs,internal/poll}/
# initialize.lean`).
SPECIAL['syscall'] = dict(
    doc='''Its fact is `True` (`Proof/syscall/PkgInit.lean`). Its initializer initializes `sync`
and runs its variables' translated initializers (`envs = runtime_envs()`, whose trusted model is an
arbitrary `[]string`; `copyenv = sync.OnceFunc(...)`, constants, a map, `sync.Pool` and `mmapper`
literals), then its `init` function, whose trusted model does nothing (`TrustedCode/syscall.lean`:
the RLIMIT_NOFILE raise, unobservable to what Perennial models).''',
    imports=['Proof.syscall.Models', 'Perennial.Proof.sync.Link'],
    alloc_types=_ALLOC_ANY,
    before={'$inits': [
        'wp_func_call',
        'unfold runtime_envs.impl',
        'wp_apply syscall.wp_arbitraryStrings as %envsl ⟨%xs, Henvsl, Henvscap⟩',
        'set_option maxRecDepth 20000 in',
        'wp_apply _root_.Perennial.sync.wp_OnceFunc as %cpe -',
        'try unfold EAGAIN EINVAL ENOENT',
        'repeat (first',
        '  | (rw [recv_eq_func_mk BAnon BAnon]; wp_auto)',
        '  | wp_auto)',
        'wp_apply wp_map_make1 (K := Loc) (V := GoSlice) as %mref Hm',
        'try wp_auto']},
    heavy=True,
    finish=['ipersist Herrors', 'iframe Hown', 'imodintro', 'isplitr',
            '· ipureintro', '  exact isPanic_intoVal _', 'is_pkg_init_finish',
            # the error table's fact (`errorsOk`): each entry, a literal, within `errnoMsgMax`
            'try imodintro', 'unfold syscall.errorsOk', 'iexists _', 'iframe Herrors', 'ipureintro',
            'dsimp only',
            'repeat (refine syscall.forall_mem_set_of _ _ (by simp [syscall.errnoMsgMax]) ?_)',
            'intro s hs', 'rw [List.eq_of_mem_replicate hs]', 'decide'],
)

SPECIAL['io.fs'] = dict(
    doc='''Its fact (`Proof/os/PkgInit.lean`): its five error variables, which `os`'s initializer
copies, hold some error for good. Its initializer copies internal/oserror's errors into them
(`errInvalid()`, ...) and makes `SkipDir` and `SkipAll` (`errors.New`).''',
    imports=['Perennial.Proof.internal.oserror.Link', 'Perennial.Proof.errors.NewVar'],
    alloc_types=_ALLOC_ANY,
    before={'$end': [
        'ihave #Hos := _root_.Perennial.internal.oserror.isInit_access $$ {Hd:internal.oserror}',
        'icases Hos with ⟨#VIn, #VPe, #VEx, #VNE, #VCl⟩',
        'iunfold _root_.Perennial.errors.newVar at VIn VPe VEx VNE VCl',
        'icases VIn with ⟨%xIn, #OIn, #_, #EIn⟩',
        'icases VPe with ⟨%xPe, #OPe, #_, #EPe⟩',
        'icases VEx with ⟨%xEx, #OEx, #_, #EEx⟩',
        'icases VNE with ⟨%xNE, #ONE, #_, #ENE⟩',
        'icases VCl with ⟨%xCl, #OCl, #_, #ECl⟩',
        'wp_func_call', 'wp_call', 'wp_auto', 'ipersist HErrInvalid',
        'wp_func_call', 'wp_call', 'wp_auto', 'ipersist HErrPermission',
        'wp_func_call', 'wp_call', 'wp_auto', 'ipersist HErrExist',
        'wp_func_call', 'wp_call', 'wp_auto', 'ipersist HErrNotExist',
        'wp_func_call', 'wp_call', 'wp_auto', 'ipersist HErrClosed',
        'wp_apply _root_.Perennial.errors.wp_New_errorString as %xSD ⟨#_, #ESD⟩',
        'wp_apply _root_.Perennial.errors.wp_New_errorString as %xSA ⟨#_, #ESA⟩']},
    finish=['iframe Hown', 'is_pkg_init_finish'],
)

SPECIAL['internal.syscall.unix'] = dict(alloc_types=_ALLOC_ANY)

# (prove-rtsys, 2026-11-27) `internal/runtime/sys`'s variables translated with their bodies (Perennial's
# `Code/internal/runtime/sys.toml`; until then names-only, the trust-boundary axiom `opaqueInitsOk`):
# the two de Bruijn tables (array literals of constants) and `DITSupported` (`false`, `no_dit.go`).
SPECIAL['internal.runtime.sys'] = dict(
    doc='''Its fact is `True` (Perennial's `isPkgInit`). Its initializer allocates its variables and runs
their translated initializers (`intrinsics.go`: the array literals `deBruijn32tab` and `deBruijn64tab`;
`no_dit.go`, off arm64: `DITSupported = false`). (Until 2026-11-27 names-only, with the trust-boundary
axiom `opaqueInitsOk`.)''',
    alloc_types={'deBruijn32tab': 'GoArray w8 32', 'deBruijn64tab': 'GoArray w8 64', 'DITSupported': 'Bool'},
)

# (2026-11-24, rand-retire) `math.rand` is Perennial's (47ec64a9d translates its global generator and
# proves its `wp_initialize'`, fact `isInit`); from 2026-11-23 to then its fact was `True` here and its
# `Init.lean` generated.

# (2026-11-14, the WAL over fsExt: `wal.Create` returns `os.ErrExist`, non-nil) `io/fs` and `os` record
# `ErrExist`'s error non-nil (`Proof/os/PkgInit.lean`; the part `LinuxFs/`'s until 2026-11-15, now the
# main tree's: `SPECIAL['os']`, `SPECIAL['io.fs']` below).
# (2026-11-14, `wal.Exist`'s `errors.Is(err, os.ErrNotExist)`) `os` also records
# `ErrNotExist`'s error (some error, for good).
# (2026-11-14, `WAL.Close` of a nil `dirFile`: the nil-receiver `(*File).Close` returns `os.ErrInvalid`,
# `Spec/os/File__CloseNil.lean`) `os` also records `ErrInvalid`'s error.
_lfs_fs_ex = '(∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrExist) e DFrac.discard)'
# (2026-12-18, `os.IsExist.spec` and `os.CreateTemp.spec`: `syscall.Errno.Is` compares its target with
# internal/oserror's `ErrExist`, `CreateTemp` wraps `os.ErrExist` in its error) `ErrExist`'s error pinned
# internal/oserror's `ErrExist`, an `*errorString` (`errors.New`), its `fmtErrorOk`.
_lfs_fs_ex_nn = ('(∃ x : Loc, typedPointsto (globalAddr '
                 '_root_.Perennial.io.fs.ErrExist) (interface.mkOk (go.GoType.PointerType '
                 '_root_.Perennial.errors.errorString.ty) #x) DFrac.discard ∗ typedPointsto (globalAddr '
                 '_root_.Perennial.internal.oserror.ErrExist) (interface.mkOk (go.GoType.PointerType '
                 '_root_.Perennial.errors.errorString.ty) #x) DFrac.discard ∗ EtcdGrove.fmtErrorOk '
                 '(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x))')
# (2026-11-14, the closed-file `(*os.File).Close` returns `&PathError{"close", name, ErrClosed}`,
# `Spec/os/File__CloseClosed.lean`) `io/fs` and `os` record `ErrClosed`'s error as
# one `fmt` formats (`fmtErrorOk`: internal/oserror's `errors.New`, `errorString_fmtErrorOk`).
# (2026-11-14, `wal-vsnap4`: `ValidSnapshotEntries`' `errors.Is(err, os.ErrNotExist)` on errors with `errIsTerm`,
# a pointer target) `io/fs` and `os` record `ErrNotExist`'s error as an `*errorString`
# (internal/oserror's `errors.New`).
_lfs_fs_ne = '(∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrNotExist) e DFrac.discard)'
# (2026-11-22, `errors.IsPathErrnoNotExist.spec`: `syscall.Errno.Is` compares its target with internal/oserror's
# `ErrNotExist`) and as internal/oserror's `ErrNotExist` error, which they copy.
_lfs_fs_ne_ptr = ('(∃ x : Loc, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrNotExist) (interface.mkOk '
                  '(go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard ∗ '
                  'typedPointsto (globalAddr _root_.Perennial.internal.oserror.ErrNotExist) (interface.mkOk '
                  '(go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard)')
_lfs_fs_cl = '(∃ e : GoInterface, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrClosed) e DFrac.discard)'
# (pinE walerr, 2026-12-16) `ErrClosed`'s error pinned an `*errorString` (internal/oserror's `errors.New`,
# go1.27.3 `io/fs/fs.go:162,168`, `internal/oserror/errors.go:17`), its `fmtErrorOk` of that type
_ES = '(interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x)'
_lfs_fs_cl_ok = (f'(∃ x : Loc, EtcdGrove.fmtErrorOk {_ES} ∗ typedPointsto (globalAddr '
                 f'_root_.Perennial.io.fs.ErrClosed) {_ES} DFrac.discard)')
LFS_IOFS = dict(SPECIAL['io.fs'])
LFS_IOFS['doc'] = SPECIAL['io.fs']['doc'].replace('hold some error for good.',
    'hold some error for good, `ErrExist` internal/oserror\'s (an `*errorString` `fmt` formats), `ErrNotExist` an\n`*errorString`, `ErrClosed` one `fmt` formats.')
LFS_IOFS['imports'] = SPECIAL['io.fs']['imports'] + ['Proof.errors.ErrorStringOk']
# (`is_pkg_init_finish` proves the pure conjunct and frames `ErrClosed`'s `fmtErrorOk`)
# (2026-12-18) `ErrExist`'s and `ErrClosed`'s conjuncts built whole (`xEx`, `xCl` fixed), with no `fmtErrorOk`
# left alone in the context: the finish's framing (`iframe #`) took one's `fmtErrorOk` for the other's
LFS_IOFS['finish'] = ['ihave #HEx : (iprop(∃ x : Loc, typedPointsto (globalAddr _root_.Perennial.io.fs.ErrExist) (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard ∗ typedPointsto (globalAddr _root_.Perennial.internal.oserror.ErrExist) (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard ∗ EtcdGrove.fmtErrorOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x)) : IProp GF) $$ []',
                     '· iexists xEx',
                     '  ihave #HExOk := EtcdGrove.errorString_fmtErrorOk xEx _ $$ EEx',
                     '  iframe #',
                     'ihave #HCl : (iprop(∃ x : Loc, EtcdGrove.fmtErrorOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) ∗ typedPointsto (globalAddr _root_.Perennial.io.fs.ErrClosed) (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard) : IProp GF) $$ []',
                     '· iexists xCl',
                     '  ihave #HClOk := EtcdGrove.errorString_fmtErrorOk xCl _ $$ ECl',
                     '  iframe #'] + SPECIAL['io.fs']['finish']
LFS_OS = dict(SPECIAL['os'])
LFS_OS['doc'] = SPECIAL['os']['doc'].replace("which raft's\ninitializer loads (`defaultLogger`).",
    "which raft's\ninitializer loads (`defaultLogger`), `ErrExist` internal/oserror\'s (an `*errorString` `fmt` formats),\n`ErrNotExist` an `*errorString`, `ErrInvalid` some error, `ErrClosed` one `fmt` formats (io/fs's), `checkWrapErr`\n`false`, `Args` some `[]string`, read-only.")
LFS_OS['before'] = {'dirBufPool': [l.replace(_lfs_fs_ex, _lfs_fs_ex_nn).replace('⟨%fe3, #F3⟩', '⟨%fe3, #F3, #F3x⟩')
                                    .replace(_lfs_fs_cl, _lfs_fs_cl_ok).replace(_lfs_fs_ne, _lfs_fs_ne_ptr).replace('⟨%fe5, #F5⟩', '⟨%fe5, #F5ok, #F5⟩')
                                    .replace('⟨%fe4, #F4⟩', '⟨%fe4, #F4, #F4o⟩')
                                   for l in SPECIAL['os']['before']['dirBufPool']]}
# (2026-11-22, `io.CopyFiles.spec`'s proof: `(*File).wrapErr` of an error reads `checkWrapErr`, a translated
# `var` that only os's tests set) `os` also records `checkWrapErr` false, for good.
# (featuregate-3, 2026-11-23: `flag`'s `init` reads `os.Args[0]`) and `Args`' slice, read-only for good.
LFS_OS['finish'] = ['ipersist HStderr', 'ipersist HErrExist', 'ipersist HErrNotExist', 'ipersist HErrInvalid',
                    'ipersist HErrClosed', 'ipersist HcheckWrapErr',
                    # (2026-12-18) `ErrExist`'s conjunct built whole (`fe3` fixed), as io/fs's
                    'ihave #HEx : (iprop(∃ x : Loc, typedPointsto (globalAddr _root_.Perennial.os.ErrExist) (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard ∗ typedPointsto (globalAddr _root_.Perennial.internal.oserror.ErrExist) (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) DFrac.discard ∗ EtcdGrove.fmtErrorOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x)) : IProp GF) $$ []',
                    '· iexists fe3',
                    '  icases F3x with ⟨#F3o, #F3ok⟩',
                    '  iframe #',
                    # (featuregate-3, 2026-11-23) `Args`' slice, read-only for good (`flag`'s `init`)
                    'ipersist HArgs', 'ipersist Hargs', 'iframe Hown', 'imodintro', 'isplitr',
                    '· ipureintro', '  exact isPanic_intoVal _', 'is_pkg_init_finish']

# (WAL leaf specs, 2026-11-13) the part's bufio, internal/filepathlite and path/filepath: their
# translated `errors.New` variables; fact `True` (`PkgInit.lean`), but bufio's: `ErrBufferFull`'s value (`bufioInit`).
_BUFIO_ERRS = ['ErrInvalidUnreadByte', 'ErrInvalidUnreadRune', 'ErrBufferFull', 'ErrNegativeCount',
               'errNegativeRead', 'errNegativeWrite', 'ErrTooLong', 'ErrNegativeAdvance',
               'ErrAdvanceTooFar', 'ErrBadReadCount', 'ErrFinalToken']
SPECIAL['bufio'] = dict(
    imports=['Perennial.Proof.errors.NewVar'],
    alloc_types=_ALLOC_ANY,
    # (#23, 2026-11-22: keyed `errorRune` until it was skipped, goose `[[skip]]`; it ran last)
    before={'$end': ['try wp_auto'] + [f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{i} ⟨#_, #E{i}⟩'
                     for i in range(len(_BUFIO_ERRS))]},
    doc='''Its fact (`bufioInit`, `bufio/PkgInit.lean`): `ErrBufferFull` holds its `errors.New` error (`errorsNewVar`). Its
initializer initializes its imports, allocates its variables and runs their translated initializers
(`errors.New` calls).''',
    finish=['ipersist HErrBufferFull', 'iframe Hown', 'is_pkg_init_finish',
            'unfold bufioInit EtcdGrove.errorsNewVar', 'isplitr', '· ipureintro; exact isPanic_intoVal _', 'imodintro', 'iexists _', 'iframe HErrBufferFull', 'iexact E2'],
)
# (featuregate-3, 2026-11-23) `flag` (project etcd's, `Code/flag.toml`: featuregate imports it): its
# translated `errors.New` variables and `Usage` (a function literal), then `init.0`, which reads
# `os.Args` (`os`'s fact: some read-only `[]string`) and makes `CommandLine` (`NewFlagSet`, translated);
# fact `True` (`Proof/flag/PkgInit.lean`).
SPECIAL['flag'] = dict(
    doc='''Its fact is `True` (`Proof/flag/PkgInit.lean`). Its initializer initializes its imports, allocates
its variables, runs their translated initializers (`ErrHelp`, `errParse`, `errRange`: `errors.New`;
`Usage`: a function literal) and its translated `init` function, which reads `os.Args` (`os`'s fact:
some `[]string`, read-only) and sets `CommandLine` to `NewFlagSet(os.Args[0], ExitOnError)`, or
`NewFlagSet("", ExitOnError)` when `os.Args` is empty, then its `Usage` field (featuregate-3,
2026-11-23).''',
    imports=['Perennial.Proof.errors.NewVar'],
    alloc_types=_ALLOC_ANY,
    before={'ErrHelp': ['try wp_auto'] + [f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{i} ⟨#_, #E{i}⟩'
                                          for i in range(3)] + ['try wp_auto']},
    after={'init.«0»': [
        'ihave #HA := _root_.Perennial.os.args_of_pkgInit $$ {Hd:os}',
        'icases HA with ⟨%argsl, %argsxs, #HArgs, #Hargs⟩',
        'ihave %Hlen := ownSlice_len _ _ _ $$ Hargs',
        'try wp_auto',
        'wp_if_destruct',
        # `os.Args` empty: `NewFlagSet("", ExitOnError)` (inlined), then `CommandLine.Usage = ...`
        '· try wp_auto',
        '  wp_func_call',
        '  wp_call',
        '  try unfold ExitOnError',
        '  wp_auto',
        '  iframe Hown',
        '  is_pkg_init_finish',
        # non-empty: `os.Args[0]`, read from `os`'s fact
        '· try wp_auto',
        '  have hpos : 0 < sint.Z argsl.len := by',
        '    have h0 : sint.Z argsl.len ≠ 0 := fun h => Hif (by word)',
        '    omega',
        '  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z argsl.len := ⟨by decide, by word⟩',
        '  have hxl : 0 < argsxs.length := by word',
        '  (try simp only [hb, _root_.and_self, ↓reduceIte])',
        "  wp_apply wp_load_slice_index argsl (sint.Z (W64 0)) argsxs DFrac.discard (argsxs[0]'hxl)",
        '    hb.1 $$ [Hargs] as -',
        '  · iframe #; ipureintro; simp [List.getElem?_eq_getElem hxl]',
        '  wp_func_call',
        '  wp_call',
        '  try unfold ExitOnError',
        '  wp_auto',
        '  iframe Hown',
        '  is_pkg_init_finish']},
    # (each branch above finishes)
    finish=[],
)
# (#23, 2026-11-22: path.filepath's keyed `SkipDir` until it, `SkipAll` and `lstat`, which ran after
# `ErrBadPattern`, were skipped, goose `[[skip]]`)
# (#23, 2026-11-22) k8s api/meta's `errNotList`, `errNotObject` (`fmt.Errorf` without a verb, read by the
# proved `Accessor`/`ListAccessor`, so goose cannot skip them) translated, until then `opaqueInitsOk`
newvars_cfg(SPECIAL.setdefault('k8s_io.apimachinery.pkg.api.«meta»', {}), ['errNotList', 'errNotObject'],
            errorf=dict(errNotList="object does not implement the List interfaces",
                        errNotObject="object does not implement the Object interfaces"))
# (#23, 2026-11-22) the cacher's `consistency.PanicOnCacheInconsistency = false` (read by the proved
# snapshotter, so goose cannot skip it) translated, until then `opaqueInitsOk`
# (k8s-inits-2, 2026-11-24, #32) and its `init` (`checker.go:50`) translated and proved, until then
# `initFuncsOk`
_GETENV_PARSEBOOL = ['ihave #Htl := _root_.Perennial.os.testlog_of_isPkgInit $$ {Hd:os}', 'wp_apply EtcdGrove.os.Getenv.wp_linked $$ [$Htl]', 'try wp_auto',
                     'wp_apply EtcdGrove.strconv.ParseBool.wp_proof as %_ %_ -', 'try wp_auto']
SPECIAL['k8s_io.apiserver.pkg.storage.cacher.consistency'] = dict(
    doc='''Its fact is `True` (its readers, the watch cache's snapshotter and `checkSnapshotResourceVersion`,
are proved only where they do not reach the load). Its initializer allocates
`PanicOnCacheInconsistency`, initializes its imports, runs the variable's translated initializer
(`false`) and its translated `init` (`checker.go:50`), which stores in it whether
`KUBE_WATCHCACHE_CONSISTENCY_CHECKER` parses as true (`os.Getenv`: its linked proof,
`os.Getenv.wp_linked`, the environment's value; `strconv.ParseBool.wp_proof`, proved over Perennial's translation). (Until
2026-11-24 the `init` was names-only, the trust-boundary axiom `initFuncsOk`.)''',
    alloc_types=_ALLOC_ANY,
    imports=['Proof.os.GetenvLinked', 'Proof.os.PkgInit', 'Proof.strconv.ParseBool'],
    vars=['[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]'],
    before={'$inits': ['try wp_auto']},
    after={'init.«0»': _GETENV_PARSEBOOL},
)
# (#23, 2026-11-22) k8s util/validation's `IsQualifiedName = content.IsLabelKey` (read by the translated
# `v1helper.IsExtendedResourceName`, so goose cannot skip it) translated, until then `opaqueInitsOk`
SPECIAL['k8s_io.apimachinery.pkg.util.validation'] = dict(
    alloc_types=_ALLOC_ANY,
    before={'$end': ['try wp_auto']},
)
# (#23, 2026-11-22) k8s utils/buffer's `ErrInvalidSize` (`errors.New`, read by the translated
# `NewTypedRingFixed`, so goose cannot skip it) translated, until then `opaqueInitsOk`
for _p, _k in [('internal.filepathlite', '$end'), ('path.filepath', '$end'), ('k8s_io.utils.buffer', '$end')]:
    SPECIAL[_p] = dict(
        imports=['Perennial.Proof.errors.NewVar'],
        alloc_types=_ALLOC_ANY,
        before={_k: ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New_errorString as %x0 ⟨#_, #E0⟩']},
        finish=['iframe Hown', 'is_pkg_init_finish'],
    )

# (WAL W6, 2026-11-13) the part's `pkg/v3/ioutil` (the page writer): `defaultBufferBytes`, a
# translated `var` (`128 * 1024`), read-only for good (`PkgInit.lean`)
LFS_SPECIAL = {}  # the part's packages whose main-tree namesake has another configuration
LFS_SPECIAL['go_etcd_io.etcd.pkg.v3.ioutil'] = dict(
    doc='''Its fact (`ioutilInit`, `PkgInit.lean`): `defaultBufferBytes` holds `128 * 1024`, read-only for
good, and `ErrShortRead` its `errors.New` error (`errors.newVar`). Its initializer stores that value and runs the translated initializers of its other variables,
`ErrShortRead` and `ErrExpectEOF` (`readcloser.go`: `fmt.Errorf` without verbs, whose trusted model is
`errors.New(format)`; until 2026-11-19 untranslated, `opaqueInitsOk`).''',
    alloc_types={'defaultBufferBytes': 'w64'},
    finish=['ipersist HdefaultBufferBytes', 'ipersist HErrShortRead',
            'ihave #NErrShortRead : (_root_.Perennial.errors.newVar ErrShortRead go!"ioutil: short read" : IProp GF) $$ []',
            '· unfold _root_.Perennial.errors.newVar',
            '  iunfold EtcdGrove.errStrCell at CErrShortRead',
            '  iexists _; iframe HErrShortRead CErrShortRead MErrShortRead'] + FIN_PRE[:-2] +
           ['imodintro', 'unfold EtcdGrove.ioutil.ioutilInit', 'isplitr', '· iexact HdefaultBufferBytes', 'iexact NErrShortRead'],
)
newvars_cfg(LFS_SPECIAL['go_etcd_io.etcd.pkg.v3.ioutil'], ['ErrShortRead', 'ErrExpectEOF'], cell=True,
            errorf={'ErrShortRead': 'ioutil: short read', 'ErrExpectEOF': 'ioutil: expect EOF'})
# (WAL package init, 2026-11-13) the part's `walpb`: `ErrCRCMismatch`, a translated `errors.New`
LFS_SPECIAL['go_etcd_io.etcd.server.v3.storage.wal.walpb'] = dict(
    doc='''Its fact (`walpbInit`, `PkgInit.lean`): `ErrCRCMismatch` holds for good an error whose `Error()`
returns (`errOk`) and on which `errors.Is` returns for every pointer target (`errIsTerm`: an `*errorString`
leaf, `errIsTerm_errorString`), an `*errorString` whose field holds its message (2026-11-22, `WalDecEnvSupply`'s
proof: it differs from `io.EOF`). Its initializer stores that error (a translated `errors.New` call, record.go;
Perennial's `errors.wp_New_errorString`), initializes its imports and runs the untranslated
initializers of its protobuf descriptors and its `init` function, which the trust-boundary axioms
`opaqueInitsOk` and `initFuncsOk` say run without panicking.''',
    imports=['Perennial.Proof.errors.NewVar', 'Proof.errors.ErrIsTerm', 'Proof.errors.ErrorStringOk'],
    alloc_types={'ErrCRCMismatch': 'GoInterface'},
    before={'ErrCRCMismatch': ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New_errorString as %xC ⟨#ECc, #EC⟩',
                               'try wp_auto']},
    finish=['ipersist HErrCRCMismatch', 'ihave #TC := EtcdGrove.errIsTerm_errorString xC $$ {Hd:errors}'] +
           FIN_PRE[:6] + [
        'imodintro', 'unfold EtcdGrove.walpb.walpbInit', 'iexists _',
        'iframe HErrCRCMismatch TC', 'isplitl', '· iapply EtcdGrove.errorString_errOk', '  iexact EC',
        'iexists xC', 'iframe ECc', 'ipureintro', 'rfl'],
)
# (WAL package init, 2026-11-13) the part's `fileutil`: the lock functions, chosen by its `init`'s
# `F_OFD_GETLK` probe (`syscall.FcntlFlock.wp_proofGetlk`: any errno, so either), `wrlck`, `ErrLocked`
LFS_SPECIAL['go_etcd_io.etcd.client.pkg.v3.fileutil'] = dict(
    doc='''Its fact (`fileutilInit`, `PkgInit.lean`): the lock functions `linuxLockFile`/`linuxTryLockFile`
(both OFD's or both `flock`'s), the write-lock description `wrlck` and `ErrLocked` (an error whose
`Error()` returns), read-only for good. Its initializer stores `ErrLocked` (a translated `errors.New`),
`wrlck` (a struct literal) and the `flock` functions, initializes its imports and runs its translated
`init` function (lock_linux.go), which probes OFD locks with `F_OFD_GETLK` on fd 0 and switches both
functions to OFD's on success: the probe's errno is any (`syscall.FcntlFlock.wp_proofGetlk`), so either
outcome.''',
    imports=['Perennial.Proof.errors.NewVar', 'Proof.syscall.FileOps', 'Proof.errors.ErrorStringOk'],
    vars=['[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]'],
    alloc_types={'linuxLockFile': 'GoFunc', 'linuxTryLockFile': 'GoFunc', 'wrlck': 'syscall.Flock_t',
                 'ErrLocked': 'GoInterface'},
    before={'ErrLocked': ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New_errorString as %xL ⟨#_, #EL⟩',
                          'try wp_auto']},
    after={'init.«0»': [
        "wp_apply (_root_.Perennial.EtcdGrove.syscall.FcntlFlock.wp_proofGetlk _ _ _) $$ getlk as %e ⟨%v', Hv, %hv⟩",
        'try wp_auto', 'ipersist Hwrlck', 'ipersist HErrLocked',
        # (pinE walerr, 2026-12-16) `ErrLocked`'s error pinned an `*errorString` (lock.go:22, `errors.New`)
        'ihave #Hrest : (∃ e : GoInterfaceOk, ∃ x : Loc, ⌜e = ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩⌝ ∗',
        '      globalAddr ErrLocked ↦□ GoInterface.ok e ∗ EtcdGrove.errOk e) ∗',
        '    (∃ w : syscall.Flock_t, globalAddr wrlck ↦□ w ∗',
        "      ⌜w.Type' = W16 1 ∧ w.Whence' = W16 0 ∧ w.Start' = W64 0 ∧ w.Len' = W64 0 ∧",
        "        w.Pid' = W32 0⌝) $$ []",
        '· isplitl []', '  · iexists _, xL', '    isplitr', '    · ipureintro; rfl', '    iframe HErrLocked',
        '    iapply EtcdGrove.errorString_errOk', '    iexact EL',
        '  · iexists _', '    iframe Hwrlck', '    ipureintro', '    exact ⟨rfl, rfl, rfl, rfl, rfl⟩',
        'by_cases he : e = 0'] +
        [l for ofd, eq, simps in
         [('true', 'interface.nil', '↓reduceIte'),
          ('false', 'interface.mkOk syscall.Errno.ty #e', '↓reduceIte, Bool.false_eq_true')]
         for l in [f'· rw [show errnoErr e = {eq} from by unfold errnoErr; simp only [he, ↓reduceIte]]',
                   '  wp_auto', '  ipersist HlinuxLockFile', '  ipersist HlinuxTryLockFile'] +
                  ['  ' + x for x in FIN_PRE[:6]] +
                  ['  imodintro', '  unfold EtcdGrove.fileutil.fileutilInit', '  icases Hrest with ⟨Hr1, Hr2⟩',
                   '  iframe Hr1 Hr2', f'  iexists {ofd}',
                   f'  simp only [EtcdGrove.fileutil.lockFn, EtcdGrove.fileutil.tryLockFn, {simps}]',
                   '  iframe HlinuxLockFile HlinuxTryLockFile']]},
    # (the `init` function's steps close the proof, in both branches)
    finish=[],
)
# (WAL package init, 2026-11-13) the part's WAL: the CRC table, the metrics, the segment size, the
# error variables
_WAL_NEW_ERRS = [('errBadWALName', 'BW'), ('ErrMetadataConflict', 'MC'), ('ErrFileNotFound', 'FN'),
                 ('ErrSnapshotMismatch', 'SM'), ('ErrSnapshotNotFound', 'SN'),
                 ('ErrSliceOutOfRange', 'SO'), ('ErrDecoderNotFound', 'DN'), ('ErrSaveBatchTooLarge', 'BL'),
                 # (R3-38, 2026-11-29) the snapshot-drop marker's bad-magic error (wal.go:996)
                 ('errSnapDropData', 'SD')]
_WAL_METRICS = ['walFsyncSec', 'walWriteSec', 'walWriteBytes']
_WAL_ERRS = ['errBadWALName', 'ErrMetadataConflict', 'ErrFileNotFound', 'ErrCRCMismatch',
             'ErrSnapshotMismatch', 'ErrSnapshotNotFound', 'ErrSliceOutOfRange', 'ErrDecoderNotFound',
             'ErrSaveBatchTooLarge', 'errSnapDropData']


def _walErrVar(x, tag):
    """The fact's clause of the error variable `x`, from `errors.New`'s `x<tag>` and its cell `C<tag>`
    (pinE walerr, 2026-12-16: `wal.errVar` is the typed `errVarCell`)."""
    return [f'ihave #V{x} : (EtcdGrove.wal.errVar {x} : IProp GF) $$ []',
            '· unfold EtcdGrove.wal.errVar EtcdGrove.errVarCell EtcdGrove.errStrCell',
            f'  iexists _, x{tag}', f'  iframe H{x} C{tag}']


# (metric-inits, 2026-11-19) a metric whose initializer is translated: `prometheus.New<Kind>` of an
# options literal (a histogram's buckets `ExponentialBuckets(start, 2, n)`), over prometheus's
# constructor specs; the steps before its store (`before`, keyed by the variable)
PROM_CTORS = [f'Proof.github_com.prometheus.client_golang.prometheus.{f}'
              for f in ['NewCounter', 'NewGauge', 'NewHistogram', 'ExponentialBuckets',
                        # (prove-ps2-metrics, 2026-11-22) `NewGauge` returns `isGauge`; the methods'
                        # triples come from their proofs, through these laws
                        'MetricLaws', 'gauge__Set', 'gauge__Add', 'gauge__Inc', 'gauge__Dec']]

_PM = 'EtcdGrove.prometheus'
def gauge_rep(c, h):
    """After `NewGauge` (`#R<h> : isGauge <c>`): `#C<h> : metric.gaugeSpec <c>` and
    `#D<h> : metric.gaugeSetSpec <c>`, from the methods' proofs (prove-ps2-metrics, 2026-11-22)."""
    a = f'{_PM}.gauge.Add.wp_proof'
    return [f'ihave #C{h} : ({_PM}.metric.gaugeSpec {c} : IProp GF) $$ []',
            f'· iapply {_PM}.metric.gaugeSpec_of_isGauge ({_PM}.gauge.Inc.wp_proof {a}) ({_PM}.gauge.Dec.wp_proof {a}) {a}',
            # (prom-registry) prometheus's fact at the run's registry name: `isPkgInitSome`
            '  all_goals first | iassumption | iPkgInit',
            f'ihave #D{h} : ({_PM}.metric.gaugeSetSpec {c} : IProp GF) $$ []',
            f'· iapply {_PM}.metric.gaugeSetSpec_of_isGauge {_PM}.gauge.Set.wp_proof',
            '  all_goals first | iassumption | iPkgInit']

def metric_steps(x, kind, keep_ty=False):
    """`keep_ty` (2026-12-16, #94 pin428 G3): a histogram's type fact (`NewHistogram.spec`'s
    `⌜∃ l, c = ⟨ptr histogram, #l⟩⌝`) kept as `%T<x>`, for a package predicate that pins it."""
    P = 'EtcdGrove.prometheus'
    if kind == 'counter':
        return [f'wp_apply {P}.NewCounter.wp_proof _ _ _ _ _ rfl (by decide) as %c{x} ⟨#C{x}, -⟩',
                'try wp_auto']
    if kind == 'gauge':
        return ([f'wp_apply {P}.NewGauge.wp_proof _ _ _ _ _ rfl (by decide) as %c{x} ⟨#R{x}, -⟩'] +
                gauge_rep(f'c{x}', x) + ['try wp_auto'])
    assert kind == 'hist'
    return [f'wp_apply {P}.ExponentialBuckets.wp_proof _ _ _ (by rfl) (by decide) as %b{x} B{x}',
            'try wp_auto',
            f'wp_apply {P}.NewHistogram.wp_proof _ _ _ _ _ _ _ _ (by rfl) ({P}.expBuckets_ok (by decide))'
            f' (by decide) $$ B{x} as %c{x} ⟨#C{x}, -, {f"%T{x}" if keep_ty else "-"}⟩',
            'try wp_auto']

# (prove-initmisc, 2026-11-20) the `NewGaugeFunc` gauges (mvcc's, auth's)
def gaugefunc_steps(x):
    """`x = prometheus.NewGaugeFunc(opts, func() float64 {...})`, over `NewGaugeFunc`'s spec."""
    return ['try wp_auto',
            f'wp_apply EtcdGrove.prometheus.NewGaugeFunc.wp_proof _ _ _ _ _ _ rfl as %c{x} #N{x}',
            'try wp_auto']

_MV = 'go_etcd_io.etcd.server.v3.storage.mvcc'

def metric_conv(x, kind, tgt):
    """After `metric_steps`: `#E<x> : <tgt> c<x>`, a package's own (weaker or equal) predicate, from
    the constructor's mvcc predicates (`#C<x>`; a gauge's `gaugeSetSpec` `#D<x>`)."""
    if kind == 'counter':
        get = [f'  icases C{x} with ⟨#K, -, -⟩'], 'K', 'counterSpec', 'C'
    elif kind == 'hist':
        get = [], f'C{x}', 'histSpec', 'C'
    elif tgt.endswith('gaugeAddSpec'):
        get = [f'  icases C{x} with ⟨-, -, #K⟩'], 'K', 'gaugeSpec', 'C'
    else:
        get = [], f'D{x}', 'gaugeSetSpec', 'D'
    pre, h, src, hn = get
    if tgt.startswith('EtcdGrove.wal.'):
        # (2026-12-16, #94 pin428 G3) the WAL's metric predicates pin the metric's type too (`Metrics.lean`):
        # a histogram's from `NewHistogram.spec` (`%T<x>`, `metric_steps`'s `keep_ty`), a gauge's from `isGauge`
        ty = ([f'  iexact {h}', f'  ipureintro; exact T{x}'] if kind == 'hist' else
              [f'  iexact {h}', f'  ihave #Rt{x} := R{x}', f'  iunfold EtcdGrove.prometheus.metric.isGauge at Rt{x}',
               f'  icases Rt{x} with ⟨%lt{x}, %Ht{x}, -⟩', f'  ipureintro; exact ⟨lt{x}, Ht{x}⟩'])
        return ([f'ihave #E{x} : ({tgt} c{x} : IProp GF) $$ []',
                 f'· iunfold EtcdGrove.prometheus.metric.{src} at {hn}{x}'] + pre +
                [f'  unfold {tgt}', '  isplitr'] + ty)
    return ([f'ihave #E{x} : ({tgt} c{x} : IProp GF) $$ []',
             f'· iunfold EtcdGrove.prometheus.metric.{src} at {hn}{x}'] + pre +
            [f'  unfold {tgt}', f'  iexact {h}'])

def metric_steps_to(x, kind, tgt):
    return metric_steps(x, kind, keep_ty=tgt.startswith('EtcdGrove.wal.')) + metric_conv(x, kind, tgt)

def _walMetric(x, spec):
    return dict(doc=f'/-- `{x} = prometheus.New...(...)` (`metrics.go`): a metric whose method returns. -/',
                post=f'∃ h : GoInterfaceOk, globalAddr {x} ↦ GoInterface.ok h ∗ EtcdGrove.wal.{spec} h',
                pat='⟨%h@, H@, #S@⟩')


LFS_SPECIAL['go_etcd_io.etcd.server.v3.storage.wal'] = dict(
    doc='''Its fact (`walInit`, `PkgInit.lean`): `crcTable` holds the Castagnoli table (`walCrcTable`), the
metrics `walFsyncSec`, `walWriteSec` (histograms) and `walWriteBytes` (a gauge) hold metrics whose
`Observe`/`Add` return (`wal.metricsInit`), `SegmentSizeBytes` holds `64000000`, `MaxSaveBatchBytes`
`2^42` (fix 0009), every error
variable an `*errors.errorString` with its message cell (`wal.errVar`), and `openWALFilesFn` the function
`openWALFiles`, read-only for good. Its initializer
allocates its variables, initializes its imports and runs their initializers: the metrics'
translated `prometheus` constructors (metrics.go, over prometheus's `NewHistogram`, `ExponentialBuckets`
and `NewGauge` specs; until 2026-11-19 the trust-boundary axioms `<X>_init`), the
translated `errors.New` calls, `ErrCRCMismatch = walpb.ErrCRCMismatch` (`walpbInit`), `crcTable =
crc32.MakeTable(crc32.Castagnoli)` (`hash.crc32.MakeTable.wp_proof`), and its untranslated `init`
function (`prometheus.MustRegister` of the metrics), which the trust-boundary axiom `initFuncsOk`
says returns.''',
    imports=['Perennial.Proof.errors.NewVar', 'Proof.hash.crc32.MakeTable', 'Proof.errors.NewVarCell'] + PROM_CTORS,
    alloc_types=dict({x: 'GoInterface' for x in _WAL_ERRS + _WAL_METRICS}, crcTable='Loc', openWALFilesFn='GoFunc',
                     SegmentSizeBytes='w64', MaxSaveBatchBytes='w64'),
    before=dict({x: metric_steps_to(x, k, f'EtcdGrove.wal.{t}') for x, k, t in
                 [('walFsyncSec', 'hist', 'histSpec'), ('walWriteSec', 'hist', 'histSpec'),
                  ('walWriteBytes', 'gauge', 'gaugeAddSpec')]},
                **{x: ['try wp_auto', f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{t} ⟨#C{t}, #E{t}⟩',
                     'try wp_auto'] for x, t in _WAL_NEW_ERRS},
                ErrCRCMismatch=['try wp_auto',
                    'ihave #Hpb : (EtcdGrove.walpb.walpbInit : IProp GF) $$ []',
                    '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.server.v3.storage.wal.walpb}',
                    'icases Hpb with ⟨%eC, #HpbC, #HpbOk, #HpbT, %xC, %heC, #HpbS⟩', 'try wp_auto'],
                crcTable=['try wp_auto',
                          'rw [show (W32 2197175160) = _root_.Perennial.hash.crc32.castagnoliPoly from rfl]',
                          'wp_apply _root_.Perennial.EtcdGrove.hash.crc32.MakeTable.wp_proof as %tab #Htab',
                          'try wp_auto']),
    finish=[f'ipersist H{x}' for x in _WAL_ERRS + ['crcTable', 'SegmentSizeBytes', 'MaxSaveBatchBytes', 'walFsyncSec',
                                                    'walWriteSec', 'walWriteBytes', 'openWALFilesFn']] +
           [l for x, t in _WAL_NEW_ERRS for l in _walErrVar(x, t)] +
           ['ihave #VErrCRCMismatch : (EtcdGrove.wal.errVar ErrCRCMismatch : IProp GF) $$ []',
            '· unfold EtcdGrove.wal.errVar EtcdGrove.errVarCell EtcdGrove.errStrCell',
            '  subst heC', '  iexists _, xC', '  iframe HErrCRCMismatch HpbS'] +
           FIN_PRE[:6] +
           ['imodintro', 'unfold EtcdGrove.wal.walInit EtcdGrove.WalFs.walCrcTable EtcdGrove.wal.metricsInit',
            'iframe #'],
)
# (prove-etcdint3, 2026-11-21) `hash/crc32`'s initializer translated (until then the trust-boundary
# axiom `opaqueInitsOk` of its three variables): `IEEETable = simpleMakeTable(IEEE)`, over its proved
# spec, and the two `sync.OnceFunc`s (closures not run at initialization)
# (crc32-hooks2, 2026-11-22, etcd-grove#14) `castagnoliInitOnce`'s triple and `haveCastagnoli`'s
# invariant (`PkgInit.lean`): the once's function sets up the Castagnoli state, the fast path or
# the slicing-by-8 one
_CRC32_ONCE = [
    'ipersist HcastagnoliInitOnce',
    'ihave Hhc : _root_.Perennial.sync.atomic.ownBool (GF := GF) (globalAddr haveCastagnoli) (DFrac.own 1) false $$ [HhaveCastagnoli]',
    '· rw [_root_.Perennial.sync.atomic.ownBool_unseal]',
    '  unfold _root_.Perennial.sync.atomic.ownBoolDef',
    "  have e : (zero_val _root_.Perennial.sync.atomic.Bool') =",
    "      ({ «_#0'» := zero_val _, v' := _root_.Perennial.sync.atomic.b32w false } :",
    "        _root_.Perennial.sync.atomic.Bool') := rfl",
    '  rw [← e]; iexact HhaveCastagnoli',
    'imod inv_alloc hash.crc32.crc32N ⊤ hash.crc32.haveInv $$ [Hhc] with #Hinv',
    '· inext; iunfold hash.crc32.haveInv; iexists false; iframe',
    '  simp only [Bool.false_eq_true, ↓reduceIte]; itrivial',
    'imod HcastagnoliOnce $$ %iprop(globalAddr castagnoliTable ↦ zero_val Loc ∗',
    '    globalAddr castagnoliTable8 ↦ zero_val Loc ∗ globalAddr updateCastagnoli ↦ zero_val GoFunc)',
    '    %hash.crc32.castagnoliReady %⊤ [] [HcastagnoliTable HcastagnoliTable8 HupdateCastagnoli] [] with #HcastOnce',
    '· iintro !> #HQ; imodintro; iexact HQ',
    '· iframe',
    '· iintro !> %Φ ⟨HT, HT8, HU⟩ HΦ',
    '  wp_auto',
    '  rw [show (W32 2197175160) = _root_.Perennial.hash.crc32.castagnoliPoly from rfl]',
    '  wp_apply (_root_.Perennial.EtcdGrove.hash.crc32.simpleMakeTable.wp_proof',
    '    _root_.Perennial.EtcdGrove.hash.crc32.simplePopulateTable.wp_proof) as %t Ht',
    '  try wp_auto',
    '  ipersist HT',
    '  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ht with #Ht',
    '  wp_apply _root_.Perennial.EtcdGrove.hash.crc32.archAvailableCastagnoli.wp_proof as %avail -',
    '  cases avail',
    '  · -- no fast path: the slicing-by-8 table and its closure',
    '    try simp only [Bool.false_eq_true, ↓reduceIte]',
    '    try wp_auto',
    '    rw [show (W32 2197175160) = _root_.Perennial.hash.crc32.castagnoliPoly from rfl]',
    '    wp_apply (_root_.Perennial.EtcdGrove.hash.crc32.slicingMakeTable.wp_proof',
    '      _root_.Perennial.EtcdGrove.hash.crc32.simplePopulateTable.wp_proof) as %t8 Ht8',
    '    try wp_auto',
    '    ipersist HT8',
    '    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ht8 with #Ht8',
    '    try wp_auto',
    '    ipersist HU',
    '    wp_apply_core _root_.Perennial.sync.atomic.Bool.wp_Store $$ [] [-]',
    '    · iexact Hd4',
    '    iinv Hinv with Hi Hclose',
    '    iapply fupd_mask_intro Std.LawfulSet.empty_subset',
    '    iintro Hmask',
    '    inext',
    '    iunfold hash.crc32.haveInv at Hi',
    '    icases Hi with ⟨%v, Hb, -⟩',
    '    iexists v',
    '    iframe Hb',
    '    iintro Hb',
    '    imod Hmask with _',
    '    imod Hclose $$ [Hb] with _',
    '    · inext; iunfold hash.crc32.haveInv; iexists true; iframe Hb; simp only [↓reduceIte]',
    '      isplitl []',
    '      · iunfold hash.crc32.castagnoliReady; iexists t; iframe HT; unfold castagnoliTableArr; iexact Ht',
    '      iexists _; iframe HU',
    '      iunfold hash.crc32.updSpec',
    '      iintro %c %s %bs %dq !> %Ψ Hs HΨ',
    '      wp_auto',
    '      wp_apply (_root_.Perennial.EtcdGrove.hash.crc32.slicingUpdate.wp_proof',
    '        _root_.Perennial.EtcdGrove.hash.crc32.simpleUpdate.wp_proof',
    '        _root_.Perennial.EtcdGrove.byteorder.LEUint32.wp_proof) $$ [Hs] as Hs',
    '      · iframe Hs; iexact Ht8',
    '      try wp_auto',
    '      rw [show _root_.Perennial.hash.crc32.crcUpdate (_root_.Perennial.hash.crc32.crcTableOf',
    '        _root_.Perennial.hash.crc32.castagnoliPoly) c bs = _root_.Perennial.hash.crc32.crc32c c bs from rfl]',
    '      iapply HΨ $$ Hs',
    '    imodintro',
    '    try wp_auto',
    '    iapply HΦ',
    '    iunfold hash.crc32.castagnoliReady; iexists t; iframe HT; unfold castagnoliTableArr; iexact Ht',
    '  · -- the fast path: `archInitCastagnoli()`, `updateCastagnoli = archUpdateCastagnoli`',
    '    try simp only [↓reduceIte]',
    '    try wp_auto',
    '    wp_apply _root_.Perennial.EtcdGrove.hash.crc32.archInitCastagnoli.wp_proof',
    '    try wp_auto',
    '    ipersist HU',
    '    ihave #Hus : (hash.crc32.updSpec (GF := GF) (functions archUpdateCastagnoli [])) $$ []',
    '    · iunfold hash.crc32.updSpec',
    '      iintro %c %s %bs %dq !> %Ψ Hs HΨ',
    '      wp_apply (_root_.Perennial.EtcdGrove.hash.crc32.archUpdateCastagnoli.wp_proof',
    '        (_root_.Perennial.EtcdGrove.hash.crc32.simpleMakeTable.wp_proof',
    '          _root_.Perennial.EtcdGrove.hash.crc32.simplePopulateTable.wp_proof)',
    '        _root_.Perennial.EtcdGrove.hash.crc32.simpleUpdate.wp_proof) $$ [Hs] as Hs',
    '      · iexact Hs',
    '      iapply HΨ $$ Hs',
    '    wp_apply_core _root_.Perennial.sync.atomic.Bool.wp_Store $$ [] [-]',
    '    · iexact Hd4',
    '    iinv Hinv with Hi Hclose',
    '    iapply fupd_mask_intro Std.LawfulSet.empty_subset',
    '    iintro Hmask',
    '    inext',
    '    iunfold hash.crc32.haveInv at Hi',
    '    icases Hi with ⟨%v, Hb, -⟩',
    '    iexists v',
    '    iframe Hb',
    '    iintro Hb',
    '    imod Hmask with _',
    '    imod Hclose $$ [Hb] with _',
    '    · inext; iunfold hash.crc32.haveInv; iexists true; iframe Hb; simp only [↓reduceIte]',
    '      isplitl []',
    '      · iunfold hash.crc32.castagnoliReady; iexists t; iframe HT; unfold castagnoliTableArr; iexact Ht',
    '      iexists _; iframe #',
    '    imodintro',
    '    try wp_auto',
    '    iapply HΦ',
    '    iunfold hash.crc32.castagnoliReady; iexists t; iframe HT; unfold castagnoliTableArr; iexact Ht',
]
_CRC32_FIN = [
    'unfold hash.crc32.crc32Init',
    'isplitl []',
    '· unfold hash.crc32.ieeeTableArr',
    '  iexists _',
    '  iframe HIEEETable',
    '  iexact HtI',
    'iframe Hinv',
    'iexists _',
    'iframe HcastagnoliInitOnce',
    'iexact HcastOnce',
]
SPECIAL['hash.crc32'] = dict(
    doc='''Its fact (`crc32Init`, `PkgInit.lean`): `IEEETable` holds, read-only, a pointer to the IEEE
table, read-only; `castagnoliInitOnce` a function every call of which returns with the Castagnoli
table set up (`castagnoliReady`); and `haveInv`, the invariant of `haveCastagnoli` (once true, the
table is set up and `updateCastagnoli` holds a function computing CRC-32C). Its initializer allocates
its variables, initializes its imports and runs their translated initializers: `simpleMakeTable(IEEE)`
(`crc32.go:101`, over its spec) and the two `sync.OnceFunc(func() {...})` (`castagnoliInitOnce`,
`ieeeInitOnce`: Perennial's `sync.wp_OnceFunc`; their functions run only when called). The proof
allocates `haveInv` and gives `castagnoliInitOnce`'s function its triple: it sets `castagnoliTable`
(`simpleMakeTable`), then either the fast path (`archInitCastagnoli`, `archUpdateCastagnoli`: the
trusted hooks) or the slicing-by-8 table and its closure (`slicingMakeTable`, `slicingUpdate`), and
stores `true` in `haveCastagnoli`. (prove-etcdint3, 2026-11-21: until then untranslated, the
trust-boundary axiom `opaqueInitsOk`, and its fact `True`; crc32-hooks2, 2026-11-22, etcd-grove#14:
the Castagnoli state and once.)''',
    imports=['Proof.hash.crc32.simpleMakeTable', 'Proof.hash.crc32.simplePopulateTable',
             'Proof.hash.crc32.simpleUpdate', 'Proof.hash.crc32.slicingMakeTable',
             'Proof.hash.crc32.slicingUpdate', 'Proof.hash.crc32.archAvailableCastagnoli',
             'Proof.hash.crc32.archInitCastagnoli', 'Proof.hash.crc32.archUpdateCastagnoli',
             'Proof.internal.byteorder.LEUint32'],
    alloc_types=dict(IEEETable='Loc', castagnoliInitOnce='GoFunc', ieeeInitOnce='GoFunc',
                     castagnoliTable='Loc', castagnoliTable8='Loc', updateCastagnoli='GoFunc',
                     haveCastagnoli="_root_.Perennial.sync.atomic.Bool'", ieeeTable8='Loc', updateIEEE='GoFunc'),
    before=dict(
        IEEETable=['try wp_auto',
                   'rw [show (W32 3988292384) = _root_.Perennial.hash.crc32.ieeePoly from rfl]',
                   'wp_apply (_root_.Perennial.EtcdGrove.hash.crc32.simpleMakeTable.wp_proof _root_.Perennial.EtcdGrove.hash.crc32.simplePopulateTable.wp_proof) as %tI HtI',
                   'try wp_auto'],
        castagnoliInitOnce=['try wp_auto', 'wp_apply _root_.Perennial.sync.wp_OnceFunc as %castagnoliOnce HcastagnoliOnce', 'try wp_auto'],
        ieeeInitOnce=['try wp_auto', 'wp_apply _root_.Perennial.sync.wp_OnceFunc as %_ -', 'try wp_auto'],
        **{'$end': ['try wp_auto']}),
    finish=['ipersist HIEEETable',
            'imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HtI with #HtI'] +
           _CRC32_ONCE + FIN_PRE[:6] + ['imodintro'] + _CRC32_FIN,
)
# (WAL package init, 2026-11-13) the part's raft root package (names-only): `emptyState`, a
# translated `&pb.HardState{}`; (W4c U4, 2026-11-14) in its fact (`rootInit`, `PkgInit.lean`), as the
# main tree's (`Proof/go_etcd_io/raft/v3/Init.lean`'s steps): its cells (all `nil`) frozen, its hidden
# fields in the `protobuf` invariant
# (W4c U2, 2026-11-14) the part's `examples/lib/durable`: `mu`, a mutex guarding nothing
LFS_SPECIAL['github_com.mit_pdos.etcd_grove.examples.lib.durable'] = dict(
    doc='''Its fact (`durable.durableInit`, `PkgInit.lean`): `mu` is a mutex guarding nothing (the calls are
serialized in the proofs by the file's handle). Its initializer allocates `mu` and initializes its
imports.''',
    alloc_types={'mu': '_root_.Perennial.sync.Mutex'},
    finish=['imod sync.init_Mutex iprop(True) ⊤ (globalAddr mu) $$ Hmu [] with #HM', '· inext; itrivial'] +
           FIN_PRE[:6],
)
LFS_SPECIAL['io.fs'] = LFS_IOFS
LFS_SPECIAL['os'] = LFS_OS
# (2026-11-15, the WAL in the main tree: notes/wal-lean-integration.md) the part `LinuxFs/`'s
# configurations are the main tree's (its raft root, names-only, went: the WAL imports the main raft);
# `examples/lib/durable` with bodies is the part `WalTester/`'s (`WT_SPECIAL`, `wt_inits`)
WT_SPECIAL = {'github_com.mit_pdos.etcd_grove.examples.lib.durable':
              LFS_SPECIAL.pop('github_com.mit_pdos.etcd_grove.examples.lib.durable')}
SPECIAL.update(LFS_SPECIAL)

SPECIAL['internal.poll'] = dict(
    doc='''Its fact (`PkgInit.lean`): `ErrNoDeadline`, which `os`'s initializer copies, holds some
error for good, `ErrDeadlineExceeded` (copied too) an `*DeadlineExceededError`, and
`ErrFileClosing`, which `(*os.File).wrapErr` compares with, an `*errorString` (`errors.New`). Its initializer runs its variables' translated
initializers (`sync.OnceValue(...)`, `errors.New` errors, function values, a `sync.Pool`
literal).''',
    imports=['Perennial.Proof.sync.Link', 'Perennial.Proof.errors.NewVar'],
    alloc_types=_ALLOC_ANY,
    before={'$end': [
        'set_option maxRecDepth 20000 in',
        'wp_apply _root_.Perennial.sync.wp_OnceValue as %cfr -',
        'wp_apply _root_.Perennial.errors.wp_New_errorString as %xFC ⟨#_, #EFC⟩',
        'wp_apply _root_.Perennial.errors.wp_New_errorString as %xND ⟨#_, #END⟩',
        'ipersist HErrFileClosing',
        'ipersist HErrNoDeadline',
        'wp_alloc_anon',
        'wp_auto',
        'ipersist HErrDeadlineExceeded',
        'wp_apply _root_.Perennial.errors.wp_New_errorString as %xNP ⟨#_, #ENP⟩']},
    finish=['iframe Hown', 'is_pkg_init_finish'],
)

# (v3, 2026-11-14) the part `Net/`'s `net` (project net, the net extension's): `errTimeout`
# and `ErrClosed` translated, `errClosed` a trusted model that allocates its variable
# (`Net/TrustedCode/net.lean`); the rest trusted initializers that do nothing.
NET_SPECIAL = {}
NET_SPECIAL['net'] = dict(
    doc='''Its fact (`Base.lean`'s `isInit`): `ErrClosed` and `errClosed` hold `poll.ErrNetClosing`,
`errTimeout` a `*timeoutError`. Its initializer initializes its imports, allocates `errTimeout` and
`ErrClosed` and runs their translated initializers (`&timeoutError{}`, `errClosed`), runs the
trusted model of `errClosed`'s (which allocates it and stores `poll.ErrNetClosing`'s value) and the
trusted initializers of its other variables (models in `TrustedCode/` that do nothing).''',
    alloc_types=_ALLOC_ANY,
    before={'errTimeout': ['(try wp_auto)', 'wp_alloc_anon', 'wp_auto']},
    trusted={'errClosed': ['wp_call',
                           'rw [show (go!"net.errClosed" : GoString) = errClosed by rfl]',
                           'wp_apply wp_GlobalAlloc (V := _) errClosed _ as HerrClosed',
                           '(try wp_auto)'],
             },
    finish=['ipersist HerrTimeout', 'ipersist HerrClosed', 'ipersist HErrClosed', 'iframe Hown',
            'imodintro', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
            'is_pkg_init_finish', 'unfold isInit closedErr', 'imodintro',
            'iframe HErrClosed HerrClosed', 'iexists _', 'iexact HerrTimeout'],
)

# (net-swap, 2026-11-22) the main tree's `net` is `Net/`'s: the same initializer proof
SPECIAL['net'] = NET_SPECIAL['net']

# (2026-10-24, the auth plan's A3c: the Lock and Election servers bring the client's concurrency
# package into the closure) its five error variables, translated `errors.New` calls
_CC = [('ErrElectionNotLeader', 'N'), ('ErrElectionNoLeader', 'O'), ('ErrLocked', 'L'),
       ('ErrSessionExpired', 'S'), ('ErrLockReleased', 'R')]
_CCF = ['ErrLocked', 'ErrSessionExpired', 'ErrLockReleased', 'ErrElectionNotLeader',
        'ErrElectionNoLeader']

SPECIAL['go_etcd_io.etcd.client.v3.concurrency'] = dict(
    doc='''Its fact (`concurrencyInit`, `Base.lean`): `Mutex`'s three errors and `Election`'s two each
hold a fixed non-nil error. Its initializer allocates them, initializes its imports and runs their
translated initializers (`errors.New` calls, `mutex.go`, `election.go`; Perennial's
`context.wp_New_errorString`).''',
    imports=['Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar'],
    alloc_types={x: 'GoInterface' for x, _ in _CC},
    before={'$end': ['try wp_auto'] + [l for _, t in _CC for l in [
        f'wp_apply _root_.Perennial.context.wp_New_errorString as %x{t} ⟨-, #M{t}⟩', 'try wp_auto']]},
    finish=[f'ipersist H{x}' for x, _ in _CC] + FIN_PRE[:6] + ['imodintro', 'unfold concurrencyInit'] +
           [l for x in _CCF[:-1] for l in ['isplitr', f'· iexists _; iexact H{x}']] +
           [f'iexists _; iexact H{_CCF[-1]}'],
)

# (2026-12-22) semver's error variables, translated: `StrictNewVersion` and its helpers return them
_SV = ['ErrInvalidSemVer', 'ErrEmptyString', 'ErrInvalidCharacters', 'ErrSegmentStartsZero', 'ErrInvalidMetadata',
       'ErrInvalidPrerelease', 'ErrVersionTooLong']
SPECIAL['github_com.Masterminds.semver.v3'] = newvars_cfg(dict(
    doc='''Its fact (`semverInit`, `PkgInit.lean`): the seven error variables that `StrictNewVersion` and its
helpers return each hold a fixed non-nil error. Its initializer allocates them, initializes its imports, runs
their translated initializers (`errors.New` calls and, for `ErrVersionTooLong`, `fmt.Errorf` with the constant
`MaxVersionLen`, `version.go`) and its two trusted `init` functions, whose models do nothing.''',
    imports=['Perennial.Proof.fmt.Results'],
    alloc_types={'ErrVersionTooLong': 'GoInterface'},
    before={'ErrVersionTooLong': [
        'try wp_auto',
        '-- `fmt.Errorf("... (max %d bytes)", MaxVersionLen)`: the arguments\' slice, then a non-nil error',
        'wp_apply wp_slice_literal',
        'isplitr',
        '· ipureintro; rfl',
        'iintro %svl ⟨Hsvl, -⟩',
        'try wp_auto',
        'wp_apply _root_.Perennial.fmt.wp_Errorf_argsWf _ _ _ ?wfvl $$ [$Hsvl] as %evl -',
        'case wfvl => exact _root_.Perennial.fmt.ArgsWf.cons_int _ _ _ (.int _) _root_.Perennial.fmt.ArgsWf.nil']},
    finish=[f'ipersist H{x}' for x in _SV] + FIN_PRE[:6] + ['imodintro', 'unfold semverInit'] +
           [l for x in _SV[:-1] for l in ['isplitr', f'· iexists _; iexact H{x}']] +
           [f'iexists _; iexact H{_SV[-1]}'],
), _SV[:-1])


_RECIPE_ERRORS = ['ErrKeyExists', 'ErrWaitMismatch', 'ErrTooManyClients', 'ErrNoWatcher', 'ErrWatchClosed']
SPECIAL['go_etcd_io.etcd.client.v3.experimental.recipes'] = dict(
    doc='''The five translated `errors.New` calls establish `recipesInit` in `Base.lean`.
For `ErrKeyExists`, `EtcdGrove.errorString_leaf` also proves the facts used by
`errors.Is` from the generated method set of `*errors.errorString`.''',
    imports=['Perennial.Proof.errors.NewVar', 'Proof.errors.NewVar'],
    alloc_types={x: 'GoInterface' for x in _RECIPE_ERRORS},
    before={'$end': ['try wp_auto'] + [line for x in _RECIPE_ERRORS for line in [
        f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨-, -⟩', 'try wp_auto']]},
    finish=[f'ipersist H{x}' for x in _RECIPE_ERRORS] + FIN_PRE[:6] +
           ['imodintro', 'unfold recipesInit', 'isplitr', '· iexists _', '  iframe HErrKeyExists',
            '  ipureintro', '  exact EtcdGrove.errorString_leaf xErrKeyExists'] +
           [line for x in _RECIPE_ERRORS[1:-1] for line in ['isplitr', f'· iexists _; iexact H{x}']] +
           [f'iexists _; iexact H{_RECIPE_ERRORS[-1]}'],
)

SPECIAL['go_etcd_io.etcd.client.v3.leasing'] = dict(
    doc='''Its fact (`leasingInit`, `Base.lean`): `closedCh` holds a channel anyone may receive on. Its
initializer allocates `closedCh`, initializes its imports and runs its translated `init()`
(`kv.go`: `closedCh = make(chan struct{}); close(closedCh)`).''',
    imports=['Perennial.Golang.Theory.Chan.Idioms.Broadcast'],
    alloc_types={'closedCh': 'GoChan'},
    before={'$end': [
        'wp_apply chan.wp_make1 (V := Unit) as %ch %γ ⟨#His_ch, %Hcap, Hch⟩',
        'imod alloc_broadcast_chan (E := ⊤) iprop(True) γ ch $$ His_ch Hch with Hbc',
        'try wp_auto',
        'wp_apply wp_broadcast_chan_close ch γ iprop(True) $$ [$Hbc] as Hbc',
        '· imodintro; itrivial',
        'ihave #Hunk := ownBroadcastChan_Unknown ch γ iprop(True) .Done $$ Hbc',
        'try wp_auto']},
    finish=['ipersist HclosedCh'] + FIN_PRE[:6] +
           ['imodintro', 'unfold leasingInit', 'iexists ch, γ', 'iframe HclosedCh Hunk'],
)

SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3election'] = dict(
    doc='''Its fact (`v3electionInit`, `etcdserver/api/v3election/Base.lean`; the auth plan's A3c,
2026-10-24): `ErrMissingLeaderKey` holds a fixed non-nil error. Its initializer allocates it,
initializes its imports and runs its translated initializer (an `errors.New` call, `election.go`;
Perennial's `context.wp_New_errorString`).''',
    imports=['Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar'],
    alloc_types={'ErrMissingLeaderKey': 'GoInterface'},
    before={'$end': ['try wp_auto',
        'wp_apply _root_.Perennial.context.wp_New_errorString as %xM ⟨-, #MM⟩', 'try wp_auto']},
    finish=['ipersist HErrMissingLeaderKey'] + FIN_PRE[:6] +
           ['imodintro', 'unfold v3electionInit', 'iexists _; iexact HErrMissingLeaderKey'],
)

# (2026-10-24, the auth plan's S4e) the permission type's name maps, translated: the store's
# `RoleGrantPermission` looks the granted type's name up for its log line
SPECIAL['go_etcd_io.etcd.api.v3.authpb'] = dict(
    doc='''Its fact (`authpbInit`, `cache/v3/Base.lean`): `Permission_Type_name` holds a map, read-only
for good, whose entries are the permission types' names (`0` `READ`, `1` `WRITE`, `2`
`READWRITE`). Its initializer allocates and sets the two translated name maps
(`Permission_Type_name`, `Permission_Type_value`: `map[int32]string`/`map[string]int32` literals,
`auth.pb.go`), initializes its imports and runs its other variables' untranslated initializers (the
generated protobuf descriptors), which the trust-boundary axiom `opaqueInitsOk` says run.''',
    alloc_types={'Permission_Type_name': 'Loc', 'Permission_Type_value': 'Loc'},
    before={
        'Permission_Type_name': [
            'try wp_auto',
            'wp_apply (wp_map_make1 (K := w32) (V := GoString) go.int32 go.string) as %mn Hmn',
            'try wp_auto',
            'repeat (wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hmn as Hmn; try wp_auto)'],
        'Permission_Type_value': [
            'try wp_auto',
            'wp_apply (wp_map_make1 (K := GoString) (V := w32) go.string go.int32) as %mv Hmv',
            'try wp_auto',
            'repeat (wp_apply (wp_mapInsert (K := GoString) (V := w32) go.string) $$ Hmv as Hmv; try wp_auto)']},
    finish=['ipersist HPermission_Type_name', 'ipersist Hmn'] + [
        'iframe Hown', 'imodintro', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
        'is_pkg_init_finish', 'try (isplitl []; · (imodintro; itrivial))', 'imodintro',
        'unfold go_etcd_io.etcd.cache.v3.authpbInit',
        'iexists _, _', 'iframe #', 'ipureintro', 'simp (config := {decide := true})'],
)

# (etcd-small-3, 2026-11-23, etcd-grove#39) `mvccpb`: `Event_EventType_name`, which
# `Event_EventType.String`'s trusted model reads (until then skipped; the fact `True`)
SPECIAL['go_etcd_io.etcd.api.v3.mvccpb'] = dict(
    doc='''Its fact (`mvccpbInit`, `cache/v3/Base.lean`; etcd-grove#39, 2026-11-23, `True` until then):
`Event_EventType_name` holds a map with `mvccpb.eventTypeNames` (`0` `PUT`, `1` `DELETE`), both
read-only for good: `Event_EventType.String`'s trusted model reads it. Its initializer allocates and
sets the translated name map (a `map[int32]string` literal, `kv.pb.go`), initializes its imports and
runs its trusted `init` (a no-op model).''',
    alloc_types={'Event_EventType_name': 'Loc'},
    before={
        'Event_EventType_name': [
            'try wp_auto',
            'wp_apply (wp_map_make1 (K := w32) (V := GoString) go.int32 go.string) as %mn Hmn',
            'try wp_auto',
            'repeat (wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ Hmn as Hmn; try wp_auto)']},
    finish=['ipersist HEvent_EventType_name', 'ipersist Hmn'] + [
        'iframe Hown', 'imodintro', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
        'is_pkg_init_finish', 'try (isplitl []; · (imodintro; itrivial))', 'imodintro',
        'unfold go_etcd_io.etcd.cache.v3.mvccpbInit go_etcd_io.etcd.cache.v3.mvccpb.eventTypeNames',
        'iexists _', 'iframe #'],
)

# (prove-grpc3, 2026-11-21) grpc's `resolver`, in the closure since `internal/resolver`'s `New` is
# translated (it imports `resolver/manual`): its two package variables, translated.
SPECIAL['google_golang_org.grpc.resolver'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its two variables and runs their translated
initializers (`m = make(map[string]Builder)`, `defaultScheme = "passthrough"`, `resolver.go:38-43`),
after initializing its imports (`serviceconfig`, `attributes`: types only).''',
    alloc_types={'m': 'Loc', 'defaultScheme': 'GoString'},
    before={
        'm': ['try wp_auto',
              'wp_apply (wp_map_make1 (K := GoString) (V := GoInterface) go.string '
              'google_golang_org.grpc.resolver.Builder.ty) as %mb Hmb',
              'try wp_auto'],
        'defaultScheme': ['try wp_auto']},
)

_VERS = ['V3_0', 'V3_1', 'V3_2', 'V3_3', 'V3_4', 'V3_5', 'V3_6', 'V3_7', 'V3_8', 'V3_9', 'V4_0']
_SEMVER_NEW = ('EtcdGrove.semver.New.wp_proof (EtcdGrove.semver.Version.String.wp_proof '
               '_root_.Perennial.bytes.Buffer.wp_Write _root_.Perennial.bytes.Buffer.wp_String '
               '_root_.Perennial.fmt.wp_Fprintf)')
def semver_new_steps(x):
    """`x = *semver.New(...)`: `semver.New`'s spec (a read-only version), then the load."""
    return ['try wp_auto',
            f'wp_apply ({_SEMVER_NEW}) as %p{x} ⟨%N{x}, %o{x}, #P{x}⟩',
            'try wp_auto']
SPECIAL['go_etcd_io.etcd.api.v3.version'] = dict(
    doc='''Its fact (`api/v3/version/PkgInit.lean`): `Version` holds `"3.8.0-alpha.0"`, `V3_6`, `V3_7` and `V3_8`
fixed values and `MinClusterVersion` `"3.0.0"`. Its initializer allocates and sets its translated string
variables (`version.go`: `MinClusterVersion`, `Version`, `APIVersion`, `GitSHA`; translated since
2026-11-19, until then the trust-boundary axioms `Version_init` and `MinClusterVersion_init`), its `semver`
versions (`V3_0 = *semver.New(3, 0, 0, "", "")`, ...: `semver.New`'s spec, proved over the real code) and
`AllVersions` (a slice literal of them; prove-initleft, 2026-11-21: until then the trust-boundary axioms
`V3_6_init` and `opaqueInitsOk`), and runs its translated `init` function (prove-ps2-initfuncs,
2026-11-22; until then the trust-boundary axiom `initFuncsOk`): `APIVersion` set to
`fmt.Sprintf("%d.%d", ver.Major(), ver.Minor())` of `semver.NewVersion(Version)` when that parses
(`NewVersion`'s spec, the trust boundary; `Major`/`Minor` proved), left as it was otherwise.''',
    alloc_types=dict({x: 'GoString' for x in ['MinClusterVersion', 'Version', 'APIVersion', 'GitSHA']},
                     **{x: 'github_com.Masterminds.semver.v3.Version' for x in _VERS}, AllVersions='GoSlice'),
    before=dict({x: semver_new_steps(x) for x in _VERS},
                AllVersions=['try wp_auto',
                             'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sav ⟨Sav, -⟩',
                             'try wp_auto']),
    imports=['Proof.github_com.Masterminds.semver.v3.New',
             'Proof.github_com.Masterminds.semver.v3.Version__String',
             'Perennial.Proof.bytes.Link',
             'Proof.github_com.Masterminds.semver.v3.NewVersion',
             'Proof.github_com.Masterminds.semver.v3.Version__Major',
             'Proof.github_com.Masterminds.semver.v3.Version__Minor',
             'Proof.fmt.SprintfPure'],
    # (prove-ps2-initfuncs, 2026-11-22) `init()` (`version.go`): `APIVersion` from `NewVersion(Version)`
    after={'init.«0»': [
        'wp_apply EtcdGrove.semver.NewVersion.wp_proof as %pv %err Hr',
        'try wp_auto',
        'wp_bind (If _ _ _)',
        'iapply (wp_wand_r (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ s : GoString, globalAddr APIVersion ↦ s)))',
        'isplitl [Hr HAPIVersion ver]',
        '· icases Hr with (⟨%Hok, %x, #Hx, -⟩ | %Hbad)',
        '  · obtain ⟨-, Herr⟩ := Hok',
        '    subst Herr',
        '    wp_auto',
        '    wp_apply EtcdGrove.semver.Version.Major.wp_proof',
        '    wp_apply EtcdGrove.semver.Version.Minor.wp_proof',
        '    wp_apply (wp_slice_literal (l := [_, _]))',
        '    try (isplitr; (ipureintro; rfl))',
        '    iintro %sla ⟨Hargs, -⟩',
        '    try wp_auto',
        '    wp_apply (EtcdGrove.fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%d.%d"',
        '      [.dir none _root_.Perennial.fmt.verb_d, .lit go!".", .dir none _root_.Perennial.fmt.verb_d] _ _ _ _ (by fmt_encode) (by fmt_fits)',
        '      (.int _ _ _ _ (.uint64 _) (.int _ _ _ _ (.uint64 _) .nil))) $$ [$Hargs] as %str -',
        '    try wp_auto',
        '    isplitr',
        '    · ipureintro; rfl',
        '    iexists _; iexact HAPIVersion',
        '  · obtain ⟨-, Herr⟩ := Hbad',
        '    cases err with',
        '    | nil => exact absurd rfl Herr',
        '    | ok i =>',
        '      simp only',
        '      try wp_auto',
        '      isplitr',
        '      · ipureintro; rfl',
        '      iexists _; iexact HAPIVersion',
        'iintro %v ⟨%Hv, %s, HAPIVersion⟩',
        'subst Hv',
        'try wp_auto']},
    finish=['ipersist HVersion', 'ipersist HV3_6', 'ipersist HMinClusterVersion',
            'ipersist HV3_7', 'ipersist HV3_8',
            # (b1-schema, 2026-12-04) `V3_5`, which `schema.UnsafeDetectSchemaVersion` returns
            'ipersist HV3_5',
            # (pinEr, 2026-12-16) `APIVersion`, which `client/v3`'s `withVersion` sends
            'ipersist HAPIVersion',
            # (p2-su-start, 2026-12-25) `GitSHA`, which `embed`'s `print` logs
            'ipersist HGitSHA'] + FIN_PRE[:6],
)

# (the lease-renew plan, 2026-11-01) names only: `LeaseRenew` reads `LeasePrefix`
SPECIAL['go_etcd_io.etcd.server.v3.lease.leasehttp'] = dict(
    doc='''Its fact (`lease/leasehttp/Base.lean`): `LeasePrefix` holds `"/leases"` (#89 Q1, 2026-12-04: was
some string). Its initializer
sets the translated `LeasePrefix` (`"/leases"`) and `LeaseInternalPrefix` (`http.go`; until
2026-11-19 the trust-boundary axiom `LeasePrefix_init`), and (prove-errinits, 2026-11-19) its other
variables, `applyTimeout` (`time.Second`) and `ErrLeaseHTTPTimeout` (`errors.New`), translated (until
then `opaqueInitsOk`).''',
    alloc_types={'LeasePrefix': 'GoString', 'LeaseInternalPrefix': 'GoString', 'applyTimeout': 'w64'},
    # (#85, 2026-12-04) the fact also gives `LeaseInternalPrefix`, `applyTimeout` and
    # `ErrLeaseHTTPTimeout`'s `errors.New` error (`leasehttpInit`), which the peer lease handler reads
    finish=['ipersist HLeasePrefix', 'ipersist HLeaseInternalPrefix', 'ipersist HapplyTimeout',
            'ipersist HErrLeaseHTTPTimeout'] + FIN_PRE[:6] +
           ['try (isplitl []; · (imodintro; itrivial))', 'imodintro', 'try unfold leasehttpInit',
            'simp only [EtcdGrove.errorsNewVar]',
            'try (isplitr; · iexact HLeasePrefix)',
            'isplitr', '· iexact HLeaseInternalPrefix',
            'isplitr', '· iexists _; iexact HapplyTimeout',
            # (T5(b), 2026-12-05) and its message cell (`errVarCell`)
            'isplit', '· iexists _; iframe #',
            'unfold EtcdGrove.errVarCell; iexists _; iframe HErrLeaseHTTPTimeout CErrLeaseHTTPTimeout'],
)
newvars_cfg(SPECIAL['go_etcd_io.etcd.server.v3.lease.leasehttp'], ['ErrLeaseHTTPTimeout'], cell=True)

# (prove-errinits, 2026-11-19) packages whose fact is `True`, with their `errors.New` / `fmt.Errorf`
# variables translated (until then `opaqueInitsOk`)
SPECIAL['go_etcd_io.etcd.client.pkg.v3.transport'] = newvars_cfg(dict(
    doc='''Its fact (`transportInit`, `transport/PkgInit.lean`; real start-up, 2026-12-24, `True` until then): `ErrNotTCP`
holds its `errors.New` error. Its initializer initializes its imports, allocates its one variable, `ErrNotTCP`, and
runs its translated initializer (`limit_listen.go`: an `errors.New` call; until 2026-11-19 untranslated,
`opaqueInitsOk`).''',
    finish=['ipersist HErrNotTCP'] + FIN_PRE[:6] + [
            'imodintro', 'unfold transportInit EtcdGrove.errorsNewVar', 'iexists _', 'iframe HErrNotTCP', 'iexact MErrNotTCP']), ['ErrNotTCP'])
# (real start-up, 2026-12-24) cmux (`Code/github_com/soheilhy/cmux.toml`): its variables' values
SPECIAL['github_com.soheilhy.cmux'] = newvars_cfg(dict(
    doc='''Its fact (`cmuxInit`, `cmux/PkgInit.lean`): `ErrListenerClosed`, `ErrServerClosed` and `noTimeout` hold
their values. Its initializer initializes its imports, allocates its variables and runs their translated
initializers.''',
    alloc_types={'ErrListenerClosed': 'GoString', 'noTimeout': 'w64', 'defaultHTTPMethods': 'GoSlice'},
    before={'defaultHTTPMethods': ['try wp_auto', 'wp_apply (wp_slice_literal (V := GoString) (l := _)); isplitr; (· ipureintro; rfl); iintro %sMethods -', 'try wp_auto']},
    finish=['ipersist HErrListenerClosed', 'ipersist HErrServerClosed', 'ipersist HnoTimeout'] + FIN_PRE[:6] + [
            'imodintro', 'unfold cmuxInit EtcdGrove.errorsNewVar', 'iframe HErrListenerClosed', 'isplitl []',
            '· iexists _; iframe HErrServerClosed; iexact MErrServerClosed', '· rw [show zero_val w64 = W64 0 from rfl]; iexact HnoTimeout']), ['ErrServerClosed'])
# (#101 item 8, 2026-12-21) the ordering KV: its one variable translated (`errors.New`), its fact `True`
SPECIAL['go_etcd_io.etcd.client.v3.ordering'] = newvars_cfg(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates its one variable,
`ErrNoGreaterRev`, and runs its translated initializer (`util.go`: an `errors.New` call).'''), ['ErrNoGreaterRev'])
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.version'] = newvars_cfg(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and
runs their translated initializers (`errors.go`: `errors.New` calls; until 2026-11-19 untranslated,
`opaqueInitsOk`).'''), ['ErrInvalidDowngradeTargetVersion', 'ErrDowngradeInProcess', 'ErrNoInflightDowngrade'])
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery'] = newvars_cfg(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and
runs their translated initializers (`discovery.go`: `errors.New` calls, and the retry bounds
`nRetries = uint(math.MaxUint32)` and `maxExponentialRetries = uint(8)`; until 2026-11-19
untranslated, `opaqueInitsOk`).''',
    alloc_types={'nRetries': 'w64', 'maxExponentialRetries': 'w64'}),
    ['ErrInvalidURL', 'ErrBadSizeKey', 'ErrSizeNotFound', 'ErrFullCluster', 'ErrTooManyRetries'])

# (grpcerrmap, 2026-11-26) its fact: its three error variables (`versionErrMsgs`, `membership/PkgInit.lean`),
# keys of `v3rpc`'s error map
_VER = SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.version']
_VER['doc'] = '''Its fact (`membership/PkgInit.lean`; grpcerrmap, 2026-11-26, `True` until then): every error
variable its `errors.New` error (`errorsNewVars versionErrMsgs`), keys of `v3rpc`'s error map. Its
initializer initializes its imports, allocates its variables and runs their translated initializers
(`errors.go`: `errors.New` calls; until 2026-11-19 untranslated, `opaqueInitsOk`).'''
_VER['finish'] = ([f'ipersist H{x}' for x in ['ErrInvalidDowngradeTargetVersion', 'ErrDowngradeInProcess',
                                               'ErrNoInflightDowngrade']] + FIN_PRE[:6] +
    ['imodintro',
     'unfold go_etcd_io.etcd.server.v3.etcdserver.version.versionErrMsgs',
     'simp only [EtcdGrove.errorsNewVars, EtcdGrove.errorsNewVar]',
     'iframe #'])


# The k8s etcd3 store's packages (stage 6g, 2026-10-23): their facts are in
# `Proof/k8s_io/apiserver/pkg/storage/etcd3/Base.lean`.
_K3 = 'k8s_io.apiserver.pkg.storage.etcd3'
SPECIAL[_K3 + '.metrics'] = dict(
    doc='''Its fact (`metricsInit`, `storage/etcd3/Base.lean`): `ErrTransactionConflict` holds an
`errors.New("transaction conflict")` error (`EtcdGrove.errorsNewVar`). Its initializer runs its
variables' initializers (`metrics.go`): the one the fact reads translated (an `errors.New` call,
`metrics.go:42` at the apiserver pin `9c4ec15b8038`; until 2026-11-19 the trust-boundary axiom
`errorsNewVarsInit`), the others untranslated (`opaqueInitsOk`).''',
    # (premise fixes 3, 2026-11-10, decided by etcd-grove-81) `errors.New`, as Go has it (it was a
    # custom axiom giving some error): `txnError`'s result is then one grpc's `status` accepts
    # (`statusErrOk`), which `metrics.RecordEtcdRequest` needs
    finish=['ipersist HErrTransactionConflict'] + FIN_PRE + [
            'unfold k8s_io.apiserver.pkg.storage.etcd3.metricsInit EtcdGrove.errorsNewVar',
            'iexists _', 'iframe HErrTransactionConflict', 'iexact MErrTransactionConflict'],
)
newvars_cfg(SPECIAL[_K3 + '.metrics'], ['ErrTransactionConflict'])

# KEP-6404 (2026-10-26): the watch cache's metrics; their facts are in
# `Proof/k8s_io/apiserver/pkg/storage/cacher/Base.lean`.
SPECIAL['k8s_io.apiserver.pkg.storage.cacher.metrics'] = dict(
    doc='''Its fact (`cacherMetricsInit`, `storage/cacher/Base.lean`): `WatchCacheReadWait` holds a
histogram vector of the labels `group` and `resource`. Its initializer runs its variables'
untranslated initializers (`metrics.go`); the trust-boundary axiom `WatchCacheReadWait_init` states
the one the fact reads (`compbasemetrics.NewHistogramVec(..., []string{"group", "resource"})`),
`opaqueInitsOk` the others.''',
    custom={'WatchCacheReadWait': dict(
        doc='/-- `WatchCacheReadWait = compbasemetrics.NewHistogramVec(..., []string{"group", "resource"})`\n(`metrics.go`): a `*HistogramVec` with those labels (`kmetrics.vecLabels`). -/',
        post='∃ v : Loc, globalAddr WatchCacheReadWait ↦ v ∗ ⌜EtcdGrove.kmetrics.vecLabels v [go!"group", go!"resource"]⌝',
        pat='⟨%v@, H@, %L@⟩')},
    finish=['ipersist HWatchCacheReadWait'] + FIN_PRE[:7] + [
            'imodintro', 'iexists _', 'iframe HWatchCacheReadWait', 'ipureintro',
            'exact LWatchCacheReadWait'],
)

SPECIAL['k8s_io.apiserver.pkg.util.feature'] = dict(
    doc='''Its fact (`featureInit`, `storage/etcd3/Base.lean`): `DefaultMutableFeatureGate` and
`DefaultFeatureGate` hold the same feature gate. Its initializer allocates `DefaultFeatureGate`,
initializes its import (`component-base/featuregate`, names-only), runs `DefaultMutableFeatureGate`'s
untranslated initializer (`feature_gate.go`), which the trust-boundary axiom
`DefaultMutableFeatureGate_init` (`featuregate.NewFeatureGate()`: a gate) states, and
`DefaultFeatureGate`'s translated one (`DefaultFeatureGate = DefaultMutableFeatureGate`, a conversion
between interface types, which keeps the gate). (Sweep repairs 1, B5, 2026-11-08: until then
`DefaultFeatureGate_init` gave a gate whose `Enabled` answered any `bool` for any feature, false of an
unregistered one, and `DefaultMutableFeatureGate` was `opaqueInitsOk`'s, unlinked; the gate's specs
are now `features`' registration's, `features.init_0_ok`. Until 2026-11-23, #36, `DefaultFeatureGate`'s
initializer was untranslated, the trust-boundary axiom `DefaultFeatureGate_init`.)''',
    alloc_types={'DefaultFeatureGate': 'GoInterface'},
    custom={
        'DefaultMutableFeatureGate': dict(
            doc='/-- `DefaultMutableFeatureGate = featuregate.NewFeatureGate()` (`feature_gate.go`): a feature gate, a `*featureGate` (`NewFeatureGate` returns one, `feature_gate.go:352-355`; the dynamic type pinned since etcd-grove#94 dyn, 2026-12-15), no Kubernetes feature registered yet (`features`\' `init` registers them, `features.init_0_implOk`). -/',
            post='∃ g : GoInterfaceOk, ⌜g.ty = go.GoType.PointerType k8s_io.component_base.featuregate.featureGate.ty⌝ ∗ globalAddr DefaultMutableFeatureGate ↦ GoInterface.ok g',
            # (etcd-grove#94, E 7752184518) the witness uses `go.Semantics` (`wp_GlobalAlloc`): the axiom
            # takes it explicitly (premise only), so the witness takes no class the axiom lacks
            classes='[go.Semantics]',
            pat='⟨%g@, %hg@, H@⟩',
            # (etcd-grove#94, 2026-12-15) its model: allocate the variable (goose emits no allocation
            # for an untranslated variable: its `init` is its whole initialization) and store a non-nil
            # interface value, a `*featureGate` (`NewFeatureGate`'s result type), here nil
            witness_doc='The witness allocates the variable and stores a non-nil interface value, a '
                        '`*featureGate` as `featuregate.NewFeatureGate()` returns (here a nil one: the post '
                        'says only that the interface is not nil and its dynamic type). It allocates the cell at the interface type `error`: the '
                        'variable\'s own type `featuregate.MutableVersionedFeatureGate` is axiomatized (goose\'s gap G1), '
                        'with no typed-value instance, and an interface cell is the same whatever its method set.',
            witness='''λ: <>,
      go.GlobalAlloc DefaultMutableFeatureGate go.error #() ;;
      GlobalVarAddr DefaultMutableFeatureGate #() <-[go.error] #(interface.mkOk (go.GoType.PointerType
          k8s_io.component_base.featuregate.featureGate.ty) #(null : Loc))''',
            witness_proof=['wp_start',
                           'wp_apply wp_GlobalAlloc (V := GoInterface) DefaultMutableFeatureGate go.error as HG',
                           'iapply HΦ',
                           'iexists _',
                           'iframe HG',
                           'ipureintro; rfl'])},
    before={'DefaultFeatureGate': ['try wp_auto']},
    finish=['ipersist HDefaultMutableFeatureGate', 'ipersist HDefaultFeatureGate'] + FIN_PRE[:6] + [
            'imodintro', 'iexists gDefaultMutableFeatureGate', 'iframe #',
            'try (ipureintro; exact hgDefaultMutableFeatureGate)'],
)

# (k8s 7e Freeze review, etcd-grove-81, 2026-11-10) pflag's opaque initializers: what they assumed
# (`CommandLine = NewFlagSet(os.Args[0], ExitOnError)` indexes `os.Args`) is now the reason of their
# goose `[[skip]]` entry (`Code/github_com/spf13/pflag.toml`; #23, 2026-11-22), not `opaqueInitsOk`'s.

# (k8s 7e-1, 2026-11-10, decided by etcd-grove-81) grpc's fact: `EnableTracing` holds `false`
SPECIAL['google_golang_org.grpc'] = dict(
    doc='''Its fact (`grpcInit`, `cache/v3/Base.lean`): `EnableTracing` holds `false` for good. Its
initializer initializes its imports, allocates `EnableTracing` (`var EnableTracing bool`,
`trace.go:33` at v1.84.0: translated, no initializer, so its cell holds `false`), runs the
untranslated initializers of its other variables (`X.init`, axioms of the translation), which the
trust-boundary axiom `opaqueInitsOk` says run without panicking, and its untranslated `init`
functions, which the trust-boundary axiom `initFuncsOk` says return. (Until 2026-11-19 the cell
came from the trust-boundary axiom `DefaultBackoffConfig_init`.) No translated code writes
`EnableTracing`; a program that writes it (etcd's `embed` at log level debug, grpc-proxy `--debug`)
gets no proof: it would need the cell, which `finish` makes persistent.''',
    alloc_types={'EnableTracing': 'Bool'},
    finish=['ipersist HEnableTracing'] + FIN_PRE[:6],
)
# (phase 7 S2 core, 2026-11-23, notes/phase7-plan.md §0a) the variables the client attempt's code
# reads, translated with their initializers (until then goose `[[skip]]`s): `errors.New` of
# constants (Perennial's `errors.wp_New_errorString`), `ErrClientConnClosing = status.Error(...)` of
# a constant code other than `OK` (`status.Error.wp_proof`, the existing trust-boundary axiom of
# grpc's `status`), and the slice literals of codes `transportFailureCodes` and `http2ErrConvTab`.
# The fact says nothing of them yet (`grpcInit`: a reader's proof adds what it needs).
_G = SPECIAL['google_golang_org.grpc']
_G['doc'] = _G['doc'].replace('''runs the
untranslated initializers of its other variables''', '''runs the
translated initializers of `errMalformedFrame`, `errStreamDone` and `errHeaderListTooLarge`
(`errors.New` of a constant: Perennial's `errors.wp_New_errorString`), `ErrClientConnClosing`
(`status.Error` of `codes.Canceled` and a constant: `status.Error.wp_linked`) and the slice literals of
codes `transportFailureCodes` and `http2ErrConvTab` (phase 7 S2 core, 2026-11-23: until then not
translated, goose `[[skip]]`), runs the untranslated initializers of its other variables''')
newvars_cfg(_G, ['errMalformedFrame', 'errStreamDone', 'errHeaderListTooLarge'])
_G['alloc_types'].update({'ErrClientConnClosing': 'GoInterface', 'transportFailureCodes': 'GoSlice',
                          'http2ErrConvTab': 'GoSlice'})
_G['before'].update({
    'ErrClientConnClosing': [
        'try wp_auto',
        'wp_apply _root_.Perennial.EtcdGrove.status.Error.wp_linked as %rErrClientConnClosing -',
        '· ipureintro; simp only [google_golang_org.grpc.codes.OK]; exact fun h => absurd (go.intoVal_inj h) (by decide)'],
    'transportFailureCodes': [
        'try wp_auto',
        'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %stransportFailureCodes ⟨StransportFailureCodes, -⟩',
        'try wp_auto'],
    'http2ErrConvTab': [
        'try wp_auto',
        'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %shttp2ErrConvTab ⟨Shttp2ErrConvTab, -⟩',
        'try wp_auto'],
})
_G['imports'].append('Proof.google_golang_org.grpc.status.ErrorLinked')
# (phase 7 S2 core, 2026-11-23) `metadataFromOutgoingContextRaw = internal.FromOutgoingContextRaw.(func(...))`
# (`stream.go:53`; until then a goose `[[skip]]`): the load through `internal`'s invariant gives
# `metadata.fromOutgoingContextRaw` (`metadata`'s fact: its `init` stored it), whose type is the asserted one
_G['doc'] = _G['doc'].replace('''runs the untranslated initializers of its other variables''', '''runs the
translated initializer of `metadataFromOutgoingContextRaw` (the type assertion of
`internal.FromOutgoingContextRaw`, which `metadata`'s fact says holds `metadata.fromOutgoingContextRaw`:
`grpc/internal/FromOutRaw.lean`, `wp_load_fromOutRaw`; phase 7 S2 core, 2026-11-23, until then a goose
`[[skip]]`), runs the untranslated initializers of its other variables''')
_G['alloc_types']['metadataFromOutgoingContextRaw'] = 'GoFunc'
_G['before']['metadataFromOutgoingContextRaw'] = [
    'try wp_auto',
    'ihave #Hmdi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.metadata.metadataInit (hG := hG) : IProp GF) $$ []',
    '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.metadata}',
    'wp_apply (EtcdGrove.grpcInternal.wp_load_fromOutRaw (hG := hG) _ _) $$ [Hmdi Hown] as Hown',
    '· iframe Hown Hmdi',
    'try wp_auto']
_G['imports'].append('Proof.google_golang_org.grpc.internal.FromOutRaw')
# (W1, 2026-11-26, one batch) grpc's fact gains, read-only for good: `metadataFromOutgoingContextRaw`'s
# value (the load above), `globalServerOptions` (nil, no initializer) and `defaultServerOptions` (its
# literal, translated: until then a goose `[[skip]]`), the last two read by `NewServer`'s proof
_CB = '_root_.Perennial.go_etcd_io.etcd.cache.v3'
_G['doc'] = _G['doc'].replace('''Its fact (`grpcInit`, `cache/v3/Base.lean`): `EnableTracing` holds `false` for good.''',
    '''Its fact (`grpcInit`, `cache/v3/Base.lean`): `EnableTracing` holds `false` for good; and (W1,
2026-11-26) `metadataFromOutgoingContextRaw` holds `metadata.fromOutgoingContextRaw`,
`globalServerOptions` the nil slice and `defaultServerOptions` its literal (`grpcDefaultSrvOpts`), each
read-only for good. It runs `defaultServerOptions`' translated initializer, a struct literal of
constants (until then a goose `[[skip]]`).''')
assert '(W1,\n2026-11-26)' in _G['doc']
_G['alloc_types']['defaultServerOptions'] = 'google_golang_org.grpc.serverOptions'
_G['before']['defaultServerOptions'] = ['try wp_auto']
# (#81 group D stage 3, 2026-12-03) and `globalDialOptions`, `globalPerTargetDialOptions` (nil, no
# initializer; written only by the closures in `internal`'s write-only hooks), read by `NewClient`
_G['finish'] = (['ipersist HEnableTracing', 'ipersist HmetadataFromOutgoingContextRaw',
                 'ipersist HglobalServerOptions', 'ipersist HdefaultServerOptions',
                 'ipersist HglobalDialOptions', 'ipersist HglobalPerTargetDialOptions',
                 'ipersist HerrNoTransportSecurity', 'ipersist HerrTransportCredsAndBundle',
                 'ipersist HerrNoTransportCredsInBundle', 'ipersist HerrTransportCredentialsMissing'] + FIN_PRE +
                # (the fact's first conjunct may be split off by FIN_PRE's `try (isplitl []; …)`)
                [f'try unfold {_CB}.grpcInit', 'try iframe HEnableTracing',
                 'iframe HmetadataFromOutgoingContextRaw HglobalServerOptions',
                 'iframe HglobalDialOptions HglobalPerTargetDialOptions', 'iframe Hreg',
                 'isplitl [HerrNoTransportSecurity HerrTransportCredsAndBundle HerrNoTransportCredsInBundle '
                 'HerrTransportCredentialsMissing]',
                 '· iexists xerrNoTransportSecurity, xerrTransportCredsAndBundle, xerrNoTransportCredsInBundle, '
                 'xerrTransportCredentialsMissing',
                 '  iframe HerrNoTransportSecurity HerrTransportCredsAndBundle HerrNoTransportCredsInBundle '
                 'HerrTransportCredentialsMissing',
                 'iexists _; iframe HdefaultServerOptions', 'ipureintro',
                 # (d4-deccx, 2026-12-22) a check, not part of the fact: `srvOptsIs` names the variable
                 '-- its buffer sizes are 32 KiB and its keepalive parameters zero (what `srvOptsIs` relies on;',
                 '-- checked here, not stated by the package fact)',
                 'refine (fun (so : google_golang_org.grpc.serverOptions)',
                 f'    (h : {_CB}.grpcDefaultSrvOpts so ∧',
                 "      so.writeBufferSize' = W64 32768 ∧ so.readBufferSize' = W64 32768 ∧",
                 "      so.keepaliveParams' = zero_val _) => h.1) _ ?_",
                 'refine ⟨?_, rfl, rfl, rfl⟩',
                 f'unfold {_CB}.grpcDefaultSrvOpts',
                 'refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl'])

# (#81 grpc registry, 2026-12-03) grpc's initializer freezes `resolver`'s registry, after its imports
# `internal/resolver/passthrough` and `unix` (called through their `_done` forms: lower bounds of them
# initialized), and its fact gains the frozen map (`resolverRegistry`, `regFrozen`), which `NewClient` reads
_G['doc'] = _G['doc'].replace('''Its fact (`grpcInit`, `cache/v3/Base.lean`): `EnableTracing` holds `false` for good;''',
    '''Its fact (`grpcInit`, `cache/v3/Base.lean`): `EnableTracing` holds `false` for good; (#81 grpc
registry, 2026-12-03) `resolver`'s registry is frozen (`resolverRegistry`, `regFrozen`): its initializer
calls `internal/resolver/passthrough`'s and `unix`'s through their `_done` forms and, at its end, takes the
map out of `resolver`'s init-time invariant for good (`resolver_freeze`);''')
assert '(#81 grpc\nregistry' in _G['doc']
_G['done_imports'] = ['google_golang_org.grpc.internal.resolver.passthrough',
                      'google_golang_org.grpc.internal.resolver.unix']
_G['imports'].append('Proof.google_golang_org.grpc.resolver.Registry')
_G['finish'] = [
    f'ihave #Hptf : ({_CB}.google_golang_org.grpc.resolver.passthroughInit (hG := hG) : IProp GF) $$ []',
    '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.internal.resolver.passthrough}',
    'imod (EtcdGrove.grpcResolver.resolver_freeze _ _) $$ Hptf {Hlb:google_golang_org.grpc.internal.resolver.passthrough} '
    '{Hlb:google_golang_org.grpc.internal.resolver.unix} Hown with ⟨Hown, #Hreg⟩'] + _G['finish']

# (sweep repairs 1, B5, 2026-11-08) the default gate's registration: `features`' `init`
SPECIAL['k8s_io.apiserver.pkg.features'] = dict(
    doc='''Its fact (`featuresInit`, `storage/etcd3/Base.lean`): `DefaultFeatureGate` holds a gate with
the specs of `k8sfeature.featureGateOk` (`util/feature/Gate.lean`: `Enabled` of the queried
features, `Set` of one to its `k8sSetValue`). Its initializer initializes its import (`util/feature`, whose
fact gives the gate, a `*featureGate`) and runs its trusted `init` (`kube_features.go:347-350`,
`DefaultMutableFeatureGate.AddVersioned(...)` and `zpagesfeatures.AddFeatureGates(...)` under
`runtime.Must`), whose model is the `opaque` body `init.«0».impl` (`TrustedCode/k8s_io/apiserver/pkg/features.lean`)
and whose trust-boundary axiom `init_0_implOk` says it registers the package's features with that gate
(etcd-grove#94 dyn, 2026-12-15; until then the axiom `init_0_ok`, about the table entry `@! init.«0»` and
a gate of any dynamic type).''',
    finish=FIN_PRE[:6] + ['imodintro', 'iexists _', 'iframe #'],
)

# (etcd-grove#94 dyn, 2026-12-15) `features`' `init`, trusted (an `opaque` body): its axiom is about that
# body and the `*featureGate` `DefaultMutableFeatureGate` holds (`util/feature`'s fact pins the dynamic
# type), and it takes the package's `Assumptions`, which pin `(*featureGate).Enabled`/`Set` (trusted,
# `opaque`) that `featureGateOk` claims; no witness (`featureGateOk` is over the opaque `featureOffRaw`/
# `featureOnRaw` and the opaque methods: notes/axiom-review/pindyn-prod.md)
opaque_initfn_cfg(SPECIAL['k8s_io.apiserver.pkg.features'], 'k8s_io.apiserver.pkg.features',
    "`runtime.Must(utilfeature.DefaultMutableFeatureGate.AddVersioned(defaultVersionedKubernetesFeatureGates))`; "
    "`runtime.Must(zpagesfeatures.AddFeatureGates(utilfeature.DefaultMutableFeatureGate))`",
    "Go runs it at program start, and the k8s programs start.")
SPECIAL['k8s_io.apiserver.pkg.features']['opaque_initfn']['init.«0»'].update(
    doc='''/-- **The trust boundary: `k8s_io.apiserver.pkg.features`' `init` (`init.«0»`, `kube_features.go:347-350`)
registers the package's features (and component-base's zpages features) with the default gate.** Its body
is the `opaque` `init.«0».impl` (`TrustedCode/k8s_io/apiserver/pkg/features.lean`), to which the package's
`Assumptions` pin the function table (`init.«0»_unfold`). Given the `*featureGate` `g`
`DefaultMutableFeatureGate` holds (`featuregate.NewFeatureGate()` returns a `*featureGate`,
`feature_gate.go:352-355`; `util/feature`'s fact), it returns (`AddVersioned` of the registered table
succeeds: Go runs it at every start, under `runtime.Must`), and the gate then has the specs of
`featureGateOk` (`util/feature/Gate.lean`). It takes the package's `Assumptions`, whose
`featureGate.TypeAssumptions` pin `(*featureGate).Enabled` and `Set` to their `opaque` bodies
(`TrustedCode/k8s_io/component_base/featuregate.lean`), the methods `featureGateOk` names. (Until
etcd-grove#94 dyn, 2026-12-15, `init_0_ok`: about the table entry `@! init.«0»` and a gate `g` of any
dynamic type, whose `Enabled`/`Set` no class constrained.) No model: `featureGateOk`'s answers are over the
opaque `featureOffRaw`/`featureOnRaw`. -/''',
    custom=['axiom init_0_implOk [_root_.Perennial.k8s_io.apiserver.pkg.features.Assumptions] : ∀ g : GoInterfaceOk,',
            '    {{ (⌜g.ty = go.GoType.PointerType k8s_io.component_base.featuregate.featureGate.ty⌝ ∗',
            '        globalAddr k8s_io.apiserver.pkg.util.feature.DefaultMutableFeatureGate ↦□ GoInterface.ok g : IProp GF) }}',
            '      (App (Val init.«0».impl) (Val #()))',
            '    {{ RET #(); EtcdGrove.k8sfeature.featureGateOk g }}',
            ''],
    apply=['ihave #Hfi : (_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.featureInit : IProp GF) $$ []',
           '· iapply isPkgInit_access $$ {Hd:k8s_io.apiserver.pkg.util.feature}',
           'icases Hfi with ⟨%g0, %hg0, #Hmg, #Hdg⟩',
           'wp_func_call',
           'wp_apply (init_0_implOk g0) $$ [] as #Hgate',
           '· iframe #; ipureintro; exact hg0'])

SPECIAL['k8s_io.apiserver.pkg.storage.feature'] = dict(
    doc='''Its fact (`checkerInit`, `storage/etcd3/Base.lean`): `CheckClient` on
`DefaultFeatureSupportChecker`'s checker returns, stated as the call's own WP, the variable's load
included. Its initializer initializes its imports and runs its variables' untranslated initializers
(`feature_support_checker.go`); the trust-boundary axiom `DefaultFeatureSupportChecker_init` states the
one the fact reads (`newDefaultFeatureSupportChecker()`: a `*defaultFeatureSupportChecker`), and the
fact is `storagefeature.checkerInit_of_pin` of it, over the axiom on the method's opaque body
(`storagefeature.defaultFeatureSupportChecker.CheckClient.implOk`, `ImplOk.lean`; etcd-grove#94 N9b,
2026-12-15: until then the init axiom's post was the fact itself, a WP of the interface's table entry);
`opaqueInitsOk` the others.''',
    imports=['Proof.k8s_io.apiserver.pkg.storage.feature.ImplOkWitness'],
    custom={'DefaultFeatureSupportChecker': dict(
        doc='/-- `DefaultFeatureSupportChecker = newDefaultFeatureSupportChecker()` (`feature_support_checker.go:42`, `:77`): a `*defaultFeatureSupportChecker` (etcd-grove#94 N9b: the dynamic type pinned, so that the fact `checkerInit` is about the method\'s opaque body, `checkerInit_of_pin`; until then the post was `checkerInit` itself) (the variable never changes after). -/',
        post='∃ p : Loc, globalAddr DefaultFeatureSupportChecker ↦ (interface.mkOk (go.GoType.PointerType defaultFeatureSupportChecker.ty) #p : GoInterface)',
        pat='⟨%p@, H@⟩',
        # (etcd-grove#94 N9b) its model, as `DefaultMutableFeatureGate`'s: allocate the variable and
        # store a `*defaultFeatureSupportChecker`, here nil
        witness_doc='The witness allocates the variable and stores a `*defaultFeatureSupportChecker`, as '
                    '`newDefaultFeatureSupportChecker()` returns (here a nil one: the post says only the dynamic type). '
                    'It allocates the cell at the interface type `error`, as `DefaultMutableFeatureGate_init_witness` '
                    'does: an interface cell is the same whatever its method set.',
        witness='''λ: <>,
      go.GlobalAlloc DefaultFeatureSupportChecker go.error #() ;;
      GlobalVarAddr DefaultFeatureSupportChecker #() <-[go.error] #(interface.mkOk (go.GoType.PointerType
          defaultFeatureSupportChecker.ty) #(null : Loc))''',
        witness_proof=['wp_start',
                       'wp_apply wp_GlobalAlloc (V := GoInterface) DefaultFeatureSupportChecker go.error as HG',
                       'iapply HΦ',
                       'iexists _',
                       'iexact HG'])},
    finish=['ipersist HDefaultFeatureSupportChecker',
            'ihave #HChk := EtcdGrove.storagefeature.checkerInit_of_pin pDefaultFeatureSupportChecker $$ HDefaultFeatureSupportChecker']
           + FIN_PRE[:6],
)

# (prove-b64clock, 2026-11-20) clockwork's `keyClock = contextKey("clock")`, translated (a string
# conversion, which `wp_auto` runs); `ErrFakeClockDeadlineExceeded`'s `fmt.Errorf("...: %w", ...)` stays
# untranslated (`opaqueInitsOk`): Perennial's `Errorf` model is faithful only for formats without verbs.
SPECIAL['github_com.jonboulle.clockwork'] = dict(alloc_types={'keyClock': 'GoString'})

SPECIAL['encoding.base64'] = dict(
    doc='''Its fact (`base64Init`, `encoding/base64/Base.lean`; the auth plan's E2x, 2026-10-26;
k8s 7e-2, 2026-11-09): `StdEncoding` and `RawURLEncoding` hold fixed `*Encoding`s whose
`EncodeToString` returns the standard encoding (`stdEnc`), resp. the URL encoding without padding
(`rawUrlEnc`), of its argument's bytes, stated as the method call's own WP; so does
`RawStdEncoding`'s, the standard encoding without padding (`rawStdEnc`; phase 7 S2 core, 2026-11-23).
Its initializer allocates its four variables and runs their translated initializers (`base64.go`,
translated with their bodies since 2026-11-20, prove-b64clock; until then the trust-boundary axioms
`StdEncoding_init`, `RawURLEncoding_init` and `opaqueInitsOk`): `NewEncoding` of the two alphabets
(`NewEncoding.wp_proof`; valid alphabets, `stdAlphabet_ok`, `urlAlphabet_ok`), and `WithPadding(NoPadding)`
of each (`Encoding.WithPadding.wp_proof`); the fact's parts from `EncodeToString`'s spec
(`stdEncInit_intro`, `rawUrlEncInit_intro`, `rawStdEncInit_intro`), and (#81 group S, 2026-12-03) the
two decoders' parts with their bytes from `DecodeString`'s `spec_dec` (`stdDecBInit_intro`,
`rawStdDecInit_intro`).''',
    imports=['Proof.encoding.base64.NewEncoding', 'Proof.encoding.base64.Encoding__WithPadding',
             'Proof.encoding.base64.Encoding__EncodeToString', 'Proof.encoding.base64.Encoding__EncodedLen',
             'Proof.encoding.base64.Encoding__Encode', 'Proof.encoding.base64.InitFacts',
             'Proof.encoding.base64.Encoding__DecodeString', 'Proof.encoding.base64.Encoding__DecodedLen',
             'Proof.encoding.base64.decodedLen', 'Proof.encoding.base64.Encoding__Decode',
             'Proof.encoding.base64.Encoding__decodeQuantum', 'Proof.encoding.base64.assemble32',
             'Proof.encoding.base64.assemble64', 'Proof.internal.byteorder.BEPutUint32',
             'Proof.internal.byteorder.BEPutUint64', 'Perennial.Proof.internal.byteorder.Link',
             'Proof.encoding.base64.Encoding__DecodeString_dec', 'Proof.encoding.base64.Encoding__Decode_dec',
             'Proof.encoding.base64.Encoding__decodeQuantum_dec'],
    alloc_types={'StdEncoding': 'Loc', 'URLEncoding': 'Loc', 'RawStdEncoding': 'Loc', 'RawURLEncoding': 'Loc'},
    before={'$end': [
        'try wp_auto',
        'wp_apply (EtcdGrove.base64.NewEncoding.wp_proof _ (by exact EtcdGrove.base64.stdAlphabet_ok.1)',
        '    (by exact EtcdGrove.base64.stdAlphabet_ok.2.1) (by exact EtcdGrove.base64.stdAlphabet_ok.2.2.1)',
        '    (by exact EtcdGrove.base64.stdAlphabet_ok.2.2.2)) as %eS ⟨%encS, HeS, %hS⟩',
        'try wp_auto',
        'wp_apply (EtcdGrove.base64.NewEncoding.wp_proof _ (by exact EtcdGrove.base64.urlAlphabet_ok.1)',
        '    (by exact EtcdGrove.base64.urlAlphabet_ok.2.1) (by exact EtcdGrove.base64.urlAlphabet_ok.2.2.1)',
        '    (by exact EtcdGrove.base64.urlAlphabet_ok.2.2.2)) as %eU ⟨%encU, HeU, %hU⟩',
        'try wp_auto',
        'wp_apply (EtcdGrove.base64.Encoding.WithPadding.wp_proof encS) as %eRS HeRS',
        'try wp_auto',
        'wp_apply (EtcdGrove.base64.Encoding.WithPadding.wp_proof encU) as %eRU HeRU',
        'try wp_auto']},
    finish=['ipersist HStdEncoding', 'ipersist HRawURLEncoding', 'ipersist HRawStdEncoding',
            'ipersist HeS', 'ipersist HeRU', 'ipersist HeRS'] +
           FIN_PRE[:6] + ['try (isplitl []; · (imodintro; itrivial))', 'imodintro',
            'unfold _root_.Perennial.encoding.base64.base64Init', 'isplitl',
            '· iapply (EtcdGrove.base64.stdEncInit_intro (EtcdGrove.base64.Encoding.EncodeToString.wp_proof',
            '      EtcdGrove.base64.Encoding.EncodedLen.wp_proof EtcdGrove.base64.Encoding.Encode.wp_proof)',
            '    eS encS hS.1 hS.2.1) $$ HStdEncoding HeS',
            'isplitl',
            '· iapply (EtcdGrove.base64.rawUrlEncInit_intro (EtcdGrove.base64.Encoding.EncodeToString.wp_proof',
            '      EtcdGrove.base64.Encoding.EncodedLen.wp_proof EtcdGrove.base64.Encoding.Encode.wp_proof)',
            '    eRU { encU with padChar\' := W32 (-1) } hU.1 rfl) $$ HRawURLEncoding HeRU',
            # (prove-authcrypto, 2026-11-21) the decoder's part
            'isplitl',
            '· iapply (EtcdGrove.base64.stdDecInit_intro (EtcdGrove.base64.Encoding.DecodeString.wp_proof',
            '      (EtcdGrove.base64.Encoding.DecodedLen.wp_proof EtcdGrove.base64.decodedLen.wp_proof)',
            '      (EtcdGrove.base64.Encoding.Decode.wp_proof (EtcdGrove.base64.Encoding.decodeQuantum.wp_proof)',
            '        EtcdGrove.base64.assemble32.wp_proof EtcdGrove.base64.assemble64.wp_proof',
            '        (EtcdGrove.byteorder.BEPutUint32.wp_proof _root_.Perennial.internal.byteorder.wp_BEPutUint32)',
            '        (EtcdGrove.byteorder.BEPutUint64.wp_proof _root_.Perennial.internal.byteorder.wp_BEPutUint64)))',
            '    eS encS hS.1 hS.2.1 (by rw [hS.1]; exact hS.2.2.1) hS.2.2.2) $$ HStdEncoding HeS',
            # (phase 7 S2 core, 2026-11-23) `RawStdEncoding`'s part, for grpc's `encodeBinHeader`
            'isplitl',
            '· iapply (EtcdGrove.base64.rawStdEncInit_intro (EtcdGrove.base64.Encoding.EncodeToString.wp_proof',
            '      EtcdGrove.base64.Encoding.EncodedLen.wp_proof EtcdGrove.base64.Encoding.Encode.wp_proof)',
            '    eRS { encS with padChar\' := W32 (-1) } hS.1 rfl) $$ HRawStdEncoding HeRS',
            # (#81 group S, 2026-12-03) the two decoders with their bytes, for grpc's `decodeBinHeader`;
            # (#81 stage A7, 2026-12-04) with `strconv`'s fact (`Hd2`), for their error's `Error()`
            'isplitl',
            '· iapply (EtcdGrove.base64.stdDecBInit_intro (EtcdGrove.base64.Encoding.DecodeString.wp_proof_dec',
            '      (EtcdGrove.base64.Encoding.DecodedLen.wp_proof EtcdGrove.base64.decodedLen.wp_proof)',
            '      (EtcdGrove.base64.Encoding.Decode.wp_proof_dec (EtcdGrove.base64.Encoding.decodeQuantum.wp_proof_dec)',
            '        EtcdGrove.base64.assemble32.wp_proof_val EtcdGrove.base64.assemble64.wp_proof_val',
            '        _root_.Perennial.internal.byteorder.wp_BEPutUint32 _root_.Perennial.internal.byteorder.wp_BEPutUint64))',
            '    eS encS hS.1 hS.2.1 (by rw [hS.1]; exact hS.2.2.1) hS.2.2.2) $$ HStdEncoding HeS Hd2',
            'iapply (EtcdGrove.base64.rawStdDecInit_intro (EtcdGrove.base64.Encoding.DecodeString.wp_proof_dec',
            '      (EtcdGrove.base64.Encoding.DecodedLen.wp_proof EtcdGrove.base64.decodedLen.wp_proof)',
            '      (EtcdGrove.base64.Encoding.Decode.wp_proof_dec (EtcdGrove.base64.Encoding.decodeQuantum.wp_proof_dec)',
            '        EtcdGrove.base64.assemble32.wp_proof_val EtcdGrove.base64.assemble64.wp_proof_val',
            '        _root_.Perennial.internal.byteorder.wp_BEPutUint32 _root_.Perennial.internal.byteorder.wp_BEPutUint64))',
            '    eRS { encS with padChar\' := W32 (-1) } hS.1 rfl (by rw [hS.1]; exact hS.2.2.1) hS.2.2.2) $$ HRawStdEncoding HeRS Hd2'],
)

# (prove-authcrypto, 2026-11-21) bcrypt's variables translated (until then `opaqueInitsOk`):
# `bcEncoding = base64.NewEncoding(alphabet)` over `NewEncoding`'s spec (the alphabet's validity by
# `decide`), the three `errors.New` errors and the byte-slice literal `magicCipherData`
SPECIAL['golang_org.x.crypto.bcrypt'] = newvars_cfg(dict(
    doc='''Its fact (`bcryptInit`, `auth/Base.lean`): `ErrMismatchedHashAndPassword` and `ErrPasswordTooLong`
hold their `errors.New` errors for good (`errorsNewVar`, 2026-12-21). Its initializer allocates its variables, initializes its imports and runs
their translated initializers (`bcrypt.go`, `base64.go`; prove-authcrypto, 2026-11-21: until then the
trust-boundary axiom `opaqueInitsOk`): `bcEncoding = base64.NewEncoding(alphabet)`
(`NewEncoding.wp_proof`: the alphabet is 64 distinct symbols, neither `\\n` nor `\\r`), three
`errors.New` errors (Perennial's `errors.wp_New_errorString`) and the byte-slice literal
`magicCipherData`.''',
    imports=['Proof.encoding.base64.NewEncoding'],
    alloc_types={'bcEncoding': 'Loc', 'magicCipherData': 'GoSlice'},
    before={'bcEncoding': ['try wp_auto',
                           'wp_apply (EtcdGrove.base64.NewEncoding.wp_proof _ (by decide) (by decide) (by decide)',
                           '    (by decide)) as %eB -',
                           'try wp_auto'],
            'magicCipherData': ['try wp_auto',
                'wp_apply (wp_slice_literal (V := w8) (l := _)); isplitr; (· ipureintro; rfl); iintro %sMC ⟨SMC, -⟩',
                'try wp_auto'],
            '$end': ['try wp_auto']},
    finish=['ipersist HErrMismatchedHashAndPassword', 'ipersist HErrPasswordTooLong'] + FIN_PRE + [
            'unfold golang_org.x.crypto.bcrypt.bcryptInit EtcdGrove.errorsNewVar', 'isplit',
            '· iexists _; iframe HErrMismatchedHashAndPassword; iexact MErrMismatchedHashAndPassword',
            '· iexists _; iframe HErrPasswordTooLong; iexact MErrPasswordTooLong']), ['ErrMismatchedHashAndPassword', 'ErrHashTooShort', 'ErrPasswordTooLong'])

SPECIAL['k8s_io.apiserver.pkg.storage'] = dict(
    doc='''Its fact (`storageInit`, `storage/etcd3/Base.lean`): `RequestWatchProgress` and
`tooLargeResourceVersionCauseMsg` hold strings, and `Everything` holds, for good, a predicate with no
shard selector whose label and field selectors' `Empty()` is `true` (`everythingOk`, from the two
specs' posts; k8s 7f-5b H2).
Its initializer allocates its translated variables (`errors.go`, `feature.go`, `selection_predicate.go`:
six `errors.New` errors, the map `errCodeToMessage`, three strings, and `Everything`, a
`SelectionPredicate` of `labels.Everything()` and `fields.Everything()`, both proved:
`labels.Everything.wp_proof` (#25, 2026-11-21), `fields.Everything.wp_proof`), initializes
its imports and runs the translated initializers.''',
    imports=['Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar', 'Proof.k8s_io.apimachinery.pkg.labels.Everything',
             'Proof.k8s_io.apimachinery.pkg.fields.Everything'],
    alloc_types={'Everything': 'SelectionPredicate', 'RangeStream': 'GoString',
                 'RequestWatchProgress': 'GoString', 'tooLargeResourceVersionCauseMsg': 'GoString',
                 'errCodeToMessage': 'Loc', 'ErrStorageNotReady': 'GoInterface',
                 'ErrResourceVersionSetOnCreate': 'GoInterface',
                 'ErrUnrecognizedEncodedVersion': 'GoInterface', 'ErrGenericInvalidKey': 'GoInterface',
                 'ErrEmptyStartKey': 'GoInterface', 'ErrInvalidStartRV': 'GoInterface'},
    before={'$end': [
        'try wp_auto'] + ['wp_apply _root_.Perennial.errors.wp_New_errorString as %_ -', 'try wp_auto'] * 6 + [
        'wp_apply (wp_map_make1 (K := w64) (V := GoString) go.int go.string) as %mref Hmap',
        'try wp_auto',
        'repeat (wp_apply (wp_mapInsert (K := w64) (V := GoString) go.int) $$ Hmap as Hmap; try wp_auto)',
        'wp_apply EtcdGrove.labels.Everything.wp_proof as %_ ⟨%il, %Hil, -, #HlE⟩',
        'try wp_auto',
        'wp_apply EtcdGrove.fields.Everything.wp_proof as %_ ⟨%ifd, %Hif, #HfE⟩',
        'try wp_auto']},
    finish=['ipersist HRequestWatchProgress', 'ipersist HtooLargeResourceVersionCauseMsg',
            'ipersist HEverything'] +
           FIN_PRE[:7] + ['imodintro', 'iexists _, _, _', 'iframe #',
            'unfold _root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.everythingOk',
            'isplitr', '· ipureintro; rfl',
            'isplitr', '· iexists il; iframe #; ipureintro; exact Hil',
            'iexists ifd; iframe #; ipureintro; exact Hif'],
)

# client-go's leaf libraries (2026-10-26, notes/k8s-clientgo-goose.md): their facts are `True`; their
# translated initializers are composite literals (no call), which `wp_auto` runs.
SPECIAL['k8s_io.client_go.tools.cache'] = dict(
    doc='''Its fact (`k8sCacheInit`, `Proof/k8s_io/apiserver/pkg/storage/cacher/Base.lean`; phase 4
of the DaemonSet plan, 2026-10-27): `ErrFIFOClosed` and `errorStopRequested` (untranslated
`errors.New` calls, `fifo.go`, `reflector.go`) hold some error each, for good: the trust-boundary
axioms `ErrFIFOClosed_init` and `errorStopRequested_init`. Its initializer allocates its translated
variables (`informer_metrics.go`: `globalInformerMetricsProvider`, a
`noopInformerMetricsProvider{}`, and the zero `setInformerMetricsProviderOnce`;
`mutation_detector.go`: `mutationDetectionEnabled`, `false`), initializes its imports, runs the
other variables' untranslated initializers, which the trust-boundary axiom `opaqueInitsOk` says run
without panicking, and the translated ones, and its translated `init` (`mutation_detector.go:35`),
which stores in `mutationDetectionEnabled` whether `KUBE_CACHE_MUTATION_DETECTOR` parses as true
(`os.Getenv`: its linked proof `os.Getenv.wp_linked`; `strconv.ParseBool.wp_proof`). (Until
2026-11-24 the `init`, translated but in chunks, was the trust-boundary axiom `initFuncsOk`, and
`mutationDetectionEnabled`'s initializer untranslated.)''',
    alloc_types={'setInformerMetricsProviderOnce': '_root_.Perennial.sync.Once',
                 'globalInformerMetricsProvider': 'GoInterface', 'mutationDetectionEnabled': 'Bool'},
    imports=['Proof.os.GetenvLinked', 'Proof.os.PkgInit', 'Proof.strconv.ParseBool'],
    vars=['[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]'],
    # (k8s-inits-2, 2026-11-24, #32) the translated `init` (`mutation_detector.go:35`), until then
    # `initFuncsOk` (a translated `init` in chunks kept its axiom)
    after={'init.«0»': _GETENV_PARSEBOOL},
    custom={'ErrFIFOClosed': dict(
                doc='/-- `ErrFIFOClosed = errors.New("DeltaFIFO: manipulating with closed queue")` (`fifo.go`): an error. -/',
                post='∃ e : GoInterface, globalAddr ErrFIFOClosed ↦ e', pat='⟨%e@, H@⟩'),
            'errorStopRequested': dict(
                doc='/-- `errorStopRequested = errors.New("stop requested")` (`reflector.go`): an error. -/',
                post='∃ e : GoInterface, globalAddr errorStopRequested ↦ e', pat='⟨%e@, H@⟩')},
    before={'$end': ['try wp_auto']},
    finish=['ipersist HErrFIFOClosed', 'ipersist HerrorStopRequested'] + FIN_PRE[:7] + [
            'imodintro', 'iexists _, _', 'iframe #'],
)

SPECIAL['k8s_io.client_go.util.workqueue'] = dict(
    doc='''Its fact (`workqueueInit`, `Proof/k8s_io/client_go/Base.lean`; 2026-10-26, the queue's
proofs): `globalMetricsProvider` holds the no-op provider, read-only for good. Its initializer
allocates its variables (`metrics.go`: `globalMetricsProvider`, a `noopMetricsProvider{}`, and the
zero `setGlobalMetricsProviderOnce`), initializes its imports and runs the translated initializer.''',
    alloc_types={'setGlobalMetricsProviderOnce': '_root_.Perennial.sync.Once',
                 'globalMetricsProvider': 'GoInterface'},
    before={'$end': ['try wp_auto']},
    finish=['ipersist HglobalMetricsProvider'] + FIN_PRE[:6] + ['imodintro',
            'unfold _root_.Perennial.k8s_io.client_go.workqueueInit', 'iexact HglobalMetricsProvider'],
)

SPECIAL['k8s_io.client_go.util.retry'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variables (`util.go`: `DefaultRetry`,
`DefaultBackoff`, `wait.Backoff` literals), initializes its imports and runs the translated
initializers.''',
    alloc_types={x: '_root_.Perennial.k8s_io.apimachinery.pkg.util.wait.Backoff'
                 for x in ['DefaultRetry', 'DefaultBackoff']},
    before={'$end': ['try wp_auto']},
)

# the driver's error variables and the tags of their `errors.New` results
_K8E = [('errNotObj', 'NO'), ('errBadData', 'BD'), ('errBadRV', 'BR'),
        ('errDeleteRejected', 'DR'), ('errUpdateRejected', 'UR')]

def _errVarOk(x, t):
    """`errVarOk x msg` (the driver's `Base.lean`) of the `errors.New` result `x<t>` (`#M<t>`,
    its `errorString` `#C<t>`)."""
    return [f'iexists x{t}', f'iframe H{x} C{t}',
            'unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.errorStringSpec',
            'iintro !> %Φ HΦ', f'iapply M{t}', 'inext', 'iapply HΦ']

SPECIAL['github_com.mit_pdos.etcd_grove.examples.k8s.etcd3'] = dict(
    doc='''Its fact (`drvInit`, `Base.lean`): its error variables (`k8setcd3.go`: `errNotObj`,
`errBadData`, `errBadRV`, `errDeleteRejected`, `errUpdateRejected`, translated
`errors.New` calls) each hold a fixed `*errorString` whose `Error()` returns and which holds
its message, read-only (`errors.New.wp_proofErrorStringStruct`). Its initializer allocates them, initializes
its imports and runs their translated initializers.''',
    imports=['Proof.errors.NewVarCell'],
    alloc_types={x: 'GoInterface' for x, _ in _K8E},
    before={'$end': ['try wp_auto'] + [l for _, t in _K8E for l in [
        f'wp_apply github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.errors.New.wp_proofErrorStringStruct as %x{t} ⟨#M{t}, #C{t}⟩',
        'try wp_auto']]},
    finish=[f'ipersist H{x}' for x, _ in _K8E] + FIN_PRE[:6] + ['imodintro', 'unfold drvInit'] +
           [l for x, t in _K8E[:-1] for l in ['isplitr'] + ['· ' + m if j == 0 else '  ' + m
                                                     for j, m in enumerate(_errVarOk(x, t))]] +
           _errVarOk(*_K8E[-1]),
)

SPECIAL[_K3] = dict(
    doc='''Its fact (`EtcdGrove.k8s.registryFact`, `RegistryDefs.lean`): `endpointsMapMu` is a mutex over
the compactor registry, at the registry's name (`CompactorRegistry`, a variable of every package
importing this one). Its initializer allocates its variables, initializes its imports, runs
the translated initializers (`errTooMany`, an `errors.New` error; `typeToMessage`, a map literal;
`defaultWatcherMaxLimit`, kept read-only in the fact) and its translated `init` functions: `compact.go`'s makes
`endpointsMap` (then the registry's mutex is made, with the map empty), `logger.go`'s sets grpc's logger (`grpclog.SetLoggerV2`, translated
since #81 D6, 2026-12-02: its proof, through the package state), `watcher.go`'s stores in
`fatalOnDecodeError` whether `KUBE_PANIC_WATCH_DECODE_ERROR` parses as true (`os.Getenv` and
`strconv.ParseBool`: `os.Getenv`'s linked proof `os.Getenv.wp_linked`, and `strconv.ParseBool.wp_proof`, proved
over Perennial's translation since 2026-11-20).''',
    pre=['section toLoggerV2',
         'variable [GooseExts] [GooseSemantics] [GooseInterp]',
         'variable [go_gctx : GoGlobalContext]',
         '',
         '/-- A `klogWrapper` is not grpc\'s `*componentData` (`SetLoggerV2`\'s premise). -/',
         'theorem k8s_io.apiserver.pkg.storage.etcd3.klogWrapper_ne_componentData (v w : val) :',
         '    interface.mkOk k8s_io.apiserver.pkg.storage.etcd3.klogWrapper.ty v ≠',
         '      interface.mkOk (go.GoType.PointerType google_golang_org.grpc.grpclog.componentData.ty) w := by',
         '  intro h',
         '  injection h with h',
         '  injection h with h',
         '  unfold k8s_io.apiserver.pkg.storage.etcd3.klogWrapper.ty at h',
         '  cases h',
         '',
         'end toLoggerV2',
         ''],
    imports=['Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar', 'Perennial.Proof.sync.atomic.Link',
             'Proof.google_golang_org.grpc.grpclog.SetLoggerV2', 'Proof.os.GetenvLinked', 'Proof.os.PkgInit',
             'Proof.strconv.ParseBool'],
    vars=['[reg : EtcdGrove.k8s.CompactorRegistry]', '[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]'],
    table_vars=['[reg : EtcdGrove.k8s.CompactorRegistry]'],
    finish=['ipersist HdefaultWatcherMaxLimit'] + FIN_PRE[:6] +
        ['imodintro', 'unfold EtcdGrove.k8s.registryFact', 'iframe Hreg', 'iexact HdefaultWatcherMaxLimit'],
    alloc_types={'fatalOnDecodeError': "_root_.Perennial.sync.atomic.Bool'", 'defaultWatcherMaxLimit': 'w64',
                 'typeToMessage': 'Loc', 'errTooMany': 'GoInterface', 'endpointsMap': 'Loc',
                 'endpointsMapMu': '_root_.Perennial.sync.Mutex'},
    before={'$inits': [
        'try wp_auto',
        'wp_apply _root_.Perennial.errors.wp_New_errorString as %_ -',
        'try wp_auto',
        'wp_apply (wp_map_make1 (K := w64) (V := GoString) go.int go.string) as %mref Hmap',
        'try wp_auto',
        'repeat (wp_apply (wp_mapInsert (K := w64) (V := GoString) go.int) $$ Hmap as Hmap; try wp_auto)',
        'wp_alloc dd as Hdd', 'try wp_auto', 'wp_alloc tw as Htw', 'try wp_auto']},
    after={
        # (Q1 (c), 2026-11-05) the compactor registry: the mutex over the map (`registryFact`)
        'init.«0»': ['wp_apply (wp_map_make1 (K := GoString) (V := Loc) go.string',
                     '    (go.GoType.PointerType compactor.ty)) as %em Hem',
                     'try wp_auto',
                     'imod _root_.Perennial.sync.init_Mutex (EtcdGrove.k8s.registryInv (GF := GF)) ⊤ _',
                     '    $$ HendpointsMapMu [HendpointsMap Hem] with #Hreg',
                     '· inext',
                     '  iunfold EtcdGrove.k8s.registryInv',
                     '  iexists em, ∅',
                     '  iframe HendpointsMap Hem',
                     '  iapply BigSepM.bigSepM_empty.2',
                     '  itrivial'],
        # (prove-k8s3, 2026-11-21) the conversion of the `klogWrapper` to grpclog's `LoggerV2` steps
        # (grpclog imports `grpclog/internal`, so `LoggerV2` is an interface); until then the
        # trust-boundary axiom `klogWrapper_toLoggerV2`
        # (`grpclog.LoggerV2` is a named `internal.LoggerV2`: `≤u` has no transitive instance)
        'init.«1»': ['haveI : google_golang_org.grpc.grpclog.LoggerV2.ty ≤u '
                     'google_golang_org.grpc.grpclog.internal.LoggerV2.underlying := '
                     '⟨(go.underlying_unfold (t := google_golang_org.grpc.grpclog.LoggerV2.ty)).trans '
                     '(go.underlying_unfold (t := google_golang_org.grpc.grpclog.internal.LoggerV2.ty))⟩',
                     'try wp_auto',
                     # (#81 D6, 2026-12-02) proved over its body: it stores in grpclog/internal's
                     # hook cells, through the package state (`ownInitLb`)
                     'wp_apply (EtcdGrove.grpclog.SetLoggerV2.wp_proof (hG := hG) _ _ _',
                     '    (k8s_io.apiserver.pkg.storage.etcd3.klogWrapper_ne_componentData _)) $$ [Hown] as Hown',
                     '· iframe Hown; try iexact {Hd:google_golang_org.grpc.grpclog}',
                     'try wp_auto'],
        'init.«2»': ['ihave #Htl := _root_.Perennial.os.testlog_of_isPkgInit $$ {Hd:os}', 'wp_apply EtcdGrove.os.Getenv.wp_linked $$ [$Htl]', 'try wp_auto',
                     'wp_apply EtcdGrove.strconv.ParseBool.wp_proof as %_ %_ -', 'try wp_auto',
                     'ihave Hfod : _root_.Perennial.sync.atomic.ownBool (GF := GF) (globalAddr fatalOnDecodeError) (DFrac.own 1) false $$ [HfatalOnDecodeError]',
                     '· rw [_root_.Perennial.sync.atomic.ownBool_unseal]',
                     '  unfold _root_.Perennial.sync.atomic.ownBoolDef',
                     "  have e : (zero_val _root_.Perennial.sync.atomic.Bool') =",
                     "      ({ «_#0'» := zero_val _, v' := _root_.Perennial.sync.atomic.b32w false } :",
                     "        _root_.Perennial.sync.atomic.Bool') := rfl",
                     '  rw [← e]; iexact HfatalOnDecodeError',
                     'wp_apply_core _root_.Perennial.sync.atomic.Bool.wp_Store $$ [] [-]',
                     '· iPkgInit',
                     'iapply fupd_mask_intro Std.LawfulSet.empty_subset',
                     'iintro Hmask',
                     'inext; iexists _; iframe Hfod; iintro _',
                     'imod Hmask with _',
                     'imodintro',
                     'try wp_auto']},
)

# (metric-vecs, 2026-11-19) a metric vector whose initializer is translated: `prometheus.New<kind>Vec`
# of an options literal and a `[]string` literal of label names (a histogram's buckets
# `ExponentialBuckets(start, 2, n)`), over prometheus's constructor specs: `v<x>` the vector, `#L<x>`
# its label names (`vecLabels`), the steps before its store (`before`, keyed by the variable). Until
# then the trust-boundary axioms `<X>_init`, with the same post (D19l (iii), 2026-10-18).
PROM_VEC_CTORS = [f'Proof.github_com.prometheus.client_golang.prometheus.{f}'
                  for f in ['NewCounterVec', 'NewGaugeVec', 'NewHistogramVec', 'ExponentialBuckets',
                            'VecOk', 'CounterVec__WithLabelValues', 'GaugeVec__WithLabelValues',
                            'GaugeVec__With', 'HistogramVec__WithLabelValues']]
# (#94 interp9) per kind: the vector's fact (`VecOk.lean`) and the methods' proved specs its law takes
VEC_OK = {'Counter': ('counterVecOk', 'EtcdGrove.prometheus.CounterVec.WithLabelValues.wp_proof'),
          'Gauge': ('gaugeVecOk', 'EtcdGrove.prometheus.GaugeVec.WithLabelValues.wp_proof '
                                  'EtcdGrove.prometheus.GaugeVec.With.wp_proof'),
          'Histogram': ('histVecOk', 'EtcdGrove.prometheus.HistogramVec.WithLabelValues.wp_proof')}

def vec_steps(x, kind, labels):
    P = 'EtcdGrove.prometheus'
    ls = '[' + ', '.join(f'go!"{l}"' for l in labels) + ']'
    pre, opts, more, hb = ['try wp_auto'], 'rfl', '', ''
    if kind == 'Histogram':
        pre += [f'wp_apply {P}.ExponentialBuckets.wp_proof _ _ _ (by rfl) (by decide) as %b{x} B{x}',
               'try wp_auto']
        opts, more, hb = '(by rfl)', f' ({P}.expBuckets_ok (by decide)) (by decide)', f' $B{x}'
    args = '_ _ _ _ _ ' + ('_ _ ' if kind == 'Histogram' else '') + ls + ' _ _' + (' _' if kind == 'Histogram' else '')
    return pre + [
        f'wp_apply (wp_slice_literal (l := {ls})); isplitr; (· ipureintro; rfl); iintro %s{x} ⟨S{x}, -⟩',
        'try wp_auto',
        f'wp_apply {P}.New{kind}Vec.wp_proof {args} {opts} (by decide) (by decide){more} $$ [$S{x}{hb}]'
        f' as %v{x} ⟨#L{x}, -⟩',
        # (#94 interp9, 2026-12-18) the fact states the vector's method facts (`VecOk.lean`), not
        # `vecLabels` (the sealed opaque G-6 interprets): from the constructor's post, at the methods'
        # proved specs
        f'ihave #K{x} : ⌜{P}.{VEC_OK[kind][0]} (GF := GF) v{x} {ls}⌝ $$ []',
        f'· icases L{x} with %L{x}; ipureintro; exact {P}.{VEC_OK[kind][0]}_of {VEC_OK[kind][1]} L{x}',
        'try wp_auto']

def promvec(cfg, x, kind, labels):
    """`x = prometheus.New<kind>Vec(opts, labels)`, translated (`vec_steps`) in the package config
    `cfg`: a fixed pointer with its label names (`EtcdGrove.prometheus.vecLabels`)."""
    cfg.setdefault('before', {})[x] = vec_steps(x, kind, labels)
    cfg.setdefault('alloc_types', {})[x] = 'Loc'
    imps = cfg.setdefault('imports', [])
    imps += [m for m in PROM_VEC_CTORS if m not in imps]

# (2026-10-23, rafthttp stage 4) the pipeline's metric vectors
for _x, _l in [('receivedBytes', 'From'), ('recvFailures', 'From'), ('sentBytes', 'To'),
               ('sentFailures', 'To')]:
    promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'], _x, 'Counter', [_l])
# (2026-10-23, rafthttp stage 4d) the peer status's
promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'], 'activePeers', 'Gauge', ['Local', 'Remote'])
promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'], 'disconnectedPeers', 'Counter', ['Local', 'Remote'])
# (2026-10-23, rafthttp stage 6c) the probers' round-trip histogram, which `AddPeer` hands to
# `addPeerToProber` (untranslated, the prober's axiom): (#94 N batch, 2026-12-15) the fact gives its
# label names (`vecLabels v ["To"]`), which `addPeerToProber`'s spec takes
promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'], 'rttSec', 'Histogram', ['To'])
# (prove-errinits, 2026-11-19) its errors' initializers translated, with their message cells:
# `errors.New`, and (`errMemberRemoved`, `errUnsupportedStreamType`) `fmt.Errorf` without verbs
newvars_cfg(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'],
            ['ErrExceedSizeLimit', 'errIncompatibleVersion', 'ErrClusterIDMismatch', 'errStopped',
             'errMemberRemoved', 'errUnsupportedStreamType', 'errReceivesStopped'], cell=True,
            errorf={'errMemberRemoved': 'the member has been permanently removed from the cluster',
                    'errUnsupportedStreamType': 'unsupported stream type'})
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp']['finish'][0:0] = [
    'ipersist HreceivedBytes', 'ipersist HrecvFailures', 'ipersist HsentBytes', 'ipersist HsentFailures',
    'ipersist HactivePeers', 'ipersist HdisconnectedPeers', 'ipersist HrttSec']
# (2026-10-24, rafthttp stage 7d) the snapshot sender's and handler's metric vectors
_SNAP_METRICS = [('snapshotSend', 'Counter', 'To'), ('snapshotSendInflights', 'Gauge', 'To'),
                 ('snapshotSendFailures', 'Counter', 'To'), ('snapshotSendSeconds', 'Histogram', 'To'),
                 ('snapshotReceive', 'Counter', 'From'), ('snapshotReceiveInflights', 'Gauge', 'From'),
                 ('snapshotReceiveFailures', 'Counter', 'From'),
                 ('snapshotReceiveSeconds', 'Histogram', 'From')]
for _x, _k, _l in _SNAP_METRICS:
    promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'], _x, _k, [_l])
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp']['finish'][0:0] = [
    f'ipersist H{_x}' for _x, _, _ in _SNAP_METRICS]

_MEMBERSHIP_ERRS = ['ErrIDRemoved', 'ErrIDExists', 'ErrIDNotFound', 'ErrPeerURLexists',
                    'ErrMemberNotLearner', 'ErrTooManyLearners']
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.membership'] = dict(
    doc='''Its fact (`membershipInit`, `etcdserver/apply/Base.lean`): `ClusterVersionMetrics` holds a
fixed pointer (a `*prometheus.GaugeVec`, with its label names: D19l (iii)), and (D43 M4,
2026-10-26) every error variable its `errors.New` error (`errorsNewVars membershipErrMsgs`). Its
initializer allocates its error variables, initializes its imports, runs their translated
initializers (`errors.go`: `errors.New` calls, Perennial's `errors.wp_New_errorString`; translated
since 2026-11-19, until then the trust-boundary axiom `errorsNewVarsInit`) and its other variables'
untranslated initializers (`opaqueInitsOk`), but the one the fact reads, `ClusterVersionMetrics`
(`metrics.go`: `prometheus.NewGaugeVec(...)`, translated, over its spec; until 2026-11-19 the
trust-boundary axiom `ClusterVersionMetrics_init`).''',
    imports=['Perennial.Proof.errors.NewVar'],
    alloc_types={x: 'GoInterface' for x in _MEMBERSHIP_ERRS},
    before={x: ['try wp_auto', f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨#_, #M{x}⟩']
            for x in _MEMBERSHIP_ERRS},
    finish=['ipersist HClusterVersionMetrics'] +
        [f'ipersist H{x}' for x in _MEMBERSHIP_ERRS] +
        # (prove-ps2-metrics, 2026-11-22) the membership writers' metrics, in the fact
        ['ipersist HisLearner', 'ipersist HknownPeers'] + FIN_PRE[:6] +
        ['try (isplitl []; · (imodintro; itrivial))', 'imodintro',
         'unfold membershipInit membershipErrMsgs',
         'simp only [EtcdGrove.errorsNewVars, EtcdGrove.errorsNewVar]',
         'iframe #'],
)

promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.membership'], 'ClusterVersionMetrics', 'Gauge',
        ['cluster_version'])
# (prove-errinits, 2026-11-19) its other variables translated (until then `opaqueInitsOk`): the gauge
# vector `knownPeers`, the gauge `isLearner`, and the v2 store's paths `StoreMembersPrefix` and
# `storeRemovedMembersPrefix` (`path.Join(storePrefix, ...)`, `storev2.go`; `path.Join`'s proof)
def path_join_steps(prefix_const, prefix, seg, tag):
    es = f'[go!"{prefix}", go!"{seg}"]'
    return ['try wp_auto', f'try simp only [{prefix_const}]', 'try wp_auto',
            f'wp_apply (wp_slice_literal (l := {es})); isplitr; (· ipureintro; rfl); iintro %pj{tag} ⟨Sj{tag}, -⟩',
            'try wp_auto',
            'wp_apply (EtcdGrove.path.Join.wp_proof (EtcdGrove.path.Clean.wp_proof '
            'EtcdGrove.path.lazybuf.index.wp_proof EtcdGrove.path.lazybuf.append.wp_proof '
            f'EtcdGrove.path.lazybuf.string.wp_proof)) _ {es} _ (by decide) $$ [$Sj{tag}] as %rj{tag} ⟨%Hj{tag}, -⟩',
            'try wp_auto']
_MS = SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.membership']
promvec(_MS, 'knownPeers', 'Gauge', ['Local', 'Remote'])
_MS['alloc_types'].update({'isLearner': 'GoInterface', 'StoreMembersPrefix': 'GoString',
                           'storeRemovedMembersPrefix': 'GoString'})
_MS['before'].update({'isLearner': metric_steps('isLearner', 'gauge'),
                      'StoreMembersPrefix': path_join_steps('storePrefix', '/0', 'members', 'M'),
                      'storeRemovedMembersPrefix': path_join_steps('storePrefix', '/0', 'removed_members', 'R')})
_MS['imports'] += [m for m in PROM_CTORS + ['Proof.path.Join', 'Proof.path.Clean', 'Proof.path.lazybuf__index',
                   'Proof.path.lazybuf__append', 'Proof.path.lazybuf__string'] if m not in _MS['imports']]
_MS['doc'] = _MS['doc'].replace("""untranslated initializers (`opaqueInitsOk`), but the one the fact reads,""",
    """initializers (translated 2026-11-19, until then untranslated, `opaqueInitsOk`: the gauge vector
`knownPeers`, the gauge `isLearner`, and the store paths `StoreMembersPrefix` and
`storeRemovedMembersPrefix`, `path.Join` calls, over its proof), and the one the fact reads,""")

def hist(x, file='metrics.go'):
    return dict(doc=f'/-- `{x} = prometheus.NewHistogram(...)` (`{file}`): a `Histogram`, whose `Observe` returns. -/',
                post=f'∃ h : GoInterfaceOk, globalAddr {x} ↦ GoInterface.ok h ∗ histSpec h',
                pat='⟨%h@, H@, #S@⟩')

_BE_HIST = ['commitSec', 'rebalanceSec', 'spillSec', 'writeSec']
SPECIAL['go_etcd_io.etcd.server.v3.storage.backend'] = dict(
    doc='''Its fact (`backendInit`, `Base.lean`): the commit's histograms `rebalanceSec`,
`spillSec`, `writeSec`, `commitSec` hold `Histogram`s whose `Observe` returns. Its initializer
allocates and sets its translated constants, initializes its imports and runs its variables'
untranslated initializers: the four the fact reads are translated (`metrics.go`:
`prometheus.NewHistogram(...)` of `ExponentialBuckets`, over their specs; until 2026-11-19 the
trust-boundary axioms `<X>_init`), `opaqueInitsOk` states the others.''',
    custom={},
    imports=PROM_CTORS,
    before={x: metric_steps_to(x, 'hist', 'go_etcd_io.etcd.server.v3.storage.backend.histSpec')
            for x in _BE_HIST},
    alloc_types={**{x: 'GoInterface' for x in _BE_HIST},
                 'defaultBatchLimit': 'w64', 'defaultBatchInterval': 'w64', 'defragLimit': 'w64',
                 'InitialMmapSize': 'w64', 'minSnapshotWarningTimeout': 'w64'},
    finish=['ipersist HcommitSec', 'ipersist HrebalanceSec', 'ipersist HspillSec', 'ipersist HwriteSec']
           + FIN_PRE[:6] + ['imodintro', 'unfold backendInit', 'iframe #'],
)

# (grpcdriver, 2026-11-24) gRPC's robustness driver (notes/library-drivers.md): its package's fact is
# `drvFacts` (`Base.lean`, 2026-11-25; `True` until then): `reached`, a function value, is allocated and
# stored, and its calls return
SPECIAL['github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver'] = dict(
    doc='''Its fact (`drvFacts`, `Base.lean`): its variable `reached`, read-only, holds a function whose calls
return, and grpc's `EnableTracing` is `false` for good (`tracingOff`; #102, 2026-12-25). Its initializer allocates `reached`, initializes its imports and stores `reached`'s function value.''',
    alloc_types={'reached': 'GoFunc'},
    before={'reached': ['try wp_auto']},
    finish=['ipersist Hreached',
            'iframe Hown', '@tracing', 'is_pkg_init_finish', 'try imodintro',
            'unfold github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.drvFacts',
            'try imodintro', 'try imodintro',
            'iexists _', 'iframe Hreached', 'imodintro', 'iintro %s', 'wp_auto', 'ipureintro; rfl'])
# (grpcdriver server, 2026-11-25) its fact `drvDescs` (`svc/Base.lean`): the descriptor's fields, its
# methods and streams exactly, as etcdserverpb's
SPECIAL['github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.svc'] = dict(
    doc='''Its fact (`drvDescs`, `svc/Base.lean`): its service descriptor `Driver_ServiceDesc`, read-only, with
its methods and streams exactly. Its initializer allocates and sets the descriptor (a `grpc.ServiceDesc`
literal) and initializes its imports.''',
    alloc_types={'Driver_ServiceDesc': 'google_golang_org.grpc.ServiceDesc'},
    finish=['wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %pm ⟨Sm, -⟩; wp_auto',
            'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %ps ⟨Ss, -⟩; wp_auto',
            'ipersist Sm', 'ipersist Ss', 'ipersist HDriver_ServiceDesc',
            'iStructNamed HDriver_ServiceDesc', 'iframe Hown', 'is_pkg_init_finish'] +
           ['try imodintro', 'unfold github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.svc.drvDescs go_etcd_io.etcd.cache.v3.pbDescIs',
            'iframe #',
            'repeat (first | (isplitl []; · (ipureintro; simp (config := {decide := true}) [go.arrayLiteralSize])) | (ipureintro; simp (config := {decide := true}) [go.arrayLiteralSize]))',
            'try (ipureintro; exact ⟨rfl, rfl⟩)', 'try exact ⟨rfl, rfl⟩'])

# (grpc-health, 2026-11-26) its fact `healthDescs` (`grpc/health/grpc_health_v1/Base.lean`): the
# descriptor's fields, its methods and stream exactly, as the grpcdriver's
SPECIAL['google_golang_org.grpc.health.grpc_health_v1'] = dict(
    doc='''Its fact (`healthDescs`, `grpc_health_v1/Base.lean`): its service descriptor `Health_ServiceDesc`,
read-only, with its methods and stream exactly. Its initializer allocates and sets the descriptor (a
`grpc.ServiceDesc` literal, translated since 2026-11-26), initializes its imports and runs its `init`, whose
trusted model does nothing (`TrustedCode/google_golang_org/grpc/health/grpc_health_v1.lean`).''',
    alloc_types={'Health_ServiceDesc': 'google_golang_org.grpc.ServiceDesc'},
    # the descriptor's two slice literals, before its `init` runs (Go's order: variables, then `init`)
    before={'$inits': ['wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %pm ⟨Sm, -⟩; try wp_auto',
                       'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %ps ⟨Ss, -⟩; try wp_auto']},
    finish=['try wp_auto', 'ipersist Sm', 'ipersist Ss', 'ipersist HHealth_ServiceDesc',
            'iStructNamed HHealth_ServiceDesc', 'iframe Hown', 'is_pkg_init_finish'] +
           ['try imodintro', 'unfold google_golang_org.grpc.health.grpc_health_v1.healthDescs go_etcd_io.etcd.cache.v3.pbDescIs',
            'iframe #',
            'repeat (first | (isplitl []; · (ipureintro; simp (config := {decide := true}) [go.arrayLiteralSize])) | (ipureintro; simp (config := {decide := true}) [go.arrayLiteralSize]))',
            'try (ipureintro; exact ⟨rfl, rfl⟩)', 'try exact ⟨rfl, rfl⟩',
            # the slice literal's second element, at index `sint.nat 1`
            'all_goals (simp [sint.nat, BitVec.toInt])'])

# (real start-up P10, 2026-12-25) their facts `lockDescs`, `electionDescs` (`v3lock/Base.lean`, `v3election/Base.lean`):
# the descriptor's fields, its methods and streams exactly, as `grpc_health_v1`'s; `True` until then
for _service in ('Lock', 'Election'):
    _api = 'v3' + _service.lower()
    _h = SPECIAL['google_golang_org.grpc.health.grpc_health_v1']
    _fact = f'go_etcd_io.etcd.server.v3.etcdserver.api.{_api}.{_api}pb.{_service.lower()}Descs'
    SPECIAL[f'go_etcd_io.etcd.server.v3.etcdserver.api.{_api}.{_api}pb'] = dict(
        doc=f'''Its fact (`{_service.lower()}Descs`, `{_api}/Base.lean`): its service descriptor `{_service}_ServiceDesc`,
read-only, with its methods and streams exactly. Its initializer allocates and sets the descriptor (a translated
`grpc.ServiceDesc` literal) and runs its existing file descriptor registration model.''',
        alloc_types={_service + '_ServiceDesc': 'google_golang_org.grpc.ServiceDesc'},
        before=_h['before'],
        finish=[t.replace('Health_ServiceDesc', _service + '_ServiceDesc')
                 .replace('google_golang_org.grpc.health.grpc_health_v1.healthDescs', _fact) for t in _h['finish']])

SPECIAL['go_etcd_io.etcd.api.v3.etcdserverpb'] = dict(
    doc='''Its fact is `True`. Its initializer allocates and sets the translated gRPC service
descriptors (`KV_ServiceDesc`, ...: `grpc.ServiceDesc` literals), initializes its imports and
runs its other variables' untranslated initializers (the generated protobuf descriptors and enum
name maps), which the trust-boundary axiom `opaqueInitsOk` says run.''',
    alloc_types={x: 'google_golang_org.grpc.ServiceDesc' for x in
                 ['Auth_ServiceDesc', 'Maintenance_ServiceDesc', 'Cluster_ServiceDesc',
                  'Lease_ServiceDesc', 'Watch_ServiceDesc', 'KV_ServiceDesc']},
    finish=['repeat (wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %_ ⟨-, -⟩; wp_auto)',
            'iframe Hown', 'is_pkg_init_finish'],
)

SPECIAL['go_etcd_io.etcd.server.v3.storage.schema'] = dict(
    doc='''Its fact (`schemaInit`, `etcdserver/Base.lean`): the `Meta`, `Key`, `Auth`, `AuthUsers` and
`AuthRoles` buckets, as `bucket.go` makes them, the consistent index's two key names (`cindex.go`),
the auth bucket's two key names and the auth backend's `authEnabled`/`authDisabled` values
(`auth.go`; the auth plan's S1, 2026-10-23), the lessor's `Lease` bucket (leases T3,
2026-10-25), the membership's `Members`, `MembersRemoved` and `Cluster` buckets (prove-ps2-members,
2026-11-22), the alarm store's `Alarm` bucket (prove-ps2-v3alarm, 2026-11-24) and the lease-primary claim's key
name (lease timing S5 stage B, 2026-12-07). Its initializer allocates and sets those translated variables (with the buckets'
names), initializes its imports and runs its other variables' initializers, all translated
(prove-initleft, 2026-11-21: `schemaChanges`, a map literal keyed by `version`'s versions, and the
interface assertions; until then the trust-boundary axiom `opaqueInitsOk`), and its translated `init`
function (`bucket.go`: it registers `Key`, the one safe-range bucket of `AllBuckets`, with the backend;
`InitRegister.lean`, defrag plan step 2, 2026-12-17; from 2026-11-23 a trusted model that did nothing,
etcd-grove#32; until then the trust-boundary axiom `initFuncsOk` said it returns).''',
    imports=['Proof.github_com.Masterminds.semver.v3.MapKey',
             # (defrag plan step 2, 2026-12-17) the `init` loop's spec and the registry's `Store`
             'Proof.go_etcd_io.etcd.server.v3.storage.schema.InitRegister',
             'Proof.go_etcd_io.etcd.server.v3.storage.backend.RegisterSafeRangeBucket', 'Proof.sync.Map__Store'],
    alloc_types={'schemaChanges': 'Loc', 'MetaTermKeyName': 'GoSlice', 'MetaLeasePrimaryClaimName': 'GoSlice', 'MetaConsistentIndexKeyName': 'GoSlice',
                 'Meta': 'GoInterface', 'Key': 'GoInterface', 'metaBucketName': 'GoSlice',
                 'keyBucketName': 'GoSlice', 'authEnabled': 'GoSlice', 'authDisabled': 'GoSlice',
                 'authBucketName': 'GoSlice', 'authUsersBucketName': 'GoSlice',
                 'authRolesBucketName': 'GoSlice', 'Auth': 'GoInterface', 'AuthUsers': 'GoInterface',
                 'AuthRoles': 'GoInterface', 'AuthEnabledKeyName': 'GoSlice',
                 'AuthRevisionKeyName': 'GoSlice', 'Lease': 'GoInterface',
                 'leaseBucketName': 'GoSlice',
                 **{x: 'GoSlice' for x in ['alarmBucketName', 'clusterBucketName', 'membersBucketName',
                                           'membersRemovedBucketName', 'testBucketName', 'AllBuckets',
                                           'ScheduledCompactKeyName', 'FinishedCompactKeyName',
                                           'MetaConfStateName', 'ClusterClusterVersionKeyName',
                                           'ClusterDowngradeKeyName', 'MetaStorageVersionName',
                                           'MetaConsistentIndexRaftTermName', 'emptyStorageVersion']},
                 **{x: 'GoInterface' for x in ['Alarm', 'Cluster', 'Members', 'MembersRemoved', 'Test']}},
    before={
        # `authEnabled`/`authDisabled` (slice literals), then the interface assertions `var _ ... = (*T)(nil)`
        # (prove-initleft, 2026-11-21: until then in `opaqueInitsOk`), stepped by `wp_auto`
        'keyBucketName': ['wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sen ⟨Hsen, -⟩',
                'simp only [go.arrayLiteralSize, List.foldl]', 'try wp_auto',
                'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sdis ⟨Hsdis, -⟩',
                'simp only [go.arrayLiteralSize, List.foldl]', 'try wp_auto'],
        # (2026-11-19) all of `bucket.go`'s variables are translated: the bucket names' conversions, in
        # order (`alarm` ... `test` named `-`: the fact does not read them)
        'leaseBucketName': ['wp_apply wp_string_to_bytes go!"key" as %skey ⟨Hskey, -⟩', 'try wp_auto',
                            'wp_apply wp_string_to_bytes go!"meta" as %smeta ⟨Hsmeta, -⟩', 'try wp_auto',
                            'wp_apply wp_string_to_bytes go!"lease" as %slease ⟨Hslease, -⟩', 'try wp_auto']
                           + ['wp_apply wp_string_to_bytes go!"alarm" as %salarm ⟨Hsalarm, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"cluster" as %scluster ⟨Hscluster, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"members" as %smembers ⟨Hsmembers, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"members_removed" as %smrem ⟨Hsmrem, -⟩',
                              'try wp_auto'] + [
                            'wp_apply wp_string_to_bytes go!"auth" as %sauth ⟨Hsauth, -⟩', 'try wp_auto',
                            'wp_apply wp_string_to_bytes go!"authUsers" as %sausers ⟨Hsausers, -⟩', 'try wp_auto',
                            'wp_apply wp_string_to_bytes go!"authRoles" as %saroles ⟨Hsaroles, -⟩', 'try wp_auto',
                            'wp_apply wp_string_to_bytes go!"test" as %_ ⟨-, -⟩', 'try wp_auto'],
        # the buckets (stepped by `wp_auto`), `AllBuckets`' slice literal, then the key names
        'MetaConfStateName': ['try wp_auto',
                              # (defrag plan step 2, 2026-12-17) `AllBuckets`' slice kept, for the `init` loop
                              'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sab ⟨Hsab, -⟩',
                              'simp only [go.arrayLiteralSize, List.foldl]', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"scheduledCompactRev" as %ssc ⟨Hssc, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"finishedCompactRev" as %sfc ⟨Hsfc, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"consistent_index" as %sci ⟨Hsci, -⟩',
                              'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"authEnabled" as %sae ⟨Hsae, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"authRevision" as %sar ⟨Hsar, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"term" as %sterm ⟨Hsterm, -⟩', 'try wp_auto',
                              'wp_apply wp_string_to_bytes go!"confState" as %sconf ⟨Hsconf, -⟩', 'try wp_auto']
                             # (recover-b5 B10, 2026-12-04) the cluster version's and the downgrade record's
                             # key names, in the fact (`ClusterVersionFromBackend`, `DowngradeInfoFromBackend`)
                             + ['wp_apply wp_string_to_bytes go!"clusterVersion" as %scv ⟨Hscv, -⟩', 'try wp_auto',
                                'wp_apply wp_string_to_bytes go!"downgrade" as %sdg ⟨Hsdg, -⟩', 'try wp_auto']
                             # (b1-schema, 2026-12-04) the storage version's key name, in the fact
                             + ['wp_apply wp_string_to_bytes go!"storageVersion" as %ssv ⟨Hssv, -⟩',
                                'try wp_auto']
                             # (keepfix (c), 2026-11-28) the raft-term key's name, in the fact
                             + ['wp_apply wp_string_to_bytes go!"consistentIndexRaftTerm" as %srtk ⟨Hsrtk, -⟩',
                                'try wp_auto']
                             # (lease timing S5 stage B, 2026-12-07) the lease-primary claim's key name, in the fact
                             + ['wp_apply wp_string_to_bytes go!"leasePrimaryClaim" as %slpc ⟨Hslpc, -⟩',
                                'try wp_auto']
                             # `emptyStorageVersion`, the value the first `schemaChanges` entry sets (`scSlice`)
                             + ['wp_apply wp_string_to_bytes go!"" as %sesv ⟨Hsesv, -⟩', 'try wp_auto'],
        # (prove-initleft, 2026-11-21) `schemaChanges`, a map literal keyed by `version.V3_6`, `V3_7`,
        # `V3_8` (read-only by `version`'s fact; `semver.Version` a safe map key, `MapKey.lean`), whose
        # first value is a slice of one `addNewField(...)` (translated, its body stepped); until then
        # `opaqueInitsOk`
        'schemaChanges': [
            'try wp_auto',
            'ihave #Hvv : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗',
            '    (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗',
            '    globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗',
            '    (∃ o7 o8 : GoString,',
            '      globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗',
            '    (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗',
            '    (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗',
            '    (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []',
            '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.api.v3.version}',
            'icases Hvv with ⟨-, ⟨%v36, #Hv36⟩, -, ⟨%v37, %v38, #Hv37, #Hv38⟩, -⟩',
            'try wp_auto',
            'wp_func_call', 'wp_call', 'try wp_auto',
            'wp_apply (wp_map_make1 (K := github_com.Masterminds.semver.v3.Version) (V := GoSlice) '
            'github_com.Masterminds.semver.v3.Version.ty (go.GoType.SliceType schemaChange.ty)) as %msc Hmsc'] +
            [l for i in (1, 2, 3) for l in [
             'try wp_auto',
             f'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sc{i} ⟨Hsc{i}, -⟩',
             # (b1-schema, 2026-12-04) each value a `scSlice`, for the fact's `schemaChangesOk`
             # (the first, of the storage version's change, in `finish`: its `Meta` read-only)
             f'ipersist Hsc{i}'] + ([] if i == 1 else [f'ihave #Hss{i} := scSlice_empty _ $$ Hsc{i}']) + [
             'try wp_auto',
             'wp_apply (wp_mapInsert (K := github_com.Masterminds.semver.v3.Version) (V := GoSlice) '
             'github_com.Masterminds.semver.v3.Version.ty) $$ Hmsc as Hmsc']] + ['try wp_auto'],
    },
    # (defrag plan step 2, 2026-12-17) the translated `init` (`bucket.go:61`), by its spec: it registers
    # `Key`, the one safe-range bucket of `AllBuckets`, with the backend (`InitRegister.lean`)
    initfn_apply={'init.«0»': [
        'ipersist Hskey',
        'wp_apply (EtcdGrove.schema.wp_init_register '
        '(EtcdGrove.backend.RegisterSafeRangeBucket.wp_proof EtcdGrove.sync.Map.Store.wp_proof) _ _ _ skey) '
        '$$ [{Hd:go_etcd_io.etcd.server.v3.storage.backend} $HAllBuckets $Hsab $Hskey] as ⟨HAllBuckets, -⟩',
        '· ipureintro',
        '  intro b hb',
        '  simp (config := {decide := true}) [sint.nat, BitVec.toInt, List.set] at hb',
        '  rcases hb with h | h | h | h | h | h | h | h | h | h <;> subst h <;>',
        '    exact ⟨_, rfl, fun h => by first | rfl | simp at h⟩',
        'try wp_auto']},
    finish=['ipersist Hsmeta', 'ipersist Hsci', 'ipersist Hsterm',
            'ipersist Hsen', 'ipersist Hsdis', 'ipersist Hsauth', 'ipersist Hsausers', 'ipersist Hsaroles',
            'ipersist Hsae', 'ipersist Hsar',
            'ipersist HKey', 'ipersist HMeta', 'ipersist HMetaConsistentIndexKeyName',
            'ipersist HMembers', 'ipersist HMetaTermKeyName', 'ipersist HMetaConfStateName', 'ipersist Hsconf', 'ipersist HAuth', 'ipersist HAuthUsers', 'ipersist HAuthRoles',
            'ipersist HAuthEnabledKeyName', 'ipersist HAuthRevisionKeyName', 'ipersist HauthEnabled',
            'ipersist HauthDisabled', 'ipersist Hslease', 'ipersist HLease',
            # (prove-ps2-members, 2026-11-22) the membership's three buckets
            'ipersist Hscluster', 'ipersist Hsmembers', 'ipersist Hsmrem', 'ipersist HMembersRemoved',
            'ipersist HCluster',
            # (prove-ps2-v3alarm, 2026-11-24) the alarm store's bucket
            'ipersist Hsalarm', 'ipersist HAlarm',
            # (keepfix (c), 2026-11-28) the raft-term key's name
            'ipersist Hsrtk', 'ipersist HMetaConsistentIndexRaftTermName',
            # (b1-schema, 2026-12-04) the storage version's key name and `schemaChanges`
            'ipersist Hssv', 'ipersist HMetaStorageVersionName', 'ipersist HschemaChanges', 'ipersist Hmsc',
            # (#102 item 11 stage 2, 2026-12-22) the bytes of `emptyStorageVersion`
            'ipersist Hsesv',
            'ihave #HSC : iprop(∃ (msc : Loc) (m : GMap github_com.Masterminds.semver.v3.Version GoSlice),',
            '    globalAddr schemaChanges ↦□ msc ∗ msc ↦$□ m ∗ (schemaChangesOk m : IProp GF)) $$ []',
            '· iexists _, _; iframe HschemaChanges Hmsc',
            '  iapply schemaChangesOk_three _ _ _ _ _ _ ⟨rfl, (by decide : (6 : Int) ≤ uint.Z (W64 6)), (by decide : uint.Z (W64 6) ≤ (8 : Int))⟩',
            '    ⟨rfl, (by decide : (6 : Int) ≤ uint.Z (W64 7)), (by decide : uint.Z (W64 7) ≤ (8 : Int))⟩',
            '    ⟨rfl, (by decide : (6 : Int) ≤ uint.Z (W64 8)), (by decide : uint.Z (W64 8) ≤ (8 : Int))⟩',
            '  iframe Hss2 Hss3',
            '  ihave #Hssvk : (ssv ↦*□ svKeyBytes : IProp GF) $$ []',
            '  · unfold svKeyBytes; iexact Hssv',
            '  iapply scSlice_single _ _ ssv sesv $$ [$Hsc1 $HMeta $Hssvk $Hsesv]',
            # (recover-b5 B10, 2026-12-04) the cluster version's and the downgrade record's key names
            'ipersist Hscv', 'ipersist HClusterClusterVersionKeyName', 'ipersist Hsdg',
            'ipersist HClusterDowngradeKeyName',
            # (lease timing S5 stage B, 2026-12-07) the lease-primary claim's key name
            'ipersist Hslpc', 'ipersist HMetaLeasePrimaryClaimName']
           + FIN_PRE[:6] + ['imodintro',
            'unfold schemaInit bucketIs metaName ciKeyBytes termKeyBytes raftTermKeyBytes keyName authName authUsersName authRolesName leaseName svKeyBytes leasePrimaryClaimKeyBytes',
            'iframe #', 'repeat (first | (isplitl []; · (ipureintro; rfl)) | (ipureintro; rfl))'],
)

def counter_inc(x, file='metrics.go'):
    return dict(doc=f'/-- `{x} = prometheus.NewCounter(...)` (`{file}`): a `Counter`, whose `Inc` returns. -/',
                post=f'∃ c : GoInterfaceOk, globalAddr {x} ↦ GoInterface.ok c ∗ counterSpec c',
                pat='⟨%c@, H@, #S@⟩')

SPECIAL['go_etcd_io.etcd.server.v3.lease'] = dict(
    doc='''Its fact (`leaseInit`, `Base.lean`): the error variables `ErrNotPrimary`,
`ErrLeaseNotFound`, `ErrLeaseExists`, `ErrLeaseTTLTooLarge` (translated `errors.New` calls: leaf pointer errors
without `Is`, by `EtcdGrove.ErrorStringLeaf`, whose `Error()` returns), `forever` (the zero
`time.Time`), the counters `leaseGranted`, `leaseRevoked`, `leaseRenewed` and the histogram `leaseTotalTTLs`
(`metrics.go`, translated: over prometheus's constructor specs; until 2026-11-19 the trust-boundary
axioms `<X>_init`); `opaqueInitsOk` states the
other untranslated initializers run.''',
    imports=['Proof.errors.NewVarCell', 'Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar'] + PROM_CTORS,
    alloc_types={'leaseGranted': 'GoInterface', 'leaseRevoked': 'GoInterface', 'leaseRenewed': 'GoInterface',
                 'leaseTotalTTLs': 'GoInterface',
                 'ErrNotPrimary': 'GoInterface',
                 'ErrLeaseTTLTooLarge': 'GoInterface', 'ErrLeaseExists': 'GoInterface',
                 'ErrLeaseNotFound': 'GoInterface', 'forever': '_root_.Perennial.time.Time'},
    before={'leaseGranted': [
        # (lease timing S5 stage B, 2026-12-07) `ErrNotPrimary`'s cell, for `ErrNoSpace`'s apartness
        'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %xNP ⟨#MNP, #CNP⟩',
        'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %xNF ⟨#MNF, #CNF⟩',
        'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %xEx ⟨#MEx, #CEx⟩',
        'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %xTL ⟨#MTL, #CTL⟩'] +
        metric_steps_to('leaseGranted', 'counter', 'go_etcd_io.etcd.server.v3.lease.counterSpec'),
        'leaseRevoked': metric_steps_to('leaseRevoked', 'counter', 'go_etcd_io.etcd.server.v3.lease.counterSpec'),
        # (prove-ps2-renew, 2026-11-21) `Renew`'s `leaseRenewed.Inc()`
        'leaseRenewed': metric_steps_to('leaseRenewed', 'counter', 'go_etcd_io.etcd.server.v3.lease.counterSpec'),
        'leaseTotalTTLs': metric_steps_to('leaseTotalTTLs', 'hist', 'go_etcd_io.etcd.server.v3.storage.backend.histSpec')},
    finish=['ipersist HErrNotPrimary', 'ipersist HErrLeaseNotFound', 'ipersist HErrLeaseExists', 'ipersist HErrLeaseTTLTooLarge',
            'ipersist Hforever', 'ipersist HleaseGranted', 'ipersist HleaseRevoked', 'ipersist HleaseRenewed',
            # (prove-ps2-newlessor3, 2026-11-21) `leaseConsts`, what `newLessor` and the expiry loop read
            'ipersist HdefaultLeaseRevokeRate', 'ipersist HleaseCheckpointRate', 'ipersist HmaxLeaseCheckpointBatchSize',
            'ipersist HdefaultLeaseCheckpointInterval', 'ipersist HdefaultExpiredleaseRetryInterval',
            'ipersist HleaseTotalTTLs',
            'ihave #TNP := EtcdGrove.errorMsg_triple _ _ _ $$ MNP',
            'ihave #TNF := EtcdGrove.errorMsg_triple _ _ _ $$ MNF',
            'ihave #TEx := EtcdGrove.errorMsg_triple _ _ _ $$ MEx',
            'ihave #TTL := EtcdGrove.errorMsg_triple _ _ _ $$ MTL',
            'ihave #VNF : (EtcdGrove.errVarCell ErrLeaseNotFound go!"lease not found" : IProp GF) $$ []',
            '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrLeaseNotFound CNF',
            # (lease-grant amendment (E), 2026-11-03) the grant's errors' cells, for `ErrNoSpace`'s apartness
            'ihave #VEx : (EtcdGrove.errVarCell ErrLeaseExists go!"lease already exists" : IProp GF) $$ []',
            '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrLeaseExists CEx',
            'ihave #VTL : (EtcdGrove.errVarCell ErrLeaseTTLTooLarge go!"too large lease TTL" : IProp GF) $$ []',
            '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrLeaseTTLTooLarge CTL',
            'ihave #VNP : (EtcdGrove.errVarCell ErrNotPrimary go!"not a primary lessor" : IProp GF) $$ []',
            '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrNotPrimary CNP',
            # (prove-ps2-newlessor3, 2026-11-21) the rates and intervals
            'ihave #HlC : (leaseConsts : IProp GF) $$ []',
            '· unfold leaseConsts; iframe HdefaultLeaseRevokeRate HleaseCheckpointRate HmaxLeaseCheckpointBatchSize',
            '  isplitr; · iexists _; iexact HdefaultLeaseCheckpointInterval',
            '  iexists _; iexact HdefaultExpiredleaseRetryInterval'] + FIN_PRE[:6] + [
            'imodintro', 'unfold leaseInit leaseErrVar', 'iframe #', 'dsimp only', 'iframe #',
            'repeat (first | (isplitl []; · (ipureintro; first | exact EtcdGrove.errorString_errLeaf _ | exact EtcdGrove.errorString_leaf _)) | (ipureintro; first | exact EtcdGrove.errorString_errLeaf _ | exact EtcdGrove.errorString_leaf _))'],
)

SPECIAL['go_etcd_io.etcd.pkg.v3.wait'] = dict(
    doc='''Its fact (`closecClosed`, `etcdserver/apply/Base.lean`; D19r (D), 2026-10-18: `True` until
then): `closec` holds a channel closed for good, an invariant keeping it `Closed []`. Its
initializer allocates `closec`, initializes its imports and runs its translated `init()`
(`wait_time.go`: `closec = make(chan struct{}); close(closec)`).''',
    alloc_types={'closec': 'GoChan'},
    before={'$end': [
        'wp_apply chan.wp_make1 (V := Unit) as %ch %γ ⟨#His_ch, %Hcap, Hch⟩',
        'wp_apply_core chan.wp_close (V := Unit) ch γ $$ His_ch',
        'iintro -', 'unfold closeAu', 'iapply ncfupd_of_fupd', 'iapply fupd_mask_intro Std.LawfulSet.empty_subset',
        'iintro Hmask', 'inext', 'iexists .Idle', 'iframe Hch', 'dsimp only', 'iintro Hch',
        'imod Hmask with -', 'imodintro', 'wp_auto']},
    finish=['ipersist Hclosec',
            'imod (inv_alloc _root_.Perennial.context.closedchanN ⊤ (ownChan γ Unit (.Closed []))) $$ [Hch] with #Hinv',
            '· inext; iexact Hch',
            'ihave #Hfact : (closecClosed : IProp GF) $$ []',
            '· unfold closecClosed; iexists ch, γ; iframe #',
            'imodintro', 'iframe Hown', 'is_pkg_init_finish'],
)

CV3 = 'go_etcd_io.etcd.cache.v3'
SPECIAL['go_etcd_io.etcd.api.v3.v3rpc.rpctypes'] = dict(
    doc='''Its fact (`rpctypesInit`, `cache/v3/Base.lean`): the errors `ErrFutureRev`, `ErrCompacted`
(`EtcdError`s, whose `Error()` returns), the map `errStringToError` (its values `status.Error`
errors grpc's `status` accepts), `EtcdError`'s method set (`EtcdGrove.RpctypesEtcdErrorMethods`, of
the method set goose emits), the `EtcdError`s `ErrUserEmpty`, `ErrInvalidAuthToken`,
`ErrAuthOldRevision`, `ErrNoLeader`, `ErrAuthNotEnabled` and the pointer error `ErrGRPCNotSupportedForLearner`. Its variables'
initializers (`error.go`, `metadatafields.go`) are untranslated: the trust-boundary axioms
`<X>_init` state the ones the fact reads, `opaqueInitsOk` the others.''',
    pre=['/-- **The method set of `rpctypes.EtcdError`** is `{Code, Error}` (`error.go`): no `As`,',
         '`Unwrap`, `GRPCStatus` or `Is` method: a theorem of the method set goose emits',
         '(`EtcdError.TypeAssumptions.method_set`), as `EtcdGrove.ErrorStringLeaf`. -/',
         'class EtcdGrove.RpctypesEtcdErrorMethods [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] : Prop where',
         '  leaf : ∀ v : val, errors.isLeafError ⟨go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty, v⟩',
         '  noGRPCStatus : methodSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty !! go!"GRPCStatus" = none',
         '  noIs : methodSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty !! go!"Is" = none',
         '  /-- (premise-fixes-4) nor a `Format` method (`fmt` prints it with its `Error`). -/',
         '  noFormat : methodSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty !! go!"Format" = none',
         '  /-- (fmt soundness 2) and its `Error` is `Error() string` (what `fmt.argOk` asks). -/',
         '  errorSig : methodSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty !! go!"Error" =',
         '    some (go.signature.Signature [] false [go.string])',
         '',
         'instance EtcdGrove.rpctypesEtcdErrorMethods_inst [GooseExts] [GoGlobalContext] [GoLocalContext]',
         '    [GoSemanticsFunctions] [_root_.Perennial.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] :',
         '    EtcdGrove.RpctypesEtcdErrorMethods := by',
         '  have h := fun m => go.method_set_is (t := go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) m',
         '  have hAs := h go!"As"; have hU := h go!"Unwrap"; have hG := h go!"GRPCStatus"; have hIs := h go!"Is"',
         '  have hF := h go!"Format"; have hE := h go!"Error"',
         '  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hAs hU hG hIs hF hE',
         '  exact ⟨fun _ => by simp [errors.isLeafError, hAs, hU], hG, hIs, hF, hE⟩',
         '',
         '/-- `rpctypes.EtcdError` implements `error` (its `Error` has a value receiver): a target',
         '`errors.As` accepts. -/',
         'theorem EtcdGrove.rpctypesEtcdError_asTarget [GooseExts] [GoGlobalContext] [GoLocalContext]',
         '    [sem : go.Semantics] [_root_.Perennial.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] :',
         '    errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=',
         '  Or.inr (by go_type_set)',
         ''],
    imports=['Perennial.Golang.Theory.TypeSet'],
    custom={
        'ErrFutureRev': dict(doc='/-- `ErrFutureRev = Error(ErrGRPCFutureRev)` (`error.go`): an `EtcdError`, whose `Error()` returns its description, `ErrGRPCFutureRev`\'s (k8s etcd3 7c), with no `Format` method (an `EtcdError`\'s method set is `{Code, Error}`: `fmt` prints it through `Error()`; premise-fixes-4), an `EtcdError` value (k8s etcd3 7e-2, D1: stated, checked by `examples/k8s7e2attack`\'s `TestRpctypesErrTypes` at the etcd pin). -/',
                             post=f'∃ e : GoInterfaceOk, globalAddr ErrFutureRev ↦ GoInterface.ok e ∗ {CV3}.errorStringSpec e ∗ {CV3}.descIs (GoInterface.ok e) {CV3}.futureRevDesc ∗ ⌜methodSet e.ty !! go!"Format" = none⌝ ∗ ⌜∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError, GoInterface.ok e = interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x⌝',
                             pat='⟨%e@, H@, #S@, #D@, %F@, %T@⟩'),
        'ErrCompacted': dict(doc='/-- `ErrCompacted = Error(ErrGRPCCompacted)` (`error.go`): an `EtcdError`, whose `Error()` returns its description, `ErrGRPCCompacted`\'s (k8s etcd3 7c), with no `Format` method (an `EtcdError`\'s method set is `{Code, Error}`: `fmt` prints it through `Error()`; premise-fixes-4), an `EtcdError` value (k8s etcd3 7e-2, D1: stated, checked by `examples/k8s7e2attack`\'s `TestRpctypesErrTypes` at the etcd pin). -/',
                             post=f'∃ e : GoInterfaceOk, globalAddr ErrCompacted ↦ GoInterface.ok e ∗ {CV3}.errorStringSpec e ∗ {CV3}.descIs (GoInterface.ok e) {CV3}.compactedDesc ∗ ⌜methodSet e.ty !! go!"Format" = none⌝ ∗ ⌜∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError, GoInterface.ok e = interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x⌝',
                             pat='⟨%e@, H@, #S@, #D@, %F@, %T@⟩'),
        # (k8s etcd3 7c) the server-side read errors `togRPCError` maps mvcc's to
        'ErrGRPCFutureRev': dict(doc='/-- `ErrGRPCFutureRev = status.Error(codes.OutOfRange, "etcdserver: mvcc: required revision is a future revision")` (`error.go`): with that description (k8s etcd3 7c). -/',
                             post=f'∃ e : GoInterfaceOk, globalAddr ErrGRPCFutureRev ↦ GoInterface.ok e ∗ {CV3}.descIs (GoInterface.ok e) {CV3}.futureRevDesc',
                             pat='⟨%e@, H@, #D@⟩'),
        'ErrGRPCCompacted': dict(doc='/-- `ErrGRPCCompacted = status.Error(codes.OutOfRange, "etcdserver: mvcc: required revision has been compacted")` (`error.go`): with that description (k8s etcd3 7c). -/',
                             post=f'∃ e : GoInterfaceOk, globalAddr ErrGRPCCompacted ↦ GoInterface.ok e ∗ {CV3}.descIs (GoInterface.ok e) {CV3}.compactedDesc',
                             pat='⟨%e@, H@, %D@⟩'),
        'errStringToError': dict(doc='/-- `errStringToError = map[string]error{...}` (`error.go`): a map whose values are `ErrGRPC*` errors, `status.Error(...)`s: `*status.Error`s, leaf errors whose `Error()`, `GRPCStatus()` and `Is` return. -/',
                                 post=f'∃ (mref : Loc) (m : GMap GoString GoInterface), globalAddr errStringToError ↦ mref ∗ mref ↦$□ m ∗ □ (∀ (k : GoString) (v : GoInterface), ⌜m !! k = some v⌝ → {CV3}.statusErrOk v) ∗ □ (∀ (k : GoString) (v : GoInterface), ⌜m !! k = some v⌝ → {CV3}.descIs v k)',
                                 pat='⟨%mref@, %m@, H@, #M@, #S@, #D@⟩'),
        'ErrUserEmpty': dict(doc='/-- `ErrUserEmpty = Error(ErrGRPCUserEmpty)` (`error.go`): an `EtcdError`, with `ErrGRPCUserEmpty`\'s description (D29). -/',
                             post='∃ x : EtcdError, globalAddr ErrUserEmpty ↦ interface.mkOk EtcdError.ty #x ∗ ⌜x.desc\' = go!"etcdserver: user name is empty"⌝',
                             pat='⟨%x@, H@, %D@⟩'),
        'ErrInvalidAuthToken': dict(doc='/-- `ErrInvalidAuthToken = Error(ErrGRPCInvalidAuthToken)` (`error.go`): an `EtcdError`, with `ErrGRPCInvalidAuthToken`\'s description (D29). -/',
                             post='∃ x : EtcdError, globalAddr ErrInvalidAuthToken ↦ interface.mkOk EtcdError.ty #x ∗ ⌜x.desc\' = go!"etcdserver: invalid auth token"⌝',
                             pat='⟨%x@, H@, %D@⟩'),
        'ErrAuthOldRevision': dict(doc='/-- `ErrAuthOldRevision = Error(ErrGRPCAuthOldRevision)` (`error.go`): an `EtcdError`, with `ErrGRPCAuthOldRevision`\'s description (D29). -/',
                             post='∃ x : EtcdError, globalAddr ErrAuthOldRevision ↦ interface.mkOk EtcdError.ty #x ∗ ⌜x.desc\' = go!"etcdserver: revision of auth store is old"⌝',
                             pat='⟨%x@, H@, %D@⟩'),
        'ErrGRPCNotSupportedForLearner': dict(doc='/-- `ErrGRPCNotSupportedForLearner = status.Error(codes.FailedPrecondition, "etcdserver: rpc not supported for learner")` (`error.go`): a `*status.Error`, a pointer error, with that description (D29), which grpc\'s `status.FromError` accepts (`statusErrOk`; k8s etcd3 7c, HS-6). -/',
                             post=f'∃ e : GoInterfaceOk, globalAddr ErrGRPCNotSupportedForLearner ↦ GoInterface.ok e ∗ ⌜errors.IsPointerError e⌝ ∗ {CV3}.descIs (GoInterface.ok e) go!"etcdserver: rpc not supported for learner" ∗ {CV3}.statusErrOk (GoInterface.ok e)',
                             pat='⟨%e@, H@, %P@, #D@, #S@⟩'),
        # (item 1, the client lease, 2026-10-18: the lessor's keep-alive loop compares a stream's
        # error with it, `errors.Is`)
        'ErrNoLeader': dict(doc='/-- `ErrNoLeader = Error(ErrGRPCNoLeader)` (`error.go`): an `EtcdError`. -/',
                             post='∃ x : EtcdError, globalAddr ErrNoLeader ↦ interface.mkOk EtcdError.ty #x',
                             pat='⟨%x@, H@⟩'),
        # (the auth plan's C1, 2026-10-28: the client's `getToken` compares `Authenticate`'s error
        # with it, `errors.Is`)
        'ErrAuthNotEnabled': dict(doc='/-- `ErrAuthNotEnabled = Error(ErrGRPCAuthNotEnabled)` (`error.go`): an `EtcdError`. -/',
                             post='∃ x : EtcdError, globalAddr ErrAuthNotEnabled ↦ interface.mkOk EtcdError.ty #x',
                             pat='⟨%x@, H@⟩'),
    },
    finish=['ipersist HErrFutureRev', 'ipersist HErrCompacted', 'ipersist HErrGRPCFutureRev',
            'ipersist HErrGRPCCompacted', 'ipersist HerrStringToError',
            'ipersist HErrUserEmpty', 'ipersist HErrInvalidAuthToken', 'ipersist HErrAuthOldRevision',
            'ipersist HErrGRPCNotSupportedForLearner', 'ipersist HErrNoLeader', 'ipersist HErrAuthNotEnabled',
            # (#101 item 6, 2026-12-21) `ErrAuthNotEnabled` is `Error` of its entry: its description and code
            'ihave #HANE : (go_etcd_io.etcd.cache.v3.etcdErrorVarIs ErrAuthNotEnabled',
            '    go_etcd_io.etcd.cache.v3.authNotEnabledDesc : IProp GF) $$ []',
            '· unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc',
            '  iapply IErrAuthNotEnabled $$ HErrAuthNotEnabled',
            'ipersist HErrClusterIDMismatch',
            # (kvscw, #84, 2026-12-05) the client-side KV refusals
            'ipersist HErrKeyNotFound', 'ipersist HErrDuplicateKey', 'ipersist HErrTooManyOps',
            # (kvscw-tw20, #84, 2026-12-06) `ErrInvalidSortOption`, an `EtcdError` grpc's `status` accepts
            # (its `statusErrOk` only inside `HISO`: a bare `statusErrOk` hypothesis misleads `iframe #`)
            'ipersist HErrInvalidSortOption',
            # (#90 E3, ledger Session 56) `ErrLeaseNotFound`, an `EtcdError` (the client's `KeepAliveOnce`)
            'ipersist HErrLeaseNotFound',
            # (#101 item 6, error reasons S13, 2026-12-22) `ErrPermissionDenied`, an `EtcdError` with its description
            'ipersist HErrPermissionDenied',
            # (#89, 2026-12-24) `ErrNoSpace`, an `EtcdError` with its description
            'ipersist HErrNoSpace',
            'ihave #HISO : iprop(∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError,',
            '    globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrInvalidSortOption ↦□',
            '      interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x ∗',
            '    go_etcd_io.etcd.cache.v3.statusErrOk (GF := GF)',
            '      (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x)) $$ []',
            '· iexists xErrInvalidSortOption; iframe HErrInvalidSortOption',
            '  iapply (EtcdGrove.rpctypes_etcdError_statusErrOk EtcdGrove.rpctypes.EtcdError.Error.wp_proof HtyRpc',
            '    xErrInvalidSortOption)',
            'ihave #HFRS : iprop(□ ∀ e : GoInterfaceOk, globalAddr ErrFutureRev ↦□ GoInterface.ok e -∗',
            '    go_etcd_io.etcd.cache.v3.errorStringSpec e) $$ []',
            '· iintro !> %e He',
            '  icombine HErrFutureRev He gives %Heq',
            '  cases Heq',
            '  iexact SErrFutureRev'] + FIN_PRE[:6] + [
            'imodintro', 'unfold go_etcd_io.etcd.cache.v3.rpctypesInit', 'iframe #',
            'ipureintro',
            'repeat\' (first',
            '  | assumption',
            '  | exact ⟨EtcdGrove.RpctypesEtcdErrorMethods.leaf, EtcdGrove.RpctypesEtcdErrorMethods.noGRPCStatus, EtcdGrove.RpctypesEtcdErrorMethods.noIs, EtcdGrove.RpctypesEtcdErrorMethods.noFormat, EtcdGrove.RpctypesEtcdErrorMethods.errorSig⟩',
            '  | constructor)'],
)

SPECIAL['go_etcd_io.etcd.client.v3'] = dict(
    doc='''Its fact (`clientv3Init`, `cache/v3/Base.lean`): `noPrefixEnd` (`op.go`, translated:
`[]byte{0}`) and `defaultOptions` (`retry_interceptor.go`, translated since 2026-11-22: `&options{...}`
whose backoff function, `backoffLinearWithJitter`'s, returns; until then the trust-boundary axiom
`defaultOptions_init`), and its translated
`valCtxCh`, `zeroTime` (`time.Unix(0, 0)`, `time.Unix.wp_proof`: proved over Perennial's translation since
2026-11-20, until then a trust-boundary axiom) and
`maxBackoff`, and `LeaseResponseChSize` (`lease.go`, translated: `16`; until 2026-11-19 the
trust-boundary axiom `LeaseResponseChSize_init`), and the translated constants
`defaultUnaryMaxRetries`, `defaultStreamMaxRetries` and `defaultBackoffWaitBetween`
(`options.go`). (prove-smallinits, 2026-11-20) Its other variables' initializers are translated
too: the three `errors.New` errors, the call options (grpc's `WaitForReady`, `MaxCallSendMsgSize`,
`MaxCallRecvMsgSize`), `defaultCallOpts` (their slice) and `defaultBackoffJitterFraction` (until then
`opaqueInitsOk` and the trust-boundary axioms `defaultCallOpts_init`,
`defaultBackoffJitterFraction_init`). Its `init` function (`logger.go`: with `ETCD_CLIENT_DEBUG` set,
`grpclog.SetLoggerV2` of a zap logger) is trusted, its model an `opaque` body, `init.«0».impl`
(`TrustedCode/go_etcd_io/etcd/client/v3.lean`), which the trust-boundary axiom `init_0_implOk` says
returns (etcd-grove#94, 2026-12-15; until then names-only, the trust-boundary axiom `initFuncsOk`).''',
    imports=['Proof.time.Unix', 'Proof.math.rand.Float64', 'Proof.go_etcd_io.etcd.client.v3.jitterUp',
             'Proof.go_etcd_io.etcd.client.v3.backoffLinearWithJitter'],
    alloc_types={'maxBackoff': 'w64', 'defaultOptions': 'Loc', 'zeroTime': '_root_.Perennial.time.Time', 'valCtxCh': 'GoChan',
                 'noPrefixEnd': 'GoSlice', 'LeaseResponseChSize': 'w64', 'defaultUnaryMaxRetries': 'w64', 'defaultStreamMaxRetries': 'w64',
                 'defaultBackoffWaitBetween': 'w64'},
    before={'defaultWaitForReady': [
        'wp_apply wp_slice_literal (l := [W8 0])', 'isplitr', '· ipureintro; rfl',
        'iintro %snp ⟨Hsnp, -⟩', 'try wp_auto'],
        '$inits': ['wp_apply chan.wp_make1 (V := Unit) as %ch %γ ⟨#His_ch, %Hcap, Hch⟩',
                   'wp_apply EtcdGrove.time.Unix.wp_proof as %zt -']},
    finish=['ipersist Hsnp', 'ipersist HnoPrefixEnd', 'ipersist HdefaultOptions'] + FIN_PRE[:6] + [
            'imodintro', 'unfold go_etcd_io.etcd.cache.v3.clientv3Init', 'iframe #'],
)

# (the auth plan's E2c, 2026-10-25) the strings themselves: `AuthInfoFromCtx`'s token is the
# context's metadata under these keys; (const-inits, 2026-11-19) translated, as the metadata keys
SPECIAL['go_etcd_io.etcd.api.v3.v3rpc.rpctypes'].setdefault('alloc_types', {}).update(
    {x: 'GoString' for x in ['TokenFieldNameGRPC', 'TokenFieldNameSwagger', 'MetadataRequireLeaderKey',
                             'MetadataHasLeader', 'MetadataClientAPIVersionKey']})
SPECIAL['go_etcd_io.etcd.api.v3.v3rpc.rpctypes']['finish'] = (
    ['ipersist HTokenFieldNameGRPC', 'ipersist HTokenFieldNameSwagger'] +
    SPECIAL['go_etcd_io.etcd.api.v3.v3rpc.rpctypes']['finish'])

def _cacheErrVar(x, tag, msg):
    """`cacheInit`'s `errorStringSpec` of the `errors.New(msg)` error variable `x` (`#M<tag>`)."""
    return ['isplitr',
            '· iintro !> %e #He',
            f'  icombine H{x} He gives %Heq',
            '  simp only [interface.mkOk, GoInterface.ok.injEq] at Heq',
            '  subst Heq',
            f'  iapply (errorStringSpec_of_msg _ go!"{msg}")',
            f'  iexact M{tag}']

SPECIAL['go_etcd_io.etcd.cache.v3'] = dict(
    doc='''Its fact (`cacheInit`, `Base.lean`; 2026-10-20, cachekv): the error variables `ErrUnsupportedRequest`,
`ErrKeyRangeInvalid`, `ErrCacheTimeout` (translated `errors.New` calls, whose `Error()` returns
their message) and `ErrNotReady` (a translated `fmt.Errorf` call), each a fixed non-nil error,
the first two with `errorStringSpec`. Its initializer allocates them, initializes its imports and
runs their translated initializers.''',
    imports=['Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar', 'Proof.fmt.Link'],
    vars=['[_root_.Perennial.fmt.Assumptions]'],
    alloc_types={'ErrUnsupportedRequest': 'GoInterface', 'ErrKeyRangeInvalid': 'GoInterface',
                 'ErrCacheTimeout': 'GoInterface', 'ErrNotReady': 'GoInterface'},
    before={'$end': [
        'wp_apply _root_.Perennial.context.wp_New_errorString as %xUR ⟨-, #MUR⟩',
        'wp_apply _root_.Perennial.context.wp_New_errorString as %xKR ⟨-, #MKR⟩',
        'wp_apply _root_.Perennial.context.wp_New_errorString as %xCT ⟨-, #MCT⟩',
        'wp_apply (EtcdGrove.fmt.wp_Errorf go!"cache: store not ready" slice.nil [] (DFrac.own 1))',
        '    $$ [] as %eNR -',
        '· isplitl',
        '  · iapply ownSlice_nil',
        '  fmt_args_intro; itrivial']},
    finish=['ipersist HErrUnsupportedRequest', 'ipersist HErrKeyRangeInvalid',
            'ipersist HErrCacheTimeout', 'ipersist HErrNotReady'] + FIN_PRE[:6] + [
            'imodintro', 'unfold cacheInit',
            'isplitr; · iexists _; iexact HErrNotReady',
            'isplitr; · iexists _; iexact HErrUnsupportedRequest',
            'isplitr; · iexists _; iexact HErrKeyRangeInvalid',
            'isplitr; · iexists _; iexact HErrCacheTimeout'] +
           _cacheErrVar('ErrKeyRangeInvalid', 'KR', 'cache: invalid or out‑of‑range key range')[0:1] +
           _cacheErrVar('ErrKeyRangeInvalid', 'KR', 'cache: invalid or out‑of‑range key range')[1:] +
           ['iintro !> %e #He', 'icombine HErrUnsupportedRequest He gives %Heq',
            'simp only [interface.mkOk, GoInterface.ok.injEq] at Heq', 'subst Heq',
            # (premise-fixes-4) and its type has no `Format` method (`fmt.argOk`)
            'isplitr',
            '· iapply (errorStringSpec_of_msg _ go!"cache: unsupported request parameters")',
            '  iexact MUR',
            '· ipureintro; fmt_method_facts'],
)

_AUTH_ERRS = ['ErrRootUserNotExist', 'ErrRootRoleNotExist', 'ErrUserAlreadyExist', 'ErrUserEmpty',
              'ErrUserNotFound', 'ErrRoleAlreadyExist', 'ErrRoleNotFound', 'ErrRoleEmpty',
              'ErrPermissionNotGiven', 'ErrAuthFailed', 'ErrNoPasswordUser', 'ErrPermissionDenied',
              'ErrRoleNotGranted', 'ErrPermissionNotGranted', 'ErrAuthNotEnabled', 'ErrAuthOldRevision',
              'ErrInvalidAuthToken', 'ErrInvalidAuthOpts', 'ErrInvalidAuthMgmt']
def _auth_news(names):
    # with the message cells (the auth plan's E3i, 2026-10-27: `authErrMsgs`, what tells them apart
    # from `etcdserver/errors.ErrNoSpace`)
    return [f'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %x{n} ⟨#M{n}, #C{n}⟩' for n in names]
SPECIAL['go_etcd_io.etcd.server.v3.auth'] = dict(
    doc='''Its fact (`authInit`, `Base.lean`): its error variables `ErrUserEmpty`, `ErrUserNotFound`,
`ErrPermissionDenied`, `ErrAuthOldRevision`, `ErrInvalidAuthToken`, and the admin side's eleven
(the auth plan's S4, 2026-10-24: `ErrRootUserNotExist`, ..., `ErrInvalidAuthMgmt`), and S5's two
(`ErrAuthFailed`, `ErrAuthNotEnabled`), and E2g's `ErrInvalidAuthOpts` (translated
`errors.New` calls: leaf pointer errors without `Is`, by `EtcdGrove.ErrorStringLeaf`, whose
`Error()` returns), and `rpctypes`' token keys (from `rpctypes`' fact). (prove-initmisc,
2026-11-20) Its other variables' initializers are translated too: `currentAuthRevision`
(`prometheus.NewGaugeFunc`, over its spec), `knownOptions` (a map literal), `DefaultTTL`, `_` (`var _
AuthStore = (*authStore)(nil)`), `rootPerm` (an `authpb.Permission` literal) and the JWT errors
(until then the trust-boundary axiom `opaqueInitsOk`).''',
    imports=['Proof.errors.NewVar', 'Proof.errors.NewVarCell', 'Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar',
             'Perennial.Proof.sync.RWMutexGuard', 'Proof.github_com.prometheus.client_golang.prometheus.NewGaugeFunc'],
    alloc_types={**{x: 'GoInterface' for x in reversed(_AUTH_ERRS)},
                 # the simple provider's TTL default (the auth plan's S5b, 2026-10-24), a `time.Duration`
                 'simpleTokenTTLDefault': 'w64',
                 # the keeper's tick (S5c, 2026-10-25), a `time.Duration`
                 'simpleTokenTTLResolution': 'w64',
                 # the metrics reporter and its lock (the auth plan's E2a, 2026-10-25)
                 'reportCurrentAuthRevMu': '_root_.Perennial.sync.RWMutex',
                 'reportCurrentAuthRev': 'GoFunc',
                 # (prove-initmisc, 2026-11-20) the package's other variables, translated (until
                 # then `opaqueInitsOk`)
                 'currentAuthRevision': 'GoInterface', 'knownOptions': 'Loc', 'DefaultTTL': 'w64',
                 'rootPerm': 'go_etcd_io.etcd.api.v3.authpb.Permission',
                 **{x: 'GoInterface' for x in ['ErrInvalidAuthMethod', 'ErrMissingKey', 'ErrKeyMismatch',
                                               'ErrVerifyOnly']}},
    before={
        'currentAuthRevision': gaugefunc_steps('currentAuthRevision'),
        # `map[string]bool{optSignMethod: true, ...}`: made, then its four entries inserted
        'knownOptions': ['try wp_auto',
            'wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %mko Hko',
            'try wp_auto'] + ['wp_apply (wp_mapInsert (K := GoString) (V := Bool) go.string) $$ Hko as Hko',
                              'try wp_auto'] * 4,
        # `authpb.Permission{PermType: READWRITE, Key: []byte{}, RangeEnd: []byte{0}}`
        'rootPerm': ['try wp_auto'] + [l for i in range(2) for l in [
            f'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %srp{i} ⟨Srp{i}, -⟩',
            'try wp_auto']],
        # the recipes run before the first JWT error's initializer, consuming the translated
        # `errors.New` calls that precede it in `store.go`'s order, then the JWT errors' own
        'ErrInvalidAuthMethod': _auth_news(_AUTH_ERRS) +
            ['wp_apply _root_.Perennial.errors.wp_New_errorString as %_ -', 'try wp_auto'] * 4,
    },
    finish=[f'ipersist H{n}' for n in _AUTH_ERRS] + ['ipersist HsimpleTokenTTLResolution'] +
           [f'ihave #T{n} := EtcdGrove.errorMsg_triple _ _ _ $$ M{n}' for n in _AUTH_ERRS] + [
            # the message cells (E3i): `errVarCells authErrMsgs`
            'ihave #VCells : (EtcdGrove.errVarCells go_etcd_io.etcd.server.v3.auth.authErrMsgs : IProp GF) $$ []',
            '· unfold go_etcd_io.etcd.server.v3.auth.authErrMsgs',
            '  simp only [EtcdGrove.errVarCells, EtcdGrove.errVarCell]',
            '  iframe #',
            '  repeat (first | (isplitl []; · (iexists _; iframe #)) | (iexists _; iframe #))',
            '  try itrivial'] + [
            'ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []',
            '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.api.v3.v3rpc.rpctypes}',
            'icases Hri with ⟨-, -, -, -, -, -, -, -, -, #HTG, #HTS, -⟩',
            # the metrics reporter's lock over the reporter (E2a)
            'imod (sync.init_RWMutex go_etcd_io.etcd.server.v3.auth.reportP (globalAddr reportCurrentAuthRevMu) (E := ⊤)) $$ [HreportCurrentAuthRev] HreportCurrentAuthRevMu with HRP',
            '· inext',
            '  unfold go_etcd_io.etcd.server.v3.auth.reportP',
            '  iexists _; iframe HreportCurrentAuthRev',
            'ihave ⟨-, #GRP⟩ := sync.ownRWMutex_slots_guard _ _ $$ HRP',
            # `rootPerm`, frozen (#102 item 5)
            'have hrp0 : ∀ x : w8, List.replicate (go.arrayLiteralSize []).toNat x = [] := fun _ => rfl',
            'simp only [hrp0]',
            'imod rootPermOk_alloc ⊤ _ _ _ _ $$ [HrootPerm Srp0 Srp1] with #HrootOk',
            '· iframe HrootPerm Srp0 Srp1'] + FIN_PRE[:6] + [
            'imodintro', 'unfold authInit authErrVar', 'iframe #', 'dsimp only', 'iframe #',
            'repeat (first | (isplitl []; · (ipureintro; first | exact EtcdGrove.errorString_errLeaf _ | exact EtcdGrove.errorString_leaf _)) | (ipureintro; first | exact EtcdGrove.errorString_errLeaf _ | exact EtcdGrove.errorString_leaf _))',
            # the keeper's tick (S5e): `1 * time.Second`, read-only; then E2g's error variable
            'all_goals first | (ipureintro; decide) | (ipureintro; exact EtcdGrove.errorString_errLeaf _) | (ipureintro; exact EtcdGrove.errorString_leaf _) | (ipureintro; exact ⟨by decide, EtcdGrove.errorString_errLeaf _⟩) | (ipureintro; exact ⟨by decide, EtcdGrove.errorString_leaf _⟩)'],
)

# Item 8, step 3 (2026-10-17): facts moved into their owners' packages.
_E = SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.errors']
_E['doc'] = """Its fact (`errorsInit`, `errors/Base.lean`): `ErrNoSpace` holds a pointer error, and every
error variable its `errors.New` error (`errorsNewVars errorsMsgs`). Its initializer allocates its
variables and runs their translated initializers, `errors.New` calls (`errors.go`; with their
message cells, `EtcdGrove.errors.New.wp_proofErrorStringCell`; until 2026-11-19 the trust-boundary axiom
`errorsNewVarsInit`)."""
_E['finish'] = ([f'ipersist H{x}' for x in _ETCD_ERRMSGS] + FIN_PRE[:6] +
    ['try (isplitl []; · (imodintro; itrivial))', 'imodintro',
     'unfold errorsInit errorsMsgs',
     'simp only [EtcdGrove.errorsNewVars, EtcdGrove.errorsNewVar, EtcdGrove.errVarCells, EtcdGrove.errVarCell]',
     'iframe #', 'ipureintro', 'exact ⟨_, _, rfl, rfl⟩'])

_B = SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']
# (prove-etcdint3, 2026-11-21) `boltOpenOptions` translated (`&bolt.Options{...}`, over project bboltfs's
# `syscall.MAP_POPULATE`): its allocation persisted, and `boltOpenOptionsOk` from it (until then the
# trust-boundary axiom `boltOpenOptions_init`)
_B['alloc_types']['boltOpenOptions'] = 'Loc'
# (defrag plan step 2, 2026-12-17) the safe-range bucket registry `safeRangeBucketNames` (a zero
# `sync.Map`, `batch_tx.go:56`), translated: its invariant `srRegOk` (only `"key"` registered) from the zero map
_B['alloc_types']['safeRangeBucketNames'] = '_root_.Perennial.sync.Map'
_B['before']['boltOpenOptions'] = ['try wp_auto', 'irename : (_ ↦ (_ : _root_.Perennial.go_etcd_io.bbolt.Options) : IProp GF) => HpbOO']
_B['doc'] = _B['doc'].replace("hold `Histogram`s whose `Observe` returns.", "hold `Histogram`s whose `Observe` returns, and `boltOpenOptions` (`boltOpenOptionsOk`).")
# (2026-11-07, R10) the defaults `DefaultBackendConfig` loads (translated stores of constants)
_B['doc'] = _B['doc'].replace("and `boltOpenOptions` (`boltOpenOptionsOk`).", "and `boltOpenOptions` (`boltOpenOptionsOk`), and `defaultBatchInterval`,\n`defaultBatchLimit`, `InitialMmapSize` their translated initializers' constants.")
_B['finish'] = (['ipersist HcommitSec', 'ipersist HrebalanceSec', 'ipersist HspillSec', 'ipersist HwriteSec',
                 # (backend-snapshot B4, 2026-11-21) `Snapshot`'s goroutine observes it
                 'ipersist HsnapshotTransferSec',
                 # (backend-snapshot B4, 2026-11-21) the floor of `Snapshot`'s ticker interval
                 'ipersist HminSnapshotWarningTimeout',
                 'ipersist HboltOpenOptions', 'ipersist HpbOO', 'ipersist HdefaultBatchInterval',
                 'ipersist HdefaultBatchLimit', 'ipersist HInitialMmapSize', 'ipersist HdefragLimit',
                 'ihave #HbOO : (EtcdGrove.backend.boltOpenOptionsOk : IProp GF) $$ []', '· iapply EtcdGrove.backend.boltOpenOptionsOk_intro $$ HboltOpenOptions HpbOO', '  ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩',
                 # (defrag plan step 2, 2026-12-17) the registry's invariant, from the zero map
                 'imod (go_etcd_io.etcd.server.v3.storage.backend.srRegOk_alloc (hG := hG)) $$ HsafeRangeBucketNames with #HsrReg'] + FIN_PRE[:6] +
                ['imodintro', 'unfold backendInit',
                 # `minSnapshotWarningTimeout`'s store: `30 * time.Second`, unevaluated
                 'rw [show (W64 30000000000 : w64) = W64 30 * W64 1000000000 from by decide]',
                 'iframe #',
                 # `defaultBatchInterval`'s store: `100 * time.Millisecond`, unevaluated
                 'rw [show (W64 100000000 : w64) = W64 100 * W64 1000000 from by decide]',
                 'iexact HdefaultBatchInterval'])

# (prove-protootel, 2026-11-20) otel `trace`'s `noopSpanInstance` translated (until then in its
# `opaqueInitsOk`), what `SpanFromContext` returns
SPECIAL['go_opentelemetry_io.otel.trace'] = dict(
    doc="""Its fact (`traceInit`, `storage/mvcc/Base.lean`): `noopSpanInstance` holds a `noopSpan` as a
`Span`, read-only for good. Its initializer allocates it, initializes its imports and runs its
translated initializer (`noopSpan{}` converted to `Span`, `noop.go`; prove-protootel, 2026-11-20:
until then in `opaqueInitsOk`), those of `tracerProviderInstance` and
`autoInstEnabled` (`new`) and of the `start`/`ended` func literals (prove-otel4, 2026-11-21), and the
untranslated initializers of its other variables (`maxSpan`, which goose's guard refuses, and the
`var _ I = T{}` assertions: `trace.toml`), which the trust-boundary axiom `opaqueInitsOk` says run
without panicking.""",
    alloc_types={'noopSpanInstance': 'GoInterface', 'tracerProviderInstance': 'Loc', 'start': 'GoFunc',
                 'ended': 'GoFunc', 'autoInstEnabled': 'Loc'},
    finish=['ipersist HnoopSpanInstance'] + FIN_PRE[:6] +
           ['imodintro', 'unfold traceInit', 'iexists _; iexact HnoopSpanInstance'],
)
# (otel-tracing, 2026-11-23) otel's no-op tracer package, what `traceutil.Tracer`'s initializer calls
SPECIAL['go_opentelemetry_io.otel.trace.noop'] = dict(
    doc="""Its fact (`noopInit`, `storage/mvcc/Base.lean`): `noopSpanInstance` holds a no-op `Span` as a
`trace.Span`, read-only for good. Its initializer allocates it, initializes its imports and runs its
translated initializers (`noopSpanInstance = Span{}` and the interface assertions `var _ I = T{}`,
`noop.go`).""",
    alloc_types={'noopSpanInstance': 'GoInterface'},
    finish=['ipersist HnoopSpanInstance'] + FIN_PRE[:6] +
           ['imodintro', 'unfold noopInit', 'iexists _; iexact HnoopSpanInstance'],
)
SPECIAL['go_etcd_io.etcd.pkg.v3.traceutil'] = dict(
    doc="""Its fact (`traceutilInit`, `storage/mvcc/Base.lean`): `Tracer` holds a fixed tracer. Its
initializer allocates `Tracer`, initializes its imports and runs its translated initializer,
`Tracer = noop.NewTracerProvider().Tracer(instrumentationScope)` (`trace.go`; otel-tracing,
2026-11-23: until then the trust-boundary axiom `Tracer_init`), stepping into otel's no-op
`NewTracerProvider` and `TracerProvider.Tracer` (translated with their bodies).""",
    alloc_types={'Tracer': 'GoInterface'},
    before={'Tracer': ['try wp_auto', 'wp_func_call', 'wp_auto', 'wp_method_call', 'wp_auto']},
    finish=['ipersist HTracer'] + FIN_PRE[:6] +
           ['imodintro', 'unfold traceutilInit', 'iexists _; iexact HTracer'],
)

_R = SPECIAL['go_etcd_io.etcd.api.v3.v3rpc.rpctypes']
_RERRS = ['ErrGRPCEmptyKey', 'ErrGRPCInvalidSortOption', 'ErrGRPCValueProvided', 'ErrGRPCLeaseProvided',
          'ErrGRPCTooManyOps', 'ErrGRPCDuplicateKey', 'ErrGRPCKeyNotFound', 'ErrGRPCNoSpace',
          'ErrGRPCNotCapable', 'ErrGRPCInvalidClientAPIVersion', 'ErrGRPCNoLeader']
_RKEYS = {'MetadataClientAPIVersionKey': 'client-api-version', 'MetadataRequireLeaderKey': 'hasleader',
          'MetadataHasLeader': 'true'}
# (k8s etcd3 7c, HS-1) with their descriptions: no one of them is a read error's (`handlerDescs`)
_RERRDESCS = {
           'ErrGRPCEmptyKey': ('InvalidArgument', 'etcdserver: key is not provided'),
           'ErrGRPCKeyNotFound': ('InvalidArgument', 'etcdserver: key not found'),
           'ErrGRPCValueProvided': ('InvalidArgument', 'etcdserver: value is provided'),
           'ErrGRPCLeaseProvided': ('InvalidArgument', 'etcdserver: lease is provided'),
           'ErrGRPCTooManyOps': ('InvalidArgument', 'etcdserver: too many operations in txn request'),
           'ErrGRPCDuplicateKey': ('InvalidArgument', 'etcdserver: duplicate key given in txn request'),
           'ErrGRPCInvalidClientAPIVersion': ('InvalidArgument', 'etcdserver: invalid client api version'),
           'ErrGRPCInvalidSortOption': ('InvalidArgument', 'etcdserver: invalid sort option'),
           'ErrGRPCNoSpace': ('ResourceExhausted', 'etcdserver: mvcc: database space exceeded'),
           'ErrGRPCNoLeader': ('Unavailable', 'etcdserver: no leader'),
           'ErrGRPCNotCapable': ('FailedPrecondition', 'etcdserver: not capable')}
for x in _RERRS:
    c, m = _RERRDESCS[x]
    _R['custom'][x] = dict(doc=f'/-- `{x} = status.Error(codes.{c}, "{m}")` (`error.go`): a `*status.Error`, which grpc\'s `status.FromError` accepts (`statusErrOk`; k8s etcd3 7c, HS-6), with that description (k8s etcd3 7c). -/',
                           post=f'∃ e : GoInterfaceOk, globalAddr {x} ↦ GoInterface.ok e ∗ {CV3}.statusErrOk (GoInterface.ok e) ∗ {CV3}.descIs (GoInterface.ok e) go!"{m}"',
                           pat='⟨%e@, H@, #S@, #D@⟩')
# (D19j, 2026-10-18) the `ErrGRPC*` errors `v3rpc`'s watch server returns or reports: `status.Error`
# values whose `Error()` returns
_RWERRS = {'ErrGRPCInvalidAuthToken': ('Unauthenticated', 'etcdserver: invalid auth token'),
           'ErrGRPCAuthOldRevision': ('InvalidArgument', 'etcdserver: revision of auth store is old'),
           'ErrGRPCUserEmpty': ('InvalidArgument', 'etcdserver: user name is empty'),
           'ErrGRPCPermissionDenied': ('PermissionDenied', 'etcdserver: permission denied'),
           'ErrGRPCWatchCanceled': ('Canceled', 'etcdserver: watch canceled')}
for x, (c, m) in _RWERRS.items():
    if x == 'ErrGRPCWatchCanceled':
        # (premise-fixes-7, Q1) the watch server returns it from `Watch`, a stream handler's
        # error, which grpc and the prometheus interceptor pass to `status.FromError`
        _R['custom'][x] = dict(
            doc=f'/-- `{x} = status.Error(codes.{c}, "{m}")` (`error.go`): a `*status.Error`, whose `Error()` returns, which grpc\'s `status.FromError` accepts (`statusErrOk`; premise-fixes-7: `watchServer.Watch` returns it). -/',
            post=f'∃ e : GoInterfaceOk, globalAddr {x} ↦ GoInterface.ok e ∗ {CV3}.errorStringSpec e ∗ {CV3}.statusErrOk (GoInterface.ok e)',
            pat='⟨%e@, H@, #S@, #T@⟩')
        continue
    _R['custom'][x] = dict(
        doc=f'/-- `{x} = status.Error(codes.{c}, "{m}")` (`error.go`): a `*status.Error`, whose `Error()` returns. -/',
        post=f'∃ e : GoInterfaceOk, globalAddr {x} ↦ GoInterface.ok e ∗ {CV3}.errorStringSpec e',
        pat='⟨%e@, H@, #S@⟩')
_R['finish'] = [f'ipersist H{x}' for x in _RERRS + list(_RKEYS) + list(_RWERRS)] + _R['finish']
_R['doc'] = _R['doc'].replace("the pointer error `ErrGRPCNotSupportedForLearner`.", "the pointer error `ErrGRPCNotSupportedForLearner`, the token keys, the `ErrGRPC*` errors\n`v3rpc`'s checks and interceptors return and its metadata keys, and (D19j) the `ErrGRPC*` errors its\nwatch server returns, whose `Error()` returns.")

# The status variables whose codes the final map needs.
def _rpc_map_vals():
    s = open('Proof/go_etcd_io/etcd/cache/v3/Base.lean').read()
    i = s.index('abbrev rpctypesMapVals : IProp GF :=')
    body = s[i:s.index('\n\n', i)]
    return re.findall(r'statusErrVar go_etcd_io\.etcd\.api\.v3\.v3rpc\.rpctypes\.(\w+) go!"([^"]*)"', body)
_RPC_MAPVALS = _rpc_map_vals()
assert len(_RPC_MAPVALS) == 51, len(_RPC_MAPVALS)
_RPC_MAP_NAMES = {x for x, _ in _RPC_MAPVALS}

# (prove-rpctypes, 2026-11-20) the `ErrGRPC* = status.Error(codes.X, "...")` variables the fact reads are
# translated: the steps of each initializer (`before`, keyed by the variable), `status.Error`'s spec
# (`EtcdGrove.status.Error.wp_proof`; the code is not `OK`), then the error is an interface value
# (`%e<x>`), grpc's `status` accepts it (`#O<x>`), its `Error()` returns (`#E<x>`, from `statusErrOk`'s
# stable message) and its description is the literal (`%D<x>`; `desc`: restated with the fact's
# name for it). Until then the trust-boundary axioms `<X>_init`. (prove-initmisc, 2026-11-20) also
# `ErrGRPCNotSupportedForLearner`, whose fact says its value is a pointer (`errors.IsPointerError`,
# `ptr`: from the spec's dynamic type and pointer value).
def status_steps(x, desc=None, ptr=False):
    ty = f'%T{x}, %L{x}, ' if ptr else '-, -, '
    tail = ty + f'#C{x}, -' if x in _RPC_MAP_NAMES else (ty + '-' if ptr else '-')
    pat = f'⟨%N{x}, #O{x}, #DR{x}, {tail}⟩'
    return (['try wp_auto',
             f'wp_apply _root_.Perennial.EtcdGrove.status.Error.wp_linked as %r{x} {pat}',
             '· ipureintro; simp only [google_golang_org.grpc.codes.OK]; exact fun h => absurd (go.intoVal_inj h) (by decide)',
             f'obtain ⟨e{x}, rfl⟩ : ∃ e, r{x} = GoInterface.ok e := match r{x}, N{x} with | .ok e, _ => ⟨e, rfl⟩ | .nil, h => absurd rfl h',
             f'ihave #E{x} : ({CV3}.errorStringSpec e{x} : IProp GF) $$ []',
             f'· ihave ⟨%m{x}, #M{x}⟩ := {CV3}.statusErrOk_msg _ $$ O{x}',
             f'  iapply {CV3}.errorMsgIs_errorStringSpec; iapply M{x}; ipureintro; rfl'] +
            ([f'ihave #D{x} : ({CV3}.descIs (GoInterface.ok e{x}) {CV3}.{desc} : IProp GF) $$ []',
              f'· unfold {CV3}.{desc}; iexact DR{x}'] if desc else []) +
            ([f'have P{x} : errors.IsPointerError e{x} := let ⟨l, hl⟩ := L{x} _ rfl; ⟨_, l, T{x} _ rfl, hl⟩']
             if ptr else []) +
            ['try wp_auto'])

_RSTATUS = dict({x: None for x in _RERRS + list(_RWERRS)}, ErrGRPCFutureRev='futureRevDesc',
                ErrGRPCCompacted='compactedDesc')
for x, desc in _RSTATUS.items():
    del _R['custom'][x]
    _R.setdefault('before', {})[x] = status_steps(x, desc)
    _R['alloc_types'][x] = 'GoInterface'
del _R['custom']['ErrGRPCNotSupportedForLearner']
_R.setdefault('before', {})['ErrGRPCNotSupportedForLearner'] = status_steps('ErrGRPCNotSupportedForLearner', ptr=True)
_R['alloc_types']['ErrGRPCNotSupportedForLearner'] = 'GoInterface'
# (#101 item 7, ledger 2026-12-21 "stream context (4)") `ErrGRPCNoLeader`'s conjunct also says it is a
# `*status.Error` pointer: the spec's dynamic type (`Ty<x>`) and pointer value (`P<x>`)
_R['before']['ErrGRPCNoLeader'] = (status_steps('ErrGRPCNoLeader', ptr=True)[:-1] +
    ['have TyErrGRPCNoLeader : eErrGRPCNoLeader.ty = go.GoType.PointerType '
     'google_golang_org.grpc.internal.status.Error.ty := TErrGRPCNoLeader _ rfl', 'try wp_auto'])
_R['imports'].append('Proof.google_golang_org.grpc.status.ErrorLinked')

# (prove-rpcmap, 2026-11-20) the whole package is translated: its other `ErrGRPC* = status.Error(...)`
# errors (`status_steps`), the map literal `errStringToError` and the client-side errors
# `Err* = Error(ErrGRPC*)`; until then the trust-boundary axioms `opaqueInitsOk`, `errStringToError_init`
# and the seven `Err*_init`. The map's keys are `ErrorDesc(ErrGRPC*)` (`ErrorDesc.wp_proofInit`: over grpc's
# `status`, the package's own `isPkgInit` not holding yet), each its description
# (`descIs`, errdesc stage 2b; `errDesc` until then), and its values the `ErrGRPC*` errors: built under `rpctypesErrMapInv` (each value one
# grpc's `status` accepts, under its description), it gives the fact's map. `Error(ErrGRPC*)` is then
# `Error.wp_initErr` (an `EtcdError` with `ErrGRPC*`'s description: its key is in the map, found along
# the literal's insertions) or, for `ErrGRPCTimeoutWaitAppliedIndex` (no key of the map),
# `Error.wp_initAny`.
def _rpc_code():
    return read_translation('Code/go_etcd_io/etcd/api/v3/v3rpc/rpctypes.lean')
_RPC_CODE = _rpc_code()
# the variables' stores, in execution order (the translation nests them in reverse)
_RPC_STORES = list(reversed(re.findall(r'\(GoStore go\.error\)\)\) \(Pair \(App \(Val \(GoInstruction \(GlobalVarAddr (\w+)\)',
                                       _RPC_CODE)))
# the aliases (`ErrGRPCClusterIdMismatch = ErrGRPCClusterIDMismatch`, deprecated names): a load
_RPC_ALIASES = ['ErrGRPCClusterIdMismatch', 'ErrClusterIdMismatch']
# the `status.Error(...)` errors
_RPC_STATUS = [x for x in _RPC_STORES if x.startswith('ErrGRPC') and x not in _RPC_ALIASES]
assert len(_RPC_STATUS) == _RPC_CODE.count('FuncResolve _root_.Perennial.google_golang_org.grpc.status.Error []'), _RPC_STATUS
# the map literal's keys `ErrorDesc(X)`, in the literal's order (its values are the same `X`)
_RPC_KEYS = re.findall(r'\(Let "\$k\d+" \(Let "\$a0" \(App \(Val \(GoInstruction \(GoLoad go\.error\)\)\) '
                       r'\(App \(Val \(GoInstruction \(GlobalVarAddr (\w+)\)', _RPC_CODE)
_RPC_VALS = re.findall(r'\(Let "\$v\d+" \(App \(Val \(GoInstruction \(GoLoad go\.error\)\)\) '
                       r'\(App \(Val \(GoInstruction \(GlobalVarAddr (\w+)\)', _RPC_CODE)
# `Error(X)`'s arguments in execution order, and the variables they initialize (in the same order)
_RPC_ERRARGS = re.findall(r'\(Let "\$r0" \(Let "\$a0" \(App \(Val \(GoInstruction \(GoLoad go\.error\)\)\) '
                          r'\(App \(Val \(GoInstruction \(GlobalVarAddr (\w+)\)\)\) \(Val #\(\)\)\)\)\n\s*'
                          r'\(App \(App \(Val \(GoInstruction \(FuncResolve Error \[\]\)\)\)', _RPC_CODE)

# the client-side errors `Err* = Error(ErrGRPC*)`, with their arguments
_RPC_ERRS = [x for x in _RPC_STORES if not x.startswith('ErrGRPC') and x not in _RPC_ALIASES]
assert len(_RPC_ERRS) == len(_RPC_ERRARGS) and _RPC_KEYS == _RPC_VALS, (_RPC_ERRS, _RPC_ERRARGS)
_RPC_ERRS = dict(zip(_RPC_ERRS, _RPC_ERRARGS))
_RPCST = '{Hd:google_golang_org.grpc.status}'
for x in _RPC_STATUS:
    if x not in _R['before']:
        _R['before'][x] = status_steps(x)
    _R['alloc_types'][x] = 'GoInterface'
for x in _RPC_ALIASES + list(_RPC_ERRS):
    _R['alloc_types'][x] = 'GoInterface'
_R['alloc_types']['errStringToError'] = 'Loc'
for x in ['ErrFutureRev', 'ErrCompacted', 'errStringToError', 'ErrUserEmpty', 'ErrInvalidAuthToken',
          'ErrAuthOldRevision', 'ErrNoLeader', 'ErrAuthNotEnabled']:
    del _R['custom'][x]
_RPC_FE = '(EtcdGrove.status.FromError.wp_proof EtcdGrove.rpctypes.EtcdError.Error.wp_proof)'
_RPC_ARGS = (_RPC_FE + ' EtcdGrove.rpctypes.EtcdError.Error.wp_proof HtyRpc')
_RPC_ED = '(EtcdGrove.rpctypes.ErrorDesc.wp_proofInit ' + _RPC_FE + ')'
# the map literal: its keys (`ErrorDesc(X)`, each its description), then the map made and its entries inserted
_R['before']['errStringToError'] = (
    ['have HtyRpc : go_etcd_io.etcd.cache.v3.rpctypesEtcdErrorTy (GF := GF) (hG := hG) :=',
     '  ⟨EtcdGrove.RpctypesEtcdErrorMethods.leaf, EtcdGrove.RpctypesEtcdErrorMethods.noGRPCStatus,',
     '   EtcdGrove.RpctypesEtcdErrorMethods.noIs, EtcdGrove.RpctypesEtcdErrorMethods.noFormat,',
     '   EtcdGrove.RpctypesEtcdErrorMethods.errorSig⟩'] +
    sum([['try wp_auto',
          f'wp_apply ({_RPC_ED} (GoInterface.ok e{x}) _) $$ [${_RPCST} $O{x} $DR{x}]'] for x in _RPC_KEYS], []) +
    ['try wp_auto',
     'wp_apply (wp_map_make1 (K := GoString) (V := GoInterface) go.string go.error) as %mesm Hesm0',
     'ihave Hesm := EtcdGrove.rpctypes_errMapInv_empty mesm $$ Hesm0',
     'try wp_auto'] +
    sum([[f'wp_apply (EtcdGrove.rpctypes_wp_errMapInsert mesm _ e{x} _) $$ [$Hesm $O{x} $DR{x}] as Hesm',
          'try wp_auto'] for x in _RPC_KEYS], []))
# `Err* = Error(ErrGRPC*)`: the map's facts first (before the first one), then each call
_RPC_FIRST = next(iter(_RPC_ERRS))
for x, g in _RPC_ERRS.items():
    st = []
    if x == _RPC_FIRST:
        st += ['try wp_auto', 'ihave ⟨Hesm, #MS, #MD⟩ := EtcdGrove.rpctypes_errMapInv_elim _ _ $$ Hesm', 'ipersist Hesm', 'ipersist HerrStringToError']
    st += ['try wp_auto']
    if g in _RPC_KEYS:
        st += [f'wp_apply (EtcdGrove.rpctypes.Error.wp_initErr {_RPC_ED} {_RPC_ARGS} e{g} _)',
               f'    $$ [${_RPCST} $HerrStringToError $Hesm $MS $MD $O{g} $DR{g}] as %x{x} ⟨%X{x}, #S{x}, ' + ('#I' + x if x == 'ErrAuthNotEnabled' else '-') + '⟩',
               '· ipureintro',
               '  repeat (first | exact EtcdGrove.rpctypes_lookup_insert_isSome _ _ _ _ (Or.inl rfl) | refine EtcdGrove.rpctypes_lookup_insert_isSome _ _ _ _ (Or.inr ?_))']
        if x in ('ErrFutureRev', 'ErrCompacted'):
            st += [f'ihave #D{x} : (go_etcd_io.etcd.cache.v3.descIs (interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x{x})',
                   f'    go_etcd_io.etcd.cache.v3.{_RSTATUS[g]} : IProp GF) $$ []',
                   f'· iapply (go_etcd_io.etcd.cache.v3.descIs_etcdError_of _ _ (by unfold go_etcd_io.etcd.cache.v3.{_RSTATUS[g]}; exact X{x}))',
                   f'have F{x} : methodSet go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty !! go!"Format" = none := HtyRpc.2.2.2.1',
                   f'have T{x} : ∃ x : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError, interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x{x} =',
                   f'    interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x := ⟨_, rfl⟩']
    else:
        st += [f'wp_apply (EtcdGrove.rpctypes.Error.wp_initAny {_RPC_ED} {_RPC_ARGS} e{g})',
               f'    $$ [${_RPCST} $HerrStringToError $Hesm $MS $MD $O{g}] as %r{x} -']
    st += ['try wp_auto']
    _R['before'][x] = st
_R['finish'].remove('ipersist HerrStringToError')

# (grpcerrmap, 2026-11-26) `rpctypesInit`'s last conjunct, `rpctypesMapVals` (`cache/v3/Base.lean`): the
# values of `v3rpc`'s error map `toGRPCErrorMap`, each one grpc's `status` accepts with its description
# (`status_steps`' `#O<x>`, `#DR<x>`; `ErrTooManyRequests` and `ErrMemberNotEnoughStarted`: `EtcdError`
# values, `rpctypes_etcdError_statusErrOk` and `Error.wp_initErr`'s description). A gRPC error
# retains status.Error's nonzero code. An EtcdError has no GRPCStatus method, hence code Unknown (2).
_rmv = [f'ipersist H{x}' for x, _ in _RPC_MAPVALS if f'ipersist H{x}' not in _R['finish']]
_rmv += ['-- (grpcerrmap) the values of `v3rpc`\'s error map, with their descriptions',
         'ihave #RMV : (go_etcd_io.etcd.cache.v3.rpctypesMapVals : IProp GF) $$ []']
for _i, (x, m) in enumerate(_RPC_MAPVALS):
    if _i + 1 < len(_RPC_MAPVALS):
        _rmv += ['isplitl []']
    if x in _RPC_ERRS:
        _rmv += [f'· iexists ⟨go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty, #x{x}⟩',
                 f'  iframe H{x}',
                 '  isplitl []',
                 f'  · iapply (EtcdGrove.rpctypes_etcdError_statusErrOk EtcdGrove.rpctypes.EtcdError.Error.wp_proof HtyRpc x{x})',
                 '  isplitl []',
                 f'  · iapply (go_etcd_io.etcd.cache.v3.descIs_etcdError_of _ _ X{x})',
                 '  iexists W32 2',
                 '  isplitl []',
                 '  · ipureintro; decide',
                 '  unfold go_etcd_io.etcd.cache.v3.statusCodeIs',
                 '  iright; ileft',
                 f'  iexists ⟨go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty, #x{x}⟩',
                 '  ipureintro; exact ⟨rfl, (fun hg => by cases HtyRpc.2.1.symm.trans hg), rfl⟩']
    else:
        _rmv += [f'· iexists e{x}; iframe H{x} O{x} DR{x}',
                 f'  iexists _; iframe C{x}; ipureintro; decide']
_R['finish'][_R['finish'].index('iframe Hown'):_R['finish'].index('iframe Hown')] = _rmv

_R['rec_depth'] = 200000
_R['imports'] += ['Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Error',
                  'Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrorDesc',
                  'Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError__Error',
                  'Proof.google_golang_org.grpc.status.FromError']
_R['pre'] += [
    'section rpcmap',
    'variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]',
    'variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]',
    '',
    '/-- (prove-rpcmap) A lookup in `<[k := v]> m` finds `v` at `k`, or one of `m`\'s entries. -/',
    'theorem EtcdGrove.rpctypes_lookup_insert_some {K V : Type} [DecidableEq K] {m : GMap K V} {k k\' : K}',
    '    {v w : V} (h : (<[k := v]> m) !! k\' = some w) : (k = k\' ∧ v = w) ∨ m !! k\' = some w :=',
    '  ((GMap.lookup_insert_Some m k k\' v w).1 h).imp id And.right',
    '',
    '/-- (prove-rpcmap) A key of `<[k := v]> m`: `k`, or one of `m`\'s. -/',
    'theorem EtcdGrove.rpctypes_lookup_insert_isSome {K V : Type} [DecidableEq K] (m : GMap K V) (k k\' : K)',
    '    (v : V) (h : k = k\' ∨ (m !! k\').isSome) : ((<[k := v]> m) !! k\').isSome :=',
    '  (GMap.lookup_insert_is_Some m k k\' v).2 (by by_cases hk : k = k\' <;> simp_all)',
    '',
    '/-- (prove-rpcmap) The map literal `errStringToError` while `rpctypes`\' initializer builds it: its',
    'values are errors grpc\'s `status` accepts, each under its description (`rpctypesInit`\'s map). -/',
    'abbrev EtcdGrove.rpctypesErrMapInv (mref : Loc) (M : GMap GoString GoInterface) : IProp GF :=',
    '  iprop(mref ↦$ M ∗',
    '    (□ ∀ (k : GoString) (v : GoInterface), ⌜M !! k = some v⌝ → go_etcd_io.etcd.cache.v3.statusErrOk v) ∗',
    '    (□ ∀ (k : GoString) (v : GoInterface), ⌜M !! k = some v⌝ → go_etcd_io.etcd.cache.v3.descIs v k))',
    '',
    'theorem EtcdGrove.rpctypes_errMapInv_elim (mref : Loc) (M : GMap GoString GoInterface) :',
    '    (EtcdGrove.rpctypesErrMapInv mref M : IProp GF) ⊢ mref ↦$ M ∗',
    '      (□ ∀ (k : GoString) (v : GoInterface), ⌜M !! k = some v⌝ → go_etcd_io.etcd.cache.v3.statusErrOk v) ∗',
    '      (□ ∀ (k : GoString) (v : GoInterface), ⌜M !! k = some v⌝ → go_etcd_io.etcd.cache.v3.descIs v k) := by',
    '  iintro H; iexact H',
    '',
    'theorem EtcdGrove.rpctypes_errMapInv_empty (mref : Loc) :',
    '    (mref ↦$ (∅ : GMap GoString GoInterface) : IProp GF) ⊢ EtcdGrove.rpctypesErrMapInv mref ∅ := by',
    '  iintro Hm',
    '  unfold EtcdGrove.rpctypesErrMapInv',
    '  iframe Hm',
    '  isplitr',
    '  · iintro !> %k %v %h; simp at h',
    '  · iintro !> %k %v %h; simp at h',
    '',
    '/-- (prove-rpcmap) Inserting an error grpc\'s `status` accepts under its description. -/',
    'theorem EtcdGrove.rpctypes_wp_errMapInsert (mref : Loc) (M : GMap GoString GoInterface) (e : GoInterfaceOk)',
    '    (d : GoString) :',
    '    {{ (EtcdGrove.rpctypesErrMapInv mref M : IProp GF) ∗ go_etcd_io.etcd.cache.v3.statusErrOk (GoInterface.ok e) ∗',
    '        go_etcd_io.etcd.cache.v3.descIs (GoInterface.ok e) d }}',
    '      (App (App (App (Val (map.insert go.string)) (Val #mref))',
    '        (Val #d)) (Val #(GoInterface.ok e)))',
    '    {{ RET #(); EtcdGrove.rpctypesErrMapInv mref (<[d := GoInterface.ok e]> M) }} := by',
    '  wp_start_folded as ⟨Hinv, #Hok, #Hd⟩',
    '  ihave ⟨Hm, #HS, #HD⟩ := EtcdGrove.rpctypes_errMapInv_elim _ _ $$ Hinv',
    '  wp_apply (wp_mapInsert (K := GoString) (V := GoInterface) go.string) $$ Hm as Hm',
    '  iapply HΦ',
    '  unfold EtcdGrove.rpctypesErrMapInv',
    '  iframe Hm',
    '  isplitr',
    '  · iintro !> %k %v %h',
    '    rcases EtcdGrove.rpctypes_lookup_insert_some h with ⟨-, rfl⟩ | h',
    '    · iexact Hok',
    '    · iapply HS; ipureintro; exact h',
    '  · iintro !> %k %v %h',
    '    rcases EtcdGrove.rpctypes_lookup_insert_some h with ⟨rfl, rfl⟩ | h',
    '    · iexact Hd',
    '    · iapply HD; ipureintro; exact h',
    '',
    'end rpcmap',
    '']
_R['doc'] = _R['doc'].replace("""Its variables'
initializers (`error.go`, `metadatafields.go`) are untranslated: the trust-boundary axioms
`<X>_init` state the ones the fact reads, `opaqueInitsOk` the others.""",
"""(prove-rpcmap, 2026-11-20) Its
variables' initializers (`error.go`, `md.go`, `metadatafields.go`) are all translated: the
`status.Error` errors, the map literal `errStringToError` (keys `ErrorDesc(ErrGRPC*)`) and the
client-side `Err* = Error(ErrGRPC*)` (`Error.wp_initErr`); until then the trust-boundary axioms
`opaqueInitsOk`, `errStringToError_init` and `<X>_init` for the errors the fact reads.""")

_P = SPECIAL['go_etcd_io.etcd.api.v3.etcdserverpb']
_P['doc'] = """Its fact (`etcdserverpbInit`, `cache/v3/Base.lean`): the sort enumerations' name maps. Its
initializer allocates and sets the translated gRPC service descriptors (`KV_ServiceDesc`, ...:
`grpc.ServiceDesc` literals), initializes its imports and runs its other variables' untranslated
initializers (the generated protobuf descriptors and enum maps), which the trust-boundary axiom
`opaqueInitsOk` says run. (const-inits, 2026-11-19) The two sort enumerations' name maps the fact
reads (`RangeRequest_SortOrder_name`, `RangeRequest_SortTarget_name`: `map[int32]string` literals,
`rpc.pb.go`) are translated and set; until then the trust-boundary axioms `<X>_init`."""
_P['alloc_types'].update({'RangeRequest_SortOrder_name': 'Loc', 'RangeRequest_SortTarget_name': 'Loc'})
# (etcd-small-3, 2026-11-23, etcd-grove#39) and `AlarmType_name`, which `AlarmType.String`'s trusted
# model reads (until then skipped)
_P['doc'] += """ (etcd-grove#39, 2026-11-23) And `AlarmType_name` (a `map[int32]string` literal),
which the fact holds read-only, `etcdserverpb.alarmTypeNames`: `AlarmType.String`'s trusted model reads
it."""
_P['alloc_types']['AlarmType_name'] = 'Loc'
_P['heavy'] = True
_P['pre'] = ['/-- A small 64-bit literal\'s value as a signed natural (the descriptors\' slice indices). -/',
             'theorem EtcdGrove.sint_nat_ofNat64 (n : Nat) (h : n < 2 ^ 63) : sint.nat (BitVec.ofNat 64 n) = n := by',
             '  simp [sint.nat, BitVec.toInt]; omega', '']
_PB_SL = ['KVm', 'KVs', 'Wm', 'Ws', 'Lm', 'Ls', 'Cm', 'Cs', 'Mm', 'Ms', 'Am', 'As']
_PB_DESCS = ['KV', 'Watch', 'Lease', 'Cluster', 'Maintenance', 'Auth']
_P['before'] = {'$inits': [f'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %p{t} ⟨S{t}, -⟩; try wp_auto'
                            for t in _PB_SL] + ['try wp_auto']}
# (const-inits, 2026-11-19) the sort enumerations' name maps: `map[int32]string` literals
for _x, _h in [('RangeRequest_SortOrder_name', 'Hso'), ('RangeRequest_SortTarget_name', 'Hst'),
               ('AlarmType_name', 'Hatn')]:
    _P['before'][_x] = ['try wp_auto',
        f'wp_apply (wp_map_make1 (K := w32) (V := GoString) go.int32 go.string) as %m{_h} {_h}',
        'try wp_auto',
        f'repeat (wp_apply (wp_mapInsert (K := w32) (V := GoString) go.int32) $$ {_h} as {_h}; try wp_auto)']
def _PB_DOM(n):
    """The name map's domain, keys `0` to `n`: the literal's lookups, case by case."""
    ks = ' ∨ '.join(f'k = W32 {i}' for i in range(n + 1))
    pats = ' | '.join(['rfl'] * (n + 1))
    nes = ', '.join(f'if_neg (show ¬(W32 {i} = k) from fun h => hk (by subst h; simp))' for i in reversed(range(n + 1)))
    return ('ipureintro; intro k; simp only [GMap.lookup_insert_eq_iff, GMap.lookup_empty]; '
            f'by_cases hk : {ks}; '
            f'(· rcases hk with {pats} <;> simp (config := {{decide := true}})); '
            f'(· have hr : ¬ (0 ≤ sint.Z k ∧ sint.Z k ≤ {n}) := fun hr => hk (by word); '
            'simp only [hr, iff_false, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]; '
            f'rw [{nes}])')
_P['finish'] = ([f'ipersist S{t}' for t in _PB_SL] +
                [f'ipersist H{d}_ServiceDesc' for d in _PB_DESCS] +
                [f'iStructNamedSuffix H{d}_ServiceDesc "{d}"' for d in _PB_DESCS] +
                ['ipersist HRangeRequest_SortOrder_name', 'ipersist HRangeRequest_SortTarget_name',
                 'ipersist Hso', 'ipersist Hst', 'ipersist HAlarmType_name', 'ipersist Hatn'] +
                FIN_PRE[:6] + ['imodintro', 'unfold go_etcd_io.etcd.cache.v3.etcdserverpbInit go_etcd_io.etcd.cache.v3.etcdserverpbDescs go_etcd_io.etcd.cache.v3.pbDescIs',
                 'isplitl []', '· iexists _, _; iframe HRangeRequest_SortOrder_name Hso; ' + _PB_DOM(2),
                 'isplitl []', '· iexists _, _; iframe HRangeRequest_SortTarget_name Hst; ' + _PB_DOM(4),
                 'isplitl []', '· iexists _; iframe HAlarmType_name; unfold go_etcd_io.etcd.cache.v3.etcdserverpb.alarmTypeNames; iexact Hatn',
                 'iframe #',
                 'repeat (first | (isplitl []; · (ipureintro; simp (config := {decide := true}) [go.arrayLiteralSize, EtcdGrove.sint_nat_ofNat64])) | (ipureintro; simp (config := {decide := true}) [go.arrayLiteralSize, EtcdGrove.sint_nat_ofNat64]))'])

_C = SPECIAL['go_etcd_io.etcd.client.v3']
# (#94, 2026-12-15) its `init` trusted, an `opaque` body pinned by goose's `Assumptions`: the axiom
# about the body, with its witness (until then names-only, `initFuncsOk`)
opaque_initfn_cfg(_C, 'go_etcd_io.etcd.client.v3',
    'with `ETCD_CLIENT_DEBUG` set, `grpclog.SetLoggerV2` of a zap logger',
    '''Go runs it at program start, and etcd starts, so it returns without panicking: without
`ETCD_CLIENT_DEBUG` it does nothing; with it, `ClientLogLevel` falls back to `info` on an invalid level
(`log.Print`), `CreateDefaultZapLogger` builds zap's JSON logger over `stderr` (no file opened, so no
error), and `grpclog.SetLoggerV2` stores in `grpclog/internal`'s logger variables, write-only hook cells
(`grpclogInternalInit`).''')
# (prove-smallinits, 2026-11-20) the package's other variables translated (until then `opaqueInitsOk`
# and the trust-boundary axioms `defaultCallOpts_init` and `defaultBackoffJitterFraction_init`): the
# three `errors.New` errors, the call options (grpc's `WaitForReady`, `MaxCallSendMsgSize`,
# `MaxCallRecvMsgSize`, translated: struct literals converted to `CallOption`), their slice
# `defaultCallOpts` and the float `defaultBackoffJitterFraction`.
newvars_cfg(_C, ['ErrNoAvailableEndpoints', 'ErrOldCluster', 'ErrMutuallyExclusiveCfg'])
_C['before']['defaultWaitForReady'] = (
    [l for x in ['ErrNoAvailableEndpoints', 'ErrOldCluster', 'ErrMutuallyExclusiveCfg'] for l in newvar_steps(x)] +
    ['try wp_auto'] + _C['before']['defaultWaitForReady'] + ['try wp_auto'] +
    # the three grpc option constructors (translated: a struct literal converted to `CallOption`)
    ['wp_func_call', 'wp_call', 'try wp_auto'] * 3 +
    # `defaultCallOpts`: the slice literal of the three options
    ['wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sco ⟨Sco, -⟩',
     'try wp_auto'])
del _C['before']['ErrNoAvailableEndpoints'], _C['before']['ErrOldCluster'], _C['before']['ErrMutuallyExclusiveCfg']
# (prove-ps2-rqb, 2026-11-22) `defaultOptions` translated (until then the trust-boundary axiom
# `defaultOptions_init`): `&options{..., backoffFunc: backoffLinearWithJitter(50ms, 0.10), ...}`, the
# backoff function by its proof (over `jitterUp`'s and the trust boundary's `rand.Float64`)
_C['before']['defaultOptions'] = [
    'try wp_auto',
    'wp_apply (EtcdGrove.backoffLinearWithJitter.wp_proof (EtcdGrove.jitterUp.wp_proof EtcdGrove.rand.Float64.wp_proof)) as %bfdo #BdefaultOptions',
    'try wp_auto']
_C['alloc_types'].update({'clientTargetSeq': '_root_.Perennial.sync.atomic.Uint64',
                          'defaultWaitForReady': 'GoInterface', 'defaultMaxCallSendMsgSize': 'GoInterface',
                          'defaultMaxCallRecvMsgSize': 'GoInterface', 'defaultCallOpts': 'GoSlice',
                          'defaultBackoffJitterFraction': 'w64'})
_C['finish'] = (['ipersist Hsnp', 'ipersist HnoPrefixEnd', 'ipersist HdefaultOptions', 'ipersist «$r0»', 'ipersist HdefaultCallOpts',
                 'ipersist HdefaultUnaryMaxRetries', 'ipersist HdefaultStreamMaxRetries', 'ipersist HdefaultBackoffWaitBetween',
                 'ipersist HdefaultBackoffJitterFraction', 'ipersist HvalCtxCh', 'ipersist HzeroTime',
                 'ipersist HmaxBackoff', 'ipersist HLeaseResponseChSize', 'ipersist Sco'] +
                # (2026-12-28) nobody closes `valCtxCh`: the channel's permission is given up
                ['imod _root_.Perennial.context.isNeverDoneCh_alloc ⊤ ch γ $$ His_ch Hch with #Hnever'] +
                # (real fmt stage 1, 2026-11-24) `clientTargetSeq`'s invariant (`Client.dial`'s counter)
                ['ihave Hcts : _root_.Perennial.sync.atomic.ownUint64 (GF := GF) (globalAddr go_etcd_io.etcd.client.v3.clientTargetSeq) (DFrac.own 1) (W64 0) $$ [HclientTargetSeq]',
                 '· rw [_root_.Perennial.sync.atomic.ownUint64_unseal]',
                 '  unfold _root_.Perennial.sync.atomic.ownUint64Def',
                 "  have e : (zero_val _root_.Perennial.sync.atomic.Uint64) =",
                 "      ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 0 } : _root_.Perennial.sync.atomic.Uint64) := rfl",
                 '  rw [← e]; iexact HclientTargetSeq',
                 'imod inv_alloc go_etcd_io.etcd.cache.v3.clientTargetSeqN ⊤ (∃ n : w64, _root_.Perennial.sync.atomic.ownUint64 (GF := GF) (globalAddr go_etcd_io.etcd.client.v3.clientTargetSeq) (DFrac.own 1) n) $$ [Hcts] with #Hcts',
                 '· inext; iexists _; iexact Hcts'] + FIN_PRE[:6] +
                ['imodintro', 'unfold go_etcd_io.etcd.cache.v3.clientv3Init', 'iframe #',
                 'ipureintro',
                 # `defaultOptions`' policy (its struct literal's), `defaultCallOpts`' slice
                 'refine ⟨rfl, rfl, fun v hv => ?_⟩',
                 'have h1 : sint.nat (W64 (0 + 1)) = 1 := rfl',
                 'have h2 : sint.nat (W64 (0 + 1 + 1)) = 2 := rfl',
                 'rw [h1, h2] at hv',
                 'simp only [List.set_cons_succ, List.set_cons_zero, List.mem_cons, List.not_mem_nil, _root_.or_false] at hv',
                 'rcases hv with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by simp⟩'])

_S = SPECIAL['go_etcd_io.etcd.server.v3.storage.schema']
# (2026-11-19) `AllBuckets` and the compaction's two key names are translated (they were the
# trust-boundary axioms `<X>_init`)
_S['doc'] = _S['doc'].replace("and the consistent index's two key names (`cindex.go`).", "the consistent index's two key names (`cindex.go`), `AllBuckets` and the compaction's two key\nnames.")
_S['finish'] = (_S['finish'][:8] + ['ipersist HAllBuckets', 'ipersist HScheduledCompactKeyName', 'ipersist HFinishedCompactKeyName',
                                    'ipersist Hssc', 'ipersist Hsfc']
                + _S['finish'][8:])


def errVarFrom(pkg, X, msg, hd, tag):
    """Lines taking `X`'s `errorsNewVar` from `etcdserver/errors`' fact (`errorsInit`) at `hd`."""
    return [f'ihave Hei{tag} : ({pkg}.errorsInit : IProp GF) $$ []',
            f'· iapply isPkgInit_access $$ {hd}',
            f'icases Hei{tag} with ⟨-, #Hev{tag}, -⟩',
            f'ihave #N{tag} := EtcdGrove.errorsNewVars_mem (X := {pkg}.{X}) (m := go!"{msg}")'
            f' (by unfold {pkg}.errorsMsgs; mem_tac) $$ Hev{tag}']

# Item 8, step 4 (2026-10-17): mvcc, txn, apply.
def _metric(x, kind, preds, file='metrics.go'):
    post = f'∃ m : GoInterfaceOk, globalAddr {x} ↦ GoInterface.ok m ∗ ' + ' ∗ '.join(f'{q} m' for q in preds)
    pat = '⟨%m@, H@' + ''.join(f', #S{i}@' for i in range(len(preds))) + '⟩'
    what = {'counter': 'a `Counter`: `Inc` returns, and `Add` of a non-negative value',
            'gauge': 'a `Gauge`, whose `Inc`, `Dec`, `Add`, `Set` return',
            'hist': 'a `Histogram`, whose `Observe` returns'}[kind]
    ctor = {'counter': 'NewCounter', 'gauge': 'NewGauge', 'hist': 'NewHistogram'}[kind]
    return dict(doc=f'/-- `{x} = prometheus.{ctor}(...)` (`{file}`): {what}. -/', post=post, pat=pat)

_MV_CNT = ['rangeCounter', 'putCounter', 'deleteCounter', 'txnCounter', 'dbCompactionKeysCounter']
_MV_GAU = ['watchStreamGauge', 'watcherGauge', 'pendingEventsGauge', 'totalPutSizeGauge']
_MV_HIS = ['indexCompactionPauseMs', 'dbCompactionPauseMs', 'dbCompactionTotalMs']
# (metric-inits, 2026-11-19) its metrics' initializers are translated (`metric_steps`): until then
# the trust-boundary axioms `<X>_init`
_MV_GAU += ['slowWatcherGauge', 'keysGauge', 'dbCompactionLast']
_MV_METRICS = ([(x, 'counter') for x in _MV_CNT] + [(x, 'gauge') for x in _MV_GAU] +
               [(x, 'hist') for x in _MV_HIS])
# (prove-initmisc, 2026-11-20) the metrics no fact names, translated too (until then `opaqueInitsOk`):
# a counter and two histograms (`metric_steps`) and the `NewGaugeFunc` gauges (`gaugefunc_steps`)
_MV_OTHER = [('totalEventsCounter', 'counter'), ('hashSec', 'hist'), ('hashRevSec', 'hist')]
_MV_GFUNC = ['dbTotalSize', 'dbTotalSizeInUse', 'dbOpenReadTxN', 'currentRev', 'compactRev']

_mv_custom = {}
_MV_ERR = {'ErrRevisionNotFound': 'RNF', 'ErrCompacted': 'CP', 'ErrFutureRev': 'FR',
           'ErrWatcherNotExist': 'WNE', 'ErrEmptyWatcherRange': 'EWR', 'ErrWatcherDuplicateID': 'WDI'}
# (R2 of the restore plan) the metrics reporters `setupMetricsReporter` sets, each under its lock.
_MV_REPORT = ['reportDbTotalSizeInBytes', 'reportDbTotalSizeInUseInBytes', 'reportDbOpenReadTxN',
              'reportCurrentRev', 'reportCompactRev']

SPECIAL['go_etcd_io.etcd.server.v3.storage.mvcc'] = dict(
    doc="""Its fact (`mvccInit`, `Base.lean`): its error variables (translated `errors.New` calls), its
metrics (`metrics.go`, translated: `prometheus.NewCounter`, `NewGauge` and `NewHistogram` of an
options literal, the trust-boundary axioms of those constructors and `ExponentialBuckets`'s spec; a
counter's `Add` only of a non-negative value), its constants, and `schema`'s two compaction key names (from `schema`'s
fact). (prove-initmisc, 2026-11-20) Its other metrics (`totalEventsCounter`, `hashSec`,
`hashRevSec`, and the `NewGaugeFunc` gauges, over that constructor's spec) and `_` (`var _
WatchableKV = (*watchableStore)(nil)`) are translated too (until then the trust-boundary axiom
`opaqueInitsOk`).""",
    imports=['Perennial.Proof.context.NewErrorString', 'Perennial.Proof.errors.NewVar', 'Proof.errors.NewVarCell',
             'Perennial.Proof.sync.RWMutexGuard'] + PROM_CTORS +
            ['Proof.github_com.prometheus.client_golang.prometheus.NewGaugeFunc'],
    custom=_mv_custom,
    alloc_types={**{f'{x}Mu': '_root_.Perennial.sync.RWMutex' for x in _MV_REPORT},
                 **{x: 'GoInterface' for x, _ in _MV_METRICS + _MV_OTHER},
                 **{x: 'GoInterface' for x in _MV_GFUNC},
                 **{x: 'GoFunc' for x in _MV_REPORT},
                 'watchBatchMaxRevs': 'w64', 'ErrWatcherDuplicateID': 'GoInterface',
                 'ErrEmptyWatcherRange': 'GoInterface', 'ErrWatcherNotExist': 'GoInterface',
                 'watchResyncPeriod': 'w64', 'defaultCompactionBatchLimit': 'w64',
                 'defaultCompactionSleepInterval': 'w64', 'maxWatchersPerSync': 'w64', 'chanBufLen': 'w64',
                 'ErrFutureRev': 'GoInterface', 'ErrCompacted': 'GoInterface',
                 'ErrRevisionNotFound': 'GoInterface', 'restoreChunkKeys': 'w64'},
    before={'defaultCompactionBatchLimit': ['wp_apply _root_.Perennial.context.wp_New_errorString as %xRNF ⟨-, #MRNF⟩'] +
                                [f'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %x{t} ⟨#M{t}, #C{t}⟩'
                                 for t in ['CP', 'FR']],
            # (mvccfull's Freeze, 2026-11-10) `ErrWatcherNotExist`'s and `ErrEmptyWatcherRange`'s
            # message cells too, for `errVars.law`'s apartness (`mvccInit`'s last conjunct)
            '$inits': [f'wp_apply EtcdGrove.errors.New.wp_proofErrorStringCell as %x{t} ⟨#M{t}, #C{t}⟩'
                       for t in ['WNE', 'EWR']] +
                      [f'wp_apply _root_.Perennial.context.wp_New_errorString as %x{t} ⟨-, #M{t}⟩'
                       for t in ['WDI']],
            **{x: metric_steps(x, k) for x, k in _MV_METRICS + _MV_OTHER},
            **{x: gaugefunc_steps(x) for x in _MV_GFUNC}},
    finish=([f'ipersist H{x}' for x in _MV_ERR] +
            [f'ipersist H{x}' for x in list(_mv_custom)] + [f'ipersist H{x}' for x, _ in _MV_METRICS] +
            # (prove-ps2-metrics, 2026-11-22) `ReportEventReceived`'s counter, in the fact's last conjunct
            ['ipersist HtotalEventsCounter'] +
            # (the late-reader stage, 2026-12-05) `hashByRev`'s histogram, in the fact's last conjunct
            ['ipersist HhashRevSec'] +
            ['ipersist HdefaultCompactionBatchLimit', 'ipersist HdefaultCompactionSleepInterval'] +
            ['ipersist HchanBufLen', 'ipersist HmaxWatchersPerSync', 'ipersist HwatchResyncPeriod',
             'ipersist HwatchBatchMaxRevs', 'ipersist HrestoreChunkKeys',
             'ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.server.v3.storage.schema}',
             'icases Hsi with ⟨-, -, -, -, -, #HSK, #HFK, -⟩',
             'ihave #VCP : (EtcdGrove.errVarCell ErrCompacted go!"mvcc: required revision has been compacted" : IProp GF) $$ []',
             '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrCompacted CCP',
             'ihave #VFR : (EtcdGrove.errVarCell ErrFutureRev go!"mvcc: required revision is a future revision" : IProp GF) $$ []',
             '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrFutureRev CFR',
             'ihave #VEWR : (EtcdGrove.errVarCell ErrEmptyWatcherRange go!"mvcc: watcher range is empty" : IProp GF) $$ []',
             '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrEmptyWatcherRange CEWR',
             'ihave #VWNE : (EtcdGrove.errVarCell ErrWatcherNotExist go!"mvcc: watcher does not exist" : IProp GF) $$ []',
             '· unfold EtcdGrove.errVarCell; iexists _; iframe HErrWatcherNotExist CWNE',
             '-- (R2) the metrics reporters\' locks, each over its reporter (any closure)'] +
            [l for i, x in enumerate(_MV_REPORT) for l in [
                f'imod (sync.init_RWMutex (go_etcd_io.etcd.server.v3.storage.mvcc.reportP {x}) (globalAddr {x}Mu) (E := ⊤)) $$ [H{x}] H{x}Mu with HRP{i}',
                '· inext',
                '  unfold go_etcd_io.etcd.server.v3.storage.mvcc.reportP',
                f'  iexists _; iframe H{x}',
                f'ihave ⟨-, #GRP{i}⟩ := sync.ownRWMutex_slots_guard _ _ $$ HRP{i}']] + FIN_PRE[:6] +
           ['imodintro', 'unfold mvccInit EtcdGrove.errorsNewVar', 'iframe #',
            'rw [show (W64 100000000 : w64) = W64 100 * W64 1000000 by rfl]', 'iexact HwatchResyncPeriod']),
)

SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.txn'] = dict(
    doc="""Its fact (`txnInit`, `Base.lean`): `lease.ErrLeaseNotFound` and `etcdserver/errors.ErrKeyNotFound`
(from their packages' facts) and its counter `slowApplies` (`metrics.go`, translated: `NewCounter`'s
spec; until 2026-11-19 the trust-boundary axiom `slowApplies_init`). `opaqueInitsOk` states its other untranslated
initializers run.""",
    imports=PROM_CTORS,
    alloc_types={'slowApplies': 'GoInterface'},
    before={'slowApplies': metric_steps_to('slowApplies', 'counter', 'go_etcd_io.etcd.server.v3.lease.counterSpec')},
    finish=['ipersist HslowApplies',
            'ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []',
            '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.server.v3.lease}',
            'icases Hli with ⟨#HLNF0, -⟩',
            'iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HLNF0',
            'icases HLNF0 with ⟨%eLNF, #HLNF, -⟩'] +
           errVarFrom('go_etcd_io.etcd.server.v3.etcdserver.errors', 'ErrKeyNotFound', 'etcdserver: key not found', '{Hd:go_etcd_io.etcd.server.v3.etcdserver.errors}', 'KNF') +
           ['iunfold EtcdGrove.errorsNewVar at NKNF', 'icases NKNF with ⟨%xKNF, #HKNF, -⟩'] +
           FIN_PRE[:6] + ['imodintro', 'unfold txnInit', 'iframe #'],
)

_ERRLEAF_PRE = [
    'section errVarLeafOfNew',
    'variable [GooseExts] [GooseSemantics] [GooseInterp]',
    'variable [go_gctx : GoGlobalContext]',
    'variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]',
    'variable [sem : go.Semantics] [_root_.Perennial.errors.Assumptions]',
    '',
    '/-- An `errors.New` variable (`errorsNewVar`) holds a leaf pointer error without `Is` whose',
    '`Error()` returns (`errVarLeaf`), by `ErrorStringLeaf`. -/',
    'theorem EtcdGrove.errVarLeaf_of_newVar (X msg : GoString) :',
    '    EtcdGrove.errorsNewVar (GF := GF) X msg ⊢ EtcdGrove.errVarLeaf X := by',
    '  unfold EtcdGrove.errorsNewVar EtcdGrove.errVarLeaf',
    '  iintro ⟨%x, #Hx, #Hm⟩',
    '  iexists _',
    '  iframe Hx',
    '  isplitr',
    '  · ipureintro; first | exact EtcdGrove.errorString_errLeaf x | exact EtcdGrove.errorString_leaf x',
    '  unfold EtcdGrove.errMsgOk',
    '  iapply EtcdGrove.errorMsg_triple',
    '  iexact Hm',
    '',
    'end errVarLeafOfNew',
    '']

def errLeafFrom(pkg, X, msg, hd, tag):
    """`X`'s `errVarLeaf` (`#L<tag>`) and points-to (`#H<tag>`), from `etcdserver/errors`' fact."""
    return errVarFrom(pkg, X, msg, hd, tag) + [
        f'ihave #L{tag} := EtcdGrove.errVarLeaf_of_newVar _ _ $$ N{tag}',
        f'iunfold EtcdGrove.errorsNewVar at N{tag}', f'icases N{tag} with ⟨%x{tag}, #H{tag}, -⟩']

def _noSpaceApart():
    """D19k: `ErrNoSpace` apart from the backend's errors (`applyErrVars`' last four), from the
    message cells of `etcdserver/errors`' (`Hd19`), `lease`'s (`CLNF`) and `mvcc`'s (`CMC`, `CMF`)."""
    E = 'go_etcd_io.etcd.server.v3.etcdserver.errors'
    def cell(X, msg, tag):
        return (f'ihave #C{tag} := EtcdGrove.errVarCells_mem (X := {E}.{X}) (m := go!"{msg}")'
                f' (by unfold {E}.errorsMsgs; mem_tac) $$ HcE')
    def apart(h, mh, tag):
        return (f'ihave #A{tag} := EtcdGrove.errVarApart_of {E}.ErrNoSpace {h} go!"etcdserver: no space"'
                f' go!"{mh}" (by decide) $$ CNSP C{tag}')
    return [f'ihave HeiE : ({E}.errorsInit : IProp GF) $$ []',
            '· iapply isPkgInit_access $$ Hd19',
            'icases HeiE with ⟨-, -, #HcE⟩',
            cell('ErrNoSpace', 'etcdserver: no space', 'NSP'),
            cell('ErrKeyNotFound', 'etcdserver: key not found', 'KNF'),
            apart(f'{E}.ErrKeyNotFound', 'etcdserver: key not found', 'KNF'),
            apart('go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound', 'lease not found', 'LNF'),
            # (lease-grant amendment (E)) the grant's backend errors
            apart('go_etcd_io.etcd.server.v3.lease.ErrLeaseExists', 'lease already exists', 'LEx'),
            apart('go_etcd_io.etcd.server.v3.lease.ErrLeaseTTLTooLarge', 'too large lease TTL', 'LTL'),
            apart('go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev',
                  'mvcc: required revision is a future revision', 'MF'),
            apart('go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted',
                  'mvcc: required revision has been compacted', 'MC')]

SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.apply'] = dict(
    doc="""Its fact (`applyInit`, `Base.lean`): its gauge vector `alarms` with its label names
(`metrics.go`, translated, over prometheus's `NewGaugeVec` spec; until 2026-11-19 the
trust-boundary axiom `alarms_init`), and the error variables it returns or compares with
(`applyErrVars`), from their packages' facts (`etcdserver/errors`', `lease`'s, `mvcc`'s), leaf
errors by `EtcdGrove.ErrorStringLeaf`.""",
    pre=_ERRLEAF_PRE,
    finish=(['ipersist Halarms'] +
            errLeafFrom('go_etcd_io.etcd.server.v3.etcdserver.errors', 'ErrCorrupt', 'etcdserver: corrupt cluster', 'Hd19', 'COR') +
            errLeafFrom('go_etcd_io.etcd.server.v3.etcdserver.errors', 'ErrNoSpace', 'etcdserver: no space', 'Hd19', 'NSP') +
            errLeafFrom('go_etcd_io.etcd.server.v3.etcdserver.errors', 'ErrKeyNotFound', 'etcdserver: key not found', 'Hd19', 'KNF') +
            ['ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ Hd10',
             'icases Hli with ⟨#HLNF0, -, -, -, -, -, -, #CLNF, #CLEx, #CLTL, #HLNP0, #CLNP⟩',
             'ihave #LLNF : (EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound : IProp GF) $$ []',
             '· unfold EtcdGrove.errVarLeaf EtcdGrove.errLeaf EtcdGrove.errMsgOk',
             '  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HLNF0',
             '  iexact HLNF0',
             # (lease timing S5 stage B, 2026-12-07) `ErrNotPrimary`, the claim check's answer
             'ihave #LLNP : (EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.lease.ErrNotPrimary : IProp GF) $$ []',
             '· unfold EtcdGrove.errVarLeaf EtcdGrove.errLeaf EtcdGrove.errMsgOk',
             '  iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HLNP0',
             '  iexact HLNP0',
             'ihave Hmi : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ Hd18',
             'icases Hmi with ⟨' + '-, ' * 30 + '#NMC, #NMF, -, -, #CMC, #CMF, -⟩',
             'ihave #LMC := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NMC',
             'ihave #LMF := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NMF'] +
            _noSpaceApart() +
            ['ihave #ALNP := EtcdGrove.errVarApart_of go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace'
             ' go_etcd_io.etcd.server.v3.lease.ErrNotPrimary go!"etcdserver: no space" go!"not a primary lessor"'
             ' (by decide) $$ CNSP CLNP'] +
            # (the auth plan's E3i, 2026-10-27) `ErrNoSpace` apart from the auth package's error
            # variables, from their message cells (`authInit`'s last conjunct but one)
            ['ihave Hau : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.server.v3.auth}',
             'icases Hau with ⟨' + '-, ' * 23 + '#AUC, -⟩',
             'ihave #AAU := EtcdGrove.errVarApart_cells go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace'
             ' go!"etcdserver: no space" go_etcd_io.etcd.server.v3.auth.authErrMsgs'
             ' (go_etcd_io.etcd.server.v3.auth.authErrMsgs_ne_of _ (by decide)) $$ CNSP AUC'] +
            FIN_PRE[:6] + ['imodintro', 'unfold applyInit applyErrVars authErrsApart', 'iframe #']),
)

promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.apply'], 'alarms', 'Gauge', ['server_id', 'alarm_type'])

_SRV_ERRS = [('ErrTooManyRequests', 'etcdserver: too many requests', 'TMR'),
             ('ErrRequestTooLarge', 'etcdserver: request is too large', 'RTL'),
             ('ErrStopped', 'etcdserver: server stopped', 'STP'),
             ('ErrCanceled', 'etcdserver: request cancelled', 'CAN'),
             ('ErrTimeout', 'etcdserver: request timed out', 'TMO'),
             ('ErrTimeoutDueToLeaderFail', 'etcdserver: request timed out, possibly due to previous leader failure', 'TLF'),
             ('ErrTimeoutDueToConnectionLost', 'etcdserver: request timed out, possibly due to connection lost', 'TCL')]
# (metric-inits, 2026-11-19) its gauges and counters translated (`metric_steps`): until then the
# trust-boundary axioms `<X>_init`
_SRV_SET = ['hasLeader', 'isLeader', 'proposalsCommitted', 'proposalsApplied']
_SRV_METRICS = ([(x, 'gauge') for x in _SRV_SET + ['proposalsPending', 'applySnapshotInProgress']] +
                [(x, 'counter') for x in ['leaderChanges', 'heartbeatSendFailures', 'proposalsFailed']])
_srv_steps = {x: (metric_steps_to(x, k, 'go_etcd_io.etcd.server.v3.etcdserver.gaugeSetSpec')
                  if x in _SRV_SET else metric_steps(x, k)) for x, k in _SRV_METRICS}
# the construction's gauge vectors (unit N4, 2026-10-17: `NewServer` reads them) and the request
# path's histogram vector (translated since 2026-11-19, `promvec` below)
_SRV_VECS = [('serverFeatureEnabled', 'Gauge', ['name', 'stage']), ('serverID', 'Gauge', ['server_id']),
             ('requestDurationSec', 'Histogram', ['type', 'success'])]
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver'] = dict(
    doc="""Its fact (`srvInit`, `BaseApply.lean`): its metrics (`metrics.go`: the gauges and counters
translated, over prometheus's constructor specs, until 2026-11-19 the trust-boundary axioms
`<X>_init`; the vectors, with their label names, translated over the `New<Kind>Vec` specs, until
2026-11-19 the axioms `<X>_init`), and from its imports' facts `traceutil.Tracer`, `schema`'s
`AllBuckets` and the error variables of `etcdserver/errors`, `auth` and raft it returns (leaf
errors by `EtcdGrove.ErrorStringLeaf`). Its precondition has the
registration rights of the metric names of its import closure (`namesFree initNames`, decision D16;
the read package's, `EtcdGrove.read.readRegPerm`, until mustreg, 2026-11-20), which it passes on to
the registering packages' initializers. (D19r (C), 2026-10-18) And `raftStatusMu` (`raft.go`), initialized here,
guarding `raftStatus` (`rnRaftStatusOk`; the `init()` of `raft.go` registers an `expvar` closure that
reads `raftStatus` under the mutex: a trusted no-op model since etcd-grove#39, 2026-11-23, as `server.go`'s,
since no verified code reads `expvar`'s registry; `metrics.go`'s, which registers the metrics, is
trusted, an `opaque` body (translating it needs Perennial's `runtime.Version`), of the trust-boundary
axiom `init_0_implOk`, which consumes the 19 metrics' registration rights (this package's own entry of
`regQs`, etcd-grove#94, 2026-12-15; until then names-only, `initFuncsOk`, which consumed none)). (revoke-open, 2026-11-06) And the counter `leaseExpired`
(`metrics.go`, translated: `prometheus.NewCounter` of a `CounterOpts` literal, the trust-boundary
axiom `NewCounter.wp_proof`), which
`revokeExpiredLeases` increments. (auth-mediation M2, 2026-11-20) And `PromoteMember`'s metrics,
the counter `learnerPromoteSucceed` and the counter vector `learnerPromoteFailed`.""",
    imports=PROM_CTORS,
    alloc_types={'raftStatusMu': '_root_.Perennial.sync.Mutex', 'raftStatus': 'GoFunc',
                 'leaseExpired': 'GoInterface', **{x: 'GoInterface' for x, _ in _SRV_METRICS}},
    # (revoke-open, 2026-11-06) `leaseExpired`'s translated initializer: the literal, `NewCounter`
    before={'leaseExpired': [
        'wp_apply EtcdGrove.prometheus.NewCounter.wp_proof _ _ _ _ _ rfl (by decide) as %cLE ⟨#CLE, -⟩',
        'try wp_auto'], **_srv_steps},
    finish=([f'ipersist H{x}' for x, _, _ in _SRV_VECS] + [f'ipersist H{x}' for x, _ in _SRV_METRICS] +
            ['ipersist HleaseExpired', 'ipersist HlearnerPromoteSucceed', 'ipersist HlearnerPromoteFailed',
             'ipersist HfdUsed', 'ipersist HfdLimit'] +
            # (claim #34, 2026-11-23) `bootstrap`'s request-size warning reads the string
            ['ipersist HrecommendedMaxRequestBytesString'] +
            # (#102 item 11, 2026-12-22) the version monitors read it
            ['ipersist HmonitorVersionInterval'] +
            ['imod sync.init_Mutex (iprop(∃ f : GoFunc, globalAddr raftStatus ↦ f)) ⊤ (globalAddr raftStatusMu) $$ HraftStatusMu [HraftStatus] with #HRSM',
             '· inext', '  iexists _', '  iframe HraftStatus'] +
            sum([errLeafFrom('go_etcd_io.etcd.server.v3.etcdserver.errors', x, m,
                             '{Hd:go_etcd_io.etcd.server.v3.etcdserver.errors}', t)
                 for (x, m, t) in _SRV_ERRS], []) +
            ['ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.server.v3.auth}',
             'icases Hai with ⟨-, -, -, #HAOR0, -⟩',
             'ihave #LAOR : (EtcdGrove.errVarLeaf go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision : IProp GF) $$ []',
             '· unfold EtcdGrove.errVarLeaf EtcdGrove.errLeaf EtcdGrove.errMsgOk',
             '  iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HAOR0',
             '  iexact HAOR0',
             'ihave Hri : (go_etcd_io.raft.v3.isInitialized : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.raft.v3}',
             'iunfold go_etcd_io.raft.v3.isInitialized at Hri',
             'icases Hri with ⟨%_, %_, %_, %_, %_, %_, %_, %_, %_, %_, Hrr⟩',
             'iNamed Hrr',
             'ihave #LPD := EtcdGrove.errVarLeaf_of_newVar _ _ $$ ErrPropDroppedNew',
             'ihave Hti : (go_etcd_io.etcd.pkg.v3.traceutil.traceutilInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.pkg.v3.traceutil}',
             'icases Hti with ⟨%tr, #HTr⟩',
             'ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []',
             '· iPkgInit',
             'ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ Hsch',
             'icases Hsi with ⟨-, -, -, -, #HAB, -, -⟩'] +
            FIN_PRE[:6] +
            ['imodintro', 'unfold srvInit srvRaftInit srvReqInit srvApplyLoopInit srvErrVars', 'iframe #',
             'ipureintro', 'first | exact fun x => EtcdGrove.errorString_errLeaf x | exact fun x => EtcdGrove.errorString_leaf x']),
)
for _x, _k, _l in _SRV_VECS:
    promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver'], _x, _k, _l)
# (prove-errinits, 2026-11-19) its other metrics, `recommendedMaxRequestBytesString`
# (`humanize.Bytes`, over its spec) translated (until then `opaqueInitsOk`, which keeps
# `monitorVersionInterval`, which reads rafthttp's `ConnWriteTimeout`, not in rafthttp's fact, and
# `_`, an interface conversion `wp_auto` does not step)
_SV = SPECIAL['go_etcd_io.etcd.server.v3.etcdserver']
for _x, _k, _l in [('learnerPromoteFailed', 'Counter', ['Reason']), ('currentVersion', 'Gauge', ['server_version']),
                   ('currentGoVersion', 'Gauge', ['server_go_version'])]:
    promvec(_SV, _x, _k, _l)
_SV['alloc_types'].update({'learnerPromoteSucceed': 'GoInterface', 'fdUsed': 'GoInterface',
                           'fdLimit': 'GoInterface', 'recommendedMaxRequestBytesString': 'GoString'})
_SV['before'].update({'learnerPromoteSucceed': metric_steps('learnerPromoteSucceed', 'counter'),
                      # (prove-ps2-srvgoroutines, 2026-11-24) in the fact (`srvApplyLoopInit`'s last two):
                      # `monitorFileDescriptor`'s gauges (`Set`)
                      'fdUsed': metric_steps_to('fdUsed', 'gauge', 'go_etcd_io.etcd.server.v3.etcdserver.gaugeSetSpec'),
                      'fdLimit': metric_steps_to('fdLimit', 'gauge', 'go_etcd_io.etcd.server.v3.etcdserver.gaugeSetSpec'),
                      'recommendedMaxRequestBytesString': ['try wp_auto',
                          'wp_apply EtcdGrove.go_humanize.Bytes.wp_proof $$ {Hd:github_com.dustin.go_humanize} as %sRMR -',
                          'try wp_auto']})
_SV['imports'] = _SV['imports'] + ['Proof.github_com.dustin.go_humanize.Bytes']
# (prove-etcdserver, 2026-11-20) `monitorVersionInterval = rafthttp.ConnWriteTimeout - time.Second`,
# translated: `ConnWriteTimeout` from rafthttp's fact (its last part); and `_`, the adapter's
# interface conversion (`serverversion.Server` translated): `opaqueInitsOk` is empty
_SV['alloc_types']['monitorVersionInterval'] = 'w64'
_SV['before']['monitorVersionInterval'] = [
    'ihave Hrhi : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []',
    '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp}',
    'icases Hrhi with ⟨' + '-, ' * 34 + '#HCWT, -⟩',
    'imod (EtcdGrove.startCell_borrow ⊤ CoPset.subseteq_top _ _ _ (EtcdGrove.ownInitResL_state _ _)) $$ HCWT Hown with ⟨HCWTc, HCWTb⟩',
    'try wp_auto', 'imod HCWTb $$ HCWTc with Hown']
_SV['doc'] += """ (prove-errinits, 2026-11-19) Its other metrics (`learnerPromoteFailed`,
`learnerPromoteSucceed`, `currentVersion`, `currentGoVersion`, `fdUsed`, `fdLimit`),
and `recommendedMaxRequestBytesString` (`humanize.Bytes`, over its spec) are translated too;
(prove-etcdserver, 2026-11-20) and `monitorVersionInterval` (`rafthttp.ConnWriteTimeout - time.Second`,
from rafthttp's fact) and `_` (`var _ serverversion.Server = ...`, a conversion): no untranslated
initializer is left."""

# (#94, 2026-12-15, E's ruling (a) 7740193200; ledger) `metrics.go`'s `init` (`init.0`: the 19
# `MustRegister` calls, then the two version gauges' `Set`): trusted, its model the `opaque` body
# `init.«0».impl`, and the trust-boundary axiom `init_0_implOk` consumes the 19 metrics' registration
# rights (etcdserver joins `PRE_RES`, `register(..., steps=False)`: its `wp_initialize'` takes its own
# entry `HR` and hands it to the axiom). Until then names-only, `initFuncsOk`, whose `{True}` pre
# consumed no right (audit B1, #39).
_SRV_REGS = [  # (variable, kind, collector value, (namespace, subsystem, name)), `init()`'s order
    ('hasLeader', 'Gauge', 'chasLeader', ('etcd', 'server', 'has_leader')),
    ('isLeader', 'Gauge', 'cisLeader', ('etcd', 'server', 'is_leader')),
    ('leaderChanges', 'Counter', 'cleaderChanges', ('etcd', 'server', 'leader_changes_seen_total')),
    ('heartbeatSendFailures', 'Counter', 'cheartbeatSendFailures', ('etcd', 'server', 'heartbeat_send_failures_total')),
    ('applySnapshotInProgress', 'Gauge', 'capplySnapshotInProgress', ('etcd', 'server', 'snapshot_apply_in_progress_total')),
    ('proposalsCommitted', 'Gauge', 'cproposalsCommitted', ('etcd', 'server', 'proposals_committed_total')),
    ('proposalsApplied', 'Gauge', 'cproposalsApplied', ('etcd', 'server', 'proposals_applied_total')),
    ('proposalsPending', 'Gauge', 'cproposalsPending', ('etcd', 'server', 'proposals_pending')),
    ('proposalsFailed', 'Counter', 'cproposalsFailed', ('etcd', 'server', 'proposals_failed_total')),
    ('requestDurationSec', 'HistogramVec', 'vrequestDurationSec', ('etcd', 'server', 'request_duration_seconds')),
    ('leaseExpired', 'Counter', 'cLE', ('etcd_debugging', 'server', 'lease_expired_total')),
    ('currentVersion', 'GaugeVec', 'vcurrentVersion', ('etcd', 'server', 'version')),
    ('currentGoVersion', 'GaugeVec', 'vcurrentGoVersion', ('etcd', 'server', 'go_version')),
    ('serverID', 'GaugeVec', 'vserverID', ('etcd', 'server', 'id')),
    ('serverFeatureEnabled', 'GaugeVec', 'vserverFeatureEnabled', ('', '', 'etcd_server_feature_enabled')),
    ('learnerPromoteSucceed', 'Counter', 'clearnerPromoteSucceed', ('etcd', 'server', 'learner_promote_successes')),
    ('learnerPromoteFailed', 'CounterVec', 'vlearnerPromoteFailed', ('etcd', 'server', 'learner_promote_failures')),
    ('fdUsed', 'Gauge', 'cfdUsed', ('os', 'fd', 'used')),
    ('fdLimit', 'Gauge', 'cfdLimit', ('os', 'fd', 'limit'))]
_SRVPM = '_root_.Perennial.github_com.prometheus.client_golang.prometheus'
_SRVEP = 'EtcdGrove.prometheus'


def _srv_coll(k, c):
    """The collector (`GoInterfaceOk`) a variable of kind `k` holding `c` converts to, and its Go type."""
    if k.endswith('Vec'):
        ty = f'(go.GoType.PointerType {_SRVPM}.{k}.ty)'
        return f'(interface.mk {ty} #{c})', ty
    return c, f'{_SRVPM}.{k}.ty'


def _srv_fq(ns, sub, name):
    return f'({_SRVEP}.fqName go!"{ns}" go!"{sub}" go!"{name}")'


def _srv_pre():
    """The axiom's (and the witness's) precondition."""
    L = ['isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus',
         'isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version']
    for x, k, c, fq in _SRV_REGS:
        coll, _ = _srv_coll(k, c)
        L += [f'globalAddr {x} ↦□ {c}' if k.endswith('Vec') else f'globalAddr {x} ↦□ GoInterface.ok {c}',
              f'{_SRVEP}.collectorName {coll} {_srv_fq(*fq)}']
    L += [f'⌜{_SRVEP}.vecLabels .gauge vcurrentVersion [go!"server_version"]⌝',
          f'⌜{_SRVEP}.vecLabels .gauge vcurrentGoVersion [go!"server_go_version"]⌝',
          f'{_SRVEP}.idToks ({_SRVEP}.PromRegGS.γ (GF := GF)) (regNames.map {_SRVEP}.descId ++ regKeys)']
    return ' ∗\n        '.join(L)


def _srv_args():
    return (' '.join(c for _, k, c, _ in _SRV_REGS if not k.endswith('Vec')),
            ' '.join(c for _, k, c, _ in _SRV_REGS if k.endswith('Vec')))


def _srv_binders():
    cs, vs = _srv_args()
    return (f'[promreg_gs : {_SRVEP}.PromRegGS GF] [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions]\n'
            f'    (wp_MustRegister : {_SRVEP}.MustRegister.spec (GF := GF) (hG := hG))\n'
            f'    ({cs} : GoInterfaceOk)\n    ({vs} : Loc)')


def _srv_model():
    """The witness body: `init()`'s 19 registrations as goose writes them (an `exceptionSeq`'s second
    argument runs first), without the two `Set`s."""
    col = f'{_SRVPM}.Collector.ty'

    def reg(x, k, c):
        _, ty = _srv_coll(k, c)
        conv = (f'(App (Val (GoInstruction (Convert {ty} {col}))) (App (Val (GoInstruction (GoLoad {ty}))) '
                f'(App (Val (GoInstruction (GlobalVarAddr {x}))) (Val #()))))')
        sl = (f'(App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType {col})))) '
              f'(LiteralValue [(KeyedElement none (ElementExpression {col} (Var "$sl0")))]))')
        call = f'(App (App (Val (GoInstruction (FuncResolve {_SRVPM}.MustRegister []))) (Val #())) (Var "$a0"))'
        return f'(App (Val doExecute)\n    (Let "$a0" (Let "$sl0" {conv}\n    {sl})\n    {call}))'

    def seq(rs):
        if len(rs) == 1:
            return reg(*rs[0])
        return f'(App (App (Val exceptionSeq) (Lam BAnon\n  {seq(rs[1:])}))\n  {reg(*rs[0])})'
    body = seq([(x, k, c) for x, k, c, _ in _SRV_REGS])
    return f'(LamV BAnon\n  (Seq (App (Val exceptionDo)\n  {body})\n  (Val #())))'


def _srv_witness_steps():
    L = ['wp_start as ⟨' +  # (wp_start takes the two isPkgInit facts itself: Hpkg, Hpkg2)
         ', '.join(f'#G{i}, #N{i}' for i in range(1, len(_SRV_REGS) + 1)) + ', %LcV, %LcGV, HR⟩',
         'iunfold regNames at HR']
    for i, (x, k, c, fq) in enumerate(_SRV_REGS, 1):
        coll, _ = _srv_coll(k, c)
        L += ['try wp_auto',
              f'icases ({_SRVEP}.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR{i}, HR⟩',
              f'wp_apply wp_slice_literal (l := [GoInterface.ok {coll}])', 'isplitr', '· ipureintro; rfl',
              f'iintro %s{i} ⟨S{i}, -⟩', 'try wp_auto',
              f'wp_apply (wp_MustRegister _ _ _ {_srv_fq(*fq)} (by decide +kernel)) $$ [S{i} HR{i}] as S{i}',
              f'· iframe S{i} HR{i} N{i}', '  try iframe #']
    L += ['try wp_auto', 'iclear HR', 'iapply HΦ', 'itrivial']
    return L


register(_SV, 'go_etcd_io.etcd.server.v3.etcdserver',
         [(x, f'GoInterface.ok {_srv_coll(k, c)[0]}', 'NLE' if x == 'leaseExpired' else f'N{x}', fq)
          for x, k, c, fq in _SRV_REGS], steps=False)
_SV['before']['leaseExpired'] = [l.replace('⟨#CLE, -⟩', '⟨#CLE, #NLE⟩') for l in _SV['before']['leaseExpired']]
_SV['regs_consumed'] = True
_SV['imports'] = _SV['imports'] + ['Spec.github_com.prometheus.client_golang.prometheus.MustRegister',
                                   'Proof.github_com.prometheus.client_golang.prometheus.Labels']
opaque_initfn_cfg(_SV, 'go_etcd_io.etcd.server.v3.etcdserver',
    "`metrics.go`'s 19 `prometheus.MustRegister` calls, then `currentVersion.With(...).Set(1)` and "
    "`currentGoVersion.With(...).Set(1)`",
    """Its precondition is what the real body needs not to panic: prometheus and `api/v3/version`
initialized; each of the 19 variables holding, for good, a collector describing exactly one valid
descriptor of its name (`collectorName`, what the constructors' specs give); the two version vectors'
label names (`vecLabels`: `With` gets exactly those labels, whose values `version.Version` and
`runtime.Version()` are ASCII); `MustRegister`'s spec (a hypothesis: the function is translated, its
`wp_proof` proved over client_golang's registry); and **the rights to register the 19 names' IDs**
(`idToks`, this package's `regNames`), which it consumes: each `MustRegister` registers one ID, so
no proof keeps a right to register one again (until 2026-12-15 the pre was `True`, and a closed proof
could keep those rights and "prove" a second `MustRegister` of one of them safe, which panics in Go:
audit B1, #39).""")
_cs, _vs = _srv_args()
_SV['opaque_initfn']['init.«0»'].update(
    custom=(['axiom init_0_implOk ' + _srv_binders() + ' :',
             '    {{ ' + _srv_pre() + ' }}',
             '      (App (Val init.«0».impl) (Val #()))',
             '    {{ RET #(); True }}',
             '',
             "/-- The model of `init.«0».impl`: `metrics.go`'s `init` up to its two `Set`s, the 19",
             'registrations in its order (each: load the variable, convert it to `Collector`, `MustRegister`',
             'of a one-element slice), as goose translates them. -/',
             'noncomputable def init_0_implOk_model : val :=',
             '  ' + _srv_model(),
             '',
             '/-- **`init_0_implOk` has a model.** The same triple, of `init_0_implOk_model` in place of the',
             '`opaque` `init.«0».impl`, holds in every instance: interpreting the opaque as the model turns the',
             "axiom into this theorem. Each registration consumes one right (`MustRegister`'s spec). -/",
             'theorem init_0_implOk_witness ' + _srv_binders() + ' :',
             '    {{ ' + _srv_pre() + ' }}',
             '      (App (Val init_0_implOk_model) (Val #()))',
             '    {{ RET #(); True }} := by'] +
            ['  ' + l for l in _srv_witness_steps()] + ['']),
    apply=([f'ipersist H{x}' for x, _, _, _ in _SRV_REGS] +
           ['wp_func_call',
            f'wp_apply (init_0_implOk ({_SRVEP}.MustRegister.wp_proof ({_SRVEP}.Registry.MustRegister.wp_proof '
            f'{_SRVEP}.Registry.Register.wp_proof)) {_cs} {_vs}) $$ [HR]',
            '· iframe HR', '  iframe #', '  repeat (first | (ipureintro; assumption) | iPkgInit | iframe #)']))
_SV['finish'] = [l for l in _SV['finish'] if l not in [f'ipersist H{x}' for x, _, _, _ in _SRV_REGS]]

_V_ERRS = ['ErrGRPCEmptyKey', 'ErrGRPCInvalidSortOption', 'ErrGRPCValueProvided', 'ErrGRPCLeaseProvided',
           'ErrGRPCTooManyOps', 'ErrGRPCDuplicateKey', 'ErrGRPCKeyNotFound', 'ErrGRPCNoSpace',
           'ErrGRPCNotCapable', 'ErrGRPCInvalidClientAPIVersion', 'ErrGRPCNoLeader']
_V_HIST = ['watchSendLoopWatchStreamDuration', 'watchSendLoopWatchStreamDurationPerEvent',
           'watchSendLoopControlStreamDuration', 'watchSendLoopProgressDuration']
_V_WERRS = ['ErrGRPCInvalidAuthToken', 'ErrGRPCAuthOldRevision', 'ErrGRPCUserEmpty',
            'ErrGRPCPermissionDenied', 'ErrGRPCWatchCanceled']
# (kvscw, #84, 2026-12-05) the indices of `context.Canceled`/`DeadlineExceeded` among `toGRPCErrorMap`'s
# keys (checked against the literal below, `_EMKEYS`), and the unfolding that decides their messages are
# neither read error's description nor a KV refusal's nor `authNotEnabledDesc` (`ctxErrDescs`)
_EMKEYS_CTX = (51, 52)
_UNF_ALLD = ('unfold go_etcd_io.etcd.cache.v3.futureRevDesc go_etcd_io.etcd.cache.v3.compactedDesc '
             'go_etcd_io.etcd.cache.v3.kvRefusalDescs go_etcd_io.etcd.cache.v3.keyNotFoundDesc '
             'go_etcd_io.etcd.cache.v3.dupKeyDesc go_etcd_io.etcd.cache.v3.tooManyOpsDesc '
             'go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide')
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc'] = dict(
    doc="""Its fact (`v3rpcInit`, `Base.lean`): its error map `toGRPCErrorMap` and counter vector
`clientRequests` with its label names (the map untranslated: the trust-boundary axiom
`toGRPCErrorMap_init`; the vector translated, over `NewCounterVec`'s spec, until 2026-11-19 an
axiom `<X>_init`), `metricsServerLock` (an
unlocked mutex guarding `metricsServerCached`, `nil`: `metricsVars`), `rpctypes`' errors and
metadata keys and `etcdserverpb`'s sort-name maps and six `ServiceDesc`s (`svcDescsOk`, from their
facts), and `context.Canceled` a
pointer error (`EtcdGrove.ContextReadErrs.errs_strong`, from Perennial's `context.isInit`).
Its precondition has the registration rights of the metric
names of its import closure (`namesFree initNames`, decision D16; mustreg, 2026-11-20), which it
passes on to its imports' initializers.
(D19j, 2026-10-18) And what `watch.go` reads but `io.EOF` (`watchPkgVars`): `auth`'s and `mvcc`'s
errors (from their facts), `rpctypes`' (from its), its metrics `streamFailures` (with its label
names; translated, over `NewCounterVec`'s spec, until 2026-11-19 an axiom) and the four
`watchSendLoop*` histograms (translated, over prometheus's `NewHistogram` and `ExponentialBuckets`
specs; until 2026-11-19 the trust-boundary axioms `<X>_init`),
`traceutil.Tracer`, and `progressReportIntervalMu`, initialized here, guarding
`progressReportInterval` (`10 * time.Minute`: `intervalP`).""",
    imports=['Perennial.Proof.sync.RWMutexGuard'] + PROM_CTORS,
    before={x: metric_steps(x, 'hist') + [f'iunfold EtcdGrove.prometheus.metric.histSpec at C{x}'] for x in _V_HIST},
    alloc_types={**{x: 'GoInterface' for x in _V_HIST},
                 'progressReportIntervalMu': '_root_.Perennial.sync.RWMutex',
                 'progressReportInterval': 'w64', 'metricsServerCached': 'Loc',
                 'metricsServerLock': '_root_.Perennial.sync.Mutex'},
    custom={
        'toGRPCErrorMap': dict(
            doc='/-- `toGRPCErrorMap = map[error]error{...}` (`util.go`): a map whose values are `rpctypes.ErrGRPC*` errors (and `ErrTooManyRequests`, `ErrMemberNotEnoughStarted`), non-nil; mvcc\'s `ErrFutureRev` and `ErrCompacted` (the values of their cells) map to `ErrGRPCFutureRev` and `ErrGRPCCompacted`, and no other key maps to an error with one of those two descriptions, nor has one itself (k8s etcd3 7c: `grpcErrMapOk`), and the two have their `errors.New` descriptions (`kvstore.go:38-39`; k8s etcd3 7c-2 part 2, G2-a); every value is one grpc\'s `status.FromError` accepts (`statusErrOk`; k8s etcd3 7c, HS-6: the `status.Error`s and the two `EtcdError`s, leaves with only `Code` and `Error`); the value of each variable of `grpcErrKeyGlobals` (the literal\'s 53 keys) is a key (k8s etcd3 7c-2 part 2, S2: stated as a persistent wand on the variable\'s persisted cell, asserting no cell of another package). -/',
            post='∃ (mp : Loc) (M : GMap GoInterface GoInterface) (kf kc : GoInterface), globalAddr toGRPCErrorMap ↦ mp ∗ mp ↦$□ M ∗ globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ↦□ kf ∗ globalAddr go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted ↦□ kc ∗ □ (∀ (k v : GoInterface), ⌜M !! k = some v⌝ → go_etcd_io.etcd.cache.v3.statusErrOk v) ∗ □ (∀ (g : GoString) (k : GoInterface), ⌜g ∈ grpcErrKeyGlobals⌝ → globalAddr g ↦□ k -∗ ⌜(M !! k).isSome⌝) ∗ grpcErrMapOk M kf kc',
            pat='⟨%mp@, %M@, %kf@, %kc@, H@, #S@, #F@, #C@, #V@, #K@, #P@⟩'),
    },
    finish=(['ipersist HtoGRPCErrorMap', 'ipersist HclientRequests',
             'ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ Hd22',
             'icases Hri with ⟨-, ⟨%eRCP, #RCPa, #RCPs, -⟩, -, -, -, -, -, -, ⟨%eNSL, #HNSL, -, -, #SNSL⟩, -, -, ' +
             # (#101 item 7, "stream context (4)") `ErrGRPCNoLeader`'s conjunct ends with its type fact
             ', '.join(f'⟨%eV{i}, #V{i}a, #V{i}b, -⟩' if i == _V_ERRS.index('ErrGRPCNoLeader') else f'#V{i}'
                       for i in range(len(_V_ERRS) + 3)) + ', ' +
             ', '.join(f'#RW{i}' for i in range(len(_V_WERRS))) + ', -, -, -, -, ' +
             # (#84 (ii) S8) the descriptions of the checks' and interceptors' errors (`errVarDescs`)
             ', '.join(f'#CDS{i}' for i in range(11)) + ', -⟩',
             # (#101 item 7) `ErrGRPCNoLeader`'s conjunct without its type fact, as `errVarSet` states it
             f'ihave #V{_V_ERRS.index("ErrGRPCNoLeader")} : iprop(∃ e : GoInterfaceOk, globalAddr '
             'go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrGRPCNoLeader ↦□ GoInterface.ok e ∗ '
             'go_etcd_io.etcd.cache.v3.statusErrOk (GF := GF) (GoInterface.ok e)) $$ []',
             f'· iexists eV{_V_ERRS.index("ErrGRPCNoLeader")}; '
             f'iframe V{_V_ERRS.index("ErrGRPCNoLeader")}a V{_V_ERRS.index("ErrGRPCNoLeader")}b',
             # (a bare `statusErrOk` hypothesis misleads `iframe #`, as `HISO`'s note says)
             f'iclear V{_V_ERRS.index("ErrGRPCNoLeader")}a V{_V_ERRS.index("ErrGRPCNoLeader")}b',
             'ihave Hpi : (go_etcd_io.etcd.cache.v3.etcdserverpbInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ Hd2',
             'icases Hpi with ⟨#HSO, #HST, -, #HDescs⟩',
             'ihave ⟨#HCL, -⟩ := EtcdGrove.ContextReadErrs.errs_strong $$ Hd1', "-- (incomingof Part B) the context errors are keys of the map, so neither read error's description", 'ihave #HCD : (ctxErrDescs : IProp GF) $$ []',
             # (kvscw, #84, 2026-12-05) the map's keys `context.Canceled`, `context.DeadlineExceeded`, with
             # their messages as descriptions (`KV<i>`): neither read error's nor a KV refusal's
             '· unfold ctxErrDescs', '  isplitl []',
             f'  · iexists k{_EMKEYS_CTX[0]}; iframe KP{_EMKEYS_CTX[0]}; iexists _; iframe KD{_EMKEYS_CTX[0]}; ipureintro; {_UNF_ALLD}',
             f'  · iexists k{_EMKEYS_CTX[1]}; iframe KP{_EMKEYS_CTX[1]}; iexists _; iframe KD{_EMKEYS_CTX[1]}; ipureintro; {_UNF_ALLD}',
             'ihave #HCP : (∃ e : GoInterfaceOk, globalAddr _root_.Perennial.context.Canceled ↦□ GoInterface.ok e ∗',
             '    ⌜_root_.Perennial.errors.IsPointerError e⌝ : IProp GF) $$ []',
             '· iunfold EtcdGrove.errVarLeaf at HCL', '  icases HCL with ⟨%e, #He, %Hl, -⟩',
             '  iexists e', '  iframe He', '  ipureintro; exact Hl.1',
             '-- `getServerMetrics`\' lock and what it guards (`metricsServerCached`, `nil`)',
             '-- (prom-registry, 2026-11-22) and, until it registers, the rights to the server metrics\' IDs',
             '-- (`grpcKeys`, this package\'s `regKeys`) with prometheus\'s fact at their registry name',
             'imod sync.init_Mutex EtcdGrove.v3rpc.metricsP ⊤ EtcdGrove.v3rpc.metricsMu $$ HmetricsServerLock [HmetricsServerCached HRK] with #HMV',
             '· inext', '  unfold EtcdGrove.v3rpc.metricsP', '  iexists _', '  iframe HmetricsServerCached',
             '  ileft', '  isplitr', '  · ipureintro; rfl', '  iexists promreg_gs',
             '  iunfold _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.regKeys at HRK',
             '  iframe HRK', '  iexact {Hd:github_com.prometheus.client_golang.prometheus}',
             '-- the six `ServiceDesc`s, from `etcdserverpb`\'s fact',
             'icases HDescs with ⟨#HK, ⟨%wm, %ws, #HW, %HWp⟩, #HL, #HC, #HA, ⟨%mm, %ms, #HM, %HMp⟩, -⟩',
             'obtain ⟨rfl, HWp, HWc⟩ := HWp',
             'ihave #HSD : (EtcdGrove.v3rpc.svcDescsOk : IProp GF) $$ []',
             '· unfold EtcdGrove.v3rpc.svcDescsOk EtcdGrove.v3rpc.handlerTy EtcdGrove.v3rpc.kvDescMethods EtcdGrove.v3rpc.authDescMethods EtcdGrove.v3rpc.leaseDescMethods EtcdGrove.v3rpc.clusterDescMethods EtcdGrove.v3rpc.maintDescMethods',
            
            
             '  iframe HK HL HC HA',
             '  isplitr',
             '  · iexists ws',
             '    iframe HW',
             '    ipureintro; exact ⟨HWp, HWc⟩',
             '  iexists mm, ms',
             '  iframe HM',
             '  ipureintro; exact ⟨HMp.1, HMp.2.1, HMp.2.2.2⟩',
             '-- (D19j) what `watch.go` reads but `io.EOF` (`watchPkgVars`): `auth`\'s errors',
             'ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ Hd3',
             'icases Hai with ⟨#AUE, -, #APD, #AAO, #AIA, -⟩',
             'ihave #WUE := EtcdGrove.v3rpc.errVarLeaf_of_authErrVar _ $$ AUE',
             'ihave #WPD := EtcdGrove.v3rpc.errVarLeaf_of_authErrVar _ $$ APD',
             'ihave #WAO := EtcdGrove.v3rpc.errVarLeaf_of_authErrVar _ $$ AAO',
             'ihave #WIA := EtcdGrove.v3rpc.errVarLeaf_of_authErrVar _ $$ AIA',
             '-- mvcc\'s',
             'ihave Hmi : (go_etcd_io.etcd.server.v3.storage.mvcc.mvccInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.server.v3.storage.mvcc}',
             'icases Hmi with ⟨' + '-, ' * 32 + '#NEWR, #NWDI, -⟩',
             'ihave #WEWR := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NEWR',
             'ihave #WWDI := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NWDI',
             '-- `rpctypes`\'',
             'ihave #RCP : iprop(∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrCompacted ↦□ GoInterface.ok e ∗',
             '    go_etcd_io.etcd.cache.v3.errorStringSpec e) $$ []',
             '· iexists eRCP; iframe #',
             'ihave #MCP := EtcdGrove.v3rpc.msgErrVar_of_spec _ $$ RCP'] +
            [f'ihave #MRW{i} := EtcdGrove.v3rpc.{"statusMsgErrVar" if x == "ErrGRPCWatchCanceled" else "msgErrVar"}_of_spec _ $$ RW{i}' for i, x in enumerate(_V_WERRS)] +
            ['-- the metrics',
             'ipersist HstreamFailures'] +
            [f'ipersist H{x}' for x in _V_HIST] +
            [f'ihave #WH{i} : (EtcdGrove.v3rpc.histVar {x} : IProp GF) $$ []\n  · iunfold EtcdGrove.v3rpc.histVar; iexists _; iframe H{x} C{x}'
             for i, x in enumerate(_V_HIST)] +
            ['-- `traceutil.Tracer`',
             'ihave Hti : (go_etcd_io.etcd.pkg.v3.traceutil.traceutilInit : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.pkg.v3.traceutil}',
             'icases Hti with #HTR',
             '-- the progress interval\'s lock and what it guards (`progressReportInterval`, `10 * time.Minute`)',
             'imod (sync.init_RWMutex EtcdGrove.v3rpc.intervalP EtcdGrove.v3rpc.intervalMu (E := ⊤)) $$ [HprogressReportInterval] HprogressReportIntervalMu with HIS',
             '· inext',
             '  unfold EtcdGrove.v3rpc.intervalP',
             '  iexists _',
             '  iframe HprogressReportInterval',
             '  ipureintro',
             '  first | decide | (simp [_root_.Perennial.time.Minute]; decide) | word',
             'ihave ⟨HIS, #HIG⟩ := sync.ownRWMutex_slots_guard _ _ $$ HIS',
             '-- (2026-10-20, watchkv) its reader slots pooled, for the watch streams\' send loops',
             'imod (EtcdGrove.v3rpc.intervalPool_alloc ⊤) $$ [HIS] with #HIP',
             '· iframe HIG; iexact HIS'] +
            FIN_PRE[:6] +
            ['imodintro', 'unfold v3rpcInit EtcdGrove.v3rpc.watchPkgVars grpcErrMap checkErrVars sortNameMaps ctxCanceledPtr ctxErrDescs interceptorVars errVarSet EtcdGrove.v3rpc.metricsVars errVarDescs errVarDesc',
             'iframe #']),
)
promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc'], 'clientRequests', 'Counter',
        ['type', 'client_api_version'])
# (D19j, 2026-10-18) the watch server's metrics (`metrics.go`)
promvec(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc'], 'streamFailures', 'Counter', ['Type', 'API'])

# (grpcerrmap, 2026-11-26) `toGRPCErrorMap` translated (`util.go:35-93`; until then the trust-boundary
# axiom `toGRPCErrorMap_init`, whose post owned the map at Perennial's interface keys and so could not
# hold, `notes/axiom-review/togrpcerrormap-keys.md`): the literal's 53 keys, each an `errKeyOk` error
# with its description (`v3rpc.errMapKeyVar`, from its package's fact), and its values, `rpctypes`'
# (`rpctypesMapVals`, from `rpctypes`' fact); after the 106 loads, the map made and the entries
# inserted under `v3rpc.errMapInv` (`ErrMapInit.lean`), whose end gives the fact's map (`errMap_done`).
_V = SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc']
del _V['custom']['toGRPCErrorMap']
# (metricsRights, 2026-12-25) `wp_initialize'_ran`: a run of its body also gives prometheus's fact at the
# run's registry name (`Proof/runtime/PkgInitRan.lean`); `wp_initialize'_res`, unchanged, follows from it
_V['ran_dep'] = 'github_com.prometheus.client_golang.prometheus'
_V['imports'] = _V['imports'] + ['Proof.runtime.PkgInitRan']
_V['alloc_types']['toGRPCErrorMap'] = 'Loc'
_V['imports'] = _V['imports'] + ['Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ErrMapInit']
_V['doc'] = _V['doc'].replace("""(the map untranslated: the trust-boundary axiom
`toGRPCErrorMap_init`; the vector translated,""", """(the map translated since grpcerrmap,
2026-11-26: until then the trust-boundary axiom `toGRPCErrorMap_init`; the vector translated,""")
def _lean_pairs(path, name):
    s = open(path).read()
    i = s.index(f'def {name} : List (GoString × GoString) :=')
    return re.findall(r'\((\w+), go!"([^"]*)"\)', s[i:s.index(']', s.index('[', i))])
_MB = 'go_etcd_io.etcd.server.v3.etcdserver.api.membership'
_ER = 'go_etcd_io.etcd.server.v3.etcdserver.errors'
_VE = 'go_etcd_io.etcd.server.v3.etcdserver.version'
_AU = 'go_etcd_io.etcd.server.v3.auth'
_LE = 'go_etcd_io.etcd.server.v3.lease'
_MV = 'go_etcd_io.etcd.server.v3.storage.mvcc'
_MBP = 'Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/PkgInit.lean'
# a key's package: its list of `(variable, message)` (the fact's), how to take it from the fact
_EMK_LISTS = {_MB: (f'{_MB}.membershipErrMsgs', _lean_pairs(_MBP, 'membershipErrMsgs')),
              _ER: (f'{_ER}.errorsMsgs', _lean_pairs('Proof/go_etcd_io/etcd/server/v3/etcdserver/errors/Base.lean', 'errorsMsgs')),
              _VE: (f'{_VE}.versionErrMsgs', _lean_pairs(_MBP, 'versionErrMsgs')),
              _AU: (f'{_AU}.authErrMsgs', _lean_pairs('Proof/go_etcd_io/etcd/server/v3/auth/Base.lean', 'authErrMsgs'))}
_EMK_ONE = {f'{_MV}.ErrCompacted': (30, 'mvcc: required revision has been compacted'),
            f'{_MV}.ErrFutureRev': (31, 'mvcc: required revision is a future revision'),
            f'{_LE}.ErrLeaseNotFound': (7, 'lease not found'),
            f'{_LE}.ErrLeaseExists': (8, 'lease already exists'),
            f'{_LE}.ErrLeaseTTLTooLarge': (9, 'too large lease TTL')}
_EMK_FACT = {_MB: (f'{_MB}.membershipInit', 4, 1), _ER: (f'{_ER}.errorsInit', 3, 1),
             _AU: (f'{_AU}.authInit', 25, 23), _MV: (f'{_MV}.mvccInit', 43, None),
             _LE: (f'{_LE}.leaseInit', 12, None)}
def _mem_term(i):
    t = 'List.Mem.head _'
    for _ in range(i):
        t = f'List.Mem.tail _ ({t})'
    return t
def _icases_nth(n, i, name):
    return '⟨' + ', '.join([f'#{name}' if j == i else '-' for j in range(i + 1)] + (['-'] if i + 1 < n else [])) + '⟩'
_FR = 'go_etcd_io.etcd.cache.v3.futureRevDesc'
_CP = 'go_etcd_io.etcd.cache.v3.compactedDesc'
_UNFF = f'unfold {_FR}; decide'
_UNFC = f'unfold {_CP}; decide'
_UNFK = 'unfold go_etcd_io.etcd.cache.v3.keyNotFoundDesc; decide'
_UNFD = 'unfold go_etcd_io.etcd.cache.v3.dupKeyDesc; decide'
_UNFT = 'unfold go_etcd_io.etcd.cache.v3.tooManyOpsDesc; decide'
def _key_steps(i, g):
    """`ihave #KV<i> : errMapKeyVar g m`, from `g`'s package's fact; its message."""
    pkg, x = g.rsplit('.', 1)
    if g == 'context.Canceled' or g == 'context.DeadlineExceeded':
        m = 'context canceled' if x == 'Canceled' else 'context deadline exceeded'
        st = [f'ihave #KV{i} : (EtcdGrove.v3rpc.errMapKeyVar _root_.Perennial.{g} go!"{m}" : IProp GF) $$ []',
              '· ihave Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []',
              '  · iapply _root_.Perennial.context.isInit_access $$ {Hd:context}',
              '  iNamed Hci']
        if x == 'Canceled':
            st += ['  icases HCanceledCell with ⟨%xc, #Hxc, #Hxs⟩',
                   '  iapply EtcdGrove.v3rpc.keyVar_of_cell',
                   '  unfold EtcdGrove.errVarCell EtcdGrove.errStrCell',
                   '  iexists xc; iframe Hxc Hxs']
        else:
            st += ['  iapply EtcdGrove.v3rpc.keyVar_deadline $$ HDeadlineExceededTy']
        return st, m
    fact, n, at = _EMK_FACT.get(pkg, (None, None, None))
    acc = ([f'  ihave Hf : ({fact} : IProp GF) $$ []', f'  · iapply isPkgInit_access $$ {{Hd:{pkg}}}']
           if fact else [f'  ihave Hf : (EtcdGrove.errorsNewVars {_EMK_LISTS[pkg][0]} : IProp GF) $$ []',
                         f'  · iapply isPkgInit_access $$ {{Hd:{pkg}}}'])
    if g in _EMK_ONE:
        j, m = _EMK_ONE[g]
        lem = 'keyVar_of_newVar' if pkg == _MV else 'keyVar_of_cell'
        sub = acc + [f'  icases Hf with {_icases_nth(n, j, "Hx")}',
                     f'  iapply EtcdGrove.v3rpc.{lem} $$ Hx']
        return [f'ihave #KV{i} : (EtcdGrove.v3rpc.errMapKeyVar {g} go!"{m}" : IProp GF) $$ []',
                '· ' + sub[0][2:]] + sub[1:], m
    lname, pairs = _EMK_LISTS[pkg]
    j = [p[0] for p in pairs].index(x)
    m = pairs[j][1]
    cell = pkg == _AU
    st = list(acc)
    if at is not None:
        st += [f'  icases Hf with {_icases_nth(n, at, "Hl")}']
    else:
        st += ['  ihave #Hl := Hf']
    mem = f'({_mem_term(j)} : ({g}, go!"{m}") ∈ {lname})'
    if cell:
        st += [f'  ihave #Hx := EtcdGrove.errVarCells_mem (GF := GF) (l := {lname}) {mem} $$ Hl',
               '  iapply EtcdGrove.v3rpc.keyVar_of_cell $$ Hx']
    else:
        st += [f'  ihave #Hx := EtcdGrove.errorsNewVars_mem (GF := GF) (l := {lname}) {mem} $$ Hl',
               '  iapply EtcdGrove.v3rpc.keyVar_of_newVar $$ Hx']
    return [f'ihave #KV{i} : (EtcdGrove.v3rpc.errMapKeyVar {g} go!"{m}" : IProp GF) $$ []',
            '· ' + st[0][2:]] + st[1:], m
def _v3rpc_code():
    return read_translation('Code/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc.lean')
_V3C = _v3rpc_code()
_GA = r'\(App \(Val \(GoInstruction \(GoLoad go\.error\)\)\) \(App \(Val \(GoInstruction \(GlobalVarAddr _root_\.Perennial\.([\w.]+)\)\)\) \(Val #\(\)\)\)\)'
_EMKEYS = re.findall(r'\(Let "\$k\d+" ' + _GA, _V3C)
_EMVALS = re.findall(r'\(Let "\$v\d+" ' + _GA, _V3C)
assert len(_EMKEYS) == 53 and len(_EMVALS) == 53, (len(_EMKEYS), len(_EMVALS))
assert (_EMKEYS.index('context.Canceled'), _EMKEYS.index('context.DeadlineExceeded')) == _EMKEYS_CTX, _EMKEYS
_RT = 'go_etcd_io.etcd.api.v3.v3rpc.rpctypes.'
_VIDX = {x: j for j, (x, _) in enumerate(_RPC_MAPVALS)}
_VMSG = dict(_RPC_MAPVALS)
_ifr = _EMKEYS.index(f'{_MV}.ErrFutureRev')
_icp = _EMKEYS.index(f'{_MV}.ErrCompacted')
# (#84 part 2 (W1)) auth's `ErrAuthNotEnabled`, the key of the one value with `authNotEnabledDesc`
_ian = _EMKEYS.index(f'{_AU}.ErrAuthNotEnabled')
_UNFA = 'unfold go_etcd_io.etcd.cache.v3.authNotEnabledDesc; decide'
_st = ['-- the keys, from their packages\' facts']
_kmsg = []
for _i, _g in enumerate(_EMKEYS):
    _s, _m = _key_steps(_i, _g)
    _st += _s + [f'icases KV{_i} with ⟨%k{_i}, #KP{_i}, %KO{_i}, #KD{_i}⟩']
    _kmsg.append(_m)
_st += ['-- the values, from `rpctypes`\' fact',
        'ihave Hrmv : (go_etcd_io.etcd.cache.v3.rpctypesMapVals : IProp GF) $$ []',
        '· ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []',
        '  · iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.api.v3.v3rpc.rpctypes}',
        '  icases Hri with ⟨' + '-, ' * 45 + '#R, -⟩',
        '  iexact R',
        'icases Hrmv with ⟨' + ', '.join(f'⟨%v{j}, #VP{j}, #VS{j}, #VD{j}, #VN{j}⟩' for j in range(len(_RPC_MAPVALS))) + '⟩',
        '-- the loads, then the map',
        'try wp_auto',
        f'wp_apply (EtcdGrove.v3rpc.wp_errMap_make k{_ifr} k{_icp} k{_ian}) as %mpE HmE',
        'try wp_auto']
for _i, (_g, _vg) in enumerate(zip(_EMKEYS, _EMVALS)):
    assert _vg.startswith(_RT), _vg
    _vx = _vg[len(_RT):]
    _j = _VIDX[_vx]
    _mv = _VMSG[_vx]
    if _vx == 'ErrGRPCFutureRev':
        assert _i == _ifr
        _hmv = f'⟨fun _ => rfl, fun h => absurd h (by {_UNFC})⟩'
    elif _vx == 'ErrGRPCCompacted':
        assert _i == _icp
        _hmv = f'⟨fun h => absurd h (by {_UNFF}), fun _ => rfl⟩'
    else:
        _hmv = f'⟨fun h => absurd h (by {_UNFF}), fun h => absurd h (by {_UNFC})⟩'
    if _vx == 'ErrGRPCAuthNotEnabled':
        assert _i == _ian
        _hmvA = 'fun _ => rfl'
    else:
        _hmvA = f'fun h => absurd h (by {_UNFA})'
    _xg = _g if _g.startswith('go_etcd_io') else f'_root_.Perennial.{_g}'
    # (kvscw, #84, 2026-12-05) the KV refusals' descriptions: none is a duplicate-key or too-many-ops
    # one, and the key-not-found one is `errors.ErrKeyNotFound`'s (its key's message and its value's)
    _knf = 'etcdserver: key not found'
    if _kmsg[_i] == _knf or _mv == _knf:
        assert _g == f'{_ER}.ErrKeyNotFound' and _kmsg[_i] == _knf and _mv == _knf, (_g, _kmsg[_i], _mv)
        _hkk = _hkv = 'fun _ => rfl'
    else:
        _hkk = _hkv = f'fun h => absurd h (by {_UNFK})'
    # (#84 (ii) step 2a) a value with a refusal's description only at the three auth keys
    _AK = ['go_etcd_io.etcd.server.v3.auth.ErrUserEmpty', 'go_etcd_io.etcd.server.v3.auth.ErrInvalidAuthToken',
           'go_etcd_io.etcd.server.v3.auth.ErrAuthOldRevision']
    if _g in _AK:
        _hr = ('(Or.inr (by unfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.authRefusalKeys; '
               'simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]))')
    else:
        _hr = '(Or.inl (by unfold go_etcd_io.etcd.cache.v3.refusalDescs; decide))'
    # (error reasons, 2026-12-22) a denial's and an empty user's text only at their auth variables (`util.go:78,85`)
    _hau = ''
    for _d, _x in (('permissionDeniedDesc', 'ErrPermissionDenied'), ('userEmptyDesc', 'ErrUserEmpty')):
        if _g == f'{_AU}.{_x}':
            _hau += '(fun _ => rfl) '
        else:
            _hau += f'(fun h => absurd h (by unfold go_etcd_io.etcd.cache.v3.{_d}; decide)) '
    # (#89, 2026-12-24) the no-space text only at `errors.ErrNoSpace` (`util.go`)
    if _g == f'{_ER}.ErrNoSpace':
        assert _mv == 'etcdserver: mvcc: database space exceeded', _mv
        _hau += '(fun _ => rfl) '
    else:
        _hau += '(fun h => absurd h (by unfold go_etcd_io.etcd.cache.v3.noSpaceDesc; decide)) '
    _st += [f'wp_apply (EtcdGrove.v3rpc.wp_errMapInsert mpE _ k{_ifr} k{_icp} k{_ian} {_i} {_xg} k{_i} v{_j}',
            f'    go!"{_kmsg[_i]}" go!"{_mv}" rfl KO{_i} ⟨by {_UNFF}, by {_UNFC}⟩ {_hmv}',
            f'    ⟨by {_UNFD}, by {_UNFT}⟩ ⟨by {_UNFD}, by {_UNFT}⟩ ({_hkk}) ({_hkv}) {_hau}(by {_UNFA}) ({_hmvA}) {_hr})',
            f'    $$ [$HmE $KP{_i} $KD{_i} $VS{_j} $VD{_j} $VN{_j}] as HmE',
            'try wp_auto']
_st += ['-- the map built: the fact\'s pieces',
        f'ihave ⟨StoGRPCErrorMap, #VtoGRPCErrorMap, #KtoGRPCErrorMap, #PtoGRPCErrorMap, #AtoGRPCErrorMap, #NtoGRPCErrorMap⟩ := EtcdGrove.v3rpc.errMap_done _ _ _ _ _ 53 (Nat.le_of_eq rfl) $$ HmE KP{_ifr} KP{_icp}',
        'ipersist StoGRPCErrorMap']
_V['before']['toGRPCErrorMap'] = _st
_V['rec_depth'] = 200000



# Item 8 (2026-10-17): the read package, its `init()`'s `MustRegister` given the registration
# rights (`PRE_RES`; decision D16; until mustreg, 2026-11-20, `EtcdGrove.read.readRegPerm`).
_RD = 'go_etcd_io.etcd.server.v3.etcdserver.read'
_RD_CTX_PRE = [
    'section ctxFacts',
    'variable [GooseExts] [GooseSemantics] [GooseInterp]',
    'variable [go_gctx : GoGlobalContext]',
    'variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]',
    'variable [sem : go.Semantics]',
    '',
    '/-- **`context.Canceled` and `context.DeadlineExceeded` as Go defines them** (item 8, 2026-10-17;',
    'a premise, the class `ContextReadErrs`, until ctx-leaf-fix, 2026-11-25): `Canceled =',
    'errors.New("context canceled")`, a leaf pointer error without `Is` or `GRPCStatus` whose `Error()`',
    'returns its message, and `DeadlineExceeded = deadlineExceededError{}`, a leaf non-pointer error',
    "without `Is` or `GRPCStatus`, a key of `togRPCError`'s map (`errKeyOk`), whose `Error()` returns",
    "(`context.go`: its methods are `Error`, `Timeout` and `Temporary`). From Perennial's",
    "`context.isInit` (`\"#HCanceledCell\"`, `\"#HDeadlineExceededTy\"`) and the method sets goose emits.",
    "The premise had become unsatisfiable with Perennial's P8c (`DeadlineExceeded`'s value a",
    '`SafeMapKey`, which no non-pointer is): `notes/axiom-review/ctx-readerrs-vacuity.md`. -/',
    'theorem EtcdGrove.ContextReadErrs.errs [ctx_sem : _root_.Perennial.context.Assumptions]',
    '    [_root_.Perennial.errors.Assumptions] :',
    '    isPkgInit (PROP := IProp GF) pkg_id.context ⊢',
    '      EtcdGrove.errVarLeafW _root_.Perennial.context.Canceled ∗',
    '        go_etcd_io.etcd.server.v3.etcdserver.read.ctxDeadlineLeafW := by',
    '  iintro #Hp',
    '  ihave Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []',
    '  · iapply _root_.Perennial.context.isInit_access $$ Hp',
    '  iNamed Hci',
    '  icases HCanceledCell with ⟨%x, #Hx, #Hs⟩',
    '  isplitl',
    '  · iunfold EtcdGrove.errVarLeafW',
    '    iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩',
    '    iframe Hx',
    '    isplitr',
    '    · ipureintro',
    '      have h := EtcdGrove.errorString_errLeaf x',
    '      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩',
    '    · iunfold EtcdGrove.errMsgOk',
    '      iexists go!"context canceled"',
    '      iintro !> %Φ HΦ',
    '      rw [method_unfold]',
    '      wp_auto',
    '      iexact HΦ',
    '  · have h := fun m => go.method_set_is (t := _root_.Perennial.context.deadlineExceededError.ty) m',
    '    have hG := h go!"GRPCStatus"',
    '    simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at hG',
    '    have hl := EtcdGrove.deadlineExceededError_leaf (ctx_sem := ctx_sem)',
    '      (#(zero_val _root_.Perennial.context.deadlineExceededError) : val)',
    '    iexists ⟨_root_.Perennial.context.deadlineExceededError.ty,',
    '      #(zero_val _root_.Perennial.context.deadlineExceededError)⟩',
    '    iframe HDeadlineExceededTy',
    '    isplitr',
    '    · ipureintro',
    '      exact ⟨hl.1, hl.2, _root_.Perennial.context.deadlineExceededError_ne_ptr,',
    '        Or.inr (Or.inr (Or.inl rfl)), hG⟩',
    '    · iunfold EtcdGrove.errMsgOk',
    '      iexists go!"context deadline exceeded"',
    '      iintro !> %Φ HΦ',
    '      wp_method_call',
    '      unfold _root_.Perennial.context.deadlineExceededError.Error.impl',
    '      wp_auto',
    '      iexact HΦ',
    '',
    '/-- `ContextReadErrs.errs` with the two errors\' `Format` facts (premise-fixes-4: `errVarLeaf`,',
    '`ctxDeadlineLeaf`): neither has a `Format` method, from Perennial\'s `context.isInit` (`Canceled`\'s',
    'value is a `*errors.errorString`, `EtcdGrove.ErrorStringLeaf`; `DeadlineExceeded`\'s a',
    '`deadlineExceededError`, whose method set goose emits). -/',
    'theorem EtcdGrove.ContextReadErrs.errs_strong',
    '    [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] :',
    '    isPkgInit (PROP := IProp GF) pkg_id.context ⊢',
    '      EtcdGrove.errVarLeaf _root_.Perennial.context.Canceled ∗',
    '        go_etcd_io.etcd.server.v3.etcdserver.read.ctxDeadlineLeaf := by',
    '  iintro #Hp',
    '  ihave ⟨#HC, #HD⟩ := EtcdGrove.ContextReadErrs.errs $$ Hp',
    '  ihave Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []',
    '  · iapply _root_.Perennial.context.isInit_access $$ Hp',
    '  iNamed Hci',
    '  icases HCanceledCell with ⟨%x, #Hx, -⟩',
    '  iunfold EtcdGrove.errVarLeafW at HC',
    '  icases HC with ⟨%e, #He, %Hl, #Hm⟩',
    '  icombine He Hx gives %Heq',
    '  icases HD with ⟨%d, #Hd, %Hdl, #Hdm⟩',
    '  icombine Hd HDeadlineExceededTy gives %Heq2',
    '  have hF : methodSet e.ty !! go!"Format" = none := by',
    '    cases Heq; exact EtcdGrove.ErrorStringLeaf.noFormat',
    '  have hE : methodSet e.ty !! go!"Error" = some (go.signature.Signature [] false [go.string]) := by',
    '    cases Heq; exact EtcdGrove.ErrorStringLeaf.errorSig',
    '  have hF2 : methodSet d.ty !! go!"Format" = none := by',
    '    cases Heq2',
    '    have h := go.method_set_is (t := _root_.Perennial.context.deadlineExceededError.ty) go!"Format"',
    '    simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at h',
    '    exact h',
    '  have hE2 : methodSet d.ty !! go!"Error" = some (go.signature.Signature [] false [go.string]) := by',
    '    cases Heq2',
    '    have h := go.method_set_is (t := _root_.Perennial.context.deadlineExceededError.ty) go!"Error"',
    '    simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at h',
    '    exact h',
    '  isplitl',
    '  · iunfold EtcdGrove.errVarLeaf',
    '    iexists e; iframe He Hm',
    '    ipureintro; exact ⟨Hl.1, Hl.2.1, Hl.2.2.1, Hl.2.2.2, hF, hE⟩',
    '  · iexists d; iframe Hd Hdm',
    '    ipureintro; exact ⟨Hdl.1, Hdl.2.1, Hdl.2.2.1, Hdl.2.2.2.1, Hdl.2.2.2.2, hF2, hE2⟩',
    '',
    'end ctxFacts',
    '']
_RD_ERRS = [('ErrStopped', 'etcdserver: server stopped', 'STP'),
            ('ErrLeaderChanged', 'etcdserver: leader changed', 'LCH'),
            ('ErrTimeout', 'etcdserver: request timed out', 'TMO')]
_RD_PROM = 'EtcdGrove.prometheus'
SPECIAL[_RD] = dict(
    doc="""Its fact (`readInit`, `BaseApply.lean`): its counters `slowReadIndex` and `readIndexFailed`
(`metrics.go`, translated: `prometheus.NewCounter` of a `CounterOpts` literal, the trust-boundary
axiom `NewCounter.wp_proof`), `readIndexRetryTime`,
the error variables it returns or compares with, from their packages' facts (`etcdserver/errors`'
and raft's, leaf errors by `EtcdGrove.ErrorStringLeaf`), and `context`'s
(`EtcdGrove.ContextReadErrs.errs`, from Perennial's `context.isInit`; a premise until ctx-leaf-fix,
2026-11-25). Its translated
`init()` registers the two counters (`prometheus.MustRegister`, the trust-boundary axiom
`MustRegister.wp_proof`), which takes the right to register each name: the precondition
`namesFree regNames` (decision D16; until mustreg, 2026-11-20, `EtcdGrove.read.readRegPerm`).""",
    imports=['Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Metrics',
             'Proof.github_com.prometheus.client_golang.prometheus.NewCounter',
             'Proof.github_com.prometheus.client_golang.prometheus.MustRegister',
             'Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init'],
    pre=_RD_CTX_PRE,
    alloc_types={'slowReadIndex': 'GoInterface', 'readIndexFailed': 'GoInterface',
                 'readIndexRetryTime': '_root_.Perennial.time.Duration'},
    before={'$inits': [
        'wp_apply EtcdGrove.prometheus.NewCounter.wp_proof _ _ _ _ _ rfl (by decide) as %c1 ⟨#C1, #N1⟩',
        'try wp_auto',
        'wp_apply EtcdGrove.prometheus.NewCounter.wp_proof _ _ _ _ _ rfl (by decide) as %c2 ⟨#C2, #N2⟩',
        'try wp_auto']},
    finish=(['ipersist HslowReadIndex', 'ipersist HreadIndexFailed', 'ipersist HreadIndexRetryTime'] +
            sum([errLeafFrom('go_etcd_io.etcd.server.v3.etcdserver.errors', x, m,
                             '{Hd:go_etcd_io.etcd.server.v3.etcdserver.errors}', tg)
                 for (x, m, tg) in _RD_ERRS], []) +
            ['ihave Hri : (go_etcd_io.raft.v3.isInitialized : IProp GF) $$ []',
             '· iapply isPkgInit_access $$ {Hd:go_etcd_io.raft.v3}',
             'iunfold go_etcd_io.raft.v3.isInitialized at Hri',
             'icases Hri with ⟨%_, %_, %_, %_, %_, %_, %_, %_, %_, %_, Hrr⟩',
             'iNamed Hrr',
             'ihave #LRS := EtcdGrove.errVarLeaf_of_newVar _ _ $$ ErrStoppedNew',
             'ihave ⟨#LCC, #LDL⟩ := EtcdGrove.ContextReadErrs.errs_strong $$ {Hd:context}'] +
            FIN_PRE[:6] +
            ['imodintro', 'unfold readInit', 'iframe #']),
)

RAFT_INIT = {'go_etcd_io.raft.v3', 'go_etcd_io.raft.v3.quorum', 'go_etcd_io.raft.v3.tracker',
             'go_etcd_io.raft.v3.confchange', 'go_etcd_io.raft.v3.raftpb',
             'google_golang_org.protobuf.proto'}
# (`os` was here until 2026-11-03: Perennial b3e996d84 translates some of its initializers, and bbolt
# imports it too; its `wp_initialize'` is generated, `Proof/os/Init.lean`, `SPECIAL['os']`.)
# (`strconv` was here until Perennial translated it, 24bef275e: its `wp_initialize'` is Perennial's.)

# (prove-errinits, 2026-11-19) the scalar metrics and constants left untranslated in the
# `opaqueInitsOk` lists of lease, backend, v3rpc, snap and storage: translated, the metrics over
# prometheus's constructor specs (`metric_steps`), `ErrNoDBSnapshot` an `errors.New` call, storage's
# quota strings `humanize.Bytes` calls (over its spec).
def _more_metrics(cfg, metrics, consts=()):
    cfg.setdefault('alloc_types', {}).update({x: 'GoInterface' for x, _ in metrics})
    cfg['alloc_types'].update({x: 'w64' for x in consts})
    cfg.setdefault('before', {}).update({x: metric_steps(x, k) for x, k in metrics})
    imps = cfg.setdefault('imports', [])
    imps += [m for m in PROM_CTORS if m not in imps]
    return cfg

_more_metrics(SPECIAL['go_etcd_io.etcd.server.v3.lease'], [],
              ['defaultLeaseRevokeRate', 'leaseCheckpointRate', 'defaultLeaseCheckpointInterval',
               'maxLeaseCheckpointBatchSize', 'defaultExpiredleaseRetryInterval'])
# (prove-ps2-renew, 2026-11-21) `leaseRenewed` is in the fact now (`Renew`'s `Inc()`): its steps
# (with the `counterSpec` conversion) are in the package's `before` above
SPECIAL['go_etcd_io.etcd.server.v3.lease']['doc'] = SPECIAL['go_etcd_io.etcd.server.v3.lease']['doc'].replace(
    """axioms `<X>_init`); `opaqueInitsOk` states the
other untranslated initializers run.""", """axioms `<X>_init`). Its other variables' initializers are translated too (2026-11-19, until then
`opaqueInitsOk`): the rate and interval constants (`lessor.go`).""")
_more_metrics(SPECIAL['go_etcd_io.etcd.server.v3.storage.backend'],
              [('defragSec', 'hist'), ('defragBlockingSec', 'hist'), ('isDefragActive', 'gauge')])
# (backend-snapshot B4, 2026-11-21) `snapshotTransferSec`'s histogram is a fact too: `Snapshot`'s
# goroutine observes it.
SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']['alloc_types']['snapshotTransferSec'] = 'GoInterface'
# (#92 2a-bis B4, 2026-12-18) the defragmentation's metrics are facts too (`finishDefrag`, `defragBlocking`,
# `defragNonBlocking` observe and set them): converted to the package's `histSpec`/`gaugeSetSpec`, persisted
for _x, _k, _t in [('defragSec', 'hist', 'histSpec'), ('defragBlockingSec', 'hist', 'histSpec'),
                   ('isDefragActive', 'gauge', 'gaugeSetSpec')]:
    SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']['before'][_x] = metric_steps_to(
        _x, _k, f'go_etcd_io.etcd.server.v3.storage.backend.{_t}')
SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']['finish'] = (
    ['ipersist HdefragSec', 'ipersist HdefragBlockingSec', 'ipersist HisDefragActive'] +
    SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']['finish'])
SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']['before']['snapshotTransferSec'] = metric_steps_to(
    'snapshotTransferSec', 'hist', 'go_etcd_io.etcd.server.v3.storage.backend.histSpec')
SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']['doc'] = SPECIAL['go_etcd_io.etcd.server.v3.storage.backend']['doc'].replace(
    """trust-boundary axioms `<X>_init`), `opaqueInitsOk` states the others.""",
    """trust-boundary axioms `<X>_init`), and so are (2026-11-19, until then `opaqueInitsOk`) the others,
`defragSec`, `defragBlockingSec` and the gauge `isDefragActive`; (2026-11-21) `snapshotTransferSec`'s
histogram, which `Snapshot`'s goroutine observes, is in the fact, and so is `minSnapshotWarningTimeout`,
the floor of its ticker's interval.""")
_more_metrics(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc'],
              [('sentBytes', 'counter'), ('receivedBytes', 'counter')])
SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.snap'] = newvars_cfg(_more_metrics(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers (2026-11-19; until then untranslated, `opaqueInitsOk`): `ErrNoDBSnapshot`
(`db.go`, an `errors.New` call) and the histograms of `metrics.go` (over prometheus's `NewHistogram`
and `ExponentialBuckets` specs); its untranslated `init` function, which the trust-boundary axiom
`initFuncsOk` says returns.'''),
    [(x, 'hist') for x in ['snapMarshallingSec', 'snapSaveSec', 'snapFsyncSec', 'snapDBSaveSec',
                           'snapDBFsyncSec']]), ['ErrNoDBSnapshot'])
SPECIAL['go_etcd_io.etcd.server.v3.storage'] = _more_metrics(dict(
    doc='''Its fact (`quotaInit`, `etcdserver/apply/Base.lean`; #89 step 9, 2026-12-10, `True` until then):
what `NewBackendQuota` reads of `quota.go`'s variables, the gauge `quotaBackendBytes` (read-only, its `Set`
returns), the strings `DefaultQuotaSize` and `maxQuotaSize` (read-only) and the `sync.Once`
`quotaLogOnce` (Perennial's `isOnce`, from `sync.init_Once` on the zero `Once`). Its initializer
initializes its imports, allocates its variables and runs their translated initializers (`quota.go`,
2026-11-19; until then untranslated, `opaqueInitsOk`): the gauge `quotaBackendBytes` (over prometheus's
`NewGauge` spec) and the strings `DefaultQuotaSize` and `maxQuotaSize` (`humanize.Bytes` of the constant
quotas, over its spec), and (#89 step 1, 2026-12-10) the zero `sync.Once` `quotaLogOnce`; and its
translated `init` function (`prometheus.MustRegister` of the gauge).''',
    imports=['Proof.github_com.dustin.go_humanize.Bytes'],
    finish=['ipersist HquotaBackendBytes', 'ipersist HDefaultQuotaSize', 'ipersist HmaxQuotaSize',
            'imod (_root_.Perennial.sync.init_Once _ iprop(True) iprop(True) ⊤) $$ [HquotaLogOnce] with #HOnce',
            '· iframe'] + FIN_PRE[:6] +
           ['imodintro', 'unfold go_etcd_io.etcd.server.v3.storage.quotaInit', 'iframe #'],
    alloc_types={'DefaultQuotaSize': 'GoString', 'maxQuotaSize': 'GoString',
                 'quotaLogOnce': '_root_.Perennial.sync.Once'},
    before={x: ['try wp_auto',
                f'wp_apply EtcdGrove.go_humanize.Bytes.wp_proof $$ {{Hd:github_com.dustin.go_humanize}} as %s{x} -',
                'try wp_auto'] for x in ['DefaultQuotaSize', 'maxQuotaSize']}),
    [('quotaBackendBytes', 'gauge')])


# (prove-smallinits, 2026-11-20) small `opaqueInitsOk`/`initFuncsOk` lists translated: their
# initializers are `errors.New` calls, map and slice literals, scalar literals and (txn) metric vectors.
SPECIAL['path'] = newvars_cfg(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates `ErrBadPattern` and runs
its translated initializer, an `errors.New` call (prove-smallinits, 2026-11-20; until then the
trust-boundary axiom `opaqueInitsOk`).'''), ['ErrBadPattern'])
# (#101 item 7, 2026-12-21) github.com/golang/protobuf v1.5.4's `proto`, from its model
# (models/golang-protobuf): every variable translated with its initializer
_V1 = 'github_com.golang.protobuf.proto'
_V1T = '_root_.Perennial.github_com.golang.protobuf.proto.TextMarshaler'
SPECIAL[_V1] = newvars_cfg(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers: six `errors.New` errors, the two default `TextMarshaler`s (struct literals),
five byte slices (`[]byte` of string constants) and `zeroBytes` (`make([]byte, 0, 0)`); its `sync.Map`
caches are zero (#101 item 7, 2026-12-21: the package is translated from its model, models/golang-protobuf).''',
    alloc_types={'zeroBytes': 'GoSlice', 'nan': 'GoSlice', 'negInf': 'GoSlice', 'posInf': 'GoSlice',
                 'endBraceNewline': 'GoSlice', 'newline': 'GoSlice',
                 'compactTextMarshaler': _V1T, 'defaultTextMarshaler': _V1T,
                 **{x: '_root_.Perennial.sync.Map' for x in ['extensionCache', 'messageTypeCache',
                    'numFilesCache', 'enumCache', 'fileCache', 'propertiesCache']}},
    before={'newline': ['try wp_auto', 'wp_apply wp_string_to_bytes go!"\\n" as %_ ⟨-, -⟩'],
            'endBraceNewline': ['try wp_auto', 'wp_apply wp_string_to_bytes go!"}\\n" as %_ ⟨-, -⟩'],
            'posInf': ['try wp_auto', 'wp_apply wp_string_to_bytes go!"inf" as %_ ⟨-, -⟩'],
            'negInf': ['try wp_auto', 'wp_apply wp_string_to_bytes go!"-inf" as %_ ⟨-, -⟩'],
            'nan': ['try wp_auto', 'wp_apply wp_string_to_bytes go!"nan" as %_ ⟨-, -⟩'],
            'zeroBytes': ['try wp_auto',
                          'wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 0) (by decide)) as %_ ⟨-, -, -⟩']}),
    ['ErrNil', 'ErrTooLarge', 'ErrInternalBadWireType', 'ErrMissingExtension', 'errNotExtendable', 'errBadUTF8'])
SPECIAL['github_com.xiang90.probing'] = newvars_cfg(dict(
    doc='''Its fact keeps `ErrNotFound` for `Remove`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers: `ErrNotFound`, `ErrExist` (`errors.New` calls) and `α` (a float
constant) (prove-smallinits, 2026-11-20; until then the trust-boundary axiom `opaqueInitsOk`).''',
    finish=['ipersist HErrNotFound'] + FIN_PRE + [
        'unfold github_com.xiang90.probing.proberInit', 'iexists _', 'iexact HErrNotFound'],
    alloc_types={'«α»': 'w64'}), ['ErrNotFound', 'ErrExist'])
_T = SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.txn']
_T['doc'] = _T['doc'].replace("`opaqueInitsOk` states its other untranslated\ninitializers run.",
    "Its histogram vectors `applySec` and\n`rangeSec` are translated too (`NewHistogramVec`'s spec; prove-smallinits, 2026-11-20, until then\n`opaqueInitsOk`).")
promvec(_T, 'applySec', 'Histogram', ['version', 'op', 'success'])
promvec(_T, 'rangeSec', 'Histogram', ['success'])
# (prove-etcdserver, 2026-11-20) the two vectors are in the fact (`txnInit`), for the observers
_T['finish'][0:0] = ['ipersist HapplySec', 'ipersist HrangeSec']
_T['doc'] = _T['doc'].replace("`opaqueInitsOk`).", "`opaqueInitsOk`), and in its fact with their label\nnames (prove-etcdserver, 2026-11-20: `metrics.go`'s observers, translated, read them).")

def map_lit_steps(h, K, V, kt, vt, n):
    """A map literal of `n` entries (`map[kt]vt{...}`, Lean types `K`, `V`): made (`%m<h> <h>`), then its
    entries inserted."""
    return ['try wp_auto',
            f'wp_apply (wp_map_make1 (K := {K}) (V := {V}) {kt} {vt}) as %m{h} {h}',
            'try wp_auto'] + [f'wp_apply (wp_mapInsert (K := {K}) (V := {V}) {kt}) $$ {h} as {h}', 'try wp_auto'] * n

_OC = 'go_opentelemetry_io.otel.codes'
SPECIAL[_OC] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variables and runs their translated
initializers, the map literals `codeToStr` and `strToCode` (prove-smallinits, 2026-11-20; until then
the trust-boundary axiom `opaqueInitsOk`).''',
    alloc_types={'codeToStr': 'Loc', 'strToCode': 'Loc'},
    before={'codeToStr': map_lit_steps('Hcs', 'w32', 'GoString', f'{_OC}.Code.ty', 'go.string', 3),
            'strToCode': map_lit_steps('Hsc', 'GoString', 'w32', 'go.string', f'{_OC}.Code.ty', 3)},
)
# (prove-otel-encoderid, 2026-11-25) otel's `attribute`: its `init` (the fork's `id := NewEncoderID();
# defaultEncoderID = id`, etc/goose.py's `module_forks`; until then `defaultEncoderID`'s initializer, the
# trust-boundary axiom `opaqueInitsOk`), through `NewEncoderID`'s proof on the freshly allocated counter
_OA = 'go_opentelemetry_io.otel.«attribute»'
_OAQ = _OA
SPECIAL[_OA] = dict(
    doc='''Its fact is `True`. Its initializer allocates `encoderIDCounter` and `defaultEncoderID`,
initializes its import (`sync/atomic`) and runs its translated `init` (prove-otel-encoderid,
2026-11-25: the fork's `id := NewEncoderID(); defaultEncoderID = id`, in place of `defaultEncoderID =
NewEncoderID()`, which goose's modelcheck refuses and was the trust-boundary axiom `opaqueInitsOk`):
`NewEncoderID`'s proof, on the counter at zero, returns the ID 1, which it stores.''',
    alloc_types={'encoderIDCounter': '_root_.Perennial.sync.atomic.Uint64',
                 'defaultEncoderID': f'{_OAQ}.EncoderID'},
    after={'init.«0»': [
        f'ihave Hc : _root_.Perennial.sync.atomic.ownUint64 (GF := GF) (globalAddr {_OAQ}.encoderIDCounter) (DFrac.own 1) (W64 0) $$ [HencoderIDCounter]',
        '· rw [_root_.Perennial.sync.atomic.ownUint64_unseal]',
        '  unfold _root_.Perennial.sync.atomic.ownUint64Def',
        "  have e : (zero_val _root_.Perennial.sync.atomic.Uint64) =",
        "      ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 0 } : _root_.Perennial.sync.atomic.Uint64) := rfl",
        '  rw [← e]; iexact HencoderIDCounter',
        'wp_apply (EtcdGrove.«attribute».NewEncoderID.wp_proof (hG := hG) (W64 0)) $$ [Hc] as -',
        '· iexact Hc',
        'try wp_auto']},
    imports=['Proof.go_opentelemetry_io.otel.attribute.NewEncoderID'],
)
# (phase7-inits, 2026-11-25, notes/phase7-endstate.md §4; the mechanism of phase 7 S2 core's
# `FromOutgoingContextRaw`, 2026-11-23, for every hook) grpc's `internal`: names only but its hook
# variables, which the translated `init`s of `metadata`, `codes` and grpc set and no translated code
# reads. Its fact (`internalInit`, `cache/v3/Base.lean`) is the hook cells' invariants
# (`grpc/internal/Hooks.lean`); a package initializer's store goes through them, lending its package state.
_GI = 'google_golang_org.grpc.internal'
_GI_ANY = ['SetDefaultBufferPool', 'SetBufferPoolingThresholdForTesting',
           'CanonicalString', 'AddGlobalDialOptions',
           'AddGlobalPerTargetDialOptions', 'JoinDialOptions', 'DisableGlobalDialOptions',
           'AcceptCompressors', 'GetServerCredentials', 'IsRegisteredMethod', 'ServerFromContext',
           'AddGlobalServerOptions', 'JoinServerOptions', 'XDSFilterWrapperOption',
           'RegisterClientHealthCheckListener']
_GI_FUNC = ['ClearGlobalDialOptions', 'ClearGlobalPerTargetDialOptions', 'ClearGlobalServerOptions',
            'HealthCheckFunc', 'BalancerUnregister', 'SnapshotMetricRegistryForTesting']
_GI_BASE = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal'


def hook_fact_steps():
    """`internal`'s fact, from the importer's facts (an `init` storing in its hooks)."""
    return [f'ihave #Hfi : ({_GI_BASE}.internalInit (hG := hG) : IProp GF) $$ []',
            '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.internal}']


def hook_store_steps(names):
    """A translated `init`'s stores in `internal`'s hooks `names`, in order."""
    out = []
    for n in names:
        assert n in _GI_ANY + _GI_FUNC, n
        kind, lst = ('Any', 'hooksAny') if n in _GI_ANY else ('Func', 'hooksFunc')
        out += ['try wp_auto',
                f'wp_apply (EtcdGrove.grpcInternal.wp_store_hook{kind} (hG := hG) _root_.Perennial.{_GI}.{n}',
                f'    (by unfold {_GI_BASE}.{lst}; mem_tac) _ _ _) $$ [Hfi Hown] as Hown',
                '· iframe Hown Hfi']
    return out + ['try wp_auto']


def _hook_alloc_steps(V, names):
    return [f'imod (EtcdGrove.grpcInternal.hookCell_alloc (hG := hG) (V := {V}) ⊤ _ _) $$ H{n} with #C{n}' for n in names]


SPECIAL[_GI] = dict(
    doc='''Its fact (`internalInit`, `cache/v3/Base.lean`): the invariants of its hook cells (`hookCell`),
which a package initializer holding its package state opens for a plain store (`grpc/internal/Hooks.lean`).
Its initializer allocates the hook variables that the translated `init`s of `metadata`, `codes` and grpc
set (`internal.go`, `experimental.go`: no initializers, so each holds `nil`) and puts each cell in its
invariant (phase7-inits, 2026-11-25); `FromOutgoingContextRaw`, which grpc's initializer also reads, in an
invariant of its own that says `metadata`'s `init` stored `metadata.fromOutgoingContextRaw` in it
(`fromOutRawInv`, `grpc/internal/FromOutRaw.lean`; phase 7 S2 core, 2026-11-23; W1, 2026-11-26); its
other variables with initializers are goose `[[skip]]`s (literals), the rest names only.''',
    alloc_types={'FromOutgoingContextRaw': 'GoInterface', **{n: 'GoInterface' for n in _GI_ANY},
                 **{n: 'GoFunc' for n in _GI_FUNC}},
    imports=['Proof.google_golang_org.grpc.internal.Hooks', 'Proof.google_golang_org.grpc.internal.FromOutRaw'],
    finish=_hook_alloc_steps('GoInterface', _GI_ANY) + _hook_alloc_steps('GoFunc', _GI_FUNC)
        + ['imod (EtcdGrove.grpcInternal.fromOutRaw_alloc (hG := hG) _) $$ HFromOutgoingContextRaw with #CFromOutRaw']
        # (#81 group D stage 3, 2026-12-03) `UserSetDefaultScheme` holds `false` for good (`NewClient` reads it)
        # and `KeepaliveMinServerPingTime` one second (`KeepaliveParams` reads it), `KeepaliveMinPingTime` ten
        # (`WithKeepaliveParams` reads it; 2026-12-28)
        + ['ipersist HUserSetDefaultScheme', 'ipersist HKeepaliveMinServerPingTime',
           'rw [show (W64 10 * W64 1000000000 : w64) = W64 10000000000 by decide]',
           'ipersist HKeepaliveMinPingTime']
        + FIN_PRE[:6] + ['try imodintro',
                         f'unfold {_GI_BASE}.internalInit {_GI_BASE}.hooksAny {_GI_BASE}.hooksFunc',
                         f'simp only [{_GI_BASE}.hookCells]', 'iframe #', 'try (imodintro; itrivial)'],
)
# (grpc-mem, 2026-11-26) grpc's `internal/mem` and `mem`, imported by grpc since its `baseCodec` names
# `mem.BufferSlice`: types only but what their initializers run, with the bodies (their `.toml`s)
_GIM = 'google_golang_org.grpc.internal.mem'
_GIMB = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.mem'
SPECIAL[_GIM] = dict(
    doc='''Its fact (`internalMemInit`, `cache/v3/Base.lean`; grpc-mem, 2026-11-26): `uintSize` holds `64` for
good (no translated code writes it; `newBinaryTiered` reads it), and `BufferPoolingThreshold` `1024`
(2026-12-03; only its test hook writes it; `mem.IsBelowBufferPoolingThreshold` reads it). Its initializer allocates
`BufferPoolingThreshold` and `uintSize`, initializes its imports, runs their translated initializers (the
constants `1 << 10` and `bits.UintSize`) and its translated `init` function, which stores a closure in
`internal.SetBufferPoolingThresholdForTesting`, through `internal`'s invariants (`grpc/internal/Hooks.lean`).''',
    alloc_types={'BufferPoolingThreshold': 'w64', 'uintSize': 'w64'},
    imports=['Proof.google_golang_org.grpc.internal.Hooks'],
    after={'init.«0»': hook_fact_steps() + hook_store_steps(['SetBufferPoolingThresholdForTesting'])},
    finish=['ipersist HuintSize', 'ipersist HBufferPoolingThreshold'] + FIN_PRE[:6] + [
        'try imodintro', f'unfold {_GIMB}.internalMemInit', 'iframe #'],
)
_GMEM = 'google_golang_org.grpc.mem'
# `mem.NewBinaryTieredBufferPool`'s proof, linked over `internal/mem`'s and Perennial's results
_GMEM_POOL = ('(EtcdGrove.grpc.mem.NewBinaryTieredBufferPool.wp_proof (hG := hG)\n'
              '      (EtcdGrove.grpc.internal.mem.NewBinaryTieredBufferPool.wp_proof (hG := hG)\n'
              '        (EtcdGrove.grpc.internal.mem.newBinaryTiered.wp_proof (hG := hG)\n'
              '          EtcdGrove.grpc.internal.mem.compactExponents.wp_proof _root_.Perennial.slices.wp_Repeat)\n'
              '        EtcdGrove.grpc.internal.mem.newSizedBufferPool.wp_proof\n'
              '        EtcdGrove.grpc.internal.mem.sizedBufferPool__Get.wp_proof\n'
              '        EtcdGrove.grpc.internal.mem.sizedBufferPool__Put.wp_proof\n'
              '        EtcdGrove.grpc.internal.mem.SimpleBufferPool__Put.wp_proof)\n'
              '      (EtcdGrove.grpc.internal.mem.BinaryTieredBufferPool__Get.wp_proof\n'
              '        EtcdGrove.grpc.internal.mem.BinaryTieredBufferPool__poolForGet.wp_proof)\n'
              '      (EtcdGrove.grpc.internal.mem.BinaryTieredBufferPool__Put.wp_proof\n'
              '        (EtcdGrove.grpc.internal.mem.BinaryTieredBufferPool__poolForPut.wp_proof\n'
              '          EtcdGrove.grpc.internal.mem.NopBufferPool__Get.wp_proof\n'
              '          EtcdGrove.grpc.internal.mem.NopBufferPool__Put.wp_proof)))')
SPECIAL[_GMEM] = dict(
    doc='''Its fact (`memInit`, `cache/v3/Base.lean`; grpc-mem, 2026-12-03, `True` until then): `bufferObjectPool`
is a `sync.Pool` of owned `*buffer`s, whose `New` (`new(buffer)`) needs nothing; and (#81 K-a1, 2026-12-04)
`defaultBufferPool` holds the default pool for good (`isPoolUpTo` at `fallbackMax`: the cell persisted after
`init`'s store; its only other writer, the closure stored in the write-only hook `internal.SetDefaultBufferPool`,
no proof can call). Its initializer allocates
`defaultBufferPoolSizeExponents`, `defaultBufferPool` and `bufferObjectPool`, initializes its imports, runs
the translated initializers of the first and the third (grpc-mem, 2026-11-26: a slice literal of the exponents
`8, 12, 14, 15, 20`; a `sync.Pool` literal of a function literal) and its translated `init` function
(`buffer_pool.go:52`), which builds the default pool (`NewBinaryTieredBufferPool`, proved over `internal/mem`'s
translation: no error, every exponent being at most `62`, so no panic; a pool serving sizes up to `fallbackMax`,
its fallback's `SimpleBufferPool.Get` being proved, 2026-12-03), stores it in `defaultBufferPool`
and stores a closure in `internal.SetDefaultBufferPool`, through `internal`'s invariants
(`grpc/internal/Hooks.lean`).''',
    alloc_types={'defaultBufferPoolSizeExponents': 'GoSlice', 'defaultBufferPool': 'GoInterface',
                 'bufferObjectPool': '_root_.Perennial.sync.Pool'},
    before={'defaultBufferPoolSizeExponents': [
        'try wp_auto',
        'wp_apply (wp_slice_literal (V := w8) (l := [W8 8, W8 12, W8 14, W8 15, W8 20])); isplitr;'
        ' (· ipureintro; rfl); iintro %sExp ⟨SExp, -⟩',
        'try wp_auto'],
        # a `sync.Pool` literal of a function literal (built, not called)
        'bufferObjectPool': ['try wp_auto', 'wp_func_lits', 'try wp_auto']},
    imports=['Proof.google_golang_org.grpc.internal.Hooks', 'Proof.google_golang_org.grpc.mem.NewBinaryTieredBufferPool',
             'Proof.google_golang_org.grpc.internal.mem.NewBinaryTieredBufferPool',
             'Proof.google_golang_org.grpc.internal.mem.newBinaryTiered',
             'Proof.google_golang_org.grpc.internal.mem.compactExponents',
             'Proof.google_golang_org.grpc.internal.mem.newSizedBufferPool',
             'Proof.google_golang_org.grpc.internal.mem.sizedBufferPool__Get',
             'Proof.google_golang_org.grpc.internal.mem.sizedBufferPool__Put',
             'Proof.google_golang_org.grpc.internal.mem.SimpleBufferPool__Put',
             'Proof.google_golang_org.grpc.internal.mem.SimpleBufferPool__Get',
             'Proof.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__Get',
             'Proof.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__poolForGet',
             'Proof.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__Put',
             'Proof.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__poolForPut',
             'Proof.google_golang_org.grpc.internal.mem.NopBufferPool__Get',
             'Proof.google_golang_org.grpc.internal.mem.NopBufferPool__Put', 'Perennial.Proof.slices.Link',
             'Proof.google_golang_org.grpc.mem.BufDefs'],
    after={'init.«0»': ['try wp_auto',
                        f'wp_apply {_GMEM_POOL} _ [W8 8, W8 12, W8 14, W8 15, W8 20] EtcdGrove.grpc.internal.mem.fallbackMax'
                        ' (by decide) (by decide) (Or.inr ⟨Int.le_refl _,'
                        ' EtcdGrove.grpc.internal.mem.SimpleBufferPool__Get.wp_proof⟩) $$ [SExp] as %lpool #Hdpool',
                        '· iframe SExp; try iexact {Hd:google_golang_org.grpc.internal.mem}',
                        'try wp_auto'] + hook_fact_steps() + hook_store_steps(['SetDefaultBufferPool'])},
    # (grpc-mem, 2026-12-03) the fact: `bufferObjectPool`'s `isPool`, its `New` returning an owned `*buffer`
    finish=['imod (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.init_Pool_pure _ _ iprop(True) _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.bufObj ⊤) $$ [HbufferObjectPool] with #Hbop',
            '· iframe HbufferObjectPool',
            '  isplitl []',
            '  · iapply sync.newSpec_of_true',
            '    iright',
            '    wp_start',
            '    wp_auto',
            '    wp_apply (IntoValTyped.wp_alloc (V := _root_.Perennial.google_golang_org.grpc.mem.buffer)'
            ' (t := _root_.Perennial.google_golang_org.grpc.mem.buffer.ty) _) as %lb Hlb',
            '    try wp_auto',
            '    iapply HΦ',
            '    unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.bufObj',
            '    iexists _, _',
            '    iframe',
            '    ipureintro; rfl',
            '  · ipureintro; rfl',
            # (#81 K-a1, 2026-12-04) `defaultBufferPool` holds the default pool for good
            'ipersist HdefaultBufferPool'] + FIN_PRE[:6] + [
            'try imodintro', 'unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.mem.memInit',
            'isplitl []',
            '· iexists _', '  iframe Hbop', '  ipureintro', '  intro h; cases h',
            '· iexists _', '  iframe HdefaultBufferPool',
            '  iapply (EtcdGrove.grpc.mem.isBufferPool_iff_defaultPoolOk _).1',
            '  unfold EtcdGrove.grpc.mem.isBufferPool', '  iexact Hdpool'],
)
_GC = 'google_golang_org.grpc.codes'
SPECIAL[_GC] = dict(
    doc='''Its fact is `True`. Its initializer allocates `strToCode`, initializes its import (grpc's
`internal`), runs its translated initializer, a map literal (prove-smallinits, 2026-11-20; until then the
trust-boundary axiom `opaqueInitsOk`), and its translated `init` function (phase7-inits, 2026-11-25; until
then the trust-boundary axiom `initFuncsOk`), which stores `canonicalString`, converted to `any`, in
`internal.CanonicalString`, another package's variable: through `internal`'s invariants, lending the
initializer's package state (`grpc/internal/Hooks.lean`, `wp_store_hookAny`).''',
    alloc_types={'strToCode': 'Loc'},
    before={'strToCode': map_lit_steps('Hsc', 'GoString', 'w32', 'go.string', f'{_GC}.Code.ty', 17)},
    imports=['Proof.google_golang_org.grpc.internal.Hooks'],
    after={'init.«0»': hook_fact_steps() + hook_store_steps(['CanonicalString'])},
)
# (phase 7 S2 core, 2026-11-23) grpc's `internal/grpcutil`: `RegisteredCompressorNames`'s cell, nil for good
SPECIAL['google_golang_org.grpc.internal.grpcutil'] = dict(
    doc='''Its fact (`grpcutilInit`, `cache/v3/Base.lean`): `RegisteredCompressorNames` holds the nil slice
for good. Its initializer allocates it (`var RegisteredCompressorNames []string`, `compressor.go`, no
initializer: nil) and initializes its imports. Only `encoding.RegisterCompressor` writes it, which no
translated code calls (compression is outside the grpc model); a program that does gets no proof: it
would need the cell, which `finish` makes persistent.''',
    alloc_types={'RegisteredCompressorNames': 'GoSlice'},
    finish=['ipersist HRegisteredCompressorNames'] + FIN_PRE[:6],
)
_GM = 'google_golang_org.grpc.metadata'
SPECIAL[_GM] = dict(
    doc='''Its fact (`metadataInit`, `cache/v3/Base.lean`; phase 7 S2 core, 2026-11-23, until then `True`):
its `init` has stored `fromOutgoingContextRaw` in `internal.FromOutgoingContextRaw` for good (the counter of
`internal`'s invariant past `0`). Its initializer allocates `loggableMetadataKeys`, initializes its imports,
runs its variable's translated initializer, a map literal of the keys `MD.String` prints (prove-grpcext,
2026-11-20; until then the trust-boundary axiom `opaqueInitsOk`), and its translated `init` function
(phase 7 S2 core, 2026-11-23; until then the trust-boundary axiom `initFuncsOk`), which stores
`fromOutgoingContextRaw`, converted to `any`, in `internal.FromOutgoingContextRaw`, another package's
variable: through `internal`'s invariant, lending the initializer's package state
(`grpc/internal/FromOutRaw.lean`, `wp_store_fromOutRaw`).''',
    alloc_types={'loggableMetadataKeys': 'Loc'},
    before={'loggableMetadataKeys': map_lit_steps('Hlk', 'GoString', 'Bool', 'go.string', 'go.bool', 10)},
    imports=['Proof.google_golang_org.grpc.internal.FromOutRaw'],
    # (phase 7 S2 core) `init()` (`metadata.go:33`): the store through `internal`'s invariant
    after={'init.«0»': [
        'ihave #Hfi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit (hG := hG) : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.internal}',
        'wp_apply (EtcdGrove.grpcInternal.wp_store_fromOutRaw (hG := hG) _ _) $$ [Hfi Hown] as ⟨Hown, #Hfact⟩',
        '· iframe Hown Hfi',
        'try wp_auto']},
    finish=FIN_PRE[:6],
)
# (phase7-inits, 2026-11-25) grpc's three `init`s translated (until then `initFuncsOk`): their stores of
# function values and closures in `internal`'s hooks, and the slices their closures append to
# (`globalDialOptions`, `globalPerTargetDialOptions`, `globalServerOptions`: no initializers, allocated)
_G = SPECIAL['google_golang_org.grpc']
# (W1, 2026-11-26: matched from `which the` on, since phase 7 S2 core's replacements above reflow the
# text before it)
_G['doc'] = _G['doc'].replace('''which the
trust-boundary axiom `opaqueInitsOk` says run without panicking, and its untranslated `init`
functions, which the trust-boundary axiom `initFuncsOk` says return.''', '''which the
trust-boundary axiom `opaqueInitsOk` says run without panicking, and its three translated `init`
functions (`dialoptions.go`, `rpc_util.go`, `server.go`; phase7-inits, 2026-11-25, until then the
trust-boundary axiom `initFuncsOk`), which store function values and closures in `internal`'s hook
variables, through `internal`'s invariants (`grpc/internal/Hooks.lean`); it allocates the slices the
closures append to (`globalDialOptions`, `globalPerTargetDialOptions`, `globalServerOptions`).''')
assert 'phase7-inits' in _G['doc']
_G.setdefault('alloc_types', {}).update({'globalDialOptions': 'GoSlice', 'globalPerTargetDialOptions': 'GoSlice',
                                         'globalServerOptions': 'GoSlice'})
_G.setdefault('imports', []).append('Proof.google_golang_org.grpc.internal.Hooks')
_G.setdefault('after', {}).update({
    'init.«0»': hook_fact_steps() + hook_store_steps(
        ['AddGlobalDialOptions', 'ClearGlobalDialOptions', 'AddGlobalPerTargetDialOptions',
         'ClearGlobalPerTargetDialOptions', 'JoinDialOptions', 'DisableGlobalDialOptions']),
    'init.«1»': hook_fact_steps() + hook_store_steps(['AcceptCompressors']),
    'init.«2»': hook_fact_steps() + hook_store_steps(
        ['GetServerCredentials', 'IsRegisteredMethod', 'ServerFromContext', 'AddGlobalServerOptions',
         'ClearGlobalServerOptions', 'JoinServerOptions', 'XDSFilterWrapperOption']),
})
_GL = 'google_golang_org.grpc.grpclog'
SPECIAL[_GL] = dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates `cache` and runs its
translated initializer, an empty map literal (prove-grpcext, 2026-11-20; until then the trust-boundary
axiom `opaqueInitsOk`), and its untranslated `init` function (`SetLoggerV2(newLoggerV2())`), which the
trust-boundary axiom `initFuncsOk` says returns.''',
    alloc_types={'cache': 'Loc'},
    before={'cache': map_lit_steps('Hc', 'GoString', 'Loc', 'go.string',
        f'(go.GoType.PointerType {_GL}.componentData.ty)', 0)},
)
# (phase7-inits batch 2, 2026-11-25) `grpclog`'s fact: `cache`'s map in an init-time invariant, for
# `Component` (translated), which the `logger`s of grpc, `credentials`, `health` and `connectivity` call
_GLB = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog'
SPECIAL[_GL]['doc'] = '''Its fact (`grpclogInit`, `cache/v3/Base.lean`; phase7-inits batch 2, 2026-11-25, until then
`True`): `cache` holds a map for good, whose contents are in an init-time invariant (`initInv`), for
`Component`, which package initializers call (`Spec/google_golang_org/grpc/grpclog/Component.lean`). Its
initializer initializes its imports, allocates `cache` and runs its translated initializer, an empty map
literal (prove-grpcext, 2026-11-20; until then the trust-boundary axiom `opaqueInitsOk`), and its
trusted `init` function (`SetLoggerV2(newLoggerV2())`), whose model is an `opaque` body,
`init.«0».impl` (`TrustedCode/google_golang_org/grpc/grpclog.lean`), which the trust-boundary axiom
`init_0_implOk` says returns (etcd-grove#94, 2026-12-15; until then the init was names-only and the
axiom `initFuncsOk` was about the table entry `@! init.«0»`, which every semantics instance was free
to bind).'''
# (#94, 2026-12-15; prototyped on p2-opaqueimpl) the `init`'s body opaque and instance-independent,
# pinned by goose's `Assumptions` (`init.«0»_unfold`), the axiom about the body, with its witness
opaque_initfn_cfg(SPECIAL[_GL], _GL, '`SetLoggerV2(newLoggerV2())`',
    '''Go runs it at program start, and etcd starts, so it returns without panicking (`newLoggerV2` reads three
environment variables and builds a logger; `SetLoggerV2` stores it in `grpclog/internal`'s logger variables,
write-only hook cells: `grpclogInternalInit`).''')
SPECIAL[_GL]['imports'] = ['Proof.google_golang_org.grpc.internal.Hooks']
SPECIAL[_GL]['finish'] = [
    'ipersist Hcache',
    f'imod (EtcdGrove.grpcInternal.initInv_alloc (hG := hG) {_GLB}.cacheN ⊤ iprop(∃ M : GMap GoString Loc, (mHc ↦$ M : IProp GF))) $$ [Hc] with ⟨%γC, #HC⟩',
    '· inext; iexists _; iexact Hc'] + FIN_PRE[:6] + [
    'try imodintro', f'unfold {_GLB}.grpclogInit', 'iexists mHc, γC', 'iframe #']


def logger_steps():
    """A `logger`'s translated initializer, `grpclog.Component(name)`: through `Component`'s proof."""
    return ['try wp_auto',
            'wp_apply (EtcdGrove.grpclog.Component.wp_proof (hG := hG) _ _ _) $$ [Hown] as %llogger ⟨Hown, -⟩',
            '· iframe Hown; try iexact {Hd:google_golang_org.grpc.grpclog}',
            'try wp_auto']


_LOGGER_DOC = '''runs its translated initializer of `logger`, `grpclog.Component(...)` (phase7-inits batch 2,
2026-11-25, until then the trust-boundary axiom `opaqueInitsOk`; `Component`'s proof, through
`grpclog`'s fact)'''
for _p in ['google_golang_org.grpc', 'google_golang_org.grpc.credentials', 'google_golang_org.grpc.health',
           'google_golang_org.grpc.connectivity', 'google_golang_org.grpc.balancer']:
    _c = SPECIAL.setdefault(_p, {})
    _c.setdefault('alloc_types', {})['logger'] = 'GoInterface'
    _c.setdefault('before', {})['logger'] = logger_steps()
    _c.setdefault('imports', []).append('Proof.google_golang_org.grpc.grpclog.Component')
    if 'doc' in _c:
        _c['doc'] = _c['doc'].rstrip('.') + '; it ' + _LOGGER_DOC + '.'
# (#81 nc, 2026-12-03) grpc's fact gains its `logger` cell, read-only for good: a `*componentData`
# (`Component`'s result; nothing writes `logger` after its initializer), which `NewClient` reads
# (`logger.Infof`, a no-op in the grpc model: `models/grpc/grpclog/component.go`)
_G = SPECIAL['google_golang_org.grpc']
_G['before']['logger'] = [x.replace('as %llogger ⟨Hown, -⟩', 'as %llogger ⟨Hown, %Hllogger⟩')
                          for x in _G['before']['logger']]
assert any('%Hllogger' in x for x in _G['before']['logger'])
_i = _G['finish'].index('iframe Hreg')
_G['finish'][_i + 1:_i + 1] = ['isplitl [Hlogger]',
                               '· obtain ⟨plogger, Hpl⟩ := Hllogger',
                               '  rw [Hpl]; iexists plogger; iexact Hlogger']
_j = _G['finish'].index('ipersist HEnableTracing')
_G['finish'][_j + 1:_j + 1] = ['ipersist Hlogger']
_G['doc'] = _G['doc'].replace('''`resolver`'s registry is frozen''', '''(#81 nc, 2026-12-03) `logger` holds a
`*componentData` (`Component`'s result), read-only for good; `resolver`'s registry is frozen''')
assert '(#81 nc, 2026-12-03) `logger`' in _G['doc']
# (grpc-model, 2026-12-02, #81 G0, decision (i) of 7361614500) grpc's `internal/binarylog`, names only, its
# two init axioms INTERIM; (env80, 2026-12-02, #80 + binarylog (d), decision R1) its initializer translated
# with its bodies and proved on the path where the environment does not set `GRPC_BINARY_LOG_FILTER`
# (`hbinlog`, `binlog_fix`): `init` proved, `initFuncsOk` retired, `opaqueInitsOk` narrowed to seven: the four
# constant `regexp.MustCompile` patterns and the three variables whose types name the untranslated
# `grpc_binarylog_v1` (`MdToMetadataProto`, `AddrToProto`, `DefaultSink`; retired with #37's route)
# (Code/google_golang_org/grpc/internal/binarylog.toml)
SPECIAL['google_golang_org.grpc.internal.binarylog'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its translated variables, initializes its imports
(`fmt`, `os`, `grpclog`, `errors`, `regexp`, `strconv`, `strings`), runs its variables' initializers --
`grpclogLogger = grpclog.Component("binarylog")` (`Component`'s proof), the trusted ones, each an `opaque`
body with its trust-boundary axiom `X_initOk` (the four constant `regexp.MustCompile` patterns, the
test-only function values `MdToMetadataProto`, `AddrToProto`, and `DefaultSink = &noopSink{}`, whose types
name the untranslated `grpc_binarylog_v1`; etcd-grove#94, 2026-12-15, until then names-only and one axiom
`opaqueInitsOk`), `AllLogger = NewLoggerFromConfigString("*")` -- and its `init` (`binLogger =
NewLoggerFromConfigString(os.Getenv("GRPC_BINARY_LOG_FILTER"))`), on the path where the process's
environment does not set the variable (`hbinlog`: `os.Getenv` returns `""`, so no binary logger, `nil`;
env80, 2026-12-02, #80 + binarylog (d); until then names only, its `init` the trust-boundary axiom
`initFuncsOk`).''',
    alloc_types={'grpclogLogger': 'GoInterface', 'binLogger': 'GoInterface', 'AllLogger': 'GoInterface'},
    imports=['Proof.google_golang_org.grpc.grpclog.Component', 'Proof.os.GetenvLinked', 'Proof.os.PkgInit',
             'Proof.google_golang_org.grpc.internal.binarylog.NewLoggerFromConfigStringLinked'],
    vars=['[ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]'],
    before={'grpclogLogger': logger_steps(),
            'AllLogger': ['try wp_auto',
                          'wp_apply (EtcdGrove.binarylog.NewLoggerFromConfigString.wp_linked go!"*" (Or.inr rfl)) $$ [{Hd:strings}] as %lAll -',
                          'try wp_auto']},
    after={'init.«0»': ['ihave #Htl := _root_.Perennial.os.testlog_of_isPkgInit $$ {Hd:os}',
                        'wp_apply EtcdGrove.os.Getenv.wp_linked $$ [$Htl]',
                        'rw [hbinlog]',
                        'try wp_auto',
                        'wp_apply (EtcdGrove.binarylog.NewLoggerFromConfigString.wp_linked go!"" (Or.inl rfl)) $$ [{Hd:strings}] as %lNil -',
                        'try wp_auto']},
)

# (etcd-grove#94, 2026-12-15) its seven untranslated variable initializers trusted, `opaque` bodies
# (TrustedCode/google_golang_org/grpc/internal/binarylog.lean), each with its axiom and witness (until
# then one axiom, `opaqueInitsOk`, narrowed by env80 from nine to these seven, decision R1 of #81
# 7361614500; the three test/sink ones are retired when `grpc_binarylog_v1` is translated, #37's route)
_BL = SPECIAL['google_golang_org.grpc.internal.binarylog']
for _x, _what in [('MdToMetadataProto', '`MdToMetadataProto = mdToMetadataProto`, `binarylog_testutil.go`'),
                  ('AddrToProto', '`AddrToProto = addrToProto`, `binarylog_testutil.go`')]:
    opaque_varinit_cfg(_BL, 'google_golang_org.grpc.internal.binarylog', _x, _what,
                       '''It stores a top-level function value (a test-only export) into the variable:
it cannot panic, and the variable is not allocated, so it changes nothing a proof owns.''')
for _x, _pat in [('longMethodConfigRegexp', r'^([\w./]+)/((?:\w+)|[*])(.+)?$'),
                 ('headerConfigRegexp', r'^{h(?::(\d+))?}$'),
                 ('messageConfigRegexp', r'^{m(?::(\d+))?}$'),
                 ('headerMessageConfigRegexp', r'^{h(?::(\d+))?;m(?::(\d+))?}$')]:
    opaque_varinit_cfg(_BL, 'google_golang_org.grpc.internal.binarylog', _x,
                       f'`{_x} = regexp.MustCompile({_x}Str)`, `env_config.go`, the constant `` {_pat} ``',
                       '''`MustCompile` panics only if its pattern does not compile, and this constant
compiles (Go's `regexp.Compile` returns no error; Go runs it at every start of a program importing grpc,
whatever its environment); it allocates the compiled `*Regexp` and stores it into the variable, which is
not allocated here (every load of it is stuck: the translated `parseHeaderMessageLengthConfig` loads the
three `{h..}`/`{m..}` patterns, on a path no proof takes), so it changes nothing a proof owns.''')
opaque_varinit_cfg(_BL, 'google_golang_org.grpc.internal.binarylog', 'DefaultSink',
                   '`DefaultSink Sink = &noopSink{}`, `sink.go`',
                   '''It allocates an empty struct and stores the interface value into the variable: it
cannot panic, and the variable is not allocated, so it changes nothing a proof owns.''')

SPECIAL['google_golang_org.grpc.credentials']['doc'] = '''Its fact is `True`. Its initializer initializes its
imports, allocates `logger` and ''' + _LOGGER_DOC + '.'
SPECIAL['google_golang_org.grpc.balancer']['doc'] = '''Its fact is `True`. Its initializer initializes its
imports (`grpclog`, grpc's `internal`), allocates `logger`, ''' + _LOGGER_DOC + ''', and runs its translated
`init` (`balancer.go:77`), which stores `unregisterForTesting` in `internal.BalancerUnregister`, through
`internal`'s invariants (`grpc/internal/Hooks.lean`).'''
SPECIAL['google_golang_org.grpc.balancer']['imports'].append('Proof.google_golang_org.grpc.internal.Hooks')
SPECIAL['google_golang_org.grpc.balancer']['after'] = {
    'init.«0»': hook_fact_steps() + hook_store_steps(['BalancerUnregister'])}
# (grpc-model M2, 2026-12-02) `experimental/stats`, imported by `resolver` since `resolver.BuildOptions`
# (built on the dial path) names `stats.MetricsRecorder`: types only but `logger` and its `init`
# (`metricregistry.go:29`), which stores `snapshotMetricsRegistryForTesting` in
# `internal.SnapshotMetricRegistryForTesting`; as `balancer`
_GES = SPECIAL.setdefault('google_golang_org.grpc.experimental.stats', {})
_GES.setdefault('alloc_types', {})['logger'] = 'GoInterface'
_GES.setdefault('before', {})['logger'] = logger_steps()
_GES['imports'] = ['Proof.google_golang_org.grpc.grpclog.Component', 'Proof.google_golang_org.grpc.internal.Hooks']
_GES['doc'] = '''Its fact is `True`. Its initializer initializes its imports (`grpclog`, grpc's `internal`,
grpc's `stats`), allocates `logger`, ''' + _LOGGER_DOC + ''', and runs its translated `init`
(`metricregistry.go:29`, grpc-model M2, 2026-12-02), which stores `snapshotMetricsRegistryForTesting` in
`internal.SnapshotMetricRegistryForTesting`, through `internal`'s invariants (`grpc/internal/Hooks.lean`).'''
_GES['after'] = {'init.«0»': hook_fact_steps() + hook_store_steps(['SnapshotMetricRegistryForTesting'])}
SPECIAL['google_golang_org.grpc.connectivity']['doc'] = '''Its fact is `True`. Its initializer initializes its
import (`grpclog`), allocates `logger` and ''' + _LOGGER_DOC + '.'
# `health`: its `logger` and its two `init`s (until then `initFuncsOk`): `client.go`'s stores
# `clientHealthCheck` in `internal.HealthCheckFunc`; `producer.go`'s sets `producerBuilderSingleton` (its
# own variable) and stores `registerClientSideHealthCheckListener` in `internal.RegisterClientHealthCheckListener`
_GH = SPECIAL['google_golang_org.grpc.health']
_GH['doc'] = '''Its fact is `True`. Its initializer initializes its imports, allocates `logger` and
`producerBuilderSingleton`, ''' + _LOGGER_DOC + ''', and runs its two translated `init`s (phase7-inits
batch 2, 2026-11-25; until then the trust-boundary axiom `initFuncsOk`): `client.go`'s stores
`clientHealthCheck` in `internal.HealthCheckFunc` and `producer.go`'s sets `producerBuilderSingleton` to a
new `producerBuilder` and stores `registerClientSideHealthCheckListener` in
`internal.RegisterClientHealthCheckListener`, both through `internal`'s invariants (`grpc/internal/Hooks.lean`).'''
_GH['alloc_types']['producerBuilderSingleton'] = 'Loc'
_GH['imports'].append('Proof.google_golang_org.grpc.internal.Hooks')
_GH.setdefault('after', {}).update({
    'init.«0»': hook_fact_steps() + hook_store_steps(['HealthCheckFunc']),
    'init.«1»': hook_fact_steps() + ['try wp_auto'] + hook_store_steps(['RegisterClientHealthCheckListener']),
})
# (prove-http3, 2026-11-21) net/textproto: `CanonicalMIMEHeaderKey`'s interned keys
_TP = 'net.textproto'
def _tp_lit(x, n):
    return ['try wp_auto', f'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %s{x} ⟨S{x}, -⟩', 'try wp_auto'] if n else \
        ['try wp_auto', f'wp_apply wp_string_to_bytes _ as %s{x} ⟨S{x}, -⟩', 'try wp_auto']
SPECIAL[_TP] = dict(
    doc='''Its fact (`textprotoInit`, `Proof/net/textproto/Base.lean`; prove-http3, 2026-11-21):
`commonHeaderOnce` is the `sync.Once` of `initCommonHeader`, whose action owns the variable
`commonHeader`. Its initializer allocates its variables, initializes its imports and runs their
translated initializers: `errMessageTooLarge = errors.New(...)` (Perennial's `errors.wp_New`) and the
byte slices `colon`, `nl`, `crnl`, `dotcrnl`; the zero `commonHeaderOnce` and the variable
`commonHeader` then make the `Once` (Perennial's `sync.init_Once`).''',
    alloc_types={'errMessageTooLarge': 'GoInterface', 'colon': 'GoSlice', 'nl': 'GoSlice',
                 'commonHeader': 'Loc', 'commonHeaderOnce': '_root_.Perennial.sync.Once',
                 'crnl': 'GoSlice', 'dotcrnl': 'GoSlice'},
    before={'$end': ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New as %xE -']
            + _tp_lit('colon', False) + _tp_lit('nl', False) + _tp_lit('crnl', True)
            + _tp_lit('dotcrnl', True) + [
            'ihave HP : (net.textproto.commonHeaderVar : IProp GF) $$ [HcommonHeader]',
            '· unfold net.textproto.commonHeaderVar; iexists _; iexact HcommonHeader',
            'imod (_root_.Perennial.sync.init_Once _ _ net.textproto.commonHeaderOk ⊤) $$ [HcommonHeaderOnce HP] with #HOnce',
            '· iframe',
            'try wp_auto']},
    finish=FIN_PRE[:6] + ['imodintro', 'unfold net.textproto.textprotoInit net.textproto.textprotoInitLC',
                          'iexact HOnce'],
)
_OP = 'go_opentelemetry_io.otel.propagation'
SPECIAL[_OP] = dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers (prove-misc, 2026-11-20): the interface assertions (`var _
TextMapCarrier = MapCarrier{}`, ...) and `versionPart = fmt.Sprintf("%.2X", supportedVersion)`
(Perennial's `fmt.wp_Sprintf` of the real `Sprintf`, `fmt-stage15`'s `%.P`: some string, no panic).''',
    alloc_types={'versionPart': 'GoString', 'handleExtractErrOnce': '_root_.Perennial.sync.Once'},
    before={'versionPart': [
        'try wp_auto',
        'wp_apply (wp_map_make1 (K := GoString) (V := GoString) go.string go.string) as %mmc -',
        'try wp_auto',
        'wp_apply (wp_map_make1 (K := GoString) (V := GoSlice) go.string (go.GoType.SliceType go.string)) as %mhc1 -',
        'try wp_auto',
        'wp_apply (wp_map_make1 (K := GoString) (V := GoSlice) go.string (go.GoType.SliceType go.string)) as %mhc2 -',
        'try wp_auto',
        'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %svp ⟨Svp, -⟩',
        'try wp_auto',
        'wp_apply EtcdGrove.fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%.2X" '
        '[.prec 2 _root_.Perennial.fmt.verb_X] _ _ _ _ (by fmt_encode) (by fmt_fits) '
        '(.int _ _ _ _ (.int _) .nil) $$ [$Svp] as %rvp -',
        'try wp_auto']},
    imports=['Proof.fmt.SprintfPure'],
)
_ZC = 'go_uber_org.zap.zapcore'
_ZCL = f'{_ZC}.Level.ty'
_ZCC = '_root_.Perennial.go_uber_org.zap.internal.color.Color.ty'
def _zc_pool(h):
    return ['try wp_auto', 'rw [recv_eq_func_mk BAnon BAnon]',
            f'wp_apply (EtcdGrove.zap.internal.pool.New.wp_proof (GF := GF) (hG := hG) _) as %{h} -',
            'try wp_auto']
# (zap-z2, 2026-11-23) `_cePool`: the pool `New` returns becomes an `isPool` of owned entries (zapcore's fact)
_zc_ce_pool = ['try wp_auto', 'rw [recv_eq_func_mk BAnon BAnon]',
    'wp_apply (EtcdGrove.zap.internal.pool.New.wp_proof (GF := GF) (hG := hG) _) as %pce Hpce',
    'imod (EtcdGrove.zap.internal.pool.ownPool_init _ pce _ EtcdGrove.zapcore.pooledEntry ⊤) $$ [$Hpce] with #Hpce',
    '· unfold EtcdGrove.zap.internal.pool.fnSpec',
    '  imodintro',
    '  iintro %Φ - HΦ',
    '  wp_auto',
    '  wp_apply wp_slice_make2 (V := GoInterface) as %sc ⟨Hsc, Hscap⟩',
    '  · ipureintro',
    '    word',
    '  iapply HΦ',
    '  unfold EtcdGrove.zapcore.pooledEntry',
    '  iexists _',
    '  iframe',
    '  iexists []',
    '  iapply ownSlice_nil',
    'try wp_auto']
SPECIAL[_ZC] = newvars_cfg(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers and its translated `init` (prove-misc, 2026-11-20; until then the
trust-boundary axioms `opaqueInitsOk` and `initFuncsOk`): the pools (`pool.New`, proved), the interface
assertions, `nullLiteralBytes`, `errUnmarshalNilLevel` (`errors.New`), the level colors (a map literal)
and their two string maps, which `init` (`level_strings.go`) fills: each level's color formatted
around its name (`color.Add`, `fmt.Sprintf`; `Level.String`/`CapitalString` of the map's levels).''',
    alloc_types={'DefaultClock': f'{_ZC}.systemClock', '_sliceEncoderPool': 'Loc', '_cePool': 'Loc',
                 '_errArrayElemPool': 'Loc', '_jsonPool': 'Loc', 'nullLiteralBytes': 'GoSlice',
                 '_levelToColor': 'Loc', '_unknownLevelColor': 'w8',
                 '_levelToLowercaseColorString': 'Loc', '_levelToCapitalColorString': 'Loc'},
    before={'_sliceEncoderPool': _zc_pool('psl'), '_cePool': _zc_ce_pool,
            '_errArrayElemPool': _zc_pool('pea'), '_jsonPool': _zc_pool('pjs'),
            'nullLiteralBytes': ['try wp_auto', 'wp_apply wp_string_to_bytes _ as %snull ⟨Hsnull, -⟩', 'try wp_auto'],
            '_levelToColor': map_lit_steps('Hlc', 'w8', 'w8', _ZCL, _ZCC, 7),
            '_levelToLowercaseColorString': ['try wp_auto',
                f'wp_apply (wp_map_len (t := go.GoType.MapType {_ZCL} {_ZCC}) mHlc _ _) $$ [$Hlc] as Hlc',
                'try wp_auto',
                f'wp_apply (wp_map_make2 (K := w8) (V := GoString) _ {_ZCL} go.string) as %mlow Hlow',
                'try wp_auto'],
            '_levelToCapitalColorString': ['try wp_auto',
                f'wp_apply (wp_map_len (t := go.GoType.MapType {_ZCL} {_ZCC}) mHlc _ _) $$ [$Hlc] as Hlc',
                'try wp_auto',
                f'wp_apply (wp_map_make2 (K := w8) (V := GoString) _ {_ZCL} go.string) as %mcap Hcap',
                'try wp_auto']},
    after={'init.«0»': [
        'wp_func_lits',
        'wp_bind (App (App (Val (map.forRange _ _)) _) _)',
        'iapply (wp_map_for_range (K := w8) (V := w8) (fun _ _ => iprop(∃ (lv cv : w8) (L U : GMap w8 GoString), '
        'color_ptr ↦ cv ∗ level_ptr ↦ lv ∗ mlow ↦$ L ∗ mcap ↦$ U ∗ '
        'globalAddr _levelToLowercaseColorString ↦ mlow ∗ globalAddr _levelToCapitalColorString ↦ mcap))) $$ Hlc',
        'iintro %keys -',
        'isplitl [color level Hlow Hcap H_levelToLowercaseColorString H_levelToCapitalColorString]',
        '· iexists _, _, _, _; iframe',
        'isplitr',
        '· imodintro',
        '  iintro %i %key %vv ⟨-, %Hvv⟩ ⟨%lv, %cv, %L, %U, Hc, Hl, HL, HU, HgL, HgU⟩',
        '  wp_auto',
        '  have hk : ' + ' ∨ '.join(f'key = W8 {x}' for x in ['5', '4', '3', '2', '1', '0', '(-1)']) + ' := by',
        '    simp only [GMap.lookup_insert_eq_iff, GMap.lookup_empty] at Hvv',
        '    by_cases h0 : W8 5 = key; · exact Or.inl h0.symm',
        '    simp only [h0, ↓reduceIte] at Hvv',
        '    by_cases h1 : W8 4 = key; · exact Or.inr (Or.inl h1.symm)',
        '    simp only [h1, ↓reduceIte] at Hvv',
        '    by_cases h2 : W8 3 = key; · exact Or.inr (Or.inr (Or.inl h2.symm))',
        '    simp only [h2, ↓reduceIte] at Hvv',
        '    by_cases h3 : W8 2 = key; · exact Or.inr (Or.inr (Or.inr (Or.inl h3.symm)))',
        '    simp only [h3, ↓reduceIte] at Hvv',
        '    by_cases h4 : W8 1 = key; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4.symm))))',
        '    simp only [h4, ↓reduceIte] at Hvv',
        '    by_cases h5 : W8 0 = key; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5.symm)))))',
        '    simp only [h5, ↓reduceIte] at Hvv',
        '    by_cases h6 : W8 (-1) = key; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h6.symm))))))',
        '    simp only [h6, ↓reduceIte] at Hvv',
        '    simp at Hvv',
        '  iclear MerrUnmarshalNilLevel',
        '  haveI : go.NotInterface go.int8 := ⟨by unfold go.int8; trivial⟩',
        '  haveI : go.NotInterface go.uint8 := ⟨by unfold go.uint8; trivial⟩',
        '  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl',
        '  all_goals (repeat (first',
        '    | wp_apply (wp_mapInsert (K := w8) (V := GoString) _) $$ HL as HL',
        '    | wp_apply (wp_mapInsert (K := w8) (V := GoString) _) $$ HU as HU',
        '    | (wp_apply (wp_slice_literal (l := [_, _])); isplitr; (· ipureintro; rfl); iintro %sl ⟨Ssl, -⟩; '
        'try wp_auto; wp_apply EtcdGrove.fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"\\x1b[%dm%s\\x1b[0m" '
        '[.lit go!"\\x1b[", .dir none _root_.Perennial.fmt.verb_d, .lit go!"m", .dir none _root_.Perennial.fmt.verb_s, .lit go!"\\x1b[0m"] '
        '_ _ _ _ (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.uint8 _) (.str _ _ _ .nil)) $$ [$Ssl] as %r -)',
        '    | wp_method_call',
        '    | wp_auto',
        '    | wp_call))',
        '  all_goals (unfold forMapPostcondition; iright; ileft; isplitr; (· ipureintro; rfl); iexists _, _, _, _; iframe)',
        'iintro - -',
        'wp_auto',
        ]},
    imports=['Proof.go_uber_org.zap.internal.pool.New', 'Proof.fmt.SprintfPure'],
    heavy=True,
), ['errUnmarshalNilLevel'])
# (zap-z1, 2026-11-23) zap's internal buffer pool: `zap.Logger.check` reads `Get`
SPECIAL['go_uber_org.zap.internal.bufferpool'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variables, initializes `buffer` and runs their
translated initializers (zap-z1, 2026-11-23: zap's `Logger.check` reads `Get`): `_pool = buffer.NewPool()`
(`pool.New` of a function literal, proved) and `Get = _pool.Get` (a method value, not called).''',
    alloc_types={'_pool': '_root_.Perennial.go_uber_org.zap.buffer.Pool', 'Get': 'GoFunc'},
    before={'_pool': ['try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
                      'rw [recv_eq_func_mk BAnon BAnon]',
                      'wp_apply (EtcdGrove.zap.internal.pool.New.wp_proof (GF := GF) (hG := hG) _) as %pbuf -',
                      'try wp_auto']},
    imports=['Proof.go_uber_org.zap.internal.pool.New', 'Proof.fmt.SprintfPure'],
)
# (pinC zap, 2026-12-16, etcd-grove#94) zap's stack traces: `_stackPool` translated (until then skipped), since
# `Capture` and `Stack.Free`, translated so that `zap.Logger.check`'s closure is pinned, read it
SPECIAL['go_uber_org.zap.internal.stacktrace'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variable, initializes its imports and runs its
translated initializer (pinC zap, 2026-12-16; until then the variable was skipped): `_stackPool =
pool.New(func() *Stack {...})` (`pool.New` of a function literal, not called; proved).''',
    alloc_types={'_stackPool': 'Loc'},
    before={'_stackPool': ['try wp_auto', 'rw [recv_eq_func_mk BAnon BAnon]',
                           'wp_apply (EtcdGrove.zap.internal.pool.New.wp_proof (GF := GF) (hG := hG) _) as %pst -',
                           'try wp_auto']},
    imports=['Proof.go_uber_org.zap.internal.pool.New'],
)
# (zap-z2, 2026-11-23) zap's `internal/exit`: `_exit = os.Exit`, held by its fact (`zapcore.WriteThenFatal`'s
# hook calls `With`, which calls it)
SPECIAL['go_uber_org.zap.internal.exit'] = dict(
    doc='''Its fact: `_exit` holds `os.Exit` for good (zap-z2, 2026-11-23: `zap.Logger.Fatal` reaches `With`, which
calls it; only the test helpers `Stub`/`WithStub`/`Unstub`, not translated, write it). Its initializer allocates
`_exit`, initializes `os` and stores the function value.''',
    alloc_types={'_exit': 'GoFunc'},
    before={'$end': ['try wp_auto']},
    finish=['ipersist H_exit'] + FIN_PRE[:6],
)
# (zap-z2, 2026-11-23) `multierr` (zapcore's `CheckedEntry.Write` names its `Append`): its variables
_ME_BYTES = ['try wp_auto', 'wp_apply wp_string_to_bytes _ as %_ ⟨_, -⟩', 'try wp_auto']
SPECIAL['go_uber_org.multierr'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variables, initializes `bytes`, `sync` and `sync/atomic` (pinC zap, 2026-12-16:
`Append` translated) and runs their translated initializers (zap-z2, 2026-11-23: zapcore imports it): the separators (`[]byte` of string
constants) and `_bufferPool` (a `sync.Pool` literal whose `New` is a function literal, not called).''',
    alloc_types={'_singlelineSeparator': 'GoSlice', '_multilinePrefix': 'GoSlice',
                 '_multilineSeparator': 'GoSlice', '_multilineIndent': 'GoSlice',
                 '_bufferPool': '_root_.Perennial.sync.Pool'},
    before={'_singlelineSeparator': _ME_BYTES, '_multilinePrefix': _ME_BYTES,
            '_multilineSeparator': _ME_BYTES, '_multilineIndent': _ME_BYTES,
            '_bufferPool': ['try wp_auto', 'rw [recv_eq_func_mk BAnon BAnon]', 'try wp_auto'],
            '$end': ['try wp_auto']},
)
# (real start-up's initializers, 2026-12-24) otel's SDK and OTLP trace exporter
_OT = 'go_opentelemetry_io.otel'
_OTT = f'{_OT}.exporters.otlp.otlptrace'
_OTG = f'{_OTT}.otlptracegrpc'
_OTDOC = """Its fact is `True`. Its initializer allocates its variables, initializes its imports and runs
their translated initializers: """

def _otel_feature(ns, vs):
    """The configuration of an `internal/x` package: its variables `X = newFeature([]string{..}, func ..)`
    (`x`, its value type and Lean type, the suffixes)."""
    b = {}
    for x, t, v, sf in vs:
        l = ', '.join(f'(go!"{q}" : GoString)' for q in sf)
        b[x] = ['try wp_auto',
                f'wp_apply (wp_slice_literal (V := GoString) (l := [{l}])); isplitr;'
                f' (· ipureintro; rfl); iintro %sl{x} ⟨Hsl{x}, -⟩',
                'try wp_auto', 'wp_func_lits',
                f'wp_apply (EtcdGrove.{ns}.newFeature.wp_proof (hG := hG) {t} {v} _ _ _ _) $$ Hsl{x} as %k{x} -',
                'try wp_auto']
    return dict(
        doc=_OTDOC + 'features (`newFeature`, proved) of a\nlist of suffixes and a function literal, which is not called.',
        alloc_types={x: f'(_root_.Perennial.{_OT}.{ns[5:]}.Feature {v})' for x, t, v, sf in vs},
        before=b, imports=[f'Proof.{_OT}.{ns[5:]}.newFeature'])
SPECIAL[f'{_OT}.sdk.internal.x'] = _otel_feature('otel.sdk.internal.x', [
    ('Resource', 'go.string', 'GoString', ['RESOURCE']),
    ('Observability', 'go.string', 'GoString', ['OBSERVABILITY', 'SELF_OBSERVABILITY']),
    ('PerSeriesStartTimestamps', 'go.bool', 'Bool', ['PER_SERIES_START_TIMESTAMPS'])])
SPECIAL[f'{_OTG}.internal.x'] = _otel_feature('otel.otlptracegrpc.internal.x', [
    ('Observability', 'go.string', 'GoString', ['OBSERVABILITY'])])
SPECIAL[f'{_OTG}.internal.x']['alloc_types'] = {'Observability': f'(_root_.Perennial.{_OTG}.internal.x.Feature GoString)'}
SPECIAL[f'{_OTG}.internal.x']['imports'] = [f'Proof.{_OTG}.internal.x.newFeature']
SPECIAL[_OTT] = newvars_cfg(dict(doc=_OTDOC + '`errAlreadyStarted`\n(`errors.New`) and the interface assertion on `*Exporter`.'), ['errAlreadyStarted'])
SPECIAL[_OTG] = newvars_cfg(dict(doc=_OTDOC + 'two `errors.New` errors\nand the interface assertion on `*client`.'),
                            ['errAlreadyStopped', 'errShutdown'])
SPECIAL[f'{_OTG}.internal.counter'] = dict(
    doc='Its fact is `True`. Its initializer allocates `exporterN`, at zero, and initializes its import.',
    alloc_types={'exporterN': '_root_.Perennial.sync.atomic.Int64'})
SPECIAL[f'{_OTG}.internal.observ'] = dict(
    doc=_OTDOC + 'pointers to four\n`sync.Pool`s, whose `New` are function literals, not called.',
    alloc_types={x: 'Loc' for x in ('measureAttrsPool', 'addOptPool', 'recordOptPool', 'errPartialPool')},
    before={x: ['try wp_auto', 'wp_func_lits', 'try wp_auto']
            for x in ('measureAttrsPool', 'addOptPool', 'recordOptPool', 'errPartialPool')})
SPECIAL[f'{_OTG}.internal.otlpconfig'] = dict(
    doc=_OTDOC + 'the options reader\n`DefaultEnvOptionsReader`, a struct of `os.Getenv`, `os.ReadFile` and a constant.',
    alloc_types={'DefaultEnvOptionsReader': f'_root_.Perennial.{_OTG}.internal.envconfig.EnvOptionsReader'})
SPECIAL[f'{_OTG}.internal.retry'] = dict(
    doc=_OTDOC + 'the default\nconfiguration (constants) and the function value `waitFunc`.',
    alloc_types={'DefaultConfig': f'_root_.Perennial.{_OTG}.internal.retry.Config', 'waitFunc': 'GoFunc'})
SPECIAL[f'{_OT}.sdk.trace'] = newvars_cfg(dict(
    doc=_OTDOC + 'two `errors.New`\nerrors and the interface assertions; two counters stay at zero.',
    alloc_types={x: '_root_.Perennial.sync.atomic.Int64' for x in re.findall(
        r'\(go\.GlobalAlloc (\S+) _root_\.Perennial\.sync\.atomic\.Int64\.ty\)',
        read_translation('Code/go_opentelemetry_io/otel/sdk/trace.lean'))},
    # the assertions `var _ I = &T{}` allocate
    before={'$end': ['try wp_auto', 'repeat (wp_alloc_anon; try wp_auto)']}),
    ['errNegativeTraceIDRatio', 'errGreaterThanOneTraceIDRatio'])
SPECIAL[f'{_OT}.sdk.trace']['before']['errNegativeTraceIDRatio'][:0] = [
    'try wp_auto', 'repeat (wp_alloc_anon; try wp_auto)']

def _otelconv_cfg():
    """`semconv/v1.43.0/otelconv`: string constants held in variables, and the option slices
    `newX = []metric.IOption{metric.WithDescription(d), metric.WithUnit(u)}`, read off the translation."""
    M = f'_root_.Perennial.{_OT}.metric'
    t = read_translation('Code/go_opentelemetry_io/otel/semconv/v1_43_0/otelconv.lean')
    t = t[t.index("noncomputable def initialize'"):]
    at = {x: ('GoSlice' if y.startswith('(go.GoType.SliceType') else 'GoString')
          for x, y in re.findall(r'\(go\.GlobalAlloc (\S+) (\S+)', t)}
    order = [x for x in re.findall(r'GlobalVarAddr (\S+?)\)', t)][::-1]  # the stores' text is innermost first
    sl = [x for x in order if at[x] == 'GoSlice']
    args = re.findall(r'\(Let "\$a0" \(Val #\((go!"(?:[^"\\]|\\.)*")\)\)\n\s*\(App \(App \(Val \(GoInstruction '
                      r'\(FuncResolve \S+\.metric\.(WithDescription|WithUnit) ', t)
    assert [a[1] for a in args] == ['WithDescription', 'WithUnit'] * len(sl), (len(args), len(sl))
    b = {}
    for i, x in enumerate(sl):
        d, u = args[2 * i][0], args[2 * i + 1][0]
        b[x] = ['try wp_auto',
                'wp_apply EtcdGrove.otel.metric.WithDescription.wp_proof', 'try wp_auto',
                'wp_apply EtcdGrove.otel.metric.WithUnit.wp_proof', 'try wp_auto',
                f'wp_apply (wp_slice_literal (V := GoInterface) (l := [interface.mkOk {M}.descOpt.ty #({d}),',
                f'  interface.mkOk {M}.unitOpt.ty #({u})])); isplitr; (· ipureintro; rfl); iintro %sl{x} -',
                'try wp_auto', f'iclear H{x}']
    return dict(doc=_OTDOC + 'string constants, and\nthe instruments\' option slices (`metric.WithDescription`, `metric.WithUnit`, proved).',
                alloc_types=at, before=b, heavy=True,
                imports=[f'Proof.{_OT}.metric.WithDescription', f'Proof.{_OT}.metric.WithUnit'])
SPECIAL[f'{_OT}.semconv.v1_43_0.otelconv'] = _otelconv_cfg()

def _semconv_cfg():
    """`semconv/v1.40.0`: 592 `KeyValue` variables `X = K.String(v)`, run together by `kvAllocs`/`kvInits`
    (`Proof/go_opentelemetry_io/otel/attribute/KeyVars.lean`), and `fmtWrapErrorType = reflect.TypeOf(fmt.Errorf("wrapped: %w", errors.New("err")))`."""
    t = read_translation('Code/go_opentelemetry_io/otel/semconv/v1_40_0.lean')
    t = t[t.index("noncomputable def initialize'"):]
    xs = re.findall(r'KeyValue\.ty\)\)\) \(Pair \(App \(Val \(GoInstruction \(GlobalVarAddr (\S+?)\)', t)[::-1]
    al = re.findall(r'\(go\.GlobalAlloc (\S+) \S+KeyValue\.ty\)', t)[::-1]
    assert len(xs) == len(al) == 592, (len(xs), len(al))
    assert al == xs[::-1], 'semconv v1.40.0: allocated in another order than initialized'
    b = {('alloc', x): 'the allocations of the `KeyValue` variables' for x in al}
    b.update({('store', x): 'the translated initializers of the `KeyValue` variables' for x in xs})
    return dict(
        doc=_OTDOC + """its 592 `KeyValue`
variables `X = K.String(v)`, together (`kvInits`, `Proof/go_opentelemetry_io/otel/attribute/KeyVars.lean`), and
`fmtWrapErrorType` (`reflect.TypeOf` of a `fmt.Errorf` with one `%w`).""",
        alloc_types={'fmtWrapErrorType': 'GoInterface'},
        bulk=b,
        bulk_steps={
            'the allocations of the `KeyValue` variables': [
                'generalize he : (App (App (Val exceptionSeq) _) _ : Expr) = e',
                'have he1 := he.symm.trans (by', '  repeat apply EtcdGrove.kvAllocs_cons',
                '  exact EtcdGrove.kvAllocs_nil _ : _ = EtcdGrove.kvAllocs _ _)', 'clear he',
                'iapply (EtcdGrove.wp_kvAllocs _ _ _ he1)', 'clear he1', 'iintro Hkv',
                '-- the variables\' initializers, named here: the steps of the imports would step into the first',
                'generalize he : (Let (BNamed "$r0") _ _ : Expr) = eI',
                'have he2 := he.symm.trans (by', '  repeat apply EtcdGrove.kvInits_cons',
                '  exact EtcdGrove.kvInits_nil _ : _ = EtcdGrove.kvInits _ _)', 'clear he'],
            'the translated initializers of the `KeyValue` variables': [
                'iapply (EtcdGrove.wp_kvInits EtcdGrove.«attribute».Key.String.wp_proof _ _ _ he2 (by intro w; rfl))',
                'clear he2',
                'isplitl [Hkv]', '· iapply (EtcdGrove.kvCells_reverse _ _) $$ Hkv; ipureintro; rfl']},
        before={'fmtWrapErrorType': [
            'try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New_errorString as %xe ⟨#_, #Mxe⟩', 'try wp_auto',
            'wp_apply (wp_slice_literal (V := GoInterface) (l := [interface.mkOk '
            '(go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe])); isplitr; (· ipureintro; rfl);'
            ' iintro %slE ⟨HslE, -⟩', 'try wp_auto',
            'wp_apply (EtcdGrove.fmt.wp_Errorf_wrapVar _ _ xe _ (by decide) (by rfl)) $$ [HslE] as %pe -',
            '· iframe #; iexact HslE', 'try wp_auto',
            'wp_apply _root_.Perennial.reflect.wp_TypeOf.1', 'try wp_auto']},
        rec_depth=100000, heavy=True,
        imports=[f'Proof.{_OT}.attribute.KeyVars', f'Proof.{_OT}.attribute.Key__String', 'Proof.fmt.ErrorfWrapVar'])
SPECIAL[f'{_OT}.semconv.v1_40_0'] = _semconv_cfg()
SPECIAL[f'{_OT}.sdk.trace.internal.observ'] = dict(
    doc=_OTDOC + """`ErrQueueFull` (an
attribute, `AttrErrorType`) and the meter options `meterOpts` (`metric.WithInstrumentationVersion(sdk.Version())`,
`metric.WithSchemaURL`), all proved.""",
    alloc_types={'ErrQueueFull': f'_root_.Perennial.{_OA}.KeyValue', 'meterOpts': 'GoSlice'},
    before={'ErrQueueFull': [
        'try wp_auto', 'wp_apply EtcdGrove.otel.otelconv.SDKProcessorSpanProcessed.AttrErrorType.wp_proof as %kvE -',
        'try wp_auto'],
        'meterOpts': [
        'try wp_auto', 'wp_apply EtcdGrove.otel.sdk.Version.wp_proof', 'try wp_auto',
        'wp_apply EtcdGrove.otel.metric.WithInstrumentationVersion.wp_proof as %fV -', 'try wp_auto',
        'wp_apply EtcdGrove.otel.metric.WithSchemaURL.wp_proof as %fS -', 'try wp_auto',
        f'wp_apply (wp_slice_literal (V := GoInterface) (l := [interface.mkOk _root_.Perennial.{_OT}.metric.meterOptionFunc.ty #fV,',
        f'  interface.mkOk _root_.Perennial.{_OT}.metric.meterOptionFunc.ty #fS])); isplitr; (· ipureintro; rfl); iintro %slM -',
        'try wp_auto']},
    imports=[f'Proof.{_OT}.sdk.Version', f'Proof.{_OT}.metric.WithInstrumentationVersion',
             f'Proof.{_OT}.metric.WithSchemaURL',
             f'Proof.{_OT}.semconv.v1_43_0.otelconv.SDKProcessorSpanProcessed__AttrErrorType'])
_RES_FN = re.findall(r'\(go\.GlobalAlloc (\S+) (\S+)', read_translation('Code/go_opentelemetry_io/otel/sdk/resource.lean'))
SPECIAL[f'{_OT}.sdk.resource'] = newvars_cfg(dict(
    doc=_OTDOC + """error variables
(`errors.New`, and `fmt.Errorf` with one `%w`), the interface assertions, the function values its detectors
call (none is called here) and `platformHostIDReader`, whose method value `read` it takes.""",
    alloc_types={x: ('GoInterface' if y.startswith(('go.error', 'hostIDReader.ty')) else
                    'Loc' if y.startswith('(go.GoType.PointerType') else
                    '_root_.Perennial.sync.Once' if y.startswith('_root_.Perennial.sync.Once') else 'GoFunc')
                 for x, y in _RES_FN},
    before={'errMissingValue': [
        'try wp_auto',
        'wp_apply (wp_slice_literal (V := GoInterface) (l := [interface.mkOk '
        '(go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xErrPartialResource])); isplitr;'
        ' (· ipureintro; rfl); iintro %slE ⟨HslE, -⟩', 'try wp_auto',
        'wp_apply (EtcdGrove.fmt.wp_Errorf_wrapVar _ _ xErrPartialResource _ (by decide) (by rfl)) $$ [HslE] as %pe -',
        '· iframe #; iexact HslE', 'try wp_auto'],
        'platformHostIDReader': ['try wp_auto', 'wp_alloc_anon', 'try wp_auto'],
        '$end': ['try wp_auto']},
    imports=['Proof.fmt.ErrorfWrapVar'], heavy=True), ['ErrPartialResource', 'ErrSchemaURLConflict'])

# (prove-initleft, 2026-11-21) zapcore's fact: `DefaultClock` holds a fixed `systemClock` (zap's `NewNop` loads it)
SPECIAL[_ZC]['doc'] = SPECIAL[_ZC]['doc'].replace("Its fact is `True`.", "Its fact: `DefaultClock` holds a fixed `systemClock` (zap's `NewNop`, which zap's\ninitializer runs, loads it; prove-initleft, 2026-11-21: until then `True`), and `_cePool` a fixed pool of\nowned entries (zap-z2, 2026-11-23: `CheckedEntry.Write` and `After` use it).")
SPECIAL[_ZC]['finish'] = ['ipersist HDefaultClock', 'ipersist H_cePool'] + FIN_PRE[:6] + [
    'imodintro', 'isplitl []', f'· iexists (zero_val {_ZC}.systemClock)', '  itrivial',
    'iexists pce', 'iframe #']
# (prove-initleft, 2026-11-21) zap's package variables, translated but `_minTimeInt64`/`_maxTimeInt64`
# (Perennial's `time.Unix` is names only) and `_sinkRegistry`; (prove-srvloops2, 2026-11-21)
# `_minTimeInt64`/`_maxTimeInt64` translated (`time.Unix`), held by zap's fact (`zap.Time` reads them)
_Z = 'go_uber_org.zap'
_ZENC = (f'(go.GoType.FunctionType (go.signature.Signature [_root_.Perennial.{_ZC}.EncoderConfig.ty] false '
         f'[_root_.Perennial.{_ZC}.Encoder.ty, go.error]))')
SPECIAL[_Z] = newvars_cfg(dict(
    doc='''Its fact: `_minTimeInt64` and `_maxTimeInt64` hold fixed times (prove-srvloops2, 2026-11-21: `zap.Time`
compares with them; until then `True`), and `_globalMu` guards the global loggers `_globalL` and `_globalS`
(`EtcdGrove.zap.globalsInv`; p2-su-cfg, 2026-12-24: `ReplaceGlobals`). Its initializer initializes its imports, allocates its variables and runs
their translated initializers (prove-initleft, 2026-11-21; until then the trust-boundary axiom
`opaqueInitsOk` covered them all): `errNoEncoderNameSpecified` (`errors.New`), the encoder constructors (a
map literal of two func literals), `_errArrayElemPool` (`pool.New`, proved), `_globalL = NewNop()`
(`zapcore.NewNopCore()`, `zapcore.AddSync(io.Discard)` over any writer, `zapcore.DefaultClock` from
zapcore's fact), `_globalS = _globalL.Sugar()` (a copy of the logger) and the interface assertion
`var _ internal.LeveledEnabler = AtomicLevel{}`, and (prove-srvloops2) `_minTimeInt64`/`_maxTimeInt64`
(`time.Unix`); `_sinkRegistry` (`newSinkRegistry`) stays untranslated, `opaqueInitsOk`.''',
    alloc_types={'_encoderNameToConstructor': 'Loc', '_errArrayElemPool': 'Loc', '_globalL': 'Loc',
                 '_globalS': 'Loc', '_globalMu': '_root_.Perennial.sync.RWMutex', '_minTimeInt64': '_root_.Perennial.time.Time',
                 '_maxTimeInt64': '_root_.Perennial.time.Time'},
    finish=['imod EtcdGrove.zap.globalsInv_init $$ [H_globalMu H_globalL H_globalS] with #Hglobals',
            '· iframe H_globalMu', '  unfold EtcdGrove.zap.globalLoggers', '  iexists lgl, sgl', '  iframe H_globalL H_globalS', '  iframe #',
            'ipersist H_minTimeInt64', 'ipersist H_maxTimeInt64'] + FIN_PRE[:6] +
           ['imodintro', 'isplitl []', '· iexists tmin, tmax; iframe #', 'iexact Hglobals'],
    before={
        '_minTimeInt64': ['try wp_auto', 'wp_apply _root_.Perennial.time.wp_Unix as %tmin -', 'try wp_auto'],
        '_maxTimeInt64': ['try wp_auto', 'wp_apply _root_.Perennial.time.wp_Unix as %tmax -', 'try wp_auto'],
        '_encoderNameToConstructor': map_lit_steps('Henc', 'GoString', 'GoFunc', 'go.string', _ZENC, 2),
        '_errArrayElemPool': _zc_pool('pea'),
        '_globalL': ['try wp_auto',
                     'ihave #HNN : (iprop(isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) '
                     'pkg_id.go_uber_org.zap.zapcore) : IProp GF) $$ []',
                     '· isplitl []', '  · iexact {Hd:io}', '  · iexact {Hd:go_uber_org.zap.zapcore}',
                     'wp_apply EtcdGrove.zap_wp_NewNop_init $$ HNN as %lgl ⟨%vgl, Hgl, %Hvgl⟩',
                     'imod EtcdGrove.zap.nopLoggerVal_ok lgl vgl Hvgl $$ Hgl with ⟨#Hgl, -⟩', 'try wp_auto'],
        '_globalS': ['try wp_auto', 'ihave #HglN := EtcdGrove.zapLoggerOk_N lgl $$ Hgl',
                     'wp_apply (EtcdGrove.zap.Logger.Sugar.wp_proof lgl) $$ HglN as %sgl #Hsgl', 'try wp_auto'],
    },
    pre=[
        'section zapinit',
        'variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]',
        'variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]',
        'variable [package_sem : _root_.Perennial.go_uber_org.zap.Assumptions]',
        '',
        '/-- (prove-initleft) `zapcore.AddSync(w)` returns, whatever the writer (a type switch: `w` itself if',
        'it is a `WriteSyncer`, else `writerWrapper{w}`). -/',
        'theorem EtcdGrove.zap_wp_AddSync_init (w : GoInterface) :',
        '    {{ (True : IProp GF) }} (App (Val (@! _root_.Perennial.go_uber_org.zap.zapcore.AddSync)) (Val #w))',
        '    {{ (r : GoInterface), RET #r; True }} := by',
        '  wp_start',
        '  wp_auto',
        '  rcases w with wo | _',
        '  · wp_auto',
        '    cases hws : go.typeSetContains wo.ty _root_.Perennial.go_uber_org.zap.zapcore.WriteSyncer.ty',
        '    all_goals (wp_auto; iapply HΦ; itrivial)',
        '  · wp_auto',
        '    iapply HΦ',
        '    itrivial',
        '',
        '/-- (prove-initleft) `zap.NewNop()` before zap\'s `isPkgInit`: a new `Logger` (its body: `NewNopCore()`,',
        '`AddSync(io.Discard)`, `zapcore.DefaultClock`, from io\'s and zapcore\'s facts), a `nopLoggerVal`',
        '(prove-zap3: `zap.NewNop`\'s spec is proved from it). -/',
        'theorem EtcdGrove.zap_wp_NewNop_init :',
        '    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore }}',
        '      (App (Val (@! _root_.Perennial.go_uber_org.zap.NewNop)) (Val #()))',
        '    {{ (l : Loc), RET #l; ∃ v : _root_.Perennial.go_uber_org.zap.Logger, l ↦ v ∗',
        '        ⌜EtcdGrove.zap.nopLoggerVal v⌝ }} := by',
        '  wp_start',
        '  ihave #IO : (_root_.Perennial.io.isInit : IProp GF) $$ []',
        '  · iapply isPkgInit_access $$ Hpkg',
        '  iNamed IO',
        '  icases HDiscard with ⟨%wd, #HDiscard⟩',
        '  ihave #ZC := _root_.Perennial.go_uber_org.zap.zapcore.isInit_access $$ Hpkg2',
        '  icases ZC with ⟨⟨%dc, #HDC⟩, -⟩',
        '  wp_auto',
        '  wp_func_call',
        '  wp_call',
        '  wp_auto',
        '  wp_apply EtcdGrove.zap_wp_AddSync_init as %ws -',
        '  try wp_auto',
        '  iapply HΦ',
        '  iexists _',
        '  iframe',
        '  ipureintro',
        '  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, dc, rfl⟩',
        '',
        '/-- (p2-su-cfg, 2026-12-24) **A fresh logger with `NewNop`\'s fields is a zap logger** once nothing writes it (`NewNop`\'s proof, and',
        '`_globalL`\'s initializer). -/',
        'theorem EtcdGrove.zap.nopLoggerVal_ok (l : Loc) (v : _root_.Perennial.go_uber_org.zap.Logger) (hv : EtcdGrove.zap.nopLoggerVal v) :',
        '    (l ↦ v : IProp GF) ⊢ |={⊤}=> EtcdGrove.zapLoggerOk l ∗ l.[_root_.Perennial.go_uber_org.zap.Logger, go!"name"] ↦□ go!"" := by',
        '  iintro Hl',
        '  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl',
        '  obtain ⟨hc, hd, ha, hp, hf, hn, c, hclk⟩ := hv',
        '  iStructNamed Hl',
        '  rw [hc, hd, ha, hp, hf, hn, hclk]',
        '  ipersist core',
        '  ipersist development',
        '  ipersist addCaller',
        '  ipersist onPanic',
        '  ipersist onFatal',
        '  ipersist name',
        '  ipersist clock',
        '  ipersist errorOutput',
        '  ipersist addStack',
        '  ipersist callerSkip',
        '  imodintro',
        '  iframe name',
        '  unfold EtcdGrove.zapLoggerOk EtcdGrove.zap.nopLogger EtcdGrove.zap.nopLoggerB',
        '  isplitr',
        '  · ipureintro; exact Hnn',
        '  imodintro',
        '  iframe #',
        '  ipureintro; exact ⟨by decide, c, trivial⟩',
        '',
        'end zapinit'],
    imports=['Proof.go_uber_org.zap.internal.pool.New', 'Proof.fmt.SprintfPure', 'Proof.go_uber_org.zap.Logger__Sugar'],
), ['errNoEncoderNameSpecified'])
# (prove-zap3, 2026-11-21) zap's last package variable, `_sinkRegistry` (`newSinkRegistry`: the file sink registered,
# `normalizeScheme("file")` over `strings.ToLower`'s spec); `opaqueInitsOk` is gone
SPECIAL[_Z]['doc'] = SPECIAL[_Z]['doc'].replace('''`_sinkRegistry` (`newSinkRegistry`) stays untranslated, `opaqueInitsOk`.''',
'''and (prove-zap3, 2026-11-21) `_sinkRegistry = newSinkRegistry()`: a registry whose fresh mutex is locked
around the registration of the file sink, `normalizeScheme("file")` being `"file"` by `strings.ToLower`'s
spec.''')
SPECIAL[_Z]['alloc_types'].update({'_sinkRegistry': 'Loc'})
SPECIAL[_Z]['before'].update({
    '_sinkRegistry': ['try wp_auto',
                      'wp_apply (EtcdGrove.zap_wp_newSinkRegistry_init EtcdGrove.strings.ToLower.wp_proof) $$ '
                      '[{Hd:sync} {Hd:strings}] as %srl -',
                      '· iframe #',
                      'try wp_auto'],
})
# (prove-logutil, 2026-11-28) logutil's package variables, translated (until then `DefaultZapLoggerConfig`'s
# initializer was the trust-boundary axiom `opaqueInitsOk`, and `DefaultLogFormat`/`DefaultLogLevel` goose
# `[[skip]]` entries): `ConvertToZapLevel("info")` and `zap.NewAtomicLevelAt`, proved over the real code
_LU = 'go_etcd_io.etcd.client.pkg.v3.logutil'
SPECIAL[_LU] = dict(
    doc='''Its fact (`logutilInit`, `logutil/PkgInit.lean`; real start-up, 2026-12-24, `True` until then):
`DefaultZapLoggerConfig` holds some configuration, `DefaultLogFormat` holds `"json"` and `DefaultLogLevel` `"info"`, for good. Its initializer
initializes its imports (zap, zapcore, time, fmt, slices), allocates its variables and runs their translated initializers (prove-logutil, 2026-11-28; until then `DefaultZapLoggerConfig`'s
was the trust-boundary axiom `opaqueInitsOk`, and `DefaultLogFormat`/`DefaultLogLevel` were not translated):
`DefaultLogFormat = "json"`, `DefaultLogLevel = "info"` and `DefaultZapLoggerConfig`, a `zap.Config` literal
whose level is `zap.NewAtomicLevelAt(ConvertToZapLevel(DefaultLogLevel))` (`Level.Set("info")`, which
succeeds, so `ConvertToZapLevel` does not panic) and whose `EncodeTime` is a function literal (built, not
called).''',
    alloc_types={'DefaultZapLoggerConfig': '_root_.Perennial.go_uber_org.zap.Config',
                 'DefaultLogLevel': 'GoString', 'DefaultLogFormat': 'GoString'},
    before={
        'DefaultLogFormat': ['unfold JSONLogFormat', 'try wp_auto'],
        'DefaultZapLoggerConfig': [
            'try wp_auto',
            'wp_apply EtcdGrove.logutil_wp_ConvertToZapLevel_info as %lv -',
            'try wp_auto',
            'wp_apply (EtcdGrove.logutil_wp_NewAtomicLevelAt _root_.Perennial.sync.atomic.Int32.wp_Store lv) $$ {Hd:go_uber_org.zap} as %al -',
            'try wp_auto',
            "-- `EncodeTime`'s function literal, a `func` value",
            'wp_func_lits',
            'try wp_auto',
            '-- `OutputPaths`, `ErrorOutputPaths`',
            'wp_apply (wp_slice_literal (l := [go!"stderr"])); isplitr; (· ipureintro; rfl); iintro %pS1 ⟨S1, -⟩',
            'try wp_auto',
            'wp_apply (wp_slice_literal (l := [go!"stderr"])); isplitr; (· ipureintro; rfl); iintro %pS2 ⟨S2, -⟩',
            'try wp_auto',
        ],
    },
    finish=['ipersist HDefaultZapLoggerConfig', 'ipersist HDefaultLogFormat', 'ipersist HDefaultLogLevel'] + FIN_PRE[:6] +
           ['imodintro', 'unfold logutilInit', 'iframe HDefaultLogFormat HDefaultLogLevel', 'iexists _', 'iexact HDefaultZapLoggerConfig'],
    pre=[
        'section logutilinit',
        'variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]',
        'variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]',
        'variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions]',
        '',
        '/-- (prove-logutil) `ConvertToZapLevel("info")` returns (`Level.Set` over `UnmarshalText`: `[]byte("info")`,',
        'whose `unmarshalText` matches the case `"info"`, so the error is nil and nothing panics). -/',
        'theorem EtcdGrove.logutil_wp_ConvertToZapLevel_info :',
        '    {{ (True : IProp GF) }}',
        '      (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapLevel)) (Val #(go!"info")))',
        '    {{ (l : _root_.Perennial.go_uber_org.zap.zapcore.Level), RET #l; True }} := by',
        '  wp_start',
        '  wp_auto',
        '  wp_method_call',
        '  wp_call',
        '  wp_auto',
        '  wp_apply wp_string_to_bytes as %sl ⟨Hsl, Hcap⟩',
        '  try wp_auto',
        '  wp_method_call',
        '  wp_call',
        '  wp_auto',
        '  ihave ⟨level, %hnn⟩ := typedPointsto_not_null_dup _ _ _ $$ level',
        '  simp only [hnn, decide_false]',
        '  wp_auto',
        '  wp_method_call',
        '  wp_call',
        '  wp_auto',
        '  wp_apply (wp_bytes_to_string sl _ _) $$ Hsl as Hsl',
        '  try wp_auto',
        '  unfold _root_.Perennial.go_uber_org.zap.zapcore.InfoLevel',
        '  wp_auto',
        '  iapply HΦ',
        '  itrivial',
        '',
        '/-- (prove-logutil) `zap.NewAtomicLevelAt(l)`: a fresh `atomic.Int32` (`NewAtomicLevel`, `Store(InfoLevel)`),',
        "then `SetLevel(l)` (`Store(l)`), over `atomic.Int32.Store`'s spec. -/",
        'theorem EtcdGrove.logutil_wp_NewAtomicLevelAt (hStore : _root_.Perennial.sync.atomic.Int32.Store.spec (GF := GF) (hG := hG))',
        '    (l : _root_.Perennial.go_uber_org.zap.zapcore.Level) :',
        '    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}',
        '      (App (Val (@! _root_.Perennial.go_uber_org.zap.NewAtomicLevelAt)) (Val #l))',
        '    {{ (a : _root_.Perennial.go_uber_org.zap.AtomicLevel), RET #a; True }} := by',
        '  wp_start',
        '  wp_auto',
        '  wp_func_call',
        '  wp_call',
        '  wp_auto',
        '  ihave H32 : sync.atomic.ownInt32 «$v0_ptr» (DFrac.own 1) (W32 0) $$ [«$v0»]',
        '  · rw [sync.atomic.ownInt32_unseal]',
        '    unfold sync.atomic.ownInt32Def',
        "    rw [show ({ «_#0'» := zero_val _, v' := W32 0 } : sync.atomic.Int32) =",
        '      zero_val sync.atomic.Int32 from rfl]',
        '    iexact «$v0»',
        '  wp_apply_core hStore $$ [] [-]',
        '  · iPkgInit',
        '  iapply fupd_mask_intro Std.LawfulSet.empty_subset',
        '  iintro Hmask',
        '  inext',
        '  iexists _',
        '  iframe H32',
        '  iintro H32',
        '  imod Hmask with _',
        '  imodintro',
        '  wp_auto',
        '  wp_method_call',
        '  wp_call',
        '  wp_auto',
        '  wp_apply_core hStore $$ [] [-]',
        '  · iPkgInit',
        '  iapply fupd_mask_intro Std.LawfulSet.empty_subset',
        '  iintro Hmask',
        '  inext',
        '  iexists _',
        '  iframe H32',
        '  iintro H32',
        '  imod Hmask with _',
        '  imodintro',
        '  wp_auto',
        '  iapply HΦ',
        '  itrivial',
        '',
        'end logutilinit',
        '',
    ],
    imports=['Perennial.Spec.sync.atomic.Int32__Store', 'Perennial.Proof.sync.atomic.Link'],
)
_i = SPECIAL[_Z]['pre'].index('end zapinit')
SPECIAL[_Z]['pre'][_i:_i] = [
    '/-- (prove-zap3) `normalizeScheme("file")` is `("file", nil)`: `strings.ToLower` of an ASCII word with',
    'no upper-case letter is the word itself (its spec, `strings.lowersTo`), whose first byte is a letter and',
    'whose other bytes are letters. -/',
    'theorem EtcdGrove.zap_wp_normalizeScheme_file (hTL : EtcdGrove.strings.ToLower.spec (GF := GF) (hG := hG)) :',
    '    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}',
    '      (App (Val (@! _root_.Perennial.go_uber_org.zap.normalizeScheme)) (Val #(go!"file")))',
    '    {{ RET (PairV #(go!"file") #interface.nil); True }} := by',
    '  wp_start',
    '  wp_auto',
    '  wp_apply hTL as %r %Hr',
    '  have hr : r = go!"file" := (Hr go!"file" (by decide)).mpr (by decide)',
    '  subst hr',
    '  wp_auto',
    '  ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜1 ≤ sint.Z i ∧ sint.Z i ≤ 4⌝ : IProp GF) $$ [i]',
    '  · iexists W64 1; iframe; ipureintro; decide',
    '  wp_for HI',
    '  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-',
    '  try wp_auto',
    '  wp_if_destruct',
    '  · have hi : i = W64 1 ∨ i = W64 2 ∨ i = W64 3 := by',
    '      have : sint.Z i < 4 := by have h := go.intoVal_inj Hif; simp at h; word',
    '      rcases (show sint.Z i = 1 ∨ sint.Z i = 2 ∨ sint.Z i = 3 by omega) with h | h | h',
    '      · left; word',
    '      · right; left; word',
    '      · right; right; word',
    '    rcases hi with rfl | rfl | rfl',
    '    all_goals (wp_auto; wp_for_post; iframe; iexists _; iframe; ipureintro; word)',
    '  · rw [ite_eq_right_of_eq_false _ _ (by',
    '      cases h : decide (sint.Z i < sint.Z (W64 ↑[W8 102, W8 105, W8 108, W8 101].length)) <;> simp_all)]',
    '    wp_auto',
    '    iapply HΦ',
    '    itrivial',
    '',
    '/-- (prove-zap3) `newSinkRegistry()` returns (a new registry: an empty factory map, `os.OpenFile`, and the',
    'file sink registered by `RegisterSink`, under the registry\'s fresh mutex, `normalizeScheme("file")`',
    'succeeding and the map holding no factory yet). -/',
    'theorem EtcdGrove.zap_wp_newSinkRegistry_init (hTL : EtcdGrove.strings.ToLower.spec (GF := GF) (hG := hG)) :',
    '    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.strings }}',
    '      (App (Val (@! _root_.Perennial.go_uber_org.zap.newSinkRegistry)) (Val #()))',
    '    {{ (sr : Loc), RET #sr; True }} := by',
    '  wp_start as ⟨#Hsync, #Hstrings⟩',
    '  wp_auto',
    '  wp_apply wp_map_make1 (K := GoString) (V := GoFunc) as %m Hm',
    '  try wp_auto',
    '  iStructNamed «$r0»',
    '  imod sync.init_Mutex iprop(True) ⊤ («$r0_ptr».[_root_.Perennial.go_uber_org.zap.sinkRegistry, go!"mu"])',
    '    $$ mu [] with ⟨%γHmu, #Hmu⟩',
    '  · inext; itrivial',
    '  try wp_auto',
    '  wp_method_call',
    '  wp_call',
    '  rw [show _root_.Perennial.go_uber_org.zap.schemeFile = #(go!"file") from rfl]',
    '  try wp_auto',
    '  wp_apply wp_with_defer as %defer defer',
    '  try wp_auto',
    '  wp_apply sync.Mutex.wp_Lock _ _ _ $$ [$Hmu] as ⟨Hlocked, -⟩',
    '  try wp_auto',
    '  wp_apply (EtcdGrove.zap_wp_normalizeScheme_file hTL)',
    '  try wp_auto',
    '  wp_apply wp_map_lookup2 $$ [$Hm] as Hm',
    '  try wp_auto',
    '  wp_apply (wp_mapInsert (K := GoString) (V := GoFunc) _) $$ Hm as Hm',
    '  try wp_auto',
    '  wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hmu $Hlocked]',
    '  · itrivial',
    '  try wp_auto',
    '  iapply HΦ',
    '  itrivial',
    '',
]
for _m in ['Spec.strings.ToLower', 'Proof.strings.ToLower', 'Spec.go_uber_org.zap.Defs']:
    if _m not in SPECIAL[_Z]['imports']:
        SPECIAL[_Z]['imports'].append(_m)
_FG = 'go_etcd_io.etcd.pkg.v3.featuregate'
# (featuregate-3, 2026-11-23) featuregate's `defaultFeatures` and `specialFeatures` (map literals of
# constants and function values), translated; fact `featuregateInit` (`featuregate/PkgInit.lean`):
# `defaultFeatures`' map read-only, `specialFeatures` some map
SPECIAL[_FG] = dict(
    doc='''Its fact (`featuregateInit`, `featuregate/Defs.lean`; featuregate-3, 2026-11-23, until then `True`):
`defaultFeatures` holds a read-only map of `AllAlpha` and `AllBeta` (`defaultKnown`), `specialFeatures`
a read-only map keyed by them (#99 boot, 2026-12-19: until then some map), both for good. Its initializer initializes its imports, allocates the two and runs their
translated initializers, map literals of constants and function values.''',
    alloc_types={'defaultFeatures': 'Loc', 'specialFeatures': 'Loc'},
    before={'defaultFeatures': map_lit_steps('Hdf', 'GoString', f'{_FG}.FeatureSpec', f'{_FG}.Feature.ty',
                                             f'{_FG}.FeatureSpec.ty', 2),
            'specialFeatures': map_lit_steps('Hsf', 'GoString', 'GoFunc', f'{_FG}.Feature.ty', '_', 2)},
    finish=['ipersist HdefaultFeatures', 'ipersist HspecialFeatures', 'ipersist Hdf', 'ipersist Hsf',
            'iframe Hown', 'is_pkg_init_finish', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
            'imodintro', 'imodintro', 'unfold EtcdGrove.featuregate.featuregateInit',
            'iexists mHdf, mHsf, _', 'iframe HdefaultFeatures HspecialFeatures',
            # (#99 boot, 2026-12-19) `specialFeatures`' map, read-only, keyed by `AllAlpha`/`AllBeta`
            'isplitl []', '· unfold EtcdGrove.featuregate.defaultKnown EtcdGrove.featuregate.spec', '  iexact Hdf',
            'isplitl []', '· iexact Hsf', 'ipureintro', 'exact EtcdGrove.featuregate.specialKeys_lit _ _'],
)
SPECIAL['go_etcd_io.etcd.server.v3.features'] = dict(
    doc='''Its fact (`featuresInit`, `features/Defs.lean`; featuregate-3, 2026-11-23, until then `True`):
`DefaultEtcdServerFeatureGates` holds a read-only map of the server's features (`serverFeatureSpecs`),
for good. Its initializer initializes its imports, allocates `DefaultEtcdServerFeatureGates` and runs
its translated initializer, a map literal of `featuregate.FeatureSpec` literals (prove-smallinits,
2026-11-20; until then the trust-boundary axiom `opaqueInitsOk`).''',
    alloc_types={'DefaultEtcdServerFeatureGates': 'Loc'},
    before={'DefaultEtcdServerFeatureGates': map_lit_steps('Hfg', 'GoString', f'{_FG}.FeatureSpec',
        f'{_FG}.Feature.ty', f'{_FG}.FeatureSpec.ty', 10)},
    finish=['ipersist HDefaultEtcdServerFeatureGates', 'ipersist Hfg',
            'iframe Hown', 'is_pkg_init_finish', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
            'imodintro', 'imodintro', 'unfold EtcdGrove.featuresInit',
            'iexists mHfg', 'iframe HDefaultEtcdServerFeatureGates',
            'unfold EtcdGrove.serverFeatureSpecs EtcdGrove.featuregate.spec', 'iexact Hfg'],
)
_API = 'go_etcd_io.etcd.server.v3.etcdserver.api'
SPECIAL[_API] = dict(
    doc='''Its fact (`capInit`, `CapPool.lean`; prove-ps2-cap, 2026-11-23, until then `True`):
`enableMapMu`'s guard and its reader slots, pooled at level 0, over `enabledMap` holding `nil` or a
read-only map and `curVersion` `nil` or a read-only version, and the capability table `capabilityMaps`
read-only with its inner maps (recover-proof, 2026-12-03, for `UpdateCapability`). Its initializer
initializes its imports, allocates its variables and runs the
translated initializer of `capabilityMaps` (a map literal of map literals) and its translated `init`
function, which sets `enabledMap` to a map literal (prove-smallinits, 2026-11-20; until then the
trust-boundary axioms `opaqueInitsOk` and `initFuncsOk`), and makes the fact from the map, made
read-only, and the fresh lock (`capInit_alloc`).''',
    alloc_types={'capabilityMaps': 'Loc', 'enabledMap': 'Loc',
                 # (prove-ps2-cap, 2026-11-23) the lock `IsCapabilityEnabled` read-locks
                 'enableMapMu': '_root_.Perennial.sync.RWMutex',
                 # (recover-proof, 2026-12-03) `UpdateCapability`'s current version (nil at first)
                 'curVersion': 'Loc'},
    before={'capabilityMaps': ['try wp_auto',
        f'wp_apply (wp_map_make1 (K := GoString) (V := Loc) go.string (go.GoType.MapType {_API}.Capability.ty go.bool)) as %mcm Hcm',
        'try wp_auto'] + [l for k in range(9) for l in
        [f'wp_apply (wp_map_make1 (K := GoString) (V := Bool) {_API}.Capability.ty go.bool) as %mc{k} Hc{k}', 'try wp_auto'] +
        [f'wp_apply (wp_mapInsert (K := GoString) (V := Bool) {_API}.Capability.ty) $$ Hc{k} as Hc{k}', 'try wp_auto'] * 2 +
        ['wp_apply (wp_mapInsert (K := GoString) (V := Loc) go.string) $$ Hcm as Hcm', 'try wp_auto']]},
    # `enabledMap = map[Capability]bool{AuthCapability: true, V3rpcCapability: true}`
    after={'init.«0»': [f'wp_apply (wp_map_make1 (K := GoString) (V := Bool) {_API}.Capability.ty go.bool) as %me He',
        'try wp_auto'] + [f'wp_apply (wp_mapInsert (K := GoString) (V := Bool) {_API}.Capability.ty) $$ He as He', 'try wp_auto'] * 2},
    # (prove-ps2-cap, 2026-11-23) the fact `capInit`: `init()`'s map read-only, `enableMapMu`'s guard
    # and its reader slots pooled (`capInit_alloc`); (recover-proof, 2026-12-03) with `curVersion` at
    # `nil` and the capability table read-only, its nine inner maps too (`capMapsAcc`, built from the
    # last insert back)
    finish=['ipersist He', 'ipersist Hcm'] + [f'ipersist Hc{k}' for k in range(9)] +
           [f'imod ({_API}.capInit_alloc ⊤ _ _ _ _) $$ [HenabledMap HenableMapMu HcurVersion HcapabilityMaps] with #HCI',
            '· iframe HenabledMap HenableMapMu HcurVersion HcapabilityMaps',
            '  isplitr', '  · iexact He', '  isplitr', '  · iexact Hcm'] +
           [l for k in reversed(range(9)) for l in
            [f'  iapply {_API}.capMapsAcc_ins', '  isplitr', f'  · iexact Hc{k}']] +
           [f'  iapply {_API}.capMapsAcc_empty'] + FIN_PRE[:6],
)

# (prove-smallinits, 2026-11-20) k8s's single-item lists: a func literal, an `errors.New` call, empty
# struct literals, an integer constant and `var _ I = &T{}` checks, translated (until then each
# package's `opaqueInitsOk`); their facts are `True`.
_K8S_ALLOCS = {'k8s_io.utils.clock', 'k8s_io.apimachinery.pkg.util.validation.field',
               'k8s_io.klog.v2.internal.clock'}
for _p, _what in [('k8s_io.apimachinery.pkg.conversion', '`DefaultNameFunc`, a func literal'),
                  ('k8s_io.apimachinery.pkg.runtime.schema', '`EmptyObjectKind`, an empty struct literal'),
                  ('k8s_io.utils.clock', 'its `var _` conversions'),
                  # (2026-12-28) klog's clock: its two `var _` conversions, translated
                  ('k8s_io.klog.v2.internal.clock', 'its `var _` conversions')]:
    # (merge, 2026-11-20) `util/validation/field` is k8s-authz's SPECIAL entry above (its fact
    # `fieldInit`), which allocates the `var _ error = &Error{}` check as these do
    assert _p not in SPECIAL, _p
    SPECIAL[_p] = dict(doc=f'''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers: {_what} (prove-smallinits, 2026-11-20; until then the trust-boundary
axiom `opaqueInitsOk`).''', alloc_types=_ALLOC_ANY,
        # the `&T{}` allocations
        before={'$end': ['try wp_auto', 'repeat (wp_alloc_anon; try wp_auto)']} if _p in _K8S_ALLOCS else {})
# (2026-12-28) logr's `runtimeInfo`, translated: what `New` (klog's `klogLogger`) hands to a sink's `Init`
SPECIAL['github_com.go_logr.logr'] = dict(doc='''Its fact (`logrInit`, `storage/etcd3/Base.lean`): `runtimeInfo` is `RuntimeInfo{CallDepth: 1}`, read-only
for good. Its initializer allocates it and runs its translated initializer, a literal.''',
    alloc_types={'runtimeInfo': 'github_com.go_logr.logr.RuntimeInfo'},
    finish=['ipersist HruntimeInfo'] + FIN_PRE[:6] +
           # (it has no imports: their part is `True`)
           ['isplitl []', '· imodintro; itrivial',
            'imodintro', 'unfold k8s_io.apiserver.pkg.storage.etcd3.logrInit', 'iexact HruntimeInfo'],
)
# (2026-12-28) klog's line buffers: the pool `buffers`, whose `New` returns `new(Buffer)`
SPECIAL['k8s_io.klog.v2.internal.buffer'] = dict(doc='''Its fact (`klogBufferInit`, `storage/etcd3/Base.lean`): `buffers` is a
`sync.Pool` of line buffers, each owned by whoever takes it. Its initializer allocates `buffers` and stores a
`sync.Pool` literal whose `New` returns `new(Buffer)` (2026-12-28).''',
    alloc_types={'buffers': '_root_.Perennial.sync.Pool'},
    imports=['Perennial.Proof.bytes.BufferBasics'],
    before={'buffers': ['repeat (first | (rw [recv_eq_func_mk BAnon BAnon]; wp_auto) | (wp_func_lits; wp_auto) | wp_auto)']},
    finish=['imod sync.init_Pool _ _ iprop(True) k8s_io.apiserver.pkg.storage.etcd3.klogPooled ⊤ ?_ $$ [Hbuffers] with #Hpool',
            'rotate_left',
            '· iframe Hbuffers', '  iapply sync.newSpec_of_true', '  iright', '  wp_start', '  try wp_auto',
            '  wp_alloc b as Hb', '  try wp_auto', '  iStructNamed Hb', '  iapply HΦ',
            '  unfold k8s_io.apiserver.pkg.storage.etcd3.klogPooled k8s_io.apiserver.pkg.storage.etcd3.klogBufferOwn', '  iexists b, []',
            '  isplitr', '  · ipureintro; rfl', '  isplitl [Buffer]', '  · iapply bytes.ownBuffer_new; iexact Buffer',
            '  · iexists _; iexact Tmp'] + FIN_PRE[:6] +
           ['try imodintro', 'unfold k8s_io.apiserver.pkg.storage.etcd3.klogBufferInit', '· iexists _; iframe #; ipureintro; simp [func.nil]', 'rfl'],
)
# (klog-leaves, 2026-11-23; etcd-grove#25) klog's `logging`, translated (zero: no initializer) for `V`
SPECIAL['k8s_io.klog.v2'] = dict(doc='''Its fact (`klogInit`, `storage/etcd3/Base.lean`): of the global `logging`, `verbosity` and
`filterLength` are 0, `logger` is `nil` and `loggerOptions.contextualLogger` is `false`, read-only for good, and
`klogLogger` holds a fixed logger. Its initializer
initializes its imports, allocates `logging` and `commandLine` (zero: they have no initializer), runs `klogLogger`'s
translated initializer, `logr.New(&klogger{})` (2026-12-28), stepping into `logr.New`, `Logger.setSink` and
`klogger.Init`, and runs its `init` functions: the translated `init.0` (`klog.go:426`: the settings and the flags;
2026-12-28, until then a model that did nothing), by its spec (`Spec/k8s_io/klog/v2/init__0.lean`), and `init.1`
(`klog_file.go:52`: the host's name), a trusted no-op (`TrustedCode/k8s_io/klog/v2.lean`).''',
    imports=['Proof.flag.Link', 'Proof.k8s_io.klog.v2.init__0'] +
            [f'Proof.k8s_io.klog.v2.{f}' for f in ('Level__String', 'severityValue__String', 'moduleSpec__String',
                                                   'traceLocation__String', 'loggingT__setVState', 'newFlushDaemon')],
    alloc_types={'timeNow': 'GoFunc', 'logging': 'k8s_io.klog.v2.loggingT', 'commandLine': '_root_.Perennial.flag.FlagSet',
                 'klogLogger': 'github_com.go_logr.logr.Logger'},
    before={'klogLogger': [
        'try wp_auto',
        'ihave #Hrt : (k8s_io.apiserver.pkg.storage.etcd3.logrInit : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:github_com.go_logr.logr}',
        'iunfold k8s_io.apiserver.pkg.storage.etcd3.logrInit at Hrt',
        'wp_alloc sk as Hsk', 'try wp_auto',
        # `logr.New`: `setSink`, then the sink's `Init`
        'wp_func_call', 'wp_call', 'wp_auto', 'wp_method_call', 'wp_call', 'wp_auto',
        'wp_method_call', 'wp_call', 'wp_auto']},
    initfn_apply={'init.«0»': [
        'wp_apply (EtcdGrove.klog.init_0.wp_proof EtcdGrove.klog.loggingT.setVState.wp_proof',
        '    EtcdGrove.klog.newFlushDaemon.wp_proof EtcdGrove.klog.Level.String.wp_proof',
        '    EtcdGrove.klog.severityValue.String.wp_proof EtcdGrove.klog.moduleSpec.String.wp_proof',
        '    EtcdGrove.klog.traceLocation.String.wp_proof EtcdGrove.flag.FlagSet.wp_StringVar',
        '    EtcdGrove.flag.FlagSet.wp_Uint64Var EtcdGrove.flag.FlagSet.wp_BoolVar EtcdGrove.flag.FlagSet.wp_VarText)',
        '  $$ [Hlogging HcommandLine] as ⟨verbosity, filterLength, logger, contextualLogger, filter,'
        '    skipHeaders, addDirHeader, toStderr, legacyStderrThresholdBehavior, traceLocation⟩',
        '· iframe Hlogging HcommandLine', 'try wp_auto']},
    finish=['ipersist verbosity', 'ipersist filterLength', 'ipersist logger', 'ipersist contextualLogger',
            'ipersist filter', 'ipersist skipHeaders', 'ipersist addDirHeader',
            'ipersist toStderr', 'ipersist legacyStderrThresholdBehavior', 'ipersist traceLocation',
            'ipersist HtimeNow', 'ipersist HklogLogger'] + FIN_PRE[:6] +
           ['imodintro', 'unfold k8s_io.apiserver.pkg.storage.etcd3.klogInit',
            'isplitl []', '· iexact verbosity', 'isplitl []', '· iexact filterLength',
            'isplitl []', '· iexact logger', 'isplitl []', '· iexact contextualLogger',
            'isplitl []', '· iexact filter',
            'isplitl []', '· iexact skipHeaders',
            'isplitl []', '· iexact addDirHeader',
            'isplitl []', '· iexact toStderr',
            'isplitl []', '· iexact legacyStderrThresholdBehavior',
            'isplitl []', '· iexact traceLocation',
            'isplitl []', '· iexact HtimeNow',
            '· iexists _; iexact HklogLogger'],
)
# (prove-k8s, 2026-11-20) more k8s lists translated (until then each package's `opaqueInitsOk`); their
# facts are `True`.
SPECIAL['k8s_io.utils.trace'] = dict(doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers: `klogV`, a func literal over `klog.V(lvl).Enabled()` (prove-k8s,
2026-11-20; until then the trust-boundary axiom `opaqueInitsOk`).''', alloc_types=_ALLOC_ANY)
SPECIAL['k8s_io.apimachinery.pkg.apis.«meta».v1.unstructured'] = dict(doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers: `UnstructuredJSONScheme`, an empty struct literal, and the `var _ I =
&T{}` checks (prove-k8s, 2026-11-20; until then the trust-boundary axiom `opaqueInitsOk`).''',
    alloc_types=_ALLOC_ANY,
    # `runtime.Codec` is a named `Serializer`: `≤u` has no transitive instance (notes/perennial-changes.md)
    before={'UnstructuredJSONScheme': ['haveI : k8s_io.apimachinery.pkg.runtime.Codec.ty ≤u '
                'k8s_io.apimachinery.pkg.runtime.Serializer.underlying := '
                '⟨(go.underlying_unfold (t := k8s_io.apimachinery.pkg.runtime.Codec.ty)).trans '
                '(go.underlying_unfold (t := k8s_io.apimachinery.pkg.runtime.Serializer.ty))⟩'],
            '$end': ['try wp_auto', 'repeat (wp_alloc_anon; try wp_auto)']})
# (prove-metav1, 2026-11-27) metav1's `init.1` translated (`localSchemeBuilder.Register(RegisterConversions)`,
# until then `initFuncsOk`) with the two variables it reads, and `ParameterCodec` skipped (its goose config;
# until then `opaqueInitsOk`)
SPECIAL['k8s_io.apimachinery.pkg.apis.«meta».v1'] = dict(doc='''Its fact is `True`. Its initializer allocates
`schemeBuilder` (no initializer: nil) and `localSchemeBuilder`, initializes its imports, runs
`localSchemeBuilder`'s translated initializer (`&schemeBuilder`), its trusted `init.0`
(`register.go`: types registered into `scheme` through `reflect`), whose model is an `opaque` body,
`init.«0».impl` (`TrustedCode/k8s_io/apimachinery/pkg/apis/meta/v1.lean`), which the trust-boundary
axiom `init_0_implOk` says returns (etcd-grove#94, 2026-12-15; until then names-only, the
trust-boundary axiom `initFuncsOk`), and its translated `init.1` (`zz_generated.conversion.go`;
prove-metav1, 2026-11-27, until then `initFuncsOk`), which appends `RegisterConversions` to
`schemeBuilder` (`runtime.SchemeBuilder.Register.wp_proof`). (`ParameterCodec`, until then
`opaqueInitsOk`, is skipped: its goose config.)''',
    alloc_types={'localSchemeBuilder': 'Loc', 'schemeBuilder': 'GoSlice'},
    imports=['Proof.k8s_io.apimachinery.pkg.runtime.SchemeBuilder__Register'],
    after={'init.«1»': ['wp_apply wp_slice_literal (V := GoFunc)', 'isplitr', '· ipureintro; rfl',
                        'iintro %sl ⟨Hsl, -⟩', 'try wp_auto',
                        'ihave Hn := ownSlice_nil (V := GoFunc) (DFrac.own 1)',
                        'ihave Hnc := ownSliceCap_nil (V := GoFunc)',
                        'wp_apply (EtcdGrove.runtime.SchemeBuilder.Register.wp_proof (hG := hG) _ slice.nil [] _ _ _)'
                        ' $$ [HschemeBuilder Hn Hnc Hsl] as -',
                        '· iframe', '  isplitl [] <;> iassumption', 'try wp_auto']})
# (#94, 2026-12-15) its `init.0` trusted, an `opaque` body pinned by goose's `Assumptions`: the axiom
# about the body, with its witness (until then names-only, `initFuncsOk`)
opaque_initfn_cfg(SPECIAL['k8s_io.apimachinery.pkg.apis.«meta».v1'], 'k8s_io.apimachinery.pkg.apis.«meta».v1',
    '`register.go`\'s, types registered into `scheme`',
    '''Go runs it at program start, and Kubernetes starts, so it returns without panicking: it registers fixed
types and conversion functions into the fresh `scheme` (skipped: no Lean name, so no verified code reads
it), the same registrations at every start.''')
# (#94, 2026-12-15) client-go's `features` and `util/consistencydetector`: each `init` trusted, an `opaque`
# body pinned by goose's `Assumptions`: the axiom about the body, with its witness (until then
# names-only, `initFuncsOk`)
SPECIAL['k8s_io.client_go.features'] = opaque_initfn_cfg(dict(doc='''Its fact is `True`. Its initializer initializes its imports, runs the untranslated
initializers of its variables (`X.init`, axioms of the translation), which the trust-boundary axiom
`opaqueInitsOk` says run without panicking, and its trusted `init` (`features.go`: the env-var gates over
the feature table, stored in `featureGates`), whose model is an `opaque` body, `init.«0».impl`
(`TrustedCode/k8s_io/client_go/features.lean`), which the trust-boundary axiom `init_0_implOk` says
returns (etcd-grove#94, 2026-12-15; until then names-only, the trust-boundary axiom `initFuncsOk`).'''),
    'k8s_io.client_go.features',
    '`features.go`\'s, the env-var gates over the feature table stored in `featureGates`',
    '''Go runs it at program start, and Kubernetes starts, so it returns without panicking: it copies the
feature table (map loops, no index), names its call site (`naming.GetNameFromCallsite`, `runtime.Callers`),
and makes the first `Store` into `featureGates`' fresh `atomic.Value` (a non-nil `*featureGatesWrapper`, so
neither of `Store`'s panics). What it writes is reachable only from the names-only `featureGates`, of which
no proof owns anything (what `FeatureGates()` answers is the premise `features.gateIs`).''')
# (#94 N1, 2026-12-15) protobuf's `timestamppb`, types only (`Timestamp`, the type of prometheus `counter`'s
# `createdTs`): its `init` trusted, an `opaque` body pinned by goose's `Assumptions`, with its axiom and witness
SPECIAL['google_golang_org.protobuf.types.known.timestamppb'] = opaque_initfn_cfg(dict(doc='''Its fact is `True`. Its initializer runs its trusted `init` (`timestamp.pb.go`: the protobuf runtime's
registration of the package's file descriptor), whose model is an `opaque` body, `init.«0».impl`
(`TrustedCode/google_golang_org/protobuf/types/known/timestamppb.lean`), which the trust-boundary axiom
`init_0_implOk` says returns (etcd-grove#94, 2026-12-15), and initializes its imports. It has no initialized
variable.'''),
    'google_golang_org.protobuf.types.known.timestamppb',
    '`timestamp.pb.go`\'s, the registration of `google/protobuf/timestamp.proto` in protobuf\'s global registries',
    '''Go runs it at program start, and every program importing protobuf's well-known types starts, so it returns
without panicking: `file_google_protobuf_timestamp_proto_init` builds the descriptor of a well-formed generated
file and registers it once (protobuf-go v1.36.12 `reflect/protoregistry/registry.go:47-65`: it panics only on a
conflicting registration of the same file path or name, which no other package of the program makes). What it
writes (the registries, `File_google_protobuf_timestamp_proto`, the descriptor tables) is untranslated or
skipped, so no verified code reads it.''')
SPECIAL['k8s_io.client_go.util.consistencydetector'] = opaque_initfn_cfg(dict(doc='''Its fact is `True`. Its initializer initializes its imports and runs its trusted `init`
(`data_consistency_detector.go`: `KUBE_WATCHLIST_INCONSISTENCY_DETECTOR` parsed into
`dataConsistencyDetectionForWatchListEnabled`), whose model is an `opaque` body, `init.«0».impl`
(`TrustedCode/k8s_io/client_go/util/consistencydetector.lean`), which the trust-boundary axiom
`init_0_implOk` says returns (etcd-grove#94, 2026-12-15; until then names-only, the trust-boundary axiom
`initFuncsOk`). It has no initialized variable.'''),
    'k8s_io.client_go.util.consistencydetector',
    '`data_consistency_detector.go`\'s, an environment variable parsed into a skipped variable',
    '''Go runs it at program start, and Kubernetes starts, so it returns without panicking: `os.Getenv` and
`strconv.ParseBool` (its error discarded) cannot panic, and it writes only
`dataConsistencyDetectionForWatchListEnabled`, goose-skipped (no Lean name, so no verified code reads it).''')
# (prove-k8s3, 2026-11-21) grpclog's `internal`, imported (types only) so that grpclog's `LoggerV2`
# is its interface: its variables' initializers, translated.
# (#81 D6, 2026-12-02) its fact: the logger variables `LoggerV2Impl` and `DepthLoggerV2Impl` as hook cells
# (`grpclogInternalInit`, `cache/v3/Base.lean`), which `grpclog.SetLoggerV2` stores in
_GLI_BASE = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.internal'
SPECIAL['google_golang_org.grpc.grpclog.internal'] = dict(doc='''Its fact (`grpclogInternalInit`, `cache/v3/Base.lean`; #81 D6, 2026-12-02, until then `True`): the
logger variables `LoggerV2Impl` and `DepthLoggerV2Impl` (no initializers: each holds `nil`) as write-only
hook cells (`hookCell`), which `grpclog.SetLoggerV2`, called by package initializers, stores in. Its
initializer initializes its imports, allocates its variables and runs their translated initializers
(prove-k8s3, 2026-11-21): `severityName`, a slice literal, and the function values `sprintf`, `sprint`,
`sprintln` (`fmt`'s) and `exit` (`os.Exit`).''',
    alloc_types=_ALLOC_ANY,
    imports=['Proof.runtime.InitInv'],
    finish=_hook_alloc_steps('GoInterface', ['LoggerV2Impl', 'DepthLoggerV2Impl']) + FIN_PRE[:6] + [
        'try imodintro', f'unfold {_GLI_BASE}.grpclogInternalInit {_GLI_BASE}.loggerCells',
        f'simp only [{_GI_BASE}.hookCells]', 'iframe #', 'try (imodintro; itrivial)'],
    before={'severityName': ['try wp_auto',
                'wp_apply (wp_slice_literal (l := [go!"INFO", go!"WARNING", go!"ERROR", go!"FATAL"])); '
                'isplitr; (· ipureintro; rfl); iintro %sn -',
                'try wp_auto']})
SPECIAL['k8s_io.apimachinery.pkg.util.wait'] = dict(doc='''Its fact (`waitInit`, `storage/etcd3/Base.lean`; #102, 2026-12-23): `jitterRand` holds
`math/rand`'s `Float64`, read-only for good (`Jitter` calls it). Its initializer initializes its imports, allocates its variables and runs
their translated initializers (prove-k8s, 2026-11-20; until then the trust-boundary axiom
`opaqueInitsOk`): `ErrWaitTimeout` (`ErrorInterrupted` of an `errors.New` error, translated),
`errWaitTimeout` and `internalClock` (empty struct literals), `RealTimer` (a method value),
`ForeverTestTimeout` (a constant product), `NeverStop` (a fresh channel), `jitterRand` (a function
value) and `var _ context.Context = channelContext{}`.''',
    alloc_types=_ALLOC_ANY,
    before={'ErrWaitTimeout': ['try wp_auto', 'wp_apply _root_.Perennial.errors.wp_New_errorString as %xW ⟨#_, #MW⟩',
                               'try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto'],
            'NeverStop': ['try wp_auto', 'wp_apply chan.wp_make1 (V := Unit) as %ch %γ ⟨#His_ch, %Hcap, Hch⟩', 'try wp_auto']},
    finish=['try wp_auto', 'ipersist HjitterRand'] + FIN_PRE[:6] +
           ['imodintro', 'unfold k8s_io.apiserver.pkg.storage.etcd3.waitInit', 'iexact HjitterRand'])
_LB = 'k8s_io.apimachinery.pkg.labels'
SPECIAL[_LB] = dict(doc='''Its fact (`labelsInit`, `storage/etcd3/Base.lean`; #25, 2026-11-21): its shared selectors,
read-only for good, `sharedEverythingSelector` an empty `internalSelector` and `sharedNothingSelector`
a `nothingSelector` (`Everything`, `MatchesNothing`). Its initializer initializes its imports, allocates its variables and runs
their translated initializers (prove-k8s, 2026-11-20; until then the trust-boundary axiom
`opaqueInitsOk`): the operator slices `unaryOperators`, `binaryOperators` (literals) and
`validRequirementOperators` (their `append`), the shared selectors `sharedEverythingSelector` (an
empty `internalSelector` literal) and `sharedNothingSelector` (an empty struct literal), the map
literal `string2token` and `var _ Selector = ValidatedSetSelector{}` (an empty map literal).''',
    alloc_types=_ALLOC_ANY,
    before={'unaryOperators': ['try wp_auto',
                'wp_apply (wp_slice_literal (l := [go!"exists", go!"!"])); isplitr; (· ipureintro; rfl); iintro %su ⟨Su, -⟩',
                'try wp_auto'],
            'binaryOperators': ['try wp_auto',
                'wp_apply (wp_slice_literal (l := [go!"in", go!"notin", go!"=", go!"==", go!"!=", go!"gt", go!"lt"])); '
                'isplitr; (· ipureintro; rfl); iintro %sb ⟨Sb, Cb⟩',
                'try wp_auto'],
            'validRequirementOperators': ['try wp_auto',
                'wp_apply (wp_slice_append (V := GoString) _ _ _ _ _) $$ [Sb Cb Su] as %sv -',
                '· iframe Sb Cb Su',
                'try wp_auto'],
            'sharedEverythingSelector': ['try wp_auto',
                f'wp_apply (wp_slice_literal (V := {_LB}.Requirement) (l := [])); isplitr; (· ipureintro; rfl); iintro %se -',
                'try wp_auto'],
            'string2token': map_lit_steps('Hst', 'GoString', 'w64', 'go.string', f'{_LB}.Token.ty', 11),
            '$end': ['try wp_auto', f'wp_apply (wp_map_make1 (K := GoString) (V := GoString) go.string go.string) as %mvs Hvs',
                     'try wp_auto']},
    finish=['ipersist HsharedEverythingSelector', 'ipersist HsharedNothingSelector'] + FIN_PRE[:6] +
           ['imodintro', 'unfold k8s_io.apiserver.pkg.storage.etcd3.labelsInit', 'isplitl []',
            '· iexists se; rw [show (W64 0 : w64) = W64 (go.arrayLiteralSize []) by rfl]; iexact HsharedEverythingSelector', '· iexists _; iexact HsharedNothingSelector'])
SPECIAL['k8s_io.apimachinery.pkg.util.runtime'] = dict(doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers (prove-k8s, 2026-11-20; until then the trust-boundary axiom
`opaqueInitsOk`): `ReallyCrash` (`true`), `PanicHandlers` and `ErrorHandlers` (slice literals of
function values, one the closure `backoffError` returns, translated: it allocates a
`rudimentaryErrorBackoff` stamped with `time.Now()`).''',
    alloc_types=_ALLOC_ANY,
    before={'PanicHandlers': ['try wp_auto',
                'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %sp -', 'try wp_auto'],
            'ErrorHandlers': ['try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
                'imod machineClockLb_min with #Hmclk',
                'wp_apply (_root_.Perennial.time.wp_Now _) $$ [$Hmclk] as %t0 -', 'try wp_auto',
                'repeat (wp_alloc_anon; try wp_auto)',
                'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %se -', 'try wp_auto']})
_SETS_NEW = 'wp_apply (EtcdGrove.sets.New.wp_proof EtcdGrove.sets.Set.Insert.wp_proof)'
def _newstring_steps(tag, lst):
    """`sets.NewString(lst...)` (its slice literal, then `New[string]`'s spec): `H<tag>`, the set."""
    return ['try wp_auto',
            f'wp_apply (wp_slice_literal (l := {lst})); isplitr; (· ipureintro; rfl); iintro %sl{tag} ⟨S{tag}, -⟩',
            'try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
            f'{_SETS_NEW} $$ [S{tag}] as %r{tag} ⟨H{tag}, -⟩', '· iframe', 'try wp_auto']
SPECIAL['k8s_io.apiserver.pkg.endpoints.request'] = dict(doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers (prove-k8s, 2026-11-20; until then the trust-boundary axiom
`opaqueInitsOk`): `sets.NewString` calls (`sets` with bodies: `New`'s spec), the last of
`namespaceSubresources.List()` (`List`'s).''',
    alloc_types=_ALLOC_ANY,
    imports=['Proof.k8s_io.apimachinery.pkg.util.sets.New', 'Proof.k8s_io.apimachinery.pkg.util.sets.Set__Insert',
             'Proof.k8s_io.apimachinery.pkg.util.sets.List', 'Proof.k8s_io.apimachinery.pkg.util.sets.Set__UnsortedList',
             'Perennial.Proof.slices.Link', 'Perennial.Proof.cmp.Link'],
    before={'specialVerbs': _newstring_steps('1', '[go!"proxy", go!"watch"]'),
            'specialVerbsNoSubresources': _newstring_steps('2', '[go!"proxy"]'),
            'namespaceSubresources': _newstring_steps('3', '[go!"status", go!"finalize"]'),
            'verbsWithSelectors': _newstring_steps('4', '[go!"list", go!"watch", go!"deletecollection"]'),
            'NamespaceSubResourcesForTest': ['try wp_auto', 'wp_method_call', 'wp_call', 'try wp_auto',
                'wp_func_call', 'wp_call', 'try wp_auto',
                'have hsz : GMap.size (EtcdGrove.sets.insertAll (∅ : GMap GoString EtcdGrove.sets.Elem) '
                '[go!"status", go!"finalize"]) ≤ 2 ^ 62 := '
                'Nat.le_trans (EtcdGrove.sets.size_insertAll_le _ _) (by simp [GMap.map_size_empty])',
                "wp_apply (EtcdGrove.sets.List'.wp_proof EtcdGrove.sets.Set.UnsortedList.wp_proof "
                '_root_.Perennial.slices.wp_Sort _root_.Perennial.cmp.wp_Less _ _ _ hsz) $$ [H3] '
                'as %sl5 %ks5 ⟨H3, S5, -⟩', '· iframe',
                'try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
                f'{_SETS_NEW} $$ [S5] as %r5 ⟨H5, -⟩', '· iframe', 'try wp_auto']})
SPECIAL['k8s_io.apiserver.pkg.util.flowcontrol'] = dict(doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs
their translated initializers (prove-k8s2, 2026-11-20; until then the trust-boundary axiom
`opaqueInitsOk`): `readOnlyVerbs = sets.NewString(...)` (`sets` with bodies: `New`'s spec) and the
two interface assertions `var _ fmt.GoStringer = RequestDigest{}` and
`var _ fmt.GoStringer = (*priorityLevelState)(nil)` (conversions to an interface).''',
    alloc_types=_ALLOC_ANY,
    imports=['Proof.k8s_io.apimachinery.pkg.util.sets.New', 'Proof.k8s_io.apimachinery.pkg.util.sets.Set__Insert'],
    before={'readOnlyVerbs': _newstring_steps('1', '[go!"get", go!"list", go!"watch", go!"proxy"]')})
_AE = 'k8s_io.apimachinery.pkg.api.errors'
SPECIAL[_AE] = dict(doc='''Its fact (`apierrorsInit`, `storage/etcd3/Base.lean`; prove-k8s2, 2026-11-20, `True` until then):
`knownReasons` holds, read-only for good, the map of the 19 known reasons (`knownReasonsMap`), which
`IsTimeout` looks reasons up in. Its initializer initializes its imports, allocates its variables and
runs their translated initializers: `var _ error = &StatusError{}` and `knownReasons`, a map literal
of the 19 known reasons (prove-k8s, 2026-11-20; until then the trust-boundary axiom `opaqueInitsOk`).''',
    alloc_types={'knownReasons': 'Loc'},
    before={'knownReasons': ['try wp_auto', 'wp_alloc_anon'] + map_lit_steps('Hkr', 'GoString', 'Unit',
        'k8s_io.apimachinery.pkg.apis.«meta».v1.StatusReason.ty', '(go.GoType.StructType [])', 19)},
    finish=['ipersist HknownReasons', 'ipersist Hkr'] + FIN_PRE[:6] + [
        'imodintro', 'unfold k8s_io.apiserver.pkg.storage.etcd3.apierrorsInit', 'iexists _',
        'iframe HknownReasons',
        'unfold EtcdGrove.apierrors.knownReasonsMap EtcdGrove.apierrors.knownReasons',
        'simp only [List.foldl]', 'iexact Hkr'])
SPECIAL['k8s_io.apimachinery.pkg.util.errors'] = newvars_cfg(dict(
    doc='''Its fact is `True`. Its initializer initializes its imports, allocates `ErrPreconditionViolated` and
runs its translated initializer, an `errors.New` call (prove-smallinits, 2026-11-20; until then the
trust-boundary axiom `opaqueInitsOk`).'''), ['ErrPreconditionViolated'])


# (grpc-model, 2026-12-02, #81 G0) grpc's whole model package translated with its bodies, and the small
# packages it imports translated with theirs: their initializers, proved (no axiom but `binarylog`'s;
# `x/net/trace` no longer imported, #81 D3)


def status_error_steps(x):
    """`x = status.Error(c, msg)`, `c` a constant other than `codes.OK`: `status.Error.wp_linked`."""
    return ['try wp_auto',
            f'wp_apply _root_.Perennial.EtcdGrove.status.Error.wp_linked as %r{x} -',
            '· ipureintro; simp only [google_golang_org.grpc.codes.OK]; exact fun h => absurd (go.intoVal_inj h) (by decide)']


def slice_lit_steps(x):
    return ['try wp_auto',
            f'wp_apply (wp_slice_literal (l := _)); isplitr; (· ipureintro; rfl); iintro %s{x} ⟨S{x}, -⟩',
            'try wp_auto']


# (env80, 2026-12-02, #80 + binarylog (d)) `regexp` (Code/regexp.toml): names only but its initializer, with
# its bodies (binarylog imports it): zero variables, slice and array literals of constants, and `init`'s loop
# over `specialBytes` (`EtcdGrove.regexp.wp_init_specialBytes`, Proof/regexp/SpecialBytes.lean)
SPECIAL['regexp'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variables, initializes `sync`, runs its variables'
translated initializers (slice literals of constants: `noRune`, `noNext`, `anyRuneNotNL`, `anyRune`; the array
literal `matchSize`; the others zero) and its translated `init`, which sets the bits of `specialBytes` for
`QuoteMeta`'s special characters (`Proof/regexp/SpecialBytes.lean`) (env80, 2026-12-02: binarylog imports it).''',
    alloc_types={'specialBytes': 'GoArray w8 16', 'matchPool': 'GoArray _root_.Perennial.sync.Pool 5',
                 'matchSize': 'GoArray w64 5', 'anyRune': 'GoSlice', 'anyRuneNotNL': 'GoSlice',
                 'noNext': 'GoSlice', 'noRune': 'GoSlice', 'arrayNoInts': 'GoArray w64 0',
                 'onePassPool': '_root_.Perennial.sync.Pool', 'bitStatePool': '_root_.Perennial.sync.Pool'},
    imports=['Proof.regexp.SpecialBytes'],
    before={x: slice_lit_steps(x) for x in ['noRune', 'noNext', 'anyRuneNotNL', 'anyRune']} | {
        'matchSize': ['try wp_auto']},
    initfn_apply={'init.«0»': ['wp_apply (EtcdGrove.regexp.wp_init_specialBytes _) $$ HspecialBytes as ⟨%sb, HspecialBytes⟩',
                               'try wp_auto']},
)

_G = SPECIAL['google_golang_org.grpc']
_G['doc'] = _G['doc'].rstrip('.') + """. Since the grpc model's whole package is translated with its
bodies (grpc-model, 2026-12-02, #81 G0), it also runs the translated initializers of its other
variables: `errors.New` of constants (Perennial's `errors.wp_New_errorString`), `status.Error` of
constant codes other than `OK` (`status.Error.wp_linked`; the messages of `context.Canceled` and
`context.DeadlineExceeded` from `context`'s fact), `status.New(codes.OK, "")` (`status.New.wp_proofStatusAt`),
and literals."""
newvars_cfg(_G, ['errConnDrain', 'errConnClosing', 'errConnIdling', 'errNoTransportSecurity',
                 'errTransportCredsAndBundle', 'errNoTransportCredsInBundle',
                 'errTransportCredentialsMissing', 'ErrClientConnTimeout', 'ErrServerStopped'])
_G['alloc_types'].update({
    'DefaultBackoffConfig': 'google_golang_org.grpc.BackoffConfig', 'unaryStreamDesc': 'Loc',
    'invalidDefaultServiceConfigErrPrefix': 'GoString', 'PickFirstBalancerName': 'GoString',
    'grpcStatusDetailsBinHeader': 'GoString', 'errTransportClosing': 'google_golang_org.grpc.connectionError',
    'http2ErrCodeNames': 'GoSlice', 'emptyMethodConfig': 'google_golang_org.grpc.internal.serviceconfig.MethodConfig',
    'errIllegalHeaderWrite': 'GoInterface', 'statusOK': 'Loc', 'errContextCanceled': 'GoInterface',
    'errContextDeadline': 'GoInterface'})
_G['before'].update({
    'errIllegalHeaderWrite': status_error_steps('errIllegalHeaderWrite'),
    'http2ErrCodeNames': slice_lit_steps('http2ErrCodeNames'),
    # `status.Error(codes.Canceled, context.Canceled.Error())`: `Canceled`'s cell and its `errorString`'s
    # field from `context`'s fact
    'errContextCanceled': [
        'ihave #Hcti : (_root_.Perennial.context.isInit : IProp GF) $$ []',
        '· iapply _root_.Perennial.context.isInit_access $$ {Hd:context}',
        'icases Hcti with ⟨-, -, -, -, -, ⟨%xcc, #Hxcc, #Hxcs⟩, #Hxdl, -⟩',
        # (`rw` at `#xcc`: `wp_method_call` would rewrite the first `methods` term, in an `errors.New` variable's
        # `Error()` fact of the context)
        'try wp_auto', 'rw [method_unfold (v := #xcc)]', 'try wp_auto',
        ] + status_error_steps('errContextCanceled'),
    'errContextDeadline': ['try wp_auto', 'rw [method_unfold (t := _root_.Perennial.context.deadlineExceededError.ty)]',
                           'try wp_auto'] + status_error_steps('errContextDeadline'),
    'statusOK': ['try wp_auto',
                 'wp_apply (EtcdGrove.status.New.wp_proofStatusAt _ _) as %sOK #HsOK',
                 'try wp_auto'],
})
_G['imports'].append('Proof.google_golang_org.grpc.internal.status.Methods')

# (#81 group C, helper c4, 2026-12-04) grpc's fact gains, read-only for good, `transportFailureCodes`' slice
# (its literal's codes, `grpcTransportFailureCodes`), which `transportFailure` indexes, and `errTransportClosing`'s
# `connectionError`, which `streamContextErr` returns (both translated initializers, never written after them)
_G['doc'] = _G['doc'].replace('''`resolver`'s registry is frozen''', '''(#81 group C, 2026-12-04)
`transportFailureCodes` holds its literal's codes (`grpcTransportFailureCodes`) and `errTransportClosing` its
`connectionError`, read-only for good; `resolver`'s registry is frozen''')
assert '(#81 group C, 2026-12-04)' in _G['doc']
_j = _G['finish'].index('ipersist HEnableTracing')
_G['finish'][_j + 1:_j + 1] = ['ipersist HtransportFailureCodes', 'ipersist StransportFailureCodes',
                               'ipersist HerrTransportClosing']
_i = _G['finish'].index('iexists _; iframe HdefaultServerOptions')
_G['before']['transportFailureCodes'] = [
    'try wp_auto',
    f'wp_apply (wp_slice_literal (l := {_CB}.grpcTransportFailureCodes)); isplitr; (· ipureintro; rfl); '
    'iintro %stransportFailureCodes ⟨StransportFailureCodes, -⟩',
    'try wp_auto']
_G['finish'][_i:_i] = ['isplitl []',
                       '· iexists _; iframe HtransportFailureCodes StransportFailureCodes',
                       'isplitl []',
                       '· iexact HerrTransportClosing']

# (#81 group C, helper c4, 2026-12-04, second; approved by the grpc lead) and, read-only for good, the client
# transport's other variables: `errStreamDone`, `errHeaderListTooLarge`, `errMalformedFrame` (errors.New: the
# cell, the `*errorString` and its `Error()`), `http2ErrConvTab` (its literal's codes, `grpcHttp2ErrConvTab`)
# and `grpcStatusDetailsBinHeader` (a constant)
_G['doc'] = _G['doc'].replace('''`resolver`'s registry is frozen''', '''(#81 group C, 2026-12-04,
second) `errStreamDone`, `errHeaderListTooLarge`, `errMalformedFrame` hold their `*errorString`s,
`http2ErrConvTab` its literal's codes (`grpcHttp2ErrConvTab`) and `grpcStatusDetailsBinHeader` its constant,
read-only for good; `resolver`'s registry is frozen''')
assert '(#81 group C, 2026-12-04,\nsecond)' in _G['doc']
_G['before']['http2ErrConvTab'] = [
    'try wp_auto',
    f'wp_apply (wp_slice_literal (l := {_CB}.grpcHttp2ErrConvTab)); isplitr; (· ipureintro; rfl); '
    'iintro %shttp2ErrConvTab ⟨Shttp2ErrConvTab, -⟩',
    'try wp_auto']
_j = _G['finish'].index('ipersist HEnableTracing')
_G['finish'][_j + 1:_j + 1] = ['ipersist HerrStreamDone', 'ipersist HerrHeaderListTooLarge',
                               'ipersist HerrMalformedFrame', 'ipersist Hhttp2ErrConvTab',
                               'ipersist Shttp2ErrConvTab', 'ipersist HgrpcStatusDetailsBinHeader']
_i = _G['finish'].index('iexists _; iframe HdefaultServerOptions')
_G['finish'][_i:_i] = ([l for x in ['errStreamDone', 'errHeaderListTooLarge', 'errMalformedFrame']
                        for l in ['isplitl []', f'· iexists x{x}; iframe H{x} M{x}']] +
                       ['isplitl []', '· iexists _; iframe Hhttp2ErrConvTab Shttp2ErrConvTab',
                        'isplitl []', '· iexact HgrpcStatusDetailsBinHeader'])

# (#81 stage A11, helper sa4, 2026-12-04; approved by the grpc lead) and, read-only for good,
# `errIllegalHeaderWrite`'s `*status.Error` (its `status.Error` post's pure part), which `SendHeader` returns
_G['doc'] = _G['doc'].replace('''`resolver`'s registry is frozen''', '''(#81 stage A11, 2026-12-04)
`errIllegalHeaderWrite` holds a non-nil `*status.Error` with a gRPC status, read-only for good;
`resolver`'s registry is frozen''')
assert '(#81 stage A11, 2026-12-04)' in _G['doc']
_G['before']['errIllegalHeaderWrite'] = [
    'try wp_auto',
    'wp_apply _root_.Perennial.EtcdGrove.status.Error.wp_linked as %rerrIllegalHeaderWrite '
    '⟨%HneIHW, -, -, %HtyIHW, %HlIHW, -, %HgsIHW⟩',
    '· ipureintro; simp only [google_golang_org.grpc.codes.OK]; exact fun h => absurd (go.intoVal_inj h) (by decide)']
_j = _G['finish'].index('ipersist HEnableTracing')
_G['finish'][_j + 1:_j + 1] = ['ipersist HerrIllegalHeaderWrite']
_i = _G['finish'].index('iexists _; iframe HdefaultServerOptions')
_G['finish'][_i:_i] = ['isplitl []',
                       '· iexists _; iframe HerrIllegalHeaderWrite; ipureintro; '
                       'exact ⟨HneIHW, HgsIHW, fun ii h => ⟨HtyIHW ii h, HlIHW ii h⟩⟩']

# (#81 group C, helper c5, 2026-12-04, third; authorized by the grpc lead) and, read-only for good,
# `http2ErrCodeNames` (its literal's names, `grpcHttp2ErrCodeNames`), which `errCodeString` indexes
_G['doc'] = _G['doc'].replace('''`resolver`'s registry is frozen''', '''(#81 group C, 2026-12-04,
third) `http2ErrCodeNames` holds its literal's names (`grpcHttp2ErrCodeNames`), read-only for good;
`resolver`'s registry is frozen''')
assert '(#81 group C, 2026-12-04,\nthird)' in _G['doc']
_G['before']['http2ErrCodeNames'] = [
    'try wp_auto',
    f'wp_apply (wp_slice_literal (l := {_CB}.grpcHttp2ErrCodeNames)); isplitr; (· ipureintro; rfl); '
    'iintro %shttp2ErrCodeNames ⟨Shttp2ErrCodeNames, -⟩',
    'try wp_auto']
_j = _G['finish'].index('ipersist HEnableTracing')
_G['finish'][_j + 1:_j + 1] = ['ipersist Hhttp2ErrCodeNames', 'ipersist Shttp2ErrCodeNames']
_i = _G['finish'].index('iexists _; iframe HdefaultServerOptions')
_G['finish'][_i:_i] = ['isplitl []', '· iexists _; iframe Hhttp2ErrCodeNames Shttp2ErrCodeNames']

# (#81 group C, helper c7, 2026-12-04, fourth; approved by the grpc lead; ledger) and, read-only for good,
# `errConnClosing`'s `*errorString` (with its message field, which tells it apart from a fresh `errors.New`) and
# `ErrClientConnClosing`'s `*status.Error` (its `status.Error` post's pure part), which `exitIdleMode` and
# `onCallBegin` return; (#102 item 12, 2026-12-22) with its `statusErrOk`, for `ClientConn.Close`'s caller
_G['doc'] = _G['doc'].replace('''`resolver`'s registry is frozen''', '''(#81 group C, 2026-12-04,
fourth) `errConnClosing` holds its `*errorString` (with its message) and `ErrClientConnClosing` a non-nil
`*status.Error` with a gRPC status, read-only for good; `resolver`'s registry is frozen''')
assert '(#81 group C, 2026-12-04,\nfourth)' in _G['doc']
_G['before']['errConnClosing'] = [
    'try wp_auto',
    'wp_apply _root_.Perennial.errors.wp_New_errorString as %xerrConnClosing ⟨#FerrConnClosing, #MerrConnClosing⟩']
_G['before']['ErrClientConnClosing'] = [
    'try wp_auto',
    'wp_apply _root_.Perennial.EtcdGrove.status.Error.wp_linked as %rErrClientConnClosing '
    '⟨%HneCCC, #HsokCCC, -, %HtyCCC, %HlCCC, -, %HgsCCC⟩',
    '· ipureintro; simp only [google_golang_org.grpc.codes.OK]; exact fun h => absurd (go.intoVal_inj h) (by decide)']
_j = _G['finish'].index('ipersist HEnableTracing')
_G['finish'][_j + 1:_j + 1] = ['ipersist HerrConnClosing', 'ipersist HErrClientConnClosing']
_i = _G['finish'].index('iexists _; iframe HdefaultServerOptions')
_G['finish'][_i:_i] = ['isplitl []', '· iexists xerrConnClosing; iframe HerrConnClosing FerrConnClosing',
                       'isplitl []',
                       '· iexists _; iframe HErrClientConnClosing HsokCCC; ipureintro; '
                       'exact ⟨HneCCC, HgsCCC, fun ii h => ⟨HtyCCC ii h, HlCCC ii h⟩⟩']
# (#102, 2026-12-25) `EnableTracing` is a variable set at the start (`fixCell`), no longer read-only from initialization on: etcd's `main`
# stores `false` in it. The initializers of `TRACING` make it read-only (`tracingOff`, `Proof/google_golang_org/grpc/TracingOff.lean`)
_G['finish'][_G['finish'].index('ipersist HEnableTracing')] = \
    'imod (EtcdGrove.fixCell_alloc ⊤ EtcdGrove.grpcFixers _ false) $$ HEnableTracing with #HEnableTracing'
for _a, _b in [('`EnableTracing` holds `false` for good;', '`EnableTracing` holds `false`, set at the program\'s start only (`EtcdGrove.fixCell`; #102, 2026-12-25);'),
               ('''No translated code writes
`EnableTracing`; a program that writes it (etcd's `embed` at log level debug, grpc-proxy `--debug`)
gets no proof: it would need the cell, which `finish` makes persistent''', '''Of the translated code only
etcd's `main` writes `EnableTracing` in a proof: `false`, before any package of `EtcdGrove.grpcFixers` is initialized and before its start is
over; a program that writes `true` (etcd's `embed` at log level debug, grpc-proxy `--debug`) gets no proof''')]:
    assert _a in _G['doc'], _a
    _G['doc'] = _G['doc'].replace(_a, _b)

_GIC = SPECIAL['google_golang_org.grpc.internal']
_GIC['alloc_types'].update({'KeepaliveMinPingTime': 'w64', 'KeepaliveMinServerPingTime': 'w64',
                            'GRPCResolverSchemeExtraMetadata': 'GoString', 'UserSetDefaultScheme': 'Bool',
                            'TimeAfterFunc': 'GoFunc', 'NewStreamWaitingForResolver': 'GoFunc',
                            'AsyncReporterCleanupDelegate': 'GoFunc'})
_GIC.setdefault('before', {}).update({x: ['try wp_auto', 'try wp_func_lits', 'try wp_auto'] for x in
                                      ['TimeAfterFunc', 'NewStreamWaitingForResolver', 'AsyncReporterCleanupDelegate']})
_GIC['doc'] = _GIC['doc'].rstrip('.') + """; and (grpc-model, 2026-12-02, #81 G0) it runs the translated
initializers of the variables grpc's translated call path reads (`KeepaliveMinPingTime`,
`KeepaliveMinServerPingTime`, `GRPCResolverSchemeExtraMetadata`, `UserSetDefaultScheme`: constants;
`TimeAfterFunc`, `NewStreamWaitingForResolver`, `AsyncReporterCleanupDelegate`: function literals)."""

SPECIAL['compress.gzip'] = newvars_cfg(dict(
    doc="""Its fact is `True`. Its initializer allocates `ErrChecksum`, `ErrHeader` and `le`, initializes its
imports and runs their translated initializers (grpc-model, 2026-12-02, #81 G0): `errors.New` of constants
and the load of `binary.LittleEndian` (`encoding/binary`'s fact).""",
    alloc_types={'le': '_root_.Perennial.encoding.binary.littleEndian'},
    before={'le': ['ihave #Hbin := _root_.Perennial.encoding.binary.isInit_access $$ {Hd:encoding.binary}',
                   'icases Hbin with ⟨#HLE, -⟩', 'try wp_auto']},
), ['ErrChecksum', 'ErrHeader'])

_GBO = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.backoff'
SPECIAL['google_golang_org.grpc.backoff'] = dict(
    doc="""Its fact (`backoffInit`, `cache/v3/Base.lean`; grpc-model, 2026-12-02, #81 G0): `DefaultConfig`
holds its literal for good (no translated code writes it; `internal/backoff`'s initializer reads it). Its
initializer allocates it and runs its translated initializer, a struct literal of constants.""",
    alloc_types={'DefaultConfig': 'google_golang_org.grpc.backoff.Config'},
    finish=['ipersist HDefaultConfig'] + FIN_PRE[:6] + ['try imodintro', f'unfold {_GBO}.backoffInit',
                                                         'iexists _; iexact HDefaultConfig'],
)
SPECIAL['google_golang_org.grpc.internal.backoff'] = newvars_cfg(dict(
    doc="""Its fact is `True`. Its initializer allocates `DefaultExponential` and `ErrResetBackoff`,
initializes its imports and runs their translated initializers (grpc-model, 2026-12-02, #81 G0): a struct
literal of `backoff.DefaultConfig` (its load: `backoff`'s fact) and `errors.New` of a constant.""",
    alloc_types={'DefaultExponential': 'google_golang_org.grpc.internal.backoff.Exponential'},
    before={'DefaultExponential': [
        f'ihave #Hbo : ({_GBO}.backoffInit (hG := hG) : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.backoff}',
        f'unfold {_GBO}.backoffInit',
        'icases Hbo with ⟨%dc, #Hdc⟩', 'try wp_auto']},
), ['ErrResetBackoff'])

SPECIAL['google_golang_org.grpc.internal.serviceconfig'] = dict(
    doc="""Its fact is `True`. Its initializer initializes its import (`grpclog`), allocates `logger` and
""" + _LOGGER_DOC + ' (grpc-model, 2026-12-02, #81 G0).',
    alloc_types={'logger': 'GoInterface'},
    before={'logger': logger_steps()},
    imports=['Proof.google_golang_org.grpc.grpclog.Component'],
)

_GEI = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.encoding.internal'
SPECIAL['google_golang_org.grpc.encoding.internal'] = dict(
    doc="""Its fact (`encodingInternalInit`, `cache/v3/Base.lean`; grpc-model, 2026-12-02, #81 G0): its hook
variable `RegisterCompressorForTesting`'s cell in an init-time invariant (`hookCell`), which `encoding`'s
`init` writes. Its initializer allocates it (no initializer: `nil`) and puts it in its invariant.""",
    alloc_types={'RegisterCompressorForTesting': 'GoInterface'},
    imports=['Proof.google_golang_org.grpc.internal.Hooks'],
    finish=['imod (EtcdGrove.grpcInternal.hookCell_alloc (hG := hG) (V := GoInterface) ⊤ _ _) $$ '
            'HRegisterCompressorForTesting with #CRC'] + FIN_PRE[:6] + [
            'try imodintro', f'unfold {_GEI}.encodingInternalInit', 'iframe #', 'try (imodintro; itrivial)'],
)

_GEN = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.encoding'
SPECIAL['google_golang_org.grpc.encoding'] = dict(
    doc="""Its fact (`encodingInit`, `cache/v3/Base.lean`; grpc-model, 2026-12-02, #81 G0): `registeredCodecs`
holds a map for good, whose contents are in an init-time invariant (`initInv`), for `RegisterCodecV2`,
which package initializers call (`encoding/proto`'s `init`). Its initializer allocates `registeredCompressor`
and `registeredCodecs`, initializes its imports, runs their translated initializers (empty maps) and its
translated `init` function, which stores a closure in `encoding/internal`'s `RegisterCompressorForTesting`,
through that package's hook cell (`wp_store_hook`).""",
    alloc_types={'registeredCompressor': 'Loc', 'registeredCodecs': 'Loc'},
    before={'registeredCompressor': map_lit_steps('Hrcp', 'GoString', 'GoInterface', 'go.string',
                                                  'google_golang_org.grpc.encoding.Compressor.ty', 0),
            'registeredCodecs': map_lit_steps('Hrcd', 'GoString', 'GoInterface', 'go.string', 'go.any', 0)},
    imports=['Proof.google_golang_org.grpc.internal.Hooks'],
    after={'init.«0»': [
        f'ihave #Hei : ({_GEI}.encodingInternalInit (hG := hG) : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.encoding.internal}',
        f'unfold {_GEI}.encodingInternalInit',
        'try wp_auto', 'try wp_func_lits', 'try wp_auto',
        'wp_apply (EtcdGrove.grpcInternal.wp_store_hook (V := GoInterface) (t := go.any) _ _ _ _) $$ [Hei Hown] as Hown',
        '· iframe Hei Hown',
        'try wp_auto']},
    finish=['ipersist HregisteredCodecs',
            f'imod (EtcdGrove.grpcInternal.initInv_alloc (hG := hG) {_GEN}.codecsN ⊤ '
            'iprop(∃ M : GMap GoString GoInterface, (mHrcd ↦$ M : IProp GF))) $$ [Hrcd] with ⟨%γC, #HC⟩',
            '· inext; iexists _; iexact Hrcd'] + FIN_PRE[:6] + [
            'try imodintro', f'unfold {_GEN}.encodingInit', 'iexists mHrcd, γC', 'iframe #'],
)

SPECIAL['google_golang_org.grpc.encoding.proto'] = dict(
    doc="""Its fact is `True`. Its initializer initializes its import (`encoding`) and runs its translated
`init` function (grpc-model, 2026-12-02, #81 G0), `encoding.RegisterCodecV2(&codecV2{})`, whose insert in
`encoding`'s `registeredCodecs` goes through `encoding`'s init-time invariant (`wp_initMap_insert`); the
key is `strings.ToLower("proto")` (`strings.ToLower`'s spec).""",
    imports=['Proof.google_golang_org.grpc.internal.Hooks', 'Proof.strings.ToLower'],
    after={'init.«0»': [
        f'ihave #Hen : ({_GEN}.encodingInit (hG := hG) : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.encoding}',
        f'unfold {_GEN}.encodingInit',
        'icases Hen with ⟨%mpc, %γC, #Hrc, #HC⟩',
        'try wp_auto', 'wp_alloc_anon', 'try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
    ] + ['try wp_method_call', 'try wp_auto', 'try simp only [_root_.Perennial.google_golang_org.grpc.encoding.proto.Name]',
         'try wp_auto'] * 3 + [
        'wp_apply EtcdGrove.strings.ToLower.wp_proof as %lname -',
        'try wp_auto',
        'wp_apply (EtcdGrove.grpcInternal.wp_initMap_insert (V := GoInterface) _ go.string _ _ _ _ _ _) $$ [HC Hown] as Hown',
        '· iframe HC Hown',
        'try wp_auto']},
)

_GRS = '_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.resolver'
SPECIAL['google_golang_org.grpc.resolver']['doc'] = """Its fact (`resolverInit`, `cache/v3/Base.lean`;
grpc-model, 2026-12-02, #81 G0, until then `True`): `m` holds a map for good, whose contents are in an
init-time invariant (`initInv`), for `Register`, which package initializers call (the `init`s of
`internal/resolver/passthrough` and `unix`). Its initializer allocates its two variables and runs their
translated initializers (`m = make(map[string]Builder)`, `defaultScheme = "passthrough"`,
`resolver.go:38-43`), after initializing its imports."""
SPECIAL['google_golang_org.grpc.resolver']['imports'] = ['Proof.google_golang_org.grpc.internal.Hooks',
                                                         'Proof.google_golang_org.grpc.resolver.Registry']
# (#81 grpc registry, 2026-12-03) the invariant's resource is `regR` (open, `γW` whole at `false`)
SPECIAL['google_golang_org.grpc.resolver']['doc'] += """ (#81 grpc registry, 2026-12-03) The invariant's
resource is `regR` (`regR_alloc`: open, nothing registered), which grpc's initializer freezes."""
SPECIAL['google_golang_org.grpc.resolver']['finish'] = [
    'ipersist Hm',
    'imod (EtcdGrove.grpcResolver.regR_alloc mb) $$ Hmb with ⟨%γW, HRr⟩',
    f'imod (EtcdGrove.grpcInternal.initInv_alloc (hG := hG) {_GRS}.mapN ⊤ '
    f'({_GRS}.regR mb γW)) $$ [HRr] with ⟨%γR, #HR⟩',
    '· inext; iexact HRr'] + FIN_PRE[:6] + [
    'try imodintro', f'unfold {_GRS}.resolverInit', 'iexists mb, γR, γW', 'iframe #']


def resolver_register_steps(p, inserts):
    """An `init`'s `resolver.Register(b)`s: each an insert in `m`, through `resolver`'s init-time
    invariant (`regR`; #81 grpc registry, 2026-12-03: the package `p` runs knowing it is not initialized,
    which refutes the frozen state). `inserts`: each insert's lemma and its arguments after `hself`."""
    st = f'pkg_id.google_golang_org.grpc.internal.resolver.{p}'
    out = [f'ihave #Hrs : ({_GRS}.resolverInit (hG := hG) : IProp GF) $$ []',
           '· iapply isPkgInit_access $$ {Hd:google_golang_org.grpc.resolver}',
           f'unfold {_GRS}.resolverInit',
           'icases Hrs with ⟨%mpr, %γR, %γW, #Hmr, #HR⟩']
    for lemma, args, pat in inserts:
        out += ['try wp_auto',
                'wp_alloc_anon',
                'try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
                'try wp_method_call', 'try wp_auto', 'try simp only [_root_.Perennial.google_golang_org.grpc.internal.resolver.passthrough.scheme]', 'try wp_auto',
                f'wp_apply (EtcdGrove.grpcResolver.{lemma} {st} (by mem_tac) _ _ _ {args} _ _) $$ [HR Hown] as {pat}',
                '· iframe HR Hown']
    return out + ['try wp_auto']


SPECIAL['google_golang_org.grpc.internal.resolver.passthrough'] = dict(
    doc="""Its fact (`passthroughInit`, `cache/v3/Base.lean`; #81 grpc registry, 2026-12-03, until then `True`):
its builder is registered. Its initializer initializes its import (`resolver`) and runs its translated
`init` function (grpc-model, 2026-12-02, #81 G0), `resolver.Register(&passthroughBuilder{})`, whose insert in
`resolver`'s registry goes through `resolver`'s init-time invariant (`wp_reg_insert_pt`), knowing its own
package is not initialized (`wp_package_init_lb_self`: the registry is not frozen yet).""",
    imports=['Proof.google_golang_org.grpc.internal.Hooks', 'Proof.google_golang_org.grpc.resolver.Registry'],
    self_off=True,
    after={'init.«0»': resolver_register_steps('passthrough', [('wp_reg_insert_pt', '_ ⟨_, rfl⟩', '⟨Hown, #HW⟩')])},
    # the fact: the registry invariant's `γW`, discarded by the insert (no update after the body: no `wp_fupd`)
    fupd=False,
    finish=['iframe Hown', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _', 'is_pkg_init_finish',
            f'try unfold {_GRS}.passthroughInit', 'imodintro', 'iexists mpr, γR, γW', 'iframe #'],
)
SPECIAL['google_golang_org.grpc.internal.resolver.unix'] = dict(
    doc="""Its fact is `True`. Its initializer initializes its imports and runs its translated `init` function
(grpc-model, 2026-12-02, #81 G0), `resolver.Register(&builder{scheme: unixScheme})` and the same at
`unixAbstractScheme`, whose inserts in `resolver`'s registry go through `resolver`'s init-time invariant
(`wp_reg_insert_other`), knowing its own package is not initialized (`wp_package_init_lb_self`: the
registry is not frozen yet; #81 grpc registry, 2026-12-03).""",
    imports=['Proof.google_golang_org.grpc.internal.Hooks', 'Proof.google_golang_org.grpc.resolver.Registry'],
    self_off=True,
    after={'init.«0»': resolver_register_steps('unix', [('wp_reg_insert_other', '_ _ ⟨by decide, by decide⟩', 'Hown')] * 2)},
)



# (real start-up, 2026-12-24, notes/real-startup-plan.md) Packages of etcdmain's Go import closure whose initializers
# the model did not run: translated for their initializers only, their facts `True` (`Base.lean`; nothing translated
# reads their variables).
_START_DOC = """Its fact is `True`. Its initializer initializes its imports, allocates its variables and runs their
translated initializers"""
SPECIAL['github_com.coreos.go_systemd.v22.journal'] = dict(
    doc=_START_DOC + """ (`journal_unix.go`: `journalSocket`, a string constant).""", alloc_types=_ALLOC_ANY)
SPECIAL['sigs_k8s_io.yaml'] = dict(
    doc="""Its fact is `True`. Its initializer initializes its imports and allocates its variable `fieldCache`, zero.""",
    alloc_types=_ALLOC_ANY)
SPECIAL['os.user'] = dict(
    doc=_START_DOC + """ (`colon`, a one-byte slice, and constants; `cache` is zero). The pure-Go variant of the
package (tag `osusergo`).""",
    before={'colon': slice_lit_steps('cl')}, alloc_types=_ALLOC_ANY)
SPECIAL['golang_org.x.net.context'] = dict(
    doc=_START_DOC + """ (`context.go`: `Canceled =
context.Canceled` and `DeadlineExceeded = context.DeadlineExceeded`, read off `context`'s fact).""",
    alloc_types=_ALLOC_ANY,
    before={'DeadlineExceeded': [
        'ihave #Hcti : (_root_.Perennial.context.isInit : IProp GF) $$ []',
        '· iapply _root_.Perennial.context.isInit_access $$ {Hd:context}',
        'icases Hcti with ⟨-, -, -, -, -, ⟨%xcc, #Hxcc, -⟩, #Hxdl, -⟩', 'try wp_auto']})


FLIT_STEPS = ['try wp_auto', 'wp_func_lits', 'try wp_auto']


def slice_lit_steps2(x):
    """`slice_lit_steps`, for a literal with an element that takes a step (an untyped `nil`, a conversion)."""
    return ['try wp_auto', 'wp_apply (wp_slice_literal (l := _))', 'wp_func_lits', 'wp_auto', 'isplitr',
            '· ipureintro; rfl', f'iintro %s{x} ⟨S{x}, -⟩', 'try wp_auto']


SPECIAL['github_com.google.uuid'] = dict(
    doc=_START_DOC + """: the array literals `Max` and
`xvalues`, `jsonNull` (`[]byte("null")`), `timeNow = time.Now`, `rander = rand.Reader`, `ifname`, `poolEnabled`,
`poolPos`. The four name-space UUIDs (`NameSpaceDNS`, ...; `hash.go:15-18`) are goose `[[skip]]`s.""",
    alloc_types=_ALLOC_ANY,
    before={'jsonNull': ['wp_apply wp_string_to_bytes go!"null" as %sn -', 'try wp_auto'],
            'rander': ['ihave #HcrR := _root_.Perennial.crypto.rand.isInitialized_access $$ {Hd:crypto.rand}',
                       'iunfold _root_.Perennial.crypto.rand.isInitialized at HcrR', 'try wp_auto']},
    rec_depth=100000, heavy=True)
# (real start-up, 2026-12-24) the rest of etcd's `main` closure: the packages cobra's commands, the grpc proxy
# and embed's logger import
SPECIAL['github_com.tmc.grpc_websocket_proxy.wsproxy'] = dict(
    doc=_START_DOC + """: two strings, the map
literal `defaultHeadersToForward` and `upgrader`, a struct literal with a function literal (built, not called).""",
    alloc_types=_ALLOC_ANY,
    before={'defaultHeadersToForward': map_lit_steps('Hhf', 'GoString', 'Bool', 'go.string', 'go.bool', 4),
            'upgrader': FLIT_STEPS})
SPECIAL['github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors'] = dict(
    doc=_START_DOC + """: the slice literal
`AllCodes` of the 17 status codes; `var _ Reporter = NoopReporter{}` runs a conversion only.""",
    alloc_types=_ALLOC_ANY, before={'AllCodes': slice_lit_steps('ac')})
SPECIAL['go_etcd_io.etcd.client.pkg.v3.srv'] = dict(
    doc=_START_DOC + """: the function values
`lookupSRV = net.LookupSRV` and `resolveTCPAddr = net.ResolveTCPAddr` (taken, not called).""",
    alloc_types=_ALLOC_ANY)
SPECIAL['gopkg_in.natefinch.lumberjack_v2'] = dict(
    doc=_START_DOC + """: the function values
`osChown = os.Chown`, `currentTime = time.Now` and `osStat = os.Stat` (taken, not called) and `megabyte`.""",
    alloc_types=_ALLOC_ANY)
SPECIAL['go_etcd_io.etcd.pkg.v3.osutil'] = dict(
    doc="""Its fact (`osutilInit`, `Base.lean`): the two mutexes with their invariants, over the empty list of
handlers. Its initializer initializes its imports, allocates its variables and stores the function value
`setDflSignal = dflSignal` (not called); the two mutexes and `interruptHandlers` are zero.""",
    alloc_types={'interruptRegisterMu': '_root_.Perennial.sync.Mutex', 'interruptExitMu': '_root_.Perennial.sync.Mutex',
                 'interruptHandlers': 'GoSlice', 'setDflSignal': '_'},
    finish=['imod mono_list_own_alloc (GF := GF) ([] : List GoFunc) with ⟨%γl, Hhs, -⟩',
            'icases (authHalves γl []).2 $$ Hhs with ⟨Hh1, Hh2⟩',
            'imod token_alloc (GF := GF) with ⟨%γt, Htk⟩',
            'imod sync.init_Mutex (registerInv γl) ⊤ (globalAddr interruptRegisterMu) $$ HinterruptRegisterMu '
            '[HinterruptHandlers Hh1] with ⟨%γr, #Hmr⟩',
            '· inext; iunfold registerInv; iexists slice.nil, []',
            '  iframe HinterruptHandlers Hh1',
            '  isplitl []',
            '  · iapply ownSlice_nil',
            '  · iapply ownSliceCap_nil',
            'imod sync.init_Mutex (exitTok γt) ⊤ (globalAddr interruptExitMu) $$ HinterruptExitMu [Htk] with ⟨%γe, #Hme⟩',
            '· inext; iunfold exitTok; iexact Htk',
            'imod inv_alloc handlersN ⊤ (handlersInv γl γt) $$ [Hh2] with #Hhi',
            '· inext; iunfold handlersInv; iexists []; iframe Hh2; ileft; iapply BigSepL.bigSepL_nil.2; itrivial'] +
           FIN_PRE[:6] + ['imodintro', 'iunfold osutilInit', 'iexists γr, γe, γl, γt', 'iframe Hmr Hme Hhi'])
SPECIAL['go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter'] = newvars_cfg(dict(
    doc=_START_DOC + """ (`errAlreadySentHeader`,
an `errors.New` error)."""), ['errAlreadySentHeader'])
SPECIAL['go_uber_org.zap.zapgrpc'] = dict(
    doc=_START_DOC + """ (`_grpcToZapLevel`, a map
literal of four levels).""",
    alloc_types=_ALLOC_ANY,
    before={'_grpcToZapLevel': map_lit_steps('Hgz', 'w64', 'w8', 'go.int', '_root_.Perennial.go_uber_org.zap.zapcore.Level.ty', 4)})
SPECIAL['github_com.spf13.cobra'] = dict(
    doc=_START_DOC + """: constants, an empty map and a
mutex. `templateFuncs` and `configEnvVarPrefixSubstRegexp` are goose `[[skip]]`s.""",
    alloc_types=_ALLOC_ANY,
    before={'EnablePrefixMatching': ['unfold defaultPrefixMatching defaultCommandSorting defaultCaseInsensitive '
                                     'defaultTraverseRunHooks', 'try wp_auto'],
            'flagCompletionFunctions': map_lit_steps('Hfc', 'Loc', 'GoFunc',
                '(go.GoType.PointerType _root_.Perennial.github_com.spf13.pflag.Flag.ty)',
                '_root_.Perennial.github_com.spf13.cobra.CompletionFunc.ty', 0)})
_EMB_ERRF = {
    'ErrConflictBootstrapFlags': 'multiple discovery or bootstrap flags are set. Choose one of "initial-cluster", '
                                 '"discovery-endpoints" or "discovery-srv"',
    'ErrUnsetAdvertiseClientURLsFlag': '--advertise-client-urls is required when --listen-client-urls is set explicitly',
    'ErrLogRotationInvalidLogOutput': '--log-outputs requires a single file path when --log-rotate-config-json is defined'}
_EMB_VARS = ['CompactorModePeriodic', 'CompactorModeRevision', 'DefaultInitialAdvertisePeerURLs', 'DefaultAdvertiseClientURLs',
             'defaultHostname', 'defaultHostStatus']
SPECIAL['go_etcd_io.etcd.server.v3.embed'] = newvars_cfg(dict(
    doc="""Its fact (`embedInit`, `embed/PkgInit.lean`): the compactor modes, the default advertised URLs and the
machine's default host hold their values for good. Its initializer initializes its imports, runs its variables'
translated initializers (`config.go`) and its `init()`, `defaultHostname, defaultHostStatus =
netutil.GetDefaultHost()`, whose spec is a hypothesis nobody has proved (`hhost`,
`Spec/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`).""",
    imports=['Spec.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost'],
    after={'init.«0»': ['wp_apply hhost $$ {Hd:go_etcd_io.etcd.pkg.v3.netutil} as %hHost %eHost -', 'try wp_auto']},
    finish=[f'ipersist H{x}' for x in _EMB_VARS] + FIN_PRE[:6] + [
        'imodintro', 'unfold embedInit'] + [f'iframe H{x}' for x in _EMB_VARS[:4]] + [
        'isplitl []', '· iexists _; iexact HdefaultHostname', '· iexists _; iexact HdefaultHostStatus']),
    [*_EMB_ERRF, 'ErrMissingClientTLSInfoForMetricsURL'], errorf=_EMB_ERRF)
SPECIAL['go_etcd_io.etcd.server.v3.embed']['alloc_types'] = _ALLOC_ANY
SPECIAL['runtime.trace'] = newvars_cfg(dict(
    doc=_START_DOC + """ (`annotation.go`, `batch.go`:
constants, the pointer `noopRegion = &Region{}`, two `errors.New` errors).""",
    before={}), ['errOverflow', 'errEOB'])
SPECIAL['runtime.trace']['alloc_types'] = _ALLOC_ANY
_PROF_TBL = ['profileDecoder', 'valueTypeDecoder', 'sampleDecoder', 'labelDecoder', 'mappingDecoder', 'locationDecoder',
             'lineDecoder', 'functionDecoder']
SPECIAL['internal.profile'] = newvars_cfg(dict(
    doc=_START_DOC + """: the decoders' tables (slice literals
of function literals, built and not called) and two `fmt.Errorf` errors without verbs.""",
    before={x: slice_lit_steps2(x) for x in _PROF_TBL}), ['errMalformed', 'ErrNoData'],
    errorf={'errMalformed': 'malformed profile format', 'ErrNoData': 'empty input file'})
SPECIAL['internal.profile']['alloc_types'] = _ALLOC_ANY
# (p2-su-omit stage 2) cheap initializers of etc/omitted-inits.txt's old lines
SPECIAL['encoding.csv'] = newvars_cfg(dict(doc=_START_DOC + """ (five `errors.New` errors).""", before={}),
    ['ErrBareQuote', 'ErrQuote', 'ErrFieldCount', 'ErrTrailingComma', 'errInvalidDelim'])
SPECIAL['google_golang_org.grpc.internal.buffer'] = newvars_cfg(dict(
    doc=_START_DOC + """ (`errBufferClosed`, an `errors.New` error).""", before={}), ['errBufferClosed'])
SPECIAL['mime.quotedprintable'] = dict(
    doc=_START_DOC + """ (`crlf`, `lf` and `softSuffix`, conversions of constant strings to byte slices, and the
string `lwspChar`).""", alloc_types=_ALLOC_ANY,
    before={x: ['try wp_auto', f'wp_apply wp_string_to_bytes {l} as %s{x} -', 'try wp_auto']
            for x, l in (('crlf', 'go!"\\r\\n"'), ('lf', 'go!"\\n"'), ('softSuffix', 'go!"="'))})
_WS_ERRS = ['ErrBadHandshake', 'errInvalidCompression', 'errMalformedURL', 'ErrCloseSent', 'ErrReadLimit',
            'errBadWriteOpCode', 'errWriteClosed', 'errInvalidControlFrame']
SPECIAL['github_com.gorilla.websocket'] = newvars_cfg(dict(
    doc=_START_DOC + """ (eight `errors.New`
errors; the pointers `DefaultDialer`, `errWriteTimeout`, `errUnexpectedEOF` (which calls `io.ErrUnexpectedEOF.Error()`)
and the proxy's two; `validReceivedCloseCodes`' map literal; `keyGUID`; `isTokenOctet`'s array literal;
`proxy_socks5Errors`), then its translated `init()` (`proxy.go`: `proxy_RegisterDialerType("http", f)`, which makes the
map of proxy dialers and stores `f`, not called). `flateReaderPool`, a `sync.Pool` whose `New` is a function literal,
stores the function without calling it.""",
    before={'flateReaderPool': FLIT_STEPS, 'DefaultDialer': ['try wp_auto'], 'errWriteTimeout': ['try wp_auto'],
            'errUnexpectedEOF': ['ihave #Hio := _root_.Perennial.io.isInit_access $$ {Hd:io}',
                                 'iunfold _root_.Perennial.io.isInit at Hio', 'iNamed Hio',
                                 'iunfold _root_.Perennial.errors.newVar at HErrUnexpectedEOF',
                                 'icases HErrUnexpectedEOF with ⟨%xeof, #Heof, -, #Meof⟩',
                                 'try wp_auto', 'wp_apply Meof'] + ['try wp_auto'],
            'validReceivedCloseCodes': map_lit_steps('Hvr', 'w64', 'Bool', 'go.int', 'go.bool', 14),
            'keyGUID': ['wp_apply wp_string_to_bytes go!"258EAFA5-E914-47DA-95CA-C5AB0DC85B11" as %skg -', 'try wp_auto'],
            'proxy_allProxyEnv': slice_lit_steps('pa'),
            'proxy_noProxyEnv': slice_lit_steps('pn'),
            'proxy_socks5Errors': slice_lit_steps('px')},
    after={'init.«0»': ['wp_func_lits', 'try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
                        'wp_apply (wp_map_make1 (K := GoString) (V := GoFunc) go.string _) as %mps Hmps', 'try wp_auto',
                        'wp_apply (wp_mapInsert (K := GoString) (V := GoFunc) go.string) $$ Hmps as Hmps', 'try wp_auto']},
    rec_depth=100000, heavy=True), _WS_ERRS)
SPECIAL['github_com.gorilla.websocket']['alloc_types'] = _ALLOC_ANY
SPECIAL['github_com.sirupsen.logrus'] = dict(
    doc=_START_DOC + """ (`handlers`, `bufferPool`,
`minimumCallerDepth`, `ErrorKey`, `std = New()`, `AllLevels`, `levelPrefixOnce = sync.OnceValues(f)`, `baseTimestamp =
time.Now()`; the interface checks `var _ I = (*T)(nil)`).""",
    before={'handlers': slice_lit_steps('hd'), 'bufferPool': FLIT_STEPS + ['wp_alloc_anon', 'try wp_auto'],
            'std': ['ihave #Hstderr : (∃ f : Loc, typedPointsto (globalAddr _root_.Perennial.os.Stderr) f DFrac.discard : IProp GF) $$ []',
                    '· iapply (show isPkgInit (PROP := IProp GF) pkg_id.os ⊢ ∃ f : Loc, typedPointsto (globalAddr _root_.Perennial.os.Stderr) f DFrac.discard from by',
                    '    with_unfolding_all exact (isPkgInit_access (PROP := IProp GF) pkg_id.os).trans sep_elim_left) $$ {Hd:os}',
                    'icases Hstderr with ⟨%fse, #Hse⟩',
                    'try wp_auto', 'wp_func_call', 'wp_call', 'try wp_auto',
                    'wp_apply (wp_map_make1 (K := w32) (V := GoSlice) github_com.sirupsen.logrus.Level.ty (go.GoType.SliceType github_com.sirupsen.logrus.Hook.ty)) as %mlh -',
                    'try wp_auto'],
            'AllLevels': slice_lit_steps('al'),
            'levelPrefixOnce': ['try wp_auto', 'wp_func_lits', 'try wp_auto', 'wp_apply _root_.Perennial.sync.wp_OnceValues as %lpo -', 'try wp_auto'],
            'baseTimestamp': ['try wp_auto', 'imod machineClockLb_min with #Hmclk',
                              'wp_apply (_root_.Perennial.time.wp_Now _) $$ [$Hmclk] as %t0 -', 'try wp_auto']},
    alloc_types=_ALLOC_ANY, heavy=True)
SPECIAL['go_yaml_in.yaml.v2'] = dict(
    doc=_START_DOC + """ (`reflect.TypeOf`s, slice
literals, two maps), then its translated `init()` (`resolve.go`), which fills `resolveTable` and `resolveMap`.
`base60float` (`encode.go:298`) and `yamlStyleFloat` (`resolve.go:84`), `regexp.MustCompile` of constant patterns, are
goose `[[skip]]`s.""",
    before={x: ['try wp_auto', 'wp_apply _root_.Perennial.reflect.wp_TypeOf.1', 'try wp_auto']
            for x in ['mapItemType', 'durationType', 'timeType']} | {
        'ptrTimeType': ['try wp_auto', 'wp_alloc_anon', 'try wp_auto', 'wp_apply _root_.Perennial.reflect.wp_TypeOf.1', 'try wp_auto'],
        'defaultMapType': ['try wp_auto', 'wp_apply (wp_map_make1 (K := GoInterface) (V := GoInterface) (go.GoType.InterfaceType []) (go.GoType.InterfaceType [])) as %mdm -',
                           'try wp_auto', 'wp_apply _root_.Perennial.reflect.wp_TypeOf.1', 'try wp_auto'],
        'ifaceType': ['try wp_auto', 'simp only [go.tok]', 'wp_apply (_root_.Perennial.reflect.rtype.wp_Elem (T := go.GoType.MapType (go.GoType.InterfaceType []) (go.GoType.InterfaceType [])) (go.GoType.InterfaceType []) null (by simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]))',
                      'try wp_auto'],
        'default_tag_directives': ['try wp_auto'] + [y for i, t in enumerate(['!', '!', '!!', 'tag:yaml.org,2002:']) for y in
                                   [f'wp_apply wp_string_to_bytes go!"{t}" as %sd{i} -', 'try wp_auto']] + slice_lit_steps('dt'),
        'resolveTable': ['try wp_auto', 'wp_apply (wp_slice_make2 (V := w8)) as %srt ⟨Hsrt, -⟩', '· ipureintro; word', 'try wp_auto'],
        'resolveMap': ['try wp_auto', 'wp_apply (wp_map_make1 (K := GoString) (V := go_yaml_in.yaml.v2.resolveMapItem) go.string go_yaml_in.yaml.v2.resolveMapItem.ty) as %mrm Hmrm', 'try wp_auto'],
        'allowedTimestampFormats': slice_lit_steps('tf'),
        'structMap': ['try wp_auto', 'wp_apply (wp_map_make1 (K := GoInterface) (V := Loc) _root_.Perennial.reflect.Type\'.ty (go.GoType.PointerType go_yaml_in.yaml.v2.structInfo.ty)) as %msm -', 'try wp_auto'],
        'eventStrings': slice_lit_steps('es')},
    imports=['Proof.go_yaml_in.yaml.v2.Resolve'],
    initfn_apply={'init.«0»': ['wp_apply (EtcdGrove.yaml.wp_init_resolve srt mrm) $$ [HresolveTable Hsrt HresolveMap Hmrm]',
                               '· iframe', 'try wp_auto']},
    alloc_types=_ALLOC_ANY, heavy=True)

def plain(ns):
    return ns.replace('«', '').replace('»', '')

def dirof(ns):
    return plain(ns).replace('.', '/')


# (mustreg, 2026-11-20) the packages whose translated `init()` only registers their metrics
# (`prometheus.MustRegister`): `PRE_RES`, their initializers given the rights to the names
# (`regNames`, checked by the proof against the constructors' `collectorName`), in `init()`'s
# order (`metrics.go`). Until then their `init()` was names only, the trust-boundary axiom
# `initFuncsOk` (the read package's since item 8).
_E, _S, _N, _D = 'etcd', 'server', 'network', 'etcd_debugging'
register(SPECIAL[_RD], _RD, [
    reg_scalar('slowReadIndex', _E, _S, 'slow_read_indexes_total', c='c1', n='N1'),
    reg_scalar('readIndexFailed', _E, _S, 'read_indexes_failed_total', c='c2', n='N2')])
register(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.membership'],
         'go_etcd_io.etcd.server.v3.etcdserver.api.membership', [
    reg_vec('ClusterVersionMetrics', 'Gauge', _E, 'cluster', 'version'),
    reg_vec('knownPeers', 'Gauge', _E, _N, 'known_peers'),
    reg_scalar('isLearner', _E, _S, 'is_learner')])
register(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp'],
         'go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp', [
    reg_vec('activePeers', 'Gauge', _E, _N, 'active_peers'),
    reg_vec('disconnectedPeers', 'Counter', _E, _N, 'disconnected_peers_total'),
    reg_vec('sentBytes', 'Counter', _E, _N, 'peer_sent_bytes_total'),
    reg_vec('receivedBytes', 'Counter', _E, _N, 'peer_received_bytes_total'),
    reg_vec('sentFailures', 'Counter', _E, _N, 'peer_sent_failures_total'),
    reg_vec('recvFailures', 'Counter', _E, _N, 'peer_received_failures_total'),
    reg_vec('snapshotSend', 'Counter', _E, _N, 'snapshot_send_success'),
    reg_vec('snapshotSendInflights', 'Gauge', _E, _N, 'snapshot_send_inflights_total'),
    reg_vec('snapshotSendFailures', 'Counter', _E, _N, 'snapshot_send_failures'),
    reg_vec('snapshotSendSeconds', 'Histogram', _E, _N, 'snapshot_send_total_duration_seconds'),
    reg_vec('snapshotReceive', 'Counter', _E, _N, 'snapshot_receive_success'),
    reg_vec('snapshotReceiveInflights', 'Gauge', _E, _N, 'snapshot_receive_inflights_total'),
    reg_vec('snapshotReceiveFailures', 'Counter', _E, _N, 'snapshot_receive_failures'),
    reg_vec('snapshotReceiveSeconds', 'Histogram', _E, _N, 'snapshot_receive_total_duration_seconds'),
    reg_vec('rttSec', 'Histogram', _E, _N, 'peer_round_trip_time_seconds')])
register(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.snap'],
         'go_etcd_io.etcd.server.v3.etcdserver.api.snap', [
    reg_scalar('snapMarshallingSec', _D, 'snap', 'save_marshalling_duration_seconds'),
    reg_scalar('snapSaveSec', _D, 'snap', 'save_total_duration_seconds'),
    reg_scalar('snapFsyncSec', _E, 'snap', 'fsync_duration_seconds'),
    reg_scalar('snapDBSaveSec', _E, 'snap_db', 'save_total_duration_seconds'),
    reg_scalar('snapDBFsyncSec', _E, 'snap_db', 'fsync_duration_seconds')])
register(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc'],
         'go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc', [
    reg_scalar('sentBytes', _E, _N, 'client_grpc_sent_bytes_total'),
    reg_scalar('receivedBytes', _E, _N, 'client_grpc_received_bytes_total'),
    reg_vec('streamFailures', 'Counter', _E, _N, 'server_stream_failures_total'),
    reg_vec('clientRequests', 'Counter', _E, _S, 'client_requests_total'),
    reg_scalar('watchSendLoopWatchStreamDuration', _D, _S, 'watch_send_loop_watch_stream_duration_seconds'),
    reg_scalar('watchSendLoopWatchStreamDurationPerEvent', _D, _S,
               'watch_send_loop_watch_stream_duration_per_event_seconds'),
    reg_scalar('watchSendLoopControlStreamDuration', _D, _S, 'watch_send_loop_control_stream_duration_seconds'),
    reg_scalar('watchSendLoopProgressDuration', _D, _S, 'watch_send_loop_progress_duration_seconds')])
register(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.apply'], 'go_etcd_io.etcd.server.v3.etcdserver.apply', [
    reg_vec('alarms', 'Gauge', _D, _S, 'alarms')])
register(SPECIAL['go_etcd_io.etcd.server.v3.etcdserver.txn'], 'go_etcd_io.etcd.server.v3.etcdserver.txn', [
    reg_vec('applySec', 'Histogram', _E, _S, 'apply_duration_seconds'),
    reg_vec('rangeSec', 'Histogram', _E, _S, 'range_duration_seconds'),
    reg_scalar('slowApplies', _E, _S, 'slow_apply_total')])
register(SPECIAL['go_etcd_io.etcd.server.v3.storage'], 'go_etcd_io.etcd.server.v3.storage', [
    reg_scalar('quotaBackendBytes', _E, _S, 'quota_backend_bytes')])
register(SPECIAL['go_etcd_io.etcd.server.v3.storage.wal'], 'go_etcd_io.etcd.server.v3.storage.wal', [
    reg_scalar('walFsyncSec', _E, 'disk', 'wal_fsync_duration_seconds'),
    reg_scalar('walWriteSec', _E, 'disk', 'wal_write_duration_seconds'),
    reg_scalar('walWriteBytes', _E, 'disk', 'wal_write_bytes_total')])
# (etcdstorage, 2026-11-20, the user's decision: mvccrand's and mvccfull's closed theorems take
# `namesUnclaimed`) auth, lease, backend and mvcc. A `NewGaugeFunc` gauge's `collectorName` fact is
# conditional on its name's validity (`N<x> : nameOk ... → collectorName ...`), `decide`d here.
def reg_gfunc(x, ns, sub, name):
    return reg_scalar(x, ns, sub, name, n=f'(N{x} (by decide))')
register(SPECIAL['go_etcd_io.etcd.server.v3.auth'], 'go_etcd_io.etcd.server.v3.auth', [
    reg_gfunc('currentAuthRevision', _D, 'auth', 'revision')])
register(SPECIAL['go_etcd_io.etcd.server.v3.lease'], 'go_etcd_io.etcd.server.v3.lease', [
    reg_scalar('leaseGranted', _D, 'lease', 'granted_total'),
    reg_scalar('leaseRevoked', _D, 'lease', 'revoked_total'),
    reg_scalar('leaseRenewed', _D, 'lease', 'renewed_total'),
    reg_scalar('leaseTotalTTLs', _D, 'lease', 'ttl_total')])
register(SPECIAL['go_etcd_io.etcd.server.v3.storage.backend'], 'go_etcd_io.etcd.server.v3.storage.backend', [
    reg_scalar('commitSec', _E, 'disk', 'backend_commit_duration_seconds'),
    reg_scalar('rebalanceSec', _D, 'disk', 'backend_commit_rebalance_duration_seconds'),
    reg_scalar('spillSec', _D, 'disk', 'backend_commit_spill_duration_seconds'),
    reg_scalar('writeSec', _D, 'disk', 'backend_commit_write_duration_seconds'),
    reg_scalar('defragSec', _E, 'disk', 'backend_defrag_duration_seconds'),
    reg_scalar('defragBlockingSec', _E, 'disk', 'backend_defrag_blocking_duration_seconds'),
    reg_scalar('snapshotTransferSec', _E, 'disk', 'backend_snapshot_duration_seconds'),
    reg_scalar('isDefragActive', _E, 'disk', 'defrag_inflight')])
_MVR = 'mvcc'
# (prom-registry, 2026-11-23) mvcc's 23 registrations, each over its collector's (persistent `IProp`)
# `collectorName` and an `idToks` right, past the default recursion depth at the last one
SPECIAL[_MV]['rec_depth'] = 20000
register(SPECIAL[_MV], _MV, [
    reg_scalar('rangeCounter', _E, _MVR, 'range_total'),
    reg_scalar('putCounter', _E, _MVR, 'put_total'),
    reg_scalar('deleteCounter', _E, _MVR, 'delete_total'),
    reg_scalar('txnCounter', _E, _MVR, 'txn_total'),
    reg_scalar('keysGauge', _D, _MVR, 'keys_total'),
    reg_scalar('watchStreamGauge', _D, _MVR, 'watch_stream_total'),
    reg_scalar('watcherGauge', _D, _MVR, 'watcher_total'),
    reg_scalar('slowWatcherGauge', _D, _MVR, 'slow_watcher_total'),
    reg_scalar('totalEventsCounter', _D, _MVR, 'events_total'),
    reg_scalar('pendingEventsGauge', _D, _MVR, 'pending_events_total'),
    reg_scalar('indexCompactionPauseMs', _D, _MVR, 'index_compaction_pause_duration_milliseconds'),
    reg_scalar('dbCompactionPauseMs', _D, _MVR, 'db_compaction_pause_duration_milliseconds'),
    reg_scalar('dbCompactionTotalMs', _D, _MVR, 'db_compaction_total_duration_milliseconds'),
    reg_scalar('dbCompactionLast', _D, _MVR, 'db_compaction_last'),
    reg_scalar('dbCompactionKeysCounter', _D, _MVR, 'db_compaction_keys_total'),
    reg_gfunc('dbTotalSize', _E, _MVR, 'db_total_size_in_bytes'),
    reg_gfunc('dbTotalSizeInUse', _E, _MVR, 'db_total_size_in_use_in_bytes'),
    reg_gfunc('dbOpenReadTxN', _E, _MVR, 'db_open_read_transactions'),
    reg_scalar('hashSec', _E, _MVR, 'hash_duration_seconds'),
    reg_scalar('hashRevSec', _E, _MVR, 'hash_rev_duration_seconds'),
    reg_gfunc('currentRev', _D, _MVR, 'current_revision'),
    reg_gfunc('compactRev', _D, _MVR, 'compact_revision'),
    reg_scalar('totalPutSizeGauge', _D, _MVR, 'total_put_size_in_bytes')])

# (prove-t18, 2026-11-26) etcdhttp's health metrics (`health.go`), translated with its `init()` (the
# multi-machine server's peer handler package; names only since etcd-dist D2, 2026-11-24): the
# counters `healthSuccess`, `healthFailed`, the vectors `healthCheckGauge`, `healthCheckCounter`, over
# prometheus's constructor specs, registered by `init()` (`MustRegister`) with the names' rights. Until
# then `opaqueInitsOk` and `initFuncsOk`.
_EH = 'go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp'
SPECIAL[_EH] = _more_metrics(dict(
    doc='''Its fact (`etcdhttpInit`, `Base.lean`; `True` until 2026-12-22, #102 item 9): its four health metrics,
read-only, which the health handlers count and set. Its initializer initializes its imports, allocates its variables and
runs their translated initializers (`health.go`, 2026-11-26; until then untranslated, `opaqueInitsOk`): the
counters `healthSuccess` and `healthFailed` (over prometheus's `NewCounter` spec) and the vectors
`healthCheckGauge` and `healthCheckCounter` (`NewGaugeVec`, `NewCounterVec`); then its translated `init`
function (until then the trust-boundary axiom `initFuncsOk`), which registers the four with prometheus's
default registry (`MustRegister`), with the rights to their names.'''),
    [('healthSuccess', 'counter'), ('healthFailed', 'counter')])
promvec(SPECIAL[_EH], 'healthCheckGauge', 'Gauge', ['type', 'name'])
promvec(SPECIAL[_EH], 'healthCheckCounter', 'Counter', ['type', 'name', 'status'])
register(SPECIAL[_EH], _EH, [
    reg_scalar('healthSuccess', _E, _S, 'health_success'),
    reg_scalar('healthFailed', _E, _S, 'health_failures'),
    reg_vec('healthCheckGauge', 'Gauge', _E, _S, 'healthcheck'),
    reg_vec('healthCheckCounter', 'Counter', _E, _S, 'healthchecks_total')])
# (#102 item 9, 2026-12-22) the four metrics are the package's fact (`etcdhttpInit`)
SPECIAL[_EH]['finish'] = ([f'ipersist H{x}' for x in ['healthSuccess', 'healthFailed', 'healthCheckGauge',
                                                      'healthCheckCounter']] +
                          FIN_PRE[:6] + ['imodintro', 'unfold etcdhttpInit', 'iframe #'])

# (real start-up, 2026-12-26) promhttp's one translated variable, `pickDelegator`, and its `init`, which fills it.
SPECIAL['github_com.prometheus.client_golang.prometheus.promhttp'] = dict(
    doc='''Its fact is `True` (`PkgInit.lean`). Its initializer initializes its imports, makes `pickDelegator` (a slice of 32 functions, `delegator.go`) and
runs its translated `init`, which stores functions in it.''',
    alloc_types={'pickDelegator': 'GoSlice'},
    before={'pickDelegator': ['try wp_auto', 'wp_apply wp_slice_make2 (V := GoFunc) (W64 32) $$ [] as %pd ⟨Hpd, -⟩', '· ipureintro; decide', 'try wp_auto'],
            '$end': ['ihave %Hlen := ownSlice_len _ _ _ $$ Hpd', 'have Hl : sint.Z pd.len = 32 := by simp only [List.length_replicate] at Hlen; word',
                     'repeat (rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [Hl]; decide))]; wp_auto; wp_apply wp_store_slice_index (V := GoFunc) pd _ _ _ $$ [Hpd] as Hpd; '
                     '(iframe Hpd; ipureintro; simp only [List.length_set, List.length_replicate]; decide); try wp_auto)']})


# The forwarding proxy (#102 item 1). The cache reads rpctypes.ErrGRPCCompacted and sets the
# constructor's default capacity. The proxy registers all five metrics in metrics.go order.
_PROXY = 'go_etcd_io.etcd.server.v3.proxy.grpcproxy'
SPECIAL[_PROXY + '.cache'] = dict(
    doc="""Its fact (`proxyCacheInit`, `grpcproxy/Base.lean`) is the default cache capacity passed by
`NewKvProxy`. Both variable initializers are translated. The imported `rpctypesInit` supplies
the error copied into `ErrCompacted`.""",
    alloc_types={'DefaultMaxEntries': 'w64', 'ErrCompacted': 'GoInterface'},
    before={'ErrCompacted': [
        'ihave Hri : (go_etcd_io.etcd.cache.v3.rpctypesInit : IProp GF) $$ []',
        '· iapply isPkgInit_access $$ {Hd:go_etcd_io.etcd.api.v3.v3rpc.rpctypes}',
        'icases Hri with ⟨' + '-, ' * 33 + '⟨%e, #HgrpcCompacted, -⟩, -⟩', 'wp_auto']},
    finish=['ipersist HDefaultMaxEntries'] + FIN_PRE[:6])
_PROXY_METRICS = [('watchersCoalescing', 'gauge', 'watchers_coalescing_total'),
                  ('eventsCoalescing', 'counter', 'events_coalescing_total'),
                  ('cacheKeys', 'gauge', 'cache_keys_total'),
                  ('cacheHits', 'gauge', 'cache_hits_total'),
                  ('cachedMisses', 'gauge', 'cache_misses_total')]
SPECIAL[_PROXY] = _more_metrics(dict(
    doc="""Its fact (`proxyInit`, `Base.lean`) is the read-only `cacheKeys` gauge and its `Set` contract.
The translated initializers in `metrics.go` construct four gauges and one counter. The translated
`init()` registers each with the default Prometheus registry using its registration right.""",
    finish=['ipersist HcacheKeys'] + FIN_PRE[:6] +
           ['imodintro', 'unfold proxyInit', 'iexists ccacheKeys', 'iframe HcacheKeys DcacheKeys']),
    [(x, kind) for x, kind, _ in _PROXY_METRICS])
register(SPECIAL[_PROXY], _PROXY,
         [reg_scalar(x, _E, 'grpc_proxy', name) for x, _, name in _PROXY_METRICS])


# (prom-registry, route (b), 2026-11-22: notes/prom-registry.md) prometheus's default registry is the real
# client_golang code (translated with its bodies): its initializer allocates `defaultRegistry`,
# `DefaultRegisterer` and `DefaultGatherer`, runs `defaultRegistry = NewRegistry()` (stepped into: three empty
# map literals and the struct) and the two interface conversions, and then its `init()`, whose trusted model
# (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`) inserts the built-in collectors' IDs and
# names into the registry's maps (`EtcdGrove.prometheus.wp_seed_insertAll`). Until then `defaultRegistry.init`,
# `DefaultRegisterer.init` and `DefaultGatherer.init` were in `opaqueInitsOk` and `init.«0»` the trust-boundary
# axiom `initFuncsOk`.
SPECIAL['github_com.prometheus.client_golang.prometheus'] = dict(
    doc='''Its fact (`promInit γ`, `PkgInit.lean`, at the run's registry ghost name `γ`, the parameter
`PromRegGS` of the package's fact; route (b), Option 4, 2026-11-22, notes/prom-registry.md): `defaultRegistry`
and `DefaultRegisterer` hold the default registry, read-only, a registry over `γ` (`isRegistry`). Its
initializer initializes its imports and runs its translated variable initializers (the others are goose
`[[skip]]` entries, mit-pdos/etcd-grove#23): `defaultRegistry = NewRegistry()` (stepped into) and `DefaultRegisterer`/`DefaultGatherer`,
`defaultRegistry` converted to an interface; then its `init()`, whose trusted model inserts the built-in
collectors' descriptor IDs, names and collector IDs into the registry's maps
(`EtcdGrove.prometheus.wp_seed_insertAll`); the registry's lock is then made the guard of its invariant
(`EtcdGrove.prometheus.isRegistry_init`: the built-ins need no right). (Until 2026-11-22 its fact was `True`;
until step 1 of route (b) `defaultRegistry.init`, `DefaultRegisterer.init` and `DefaultGatherer.init` were
among `opaqueInitsOk`, and `init.«0»` was the trust-boundary axiom `initFuncsOk`.)''',
    imports=['Proof.github_com.prometheus.client_golang.prometheus.Seed'],
    vars=[PROMREG_VAR],
    table_vars=[PROMREG_VAR],
    alloc_types={'defaultRegistry': 'Loc', 'DefaultRegisterer': 'GoInterface', 'DefaultGatherer': 'GoInterface'},
    before={'defaultRegistry': [
        'try wp_auto',
        'wp_func_call', 'wp_call', 'try wp_auto',
        'wp_apply (wp_map_make1 (K := w64) (V := GoInterface) go.uint64 github_com.prometheus.client_golang.prometheus.Collector.ty) as %mC HmC',
        'try wp_auto',
        'wp_apply (wp_map_make1 (K := w64) (V := Unit) go.uint64 (go.GoType.StructType [])) as %mD HmD',
        'try wp_auto',
        'wp_apply (wp_map_make1 (K := GoString) (V := w64) go.string go.uint64) as %mN HmN',
        'try wp_auto']},
    after={'init.«0»': [
        'simp only [EtcdGrove.prometheus.seed_Registry_eq, EtcdGrove.prometheus.seed_Collector_eq,'
        ' EtcdGrove.prometheus.seed_defaultRegistry_eq]',
        'try wp_auto',
        'wp_apply (EtcdGrove.prometheus.wp_seed_insertAll (K := w64) (V := Unit) go.uint64 (fun id => (id, ()))'
        ' github_com.prometheus.client_golang.prometheus.seed.descIDs) $$ HmD as HmD',
        'try wp_auto',
        'wp_apply (EtcdGrove.prometheus.wp_seed_insertAll (K := GoString) (V := w64) go.string (fun nd => nd)'
        ' github_com.prometheus.client_golang.prometheus.seed.dims) $$ HmN as HmN',
        'try wp_auto',
        'wp_apply (EtcdGrove.prometheus.wp_seed_insertAll (K := w64) (V := GoInterface) go.uint64'
        ' (fun id => (id, (interface.nil : GoInterface))) github_com.prometheus.client_golang.prometheus.seed.collectorIDs) $$ HmC as HmC',
        'try wp_auto',
        '-- the registry: its fields, and its lock the guard of its invariant (`isRegistry`)',
        'irename «$r0» => Hreg0',
        'iStructNamed Hreg0',
        'imod (EtcdGrove.prometheus.isRegistry_init (GF := GF) (EtcdGrove.prometheus.PromRegGS.γ (GF := GF)) _ mC mD mN _ _ _'
        ' EtcdGrove.prometheus.seed_C_builtin EtcdGrove.prometheus.seed_D_builtin EtcdGrove.prometheus.seed_N_builtin)'
        ' $$ mtx collectorsByID descIDs dimHashesByName HmC HmD HmN with #Hreg',
        'ipersist HdefaultRegistry',
        'ipersist HDefaultRegisterer']},
    finish=['ihave #Hfact : (github_com.prometheus.client_golang.prometheus.promInit'
            ' (EtcdGrove.prometheus.PromRegGS.γ (GF := GF)) : IProp GF) $$ []',
            '· iunfold github_com.prometheus.client_golang.prometheus.promInit',
            '  iexists _',
            '  iframe #',
            'iframe Hown', 'imodintro', 'isplitr', '· ipureintro', '  exact isPanic_intoVal _',
            'is_pkg_init_finish'],
)


def closure(p):
    seen = set(); st = [p]
    while st:
        q = st.pop()
        if q in seen: continue
        seen.add(q); st += inv[q]['imports']
    return seen

# (issue #61, 2026-11-28) Packages of a part whose `wp_initialize'` is hand-written in a linking
# module (`NET_LINKED_INITS`): set while that part's files are generated.
INIT_MODULE_OVERRIDE = {}


def init_module(q):
    if q in INIT_MODULE_OVERRIDE:
        return INIT_MODULE_OVERRIDE[q]
    d = inv[q]
    if q in RAFT_INIT:
        return 'Proof.go_etcd_io.raft.v3.Init'
    if q == 'k8s_io.utils.third_party.forked.golang.btree':
        return 'Proof.k8s_io.utils.third_party.forked.golang.btree.initialize'
    if d['perennial'] and q not in PERENNIAL_HERE:
        return 'Perennial.Proof.' + plain(q) + '.Link'
    return 'Proof.' + plain(q) + '.Init'

def init_thm(q):
    if q == 'k8s_io.utils.third_party.forked.golang.btree':
        return '_root_.Perennial.EtcdGrove.btree.initialize.wp_proof'
    return '_root_.Perennial.' + q + '.wp_initialize\''

def hyps(p):
    """The assumed packages below `p`: its theorem's hypotheses, in order."""
    return sorted(q for q in closure(p) if q in ASSUMED and q != p)


def init_call(q):
    """The term proving `q`'s initializer's spec."""
    if q in ASSUMED:
        return ASSUMED[q][1]
    h = hyps(q)
    if h:
        return '(' + init_thm(q) + ' ' + ' '.join(ASSUMED[x][1] for x in h) + ')'
    return init_thm(q)


def res_list(p):
    """The packages below `p` (or `p`) whose initializers need a resource (`PRE_RES`), sorted (any
    number of `p`'s imports may lead to each: the `_res` form spends each once)."""
    return [q for q in sorted(closure(p)) if q in PRE_RES]


def qs_lit(rs):
    """The literal list of the packages `rs` with their metric names and other IDs (`regQs`' elements)."""
    return '[' + ', '.join(f'(pkg_id.{q}, _root_.Perennial.{q}.regNames, _root_.Perennial.{q}.regKeys)'
                           for q in rs) + ']'


def sublist_term(big, small):
    """A term of `small <+ big` (`List.Sublist`), over two sorted lists of `PRE_RES` packages
    (as `qs_lit` writes them)."""
    t, close, i = '', 0, 0
    for q in big:
        if i < len(small) and small[i] == q:
            t += 'List.Sublist.cons₂ _ ('; i += 1
        else:
            t += 'List.Sublist.cons _ ('
        close += 1
    assert i == len(small), (big, small)
    return t + 'List.Sublist.slnil' + ')' * close


def external(q):
    """`q`'s `wp_initialize'` is not generated here (Perennial's, raft's, the B-tree's)."""
    return (q in RAFT_INIT or q == 'k8s_io.utils.third_party.forked.golang.btree' or
            (inv[q]['perennial'] and q not in PERENNIAL_HERE))


def ext_ctor(q):
    # (`unsafe` is a Lean keyword: its constructor is `unsafe_`)
    n = plain(q).replace('.', '_')
    return n + '_' if n == 'unsafe' else n


# (L1, 2026-11-24) The external initializers each generated file names (`ExternalInit.<ctor>`),
# recorded while generating, for the registrations (`gen_ext`): a Perennial package's goes to the
# shared `Proof/runtime/PkgInitExt.lean`, any other (raft's, protobuf's `proto`, the B-tree's; a
# part's own translations) to the registration module of the tree being generated, `EXT_LOCAL_MOD`
# (the main tree's `Proof/runtime/PkgInitExtRaft.lean`; a part's: `Dsverify/`'s `PkgInitDsv`), which
# a generated file that names one imports beside the shared one.
EXT_LOCAL_MOD = 'Proof.runtime.PkgInitExtRaft'
EXT_SHARED = {}  # the shared module's registrations: package -> its translation's module
EXT_MAIN = {}  # the main tree's `PkgInitExtRaft`'s
EXT_RECORD = EXT_MAIN  # where the tree being generated records its own (a part's: a dict of its own)
_EXT_CALL = set()  # the non-Perennial externals named by the current `gen` call


def ext_shared(q):
    """`q`'s translation is Perennial's: its registration is the shared module's."""
    return code_module(q).startswith('Perennial.')


def lb_term(q, hin, g='_'):
    """A proof of `∀ σ0, {{ ownInitLb g σ0 }} q.initialize' #() {{ ... }}` (`hin`: its
    `GetIsPkgInitProp`; `g`: the table, `_` to infer it)."""
    assert q not in ASSUMED, q
    if external(q):
        if ext_shared(q):
            EXT_SHARED[q] = code_module(q)
        else:
            EXT_RECORD[q] = code_module(q)
            _EXT_CALL.add(q)
        return (f'(EtcdGrove.initLb_of_spec pkg_id.{q} _root_.Perennial.{q}.initialize\'\n'
                f'      EtcdGrove.ExternalInit.{ext_ctor(q)} {init_thm(q)} {g} {hin})')
    return f'(_root_.Perennial.{q}.wp_initialize\'_lb {g} {hin})'


def pkginfo_imports(p):
    t = open(inv[p]['file']).read()
    m = re.search(r"instance info' : PkgInfo pkg_id\.\S+ where\n  pkgImportedPkgs := \[(.*)\]", t)
    if not m or not m.group(1).strip():
        return []
    return [x.strip()[len('pkg_id.'):] for x in m.group(1).split(',')]

def exec_order(p):
    """The initializer's statements in execution order: ('import', q) / ('opaque', X) /
    ('trusted', X) / ...."""
    d = inv[p]
    t = open(d['file']).read()
    i = t.find("noncomputable def initialize'")
    j = t.find("\n\n", i)
    body = t[i:j]
    items = []
    for m in re.finditer(r"\(Val _root_\.Perennial\.(\S+)\.initialize'\)|\(Val ([^\s()]+)\.init\)|go\.GlobalAlloc (\S+) |GlobalVarAddr (\S+)\)|FuncResolve (init\.«\d+») \[\]", body):
        if m.group(1):
            items.append(('import', m.group(1)))
        elif m.group(2):
            # an untranslated initializer (an `opaque` of the translation since Perennial
            # f551a1b46, an `axiom` before), or a trusted variable's model (in `TrustedCode/`)
            x = m.group(2)
            kind = 'opaque' if f'opaque {x}.init ' in t or f'axiom {x}.init ' in t else 'trusted'
            items.append((kind, m.group(2)))
        elif m.group(3):
            items.append(('alloc', m.group(3)))
        elif m.group(4):
            items.append(('store', m.group(4)))
        else:
            # a `func init()`, `init.<k>` (as gc names them): unfolded if translated or trusted
            # (its `FuncUnfold` is an `Assumptions` field, in the package's index file when the
            # translation is in chunks: 2026-11-07 for a trusted one; k8s-inits-2, 2026-11-24, for a
            # translated one too, which until then kept its axiom)
            idx = re.sub(r'/chunk\d+\.lean$', '.lean', d['file'])
            tg = ''
            if idx != d['file'] and os.path.exists(idx):
                tg = open(idx).read()
            kind = 'initfn' if f'FuncUnfold {m.group(5)} [] ' in t + tg else 'opaqueinitfn'
            items.append((kind, m.group(5)))
    items.reverse()
    return items

def _tier_mod():
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        'tier_check', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tier-check.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


_TIER = None
_PROOFISH = {}


def proofish(m):
    """Whether the module `m` of this repository is a proof or linking module
    (`etc/tier-check.py`): an import only a linking module may have."""
    global _TIER
    if m not in _PROOFISH:
        f = m.replace('.', '/') + '.lean'
        if m.endswith('.InitLinked'):
            _PROOFISH[m] = True
        elif not os.path.exists(f):
            _PROOFISH[m] = False
        else:
            if _TIER is None:
                _TIER = _tier_mod()
            _PROOFISH[m] = _TIER.tier(m, open(f).read(), _TIER.linking_list()) in ('proof', 'linking')
    return _PROOFISH[m]


_SPLIT = {}
# the configurations of the tree being generated, over `SPECIAL` (a part's: `WT_SPECIAL`, ...)
CFG_OVERRIDE = {}


def split(p):
    """Whether `p`'s `Init.lean` is split into its facts (`Init`, defs tier) and its
    `wp_initialize'` (`InitLinked`, linking; import tiers, 2026-11-19): when the proof applies a
    proof or linking module's theorem, its own imports' or (through an import's `InitLinked`) one
    below. A key of `inv` at the time of the call (the parts' trees replace `inv`)."""
    key = (p, id(inv), id(CFG_OVERRIDE))
    if key not in _SPLIT:
        _SPLIT[key] = False
        cfg = CFG_OVERRIDE.get(p) or SPECIAL.get(p) or {}
        imps = [x for (kind, x) in exec_order(p) if kind == 'import']
        _SPLIT[key] = (any(proofish(m) for m in cfg.get('imports', []))
                       or any(q not in ASSUMED and (proofish(init_module(q))
                                                     or (not external(q) and split(q)))
                              for q in imps))
    return _SPLIT[key]


def linked_module(q):
    """The module of `q`'s `wp_initialize'`."""
    if q in ASSUMED:
        return ASSUMED[q][0]
    if not external(q) and split(q):
        return 'Proof.' + plain(q) + '.InitLinked'
    return init_module(q)


# (2026-12-02, the Perennial pin bump to `7904bb071`) `crypto/rand` is translated, and its
# `wp_initialize'` takes the run's `fips140` GODEBUG setting unset or `off` as its first hypothesis
# (`crypto/internal/fips140`'s and `drbg`'s initializers need it), as do raft's hand-written
# `wp_initialize'`s (raft imports `crypto/rand`). A generated file whose package's closure holds
# `crypto/rand`: its initialization theorems (`wp_initialize'`, `_lb`, `_res`) take the condition as
# their first explicit hypothesis `hfips` and pass it on (as `part_hyp_fix` does for `FIPS_INITS`,
# with a section hypothesis there).
RAND_PKG = 'crypto.rand'
RAND_FIPS_COND = ('_root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ '
                  '_root_.Perennial.crypto.fips140.godebugFips140 = go!"off"')
RAND_FIPS_THMS = ['crypto.rand', 'go_etcd_io.raft.v3']  # hand-written or Perennial's, taking `hfips`


def rand_fips_fix(p, txt):
    """`txt` (a generated file of `p`) with the hypothesis `hfips` when `p`'s closure holds
    `crypto/rand` (`RAND_PKG`)."""
    if p == RAND_PKG or RAND_PKG not in closure(p):
        return txt
    if 'variable (hfips :' not in txt:
        # the initialization theorems only (not the section's other lemmas and definitions)
        txt, k = re.subn(r"(?m)^(theorem wp_initialize'(?:_lb|_res|_ran)?(?: \[[^\]]*\])*) (?=\(get_is_pkg_init)",
                         lambda m: m.group(1) + f'\n    (hfips : {RAND_FIPS_COND})\n    ', txt)
        if not k:
            return txt
    for q in RAND_FIPS_THMS:
        txt = txt.replace(f"_root_.Perennial.{q}.wp_initialize' _ ", f"(_root_.Perennial.{q}.wp_initialize' hfips) _ ")
    txt = re.sub(r"_root_\.Perennial\.([\w.«»]+)\.wp_initialize'(_lb|_res|) _ ",
                 lambda m: m.group(0) if m.group(1) in RAND_FIPS_THMS or m.group(1) not in inv
                 or RAND_PKG not in closure(m.group(1))
                 else f"_root_.Perennial.{m.group(1)}.wp_initialize'{m.group(2)} hfips _ ", txt)
    txt = re.sub(r"\((wp_initialize'(?:_res|_lb|_ran)?) get_is_pkg_init", r"(\1 hfips get_is_pkg_init", txt)
    return txt


# (env80, 2026-12-02, #80 + binarylog (d)) grpc's `internal/binarylog` initializer is proved on the path
# where the process's environment does not set `GRPC_BINARY_LOG_FILTER` (`init` reads it: the empty value
# configures no binary logger); a generated file whose package's closure holds binarylog: its
# initialization theorems (`wp_initialize'`, `_lb`, `_res`) take that condition, over the process's
# environment (`Fs.fsEnv`, its machine's `OsState.env`, the Linux extension's since #80), as the explicit
# hypothesis `hbinlog` (after `hfips` when both are taken) and pass it on, as `rand_fips_fix` does `hfips`. The
# statements' premise on the machine's initial `(extLocal Fs.fsExt σ.world).env` gives it, through the
# extension's start resources.
BINLOG_PKG = 'google_golang_org.grpc.internal.binarylog'
BINLOG_COND = 'Fs.fsEnv (L := hG.goose_localGS) go!"GRPC_BINARY_LOG_FILTER" = go!""'
BINLOG_THMS = []  # hand-written `wp_initialize'`s taking `hbinlog`


def binlog_fix(p, txt):
    """`txt` (a generated file of `p`) with the hypothesis `hbinlog` when `p`'s closure holds
    `internal/binarylog` (`BINLOG_PKG`)."""
    if p not in inv or BINLOG_PKG not in closure(p):
        return txt
    if 'variable (hbinlog :' not in txt and '(hbinlog :' not in txt:
        txt, k = re.subn(r"(?m)^(theorem wp_initialize'(?:_lb|_res|_ran)?(?: \[[^\]]*\])*(?:\n    \(hfips : [^\n]*\))?)(\n    | )(?=\(get_is_pkg_init)",
                         lambda m: m.group(1) + f'\n    (hbinlog : {BINLOG_COND})\n    ', txt)
        if not k:
            return txt
    # the calls of the initialization theorems of the packages whose closure holds binarylog
    def call(m):
        q, suf, hf = m.group(1), m.group(2), m.group(3) or ''
        if q not in BINLOG_THMS and (q not in inv or BINLOG_PKG not in closure(q)):
            return m.group(0)
        return f"_root_.Perennial.{q}.wp_initialize'{suf} {hf}hbinlog _ "
    txt = re.sub(r"_root_\.Perennial\.([\w.«»]+)\.wp_initialize'(_lb|_res|) (hfips )?_ ", call, txt)
    txt = re.sub(r"\((_root_\.Perennial\.([\w.«»]+)\.wp_initialize'(?:_lb|_res|)) hfips\) _ ",
                 lambda m: m.group(0) if (m.group(2) not in BINLOG_THMS and (m.group(2) not in inv or BINLOG_PKG not in closure(m.group(2))))
                 else f"({m.group(1)} hfips hbinlog) _ ", txt)
    txt = re.sub(r"\((wp_initialize'(?:_res|_lb|_ran)?) (hfips )?get_is_pkg_init", lambda m: f"({m.group(1)} {m.group(2) or ''}hbinlog get_is_pkg_init", txt)
    return txt


# (real start-up, 2026-12-24) `embed`'s `init()` calls `netutil.GetDefaultHost`, whose body reads the kernel's routes
# over netlink (not modelled): nobody has proved its spec, and it is no axiom. The initialization theorems of `embed`
# and of every package whose closure holds it take the spec as the explicit hypothesis `hhost` (after `hfips` and
# `hbinlog`) and pass it on, as `binlog_fix` does `hbinlog`.
HOST_PKG = 'go_etcd_io.etcd.server.v3.embed'
HOST_COND = 'EtcdGrove.netutil.GetDefaultHost.spec (GF := GF) (hG := hG)'


def host_fix(p, txt):
    """`txt` (a generated file of `p`) with the hypothesis `hhost` when `p`'s closure holds `embed` (`HOST_PKG`)."""
    if p not in inv or HOST_PKG not in closure(p):
        return txt
    txt, k = re.subn(r"(?m)^(theorem wp_initialize'(?:_lb|_res|_ran)?(?: \[[^\]]*\])*(?:\n    \(h(?:fips|binlog) : [^\n]*\))*)(\n    | )(?=\(get_is_pkg_init)",
                     lambda m: m.group(1) + f'\n    (hhost : {HOST_COND})\n    ', txt)
    if not k:
        return txt
    txt = re.sub(r"_root_\.Perennial\.([\w.«»]+)\.wp_initialize'(_lb|_res|) ((?:hfips )?(?:hbinlog )?)_ ",
                 lambda m: m.group(0) if m.group(1) not in inv or HOST_PKG not in closure(m.group(1))
                 else f"_root_.Perennial.{m.group(1)}.wp_initialize'{m.group(2)} {m.group(3)}hhost _ ", txt)
    return re.sub(r"\((wp_initialize'(?:_res|_lb|_ran)?) ((?:hfips )?(?:hbinlog )?)get_is_pkg_init",
                  r"(\1 \2hhost get_is_pkg_init", txt)


def gen(p, cfg=None):
    """`_gen`'s files, each that names a non-Perennial external initializer importing the tree's
    registrations (`EXT_LOCAL_MOD`) beside the shared ones."""
    _EXT_CALL.clear()
    outs = [(path, host_fix(p, binlog_fix(p, rand_fips_fix(p, txt)))) for path, txt in _gen(p, cfg)]
    base = 'public import Proof.runtime.PkgInitExt\n'
    res = []
    for path, txt in outs:
        if any(f'EtcdGrove.ExternalInit.{ext_ctor(q)} ' in txt for q in _EXT_CALL):
            assert base in txt, path
            txt = txt.replace(base, base + f'public import {EXT_LOCAL_MOD}\n', 1)
        res.append((path, txt))
    return res


# (#102, 2026-12-25) the packages whose initializer makes grpc's `EnableTracing` read-only for good, and whose fact says so (`tracingOff`):
# Lean's `EtcdGrove.grpcFixers` (`Proof/google_golang_org/grpc/TracingOff.lean`). None may be among the imports of a program
# that runs etcd's `main`; so not `examples/lib/etcdstart`, which the deployed member's program imports.
TRACING = ('github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote', 'github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget',
           'github_com.mit_pdos.etcd_grove.examples.etcd.auth', 'github_com.mit_pdos.etcd_grove.examples.etcd.leaseN',
           'github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver',
           'go_etcd_io.etcd.etcdutl.v3.snapshot', 'raxos.replica.src')


def tracing_steps(imports):
    """The steps `@tracing` of a `TRACING` package's `finish`, after `iframe Hown`: they leave the package's fact, with `Htracing : tracingOff`."""
    g = 'google_golang_org.grpc'
    init = [] if g in imports else [
        f'ihave #Hgrpc : isPkgInit (PROP := IProp GF) pkg_id.{g} $$ []', '· iPkgInit']
    return init + ['ihave #Hcell := EtcdGrove.tracing_cell $$ ' + (f'{{Hd:{g}}}' if g in imports else 'Hgrpc'),
                   'iframe Hcell', 'try (isplitr; · ipureintro; exact isPanic_intoVal _)', 'imodintro', 'try imodintro', 'iintro #Htracing']


def _gen(p, cfg=None):
    cfg = cfg or {}
    newvars = cfg.get('newvars', {})
    custom = cfg.get('custom', {})
    d = inv[p]
    k = plain(p)
    imods = inst.get(k) or inst.get(p)
    inst_mod = PERENNIAL_INST[p] if p in PERENNIAL_INST else (
        imods[0][0][1:] if imods[0][0].startswith('@') else 'Proof.' + imods[0][0].replace('/', '.'))
    cl = closure(p)
    needs_ctx = 'context' in cl
    needs_raft = 'go_etcd_io.raft.v3' in cl
    pk = pkginfo_imports(p)
    items = exec_order(p)
    opq = [x for (kind, x) in items if kind == 'opaque' and x not in newvars and x not in custom]
    custom_initfn = cfg.get('custom_initfn', {})
    opqf = [x for (kind, x) in items if kind == 'opaqueinitfn' and x not in custom_initfn]
    trs = [x for (kind, x) in items if kind == 'trusted']
    imps = [x for (kind, x) in items if kind == 'import']
    assert sorted(imps) == sorted(pk), (p, imps, pk)
    # (mustreg) the registration rights' definitions (`regNames`: prometheus's `fqName`) and lemmas
    cfg_imps = list(cfg.get('imports', []))
    if res_list(p):
        for m in ['Proof.github_com.prometheus.client_golang.prometheus.Registry', 'Proof.runtime.PkgInitRes']:
            if m not in cfg_imps:
                cfg_imps.append(m)
    for m in ['Proof.github_com.prometheus.client_golang.prometheus.MustRegister',
              'Proof.github_com.prometheus.client_golang.prometheus.Registry__MustRegister',
              'Proof.github_com.prometheus.client_golang.prometheus.Registry__Register']:
        if p in PRE_RES and m not in cfg_imps:
            cfg_imps.append(m)
    mods = [inst_mod] + sorted({ASSUMED[q][0] if q in ASSUMED else init_module(q) for q in imps}) + cfg_imps
    if newvars: mods.append('Proof.errors.NewVarCell')
    mods.append('Proof.runtime.PkgInitExt')
    sp = split(p)
    if sp:
        # (import tiers, 2026-11-19) the facts module imports no proof or linking module: the
        # imports' facts (`Init`), not their `InitLinked`; the proofs the `wp_initialize'` applies
        # go to the linking module
        facts_mods = [inst_mod] + sorted({init_module(q) for q in imps
                                          if not proofish(init_module(q))}) + \
            [m for m in cfg_imps if not proofish(m)]
        if newvars: facts_mods.append('Proof.errors.NewVarCell')
        linked_mods = [f'Proof.{plain(p)}.Init'] + sorted({linked_module(q) for q in imps}) + \
            [m for m in cfg_imps if proofish(m)] + ['Proof.runtime.PkgInitExt']
    lines = []
    A = lines.append
    A('/-')
    A(f'Package initialization of `{p}`')
    A('(item 8, 2026-10-17): its `wp_initialize\'`.')
    A('')
    if 'doc' in cfg:
        A(cfg['doc'])
    elif trs and not opq and not opqf:
        A('Its fact is `True`. Its initializer initializes its imports and runs the trusted')
        A('initializers of its variables (`X.init`, models in `TrustedCode/` that do nothing).')
    elif opq and opqf:
        A('Its fact is `True`. Its initializer initializes its imports, runs the untranslated')
        A('initializers of its variables (`X.init`, axioms of the translation), which the')
        A('trust-boundary axiom `opaqueInitsOk` says run without panicking, and its untranslated')
        A('`init` functions, which the trust-boundary axiom `initFuncsOk` says return.')
    elif opq:
        A('Its fact is `True`. Its initializer initializes its imports and runs the untranslated')
        A('initializers of its variables (`X.init`, axioms of the translation), which the')
        A('trust-boundary axiom `opaqueInitsOk` says run without panicking.')
    elif opqf:
        A('Its fact is `True`. Its initializer initializes its imports and runs its untranslated')
        A('`init` functions, which the trust-boundary axiom `initFuncsOk` says return (it has no')
        A('initialized variable).')
    else:
        A('Its fact is `True`. Its initializer initializes its imports (it has no initialized')
        A('variable).')
    A('-/')
    A('module')
    A('')
    i_imports = len(lines)
    for m in mods:
        A(f'public import {m}')
    j_imports = len(lines)
    A('')
    A('@[expose] public section')
    A('')
    A('set_option linter.iris.style.nameCheck false')
    A('set_option linter.unusedSectionVars false')
    A('set_option linter.iris.dupNamespace false')
    # (perf 2026-12-14) the unused-variables linter walks the whole generated proof (rpctypes'
    # `InitLinked`: 22.6s of 196s); a generated proof's unused names are nobody's to fix
    A('set_option linter.unusedVariables false')
    A('')
    A('noncomputable section')
    A('')
    A('namespace Perennial')
    A('')
    A('/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/')
    A('local macro "mem_tac" : tactic =>')
    A('  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))')
    A('')
    A('open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode')
    A('')
    # (etcd-grove#94, 2026-12-15) a trusted `init` whose `TrustedCode` model is an `opaque`
    # body `init.<k>.impl` (instance-independent): goose's `Assumptions` pin the table to it
    # (`FuncUnfold`), the axiom `name` is about that body, and `name_witness` proves the same triple of
    # the body `witness`, generically in the instance: reading the opaque as the witness is a model
    opaque_initfn = cfg.get('opaque_initfn', {})
    for x in opaque_initfn:
        assert ('initfn', x) in items, (p, x, 'opaque_initfn: no FuncUnfold (not trusted?)')
    # (etcd-grove#94, 2026-12-15) a trusted variable whose initializer's `TrustedCode` model is an
    # `opaque` body `X.init`: the axiom `name` is about it, `name_witness` its model, as above
    opaque_varinit = cfg.get('opaque_varinit', {})
    for x in opaque_varinit:
        assert ('trusted', x) in items, (p, x, 'opaque_varinit: not a trusted initializer')
    if opq or opqf or newvars or custom or custom_initfn or opaque_initfn or opaque_varinit:
        A('section opaqueInits')
        A(f'namespace {p}')
        A('variable [GooseExts] [GooseSemantics] [GooseInterp]')
        A('variable [go_gctx : GoGlobalContext]')
        A('variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]')
        A('variable [sem : go.Semantics]')
        A('')
        if opq:
            A(f'/-- **The trust boundary: `{p}`\'s untranslated variable initializers run.**')
            A('Goose translates them names-only, so each `X.init` is an axiom of the translation; Go')
            A('runs them at program start, and etcd starts, so each returns without panicking.')
            for l in cfg.get('opaque_doc_extra', []):
                A(l)
            A('Satisfiable whatever the semantics (the `X.init`s are uninterpreted constants). -/')
            A('axiom opaqueInitsOk :')
            A('    ∀ v ∈ ([' + ',\n        '.join(f'{x}.init' for x in opq) + '] : List val),')
            A('    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }}')
            A('')
            if cfg.get('opaque_witness'):
                # (etcd-grove#94, init-pin batch, 2026-12-15) the model the pin gate asks of an axiom
                # over `opaque`s: each names-only `X.init` read as `λ: <>, #()`
                A('/-- **`opaqueInitsOk` has a model.** The same statement, with each `opaque` `X.init` read as the')
                A('body `λ: <>, #()`, holds in every instance (etcd-grove#94). -/')
                A('theorem opaqueInitsOk_witness :')
                A(f'    ∀ v ∈ (List.replicate {len(opq)} (λ: <>, #()) : List val),')
                A('    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }} := by')
                A('  intro v hv')
                A('  rw [List.eq_of_mem_replicate hv]')
                A('  wp_start')
                A('  iapply HΦ')
                A('  itrivial')
                A('')
        if opqf:
            A(f'/-- **The trust boundary: `{p}`\'s untranslated `init` functions return.** Goose')
            A('names a package\'s `func init()`s `init.<k>`, as gc does, and translates them names-only')
            A('here, so the model does not unfold them (`@! init.<k>`: the semantics\' `functions`, which')
            A('the package\'s `Assumptions` do not constrain for them). Go runs them at program start, and')
            A('etcd starts, so each returns without panicking. A fact about the Go code, as the axioms of')
            ex = cfg.get('initfuncs_doc_extra', [])
            A('other names-only functions (`EtcdGrove.prometheus.MustRegister.wp_proof`).' + ('' if ex else ' -/'))
            for l in ex:
                A(l)
            if ex:
                A('-/')
            A('axiom initFuncsOk :')
            A('    ∀ f ∈ ([' + ', '.join(opqf) + '] : List GoString),')
            A('    {{ (True : IProp GF) }} (App (Val (@! f)) (Val #())) {{ RET #(); True }}')
            A('')
        if newvars:
            A(f'/-- **The trust boundary: `{p}`\'s variables initialized by `errors.New`.** Each')
            A('listed `X.init` (untranslated) runs Go\'s `var X = errors.New(msg)`, as its Go source has')
            A('it, the fresh `errorString`\'s `s` field holding `msg` (`errStrCell`, D19k). -/')
            A('axiom errorsNewVarsInit :')
            A('    ∀ (init : val) (X msg : GoString), (init, X, msg) ∈ ([' + ',\n        '.join(f'({x}.init, {x}, go!{json.dumps(m)})' for x, m in newvars.items()) + '] : List (val × GoString × GoString)) →')
            A('    EtcdGrove.errorsNewVarInitC (GF := GF) init X msg')
            A('')
        for x, c in custom.items():
            # (sweep repairs 1, B5, 2026-11-08) optional `binder` (`∀ g : T,`) and `pre`: an
            # initializer that reads another variable's value (`DefaultFeatureGate =
            # DefaultMutableFeatureGate`)
            A(c['doc'])
            # (etcd-grove#94, E 7752184518, 2026-12-15) optional `classes`: instance binders written on
            # the axiom (and its witness) explicitly, so the witness takes no class its axiom lacks
            cls = f' {c["classes"]}' if 'classes' in c else ''
            A(f'axiom {x}_init{cls} :' + (f' {c["binder"]}' if 'binder' in c else ''))
            A(f'    {{{{ ({c.get("pre", "True")} : IProp GF) }}}} (App (Val {x}.init) (Val #()))')
            A(f'    {{{{ RET #(); {c["post"]} }}}}')
            A('')
            if 'witness' in c:
                # (etcd-grove#94, 2026-12-15) the model the pin gate asks of an axiom over an `opaque`
                # `X.init`: the same triple, of a concrete body, in every instance
                assert 'binder' not in c, (p, x, 'custom witness with a binder')
                A(f'/-- **`{x}_init` has a model.** The same triple, of a witness body in place of the `opaque`')
                A(f'`{x}.init`, holds in every instance: interpreting the opaque as the witness turns the axiom')
                A('into this theorem (etcd-grove#94). ' + c.get('witness_doc', '') + ' -/')
                A(f'theorem {x}_init_witness{cls} :')
                A(f'    {{{{ ({c.get("pre", "True")} : IProp GF) }}}} (App (Val ({c["witness"]} : val)) (Val #()))')
                A(f'    {{{{ RET #(); {c["post"]} }}}} := by')
                for l in c['witness_proof']:
                    A('  ' + l)
                A('')
        for x, c in custom_initfn.items():
            # (sweep repairs 1, B5, 2026-11-08) an untranslated `init` function with a spec of its
            # own (`k8s.io/apiserver/pkg/features`' registration), instead of `initFuncsOk`'s `True`
            A(c['doc'])
            A(f'axiom {c["name"]} :' + (f' {c["binder"]}' if 'binder' in c else ''))
            A(f'    {{{{ ({c.get("pre", "True")} : IProp GF) }}}} (App (Val (@! {x})) (Val #()))')
            A(f'    {{{{ RET #(); {c["post"]} }}}}')
            A('')
        for x, c in opaque_initfn.items():
            if 'custom' in c:
                continue
            # (#94, coordinator-E 7752184518) the axiom takes `go.Semantics`, which its witness takes
            # (Lean drops an axiom's unused section instance, and `include sem in` adds no binder to an
            # `axiom`): written as an explicit binder, so the witness proves it at exactly its binders
            A(c['doc'])
            A(f'axiom {c["name"]} [sem : go.Semantics] :')
            A(f'    {{{{ (True : IProp GF) }}}} (App (Val {x}.impl) (Val #())) {{{{ RET #(); True }}}}')
            A('')
            A(f'/-- **`{c["name"]}` has a model.** The same triple, of the witness body `{c["witness"]}` in place')
            A(f'of the `opaque` `{x}.impl`, holds in every instance: interpreting the opaque as the witness')
            A('turns the axiom into this theorem. -/')
            A(f'theorem {c["name"]}_witness :')
            A(f'    {{{{ (True : IProp GF) }}}} (App (Val ({c["witness"]} : val)) (Val #())) {{{{ RET #(); True }}}} := by')
            for l in c['witness_proof']:
                A('  ' + l)
            A('')
        for x, c in opaque_varinit.items():
            # (#94, coordinator-E 7752184518) the axiom takes `go.Semantics`, which its witness takes
            # (Lean drops an axiom's unused section instance, and `include sem in` adds no binder to an
            # `axiom`): written as an explicit binder, so the witness proves it at exactly its binders
            A(c['doc'])
            A(f'axiom {c["name"]} [sem : go.Semantics] :')
            A(f'    {{{{ (True : IProp GF) }}}} (App (Val {x}.init) (Val #())) {{{{ RET #(); True }}}}')
            A('')
            A(f'/-- **`{c["name"]}` has a model.** The same triple, of the witness body `{c["witness"]}` in place')
            A(f'of the `opaque` `{x}.init`, holds in every instance: interpreting the opaque as the witness')
            A('turns the axiom into this theorem. -/')
            A(f'theorem {c["name"]}_witness :')
            A(f'    {{{{ (True : IProp GF) }}}} (App (Val ({c["witness"]} : val)) (Val #())) {{{{ RET #(); True }}}} := by')
            for l in c['witness_proof']:
                A('  ' + l)
            A('')
        A(f'end {p}')
        A('end opaqueInits')
        A('')
    for l in cfg.get('pre', []):
        A(l)
    rl = res_list(p)
    if rl:
        # (mustreg, 2026-11-20) the metric names the closure's initializers register (`PRE_RES`)
        A(f'namespace {p}')
        A('')
        if p in PRE_RES:
            A('/-- The fully-qualified names of the metrics this package\'s `init()` registers with')
            A('prometheus\'s default registry, in its order (`MustRegister`; `metrics.go`). -/')
            A('def regNames : List GoString :=')
            A('  [' + ',\n   '.join(f'EtcdGrove.prometheus.fqName go!"{a}" go!"{b}" go!"{c}"'
                                   for (_, _, _, (a, b, c)) in PRE_RES[p]) + ']')
            A('')
            A('/-- The IDs besides its names\' this package\'s initializer takes the rights to (prom-registry:')
            A('a later registration\'s, `REG_KEYS`). -/')
            A(f'def regKeys : List w64 := {REG_KEYS.get(p, "[]")}')
            A('')
        A('/-- The packages of this package\'s import closure (itself included) whose initializers')
        A('register metrics, with their names and other IDs: their registration rights (keyed by ID,')
        A('`EtcdGrove.prometheus.regRes`) are its initializer\'s resources (`ownInitResL`,')
        A('`Proof/runtime/PkgInitRes.lean`; its `wp_initialize\'`\'s precondition: `regsFree regQs`). -/')
        A(f'def regQs : List (GoString × List GoString × List w64) :=\n  {qs_lit(rl)}')
        A('')
        A(f'end {p}')
        A('')
    # (#94, 2026-12-15) an opaque `init` whose axiom has a statement of its own (`custom`: the lines of
    # the axiom, its model and its witness, after `regNames`, over `HasLC.hasLC`: etcdserver's)
    for x, c in opaque_initfn.items():
        if 'custom' not in c:
            continue
        A('section opaqueInitsCustom')
        A(f'namespace {p}')
        A('variable [GooseExts] [GooseSemantics] [GooseInterp]')
        A('variable [go_gctx : GoGlobalContext]')
        A('variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]')
        A('variable [sem : go.Semantics]')
        A('')
        A(c['doc'])
        for l in c['custom']:
            A(l)
        A(f'end {p}')
        A('end opaqueInitsCustom')
        A('')
    i_init = len(lines)
    A('section init')
    A('variable [GooseExts] [GooseSemantics] [GooseInterp]')
    A('variable [go_gctx : GoGlobalContext]')
    A('variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]')
    A('variable [sem : go.Semantics]')
    A(f'variable [package_sem : _root_.Perennial.{p}.Assumptions]')
    _SP = {**SPECIAL, **WT_SPECIAL}
    vs = list(cfg.get('vars', []))
    for q in sorted(cl):
        for v in _SP.get(q, {}).get('vars', []):
            if v not in vs: vs.append(v)
    for v in vs:
        A(f'variable {v}')
    A('')
    A(f'namespace {p}')
    A('')
    if len(items) > 50 or cfg.get('heavy'):
        A('set_option maxHeartbeats 8000000 in')
    if cfg.get('rec_depth'):
        # (prove-rpcmap, 2026-11-20) an initializer too deep for the default (`rpctypes`' 180 variables)
        A(f"set_option maxRecDepth {cfg['rec_depth']} in")
    assert not hyps(p), p
    form = 'self' if p in PRE_RES else ('res' if rl else 'lb')
    # the resource list the body sees (`self`: without `p`'s own entry) and its literal
    body_rl = [q for q in rl if q != p]
    body_L = f'EtcdGrove.regResL (GF := GF) {qs_lit(body_rl)}' if form == 'self' else \
        'EtcdGrove.regResL (GF := GF) regQs'
    st = f'pkg_id.{p}'
    self_off = cfg.get('self_off', False)
    ran_dep = cfg.get('ran_dep')
    if form == 'lb' and self_off:
        # (#81 grpc registry, 2026-12-03) the body knows its own package is not initialized (its
        # imports called at `pkgInitOff [p] g`), and the caller learns it is initialized
        A('theorem wp_initialize\'_done (get_is_pkg_init : GoString → IProp GF)')
        A(f'    (Hinit : GetIsPkgInitProp {st} get_is_pkg_init) (σ0 : GMap GoString Bool) :')
        A('    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}')
        A(f'      (App (Val initialize\') (Val #()))')
        A('    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗')
        A(f'        isPkgInit (PROP := IProp GF) {st} ∗ ownGoStateLb (GMap.singleton {st} true) }}}} := by')
        A('  wp_start as Hown')
        A('  iapply EtcdGrove.wp_package_init_lb_self (heq := Hinit.1) $$ [Hown] HΦ')
        A('  iframe Hown')
        A('  iintro Hown')
    elif form == 'lb':
        A('theorem wp_initialize\'_lb (get_is_pkg_init : GoString → IProp GF)')
        A(f'    (Hinit : GetIsPkgInitProp {st} get_is_pkg_init) (σ0 : GMap GoString Bool) :')
        A('    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}')
        A(f'      (App (Val initialize\') (Val #()))')
        A('    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗')
        A(f'        isPkgInit (PROP := IProp GF) {st} }}}} := by')
        A('  wp_start as Hown')
        if p in TRACING:
            A('  iapply EtcdGrove.wp_package_init_lb_tracing (hS := by unfold EtcdGrove.grpcFixers; mem_tac) (heq := Hinit.1) $$ [Hown] HΦ')
        else:
            A('  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ')
        A('  iframe Hown')
        A('  iintro Hown')
    else:
        rres = 'EtcdGrove.regResL (GF := GF) regQs'
        if ran_dep:
            # (metricsRights, 2026-12-25) from a known package state `σ`: if `p` is not initialized in it,
            # its body runs and the fact of the import `ran_dep` comes back too
            assert form == 'self', p
            A('theorem wp_initialize\'_ran (get_is_pkg_init : GoString → IProp GF)')
            A(f'    (Hinit : GetIsPkgInitProp {st} get_is_pkg_init) (σ : GMap GoString Bool) :')
            A(f'    {{{{ EtcdGrove.ownInitResAt get_is_pkg_init ({rres}) σ }}}}')
            A(f'      (App (Val initialize\') (Val #()))')
            A(f'    {{{{ RET #(); EtcdGrove.ownInitResL get_is_pkg_init ({rres}) ∗')
            A(f'        isPkgInit (PROP := IProp GF) {st} ∗')
            A(f'        (isPkgInit (PROP := IProp GF) pkg_id.{ran_dep} ∨ ⌜σ !! {st} = some true⌝) }}}} := by')
        else:
            A('theorem wp_initialize\'_res (get_is_pkg_init : GoString → IProp GF)')
            A(f'    (Hinit : GetIsPkgInitProp {st} get_is_pkg_init) :')
            A(f'    {{{{ EtcdGrove.ownInitResL get_is_pkg_init ({rres}) }}}}')
            A(f'      (App (Val initialize\') (Val #()))')
            A(f'    {{{{ RET #(); EtcdGrove.ownInitResL get_is_pkg_init ({rres}) ∗')
            A(f'        isPkgInit (PROP := IProp GF) {st} }}}} := by')
        A('  wp_start as Hown')
        if form == 'self':
            i = rl.index(p)
            A(f'  iapply EtcdGrove.wp_package_init_resL_self{"_ran" if ran_dep else ""} (heq := Hinit.1) (L := EtcdGrove.regResL (GF := GF) regQs)')
            A(f'    (L1 := EtcdGrove.regResL (GF := GF) {qs_lit(rl[:i])})')
            A(f'    (L2 := EtcdGrove.regResL (GF := GF) {qs_lit(rl[i + 1:])})')
            A(f'    (L\' := {body_L})')
            A('    (R := EtcdGrove.prometheus.idToks (GF := GF) (EtcdGrove.prometheus.PromRegGS.γ (GF := GF))')
            A('      (regNames.map EtcdGrove.prometheus.descId ++ regKeys))')
            A('    (hL := rfl) (hL\' := rfl) $$ [Hown] HΦ')
            A('  iframe Hown')
            A('  iintro ⟨Hown, HR⟩')
            if not cfg.get('regs_consumed'):  # (#94) the opaque `init`'s axiom takes `HR` folded
                A(f'  iunfold _root_.Perennial.{p}.regNames at HR')
        else:
            if p in TRACING:
                A('  iapply EtcdGrove.wp_package_init_resL_tracing (hS := by unfold EtcdGrove.grpcFixers; mem_tac) (heq := Hinit.1) $$ [Hown] HΦ')
            else:
                A('  iapply EtcdGrove.wp_package_init_resL (heq := Hinit.1) $$ [Hown] HΦ')
            A('  iframe Hown')
            A('  iintro Hown')
    A('  wp_auto')
    if 'finish' in cfg and cfg.get('fupd', True):
        A('  iapply wp_fupd')

    def hdsub(l):
        # `{Hd:<pkg>}`: the name of the import's fact, by its position among the imports
        return re.sub(r'\{(Hd|Hlb):([\w.]+)\}', lambda m: f'{m.group(1)}{pk.index(m.group(2)) + 1}', l)
    before = dict(cfg.get('before', {}))
    bulk = cfg.get('bulk', {})  # `(kind, variable) -> group`: one group's items run by its `bulk_steps`
    bulk_done = set()
    for kind, x in items:
        g = bulk.get((kind, x.rstrip(')')))
        if g:
            # (real start-up's initializers, 2026-12-24) variables run together by one lemma, at the first
            if g not in bulk_done:
                bulk_done.add(g)
                A(f'  -- {g}')
                for l in cfg['bulk_steps'][g]:
                    A('  ' + hdsub(l))
            continue
        if kind in ('initfn', 'opaqueinitfn'):
            # the `init` functions run after every variable initializer: `$inits`' steps first
            for l in before.pop('$inits', []):
                A('  ' + hdsub(l))
        if kind == 'opaque' and x in before:
            for l in before.pop(x):
                A('  ' + hdsub(l))
        if kind == 'import':
            idx = pk.index(x) + 1
            hin = f'Hinit{".2" * idx}.1'
            xrl = [] if (external(x) or x in ASSUMED) else res_list(x)
            if form == 'lb' and self_off:
                A(f'  wp_apply {lb_term(x, f"(by solve_pkg_init_off {hin})", f"(pkgInitOff [{st}] get_is_pkg_init)")} _ $$ Hown as ⟨Hown, #Hd{idx}⟩')
            elif form == 'lb' and x in cfg.get('done_imports', ()):
                # (#81 grpc registry) an import called through its `_done` form: its lower bound kept
                A(f'  wp_apply (_root_.Perennial.{x}.wp_initialize\'_done _ {hin}) _ $$ Hown as ⟨Hown, #Hd{idx}, #Hlb{idx}⟩')
            elif form == 'lb':
                A(f'  wp_apply {lb_term(x, hin)} _ $$ Hown as ⟨Hown, #Hd{idx}⟩')
            elif xrl:
                # (mustreg) an import with some of the list's packages: the others passed on
                A(f'  wp_apply (EtcdGrove.initResL_sub _ ({body_L})')
                A(f'      (EtcdGrove.regResL (GF := GF) _root_.Perennial.{x}.regQs)')
                A(f'      (List.Sublist.map _ ({sublist_term(body_rl, xrl)}))')
                A(f'      _ _ (_root_.Perennial.{x}.wp_initialize\'_res _ {hin}))')
                A(f'    $$ Hown as ⟨Hown, #Hd{idx}⟩')
            else:
                A(f'  wp_apply (EtcdGrove.initResL_carry _ _ _ _ {lb_term(x, hin)})')
                A(f'    $$ Hown as ⟨Hown, #Hd{idx}⟩')
        elif kind == 'opaque' and x in newvars:
            A(f'  wp_apply (errorsNewVarsInit {x}.init {x} go!{json.dumps(newvars[x])} (by mem_tac))\n    as ⟨%x{x}, H{x}, #M{x}, #C{x}⟩')
        elif kind == 'opaque' and x in custom and 'apply' in custom[x]:
            for l in custom[x]['apply']:
                A('  ' + hdsub(l))
        elif kind == 'opaque' and x in custom:
            A(f'  wp_apply {x}_init as {custom[x]["pat"].replace("@", x)}')
        elif kind == 'opaqueinitfn' and x in custom_initfn:
            for l in custom_initfn[x]['apply']:
                A('  ' + hdsub(l))
        elif kind == 'opaque':
            A(f'  wp_apply (opaqueInitsOk {x}.init (by mem_tac))')
        elif kind == 'trusted' and x in opaque_varinit:
            A(f'  wp_apply {opaque_varinit[x]["name"]}  -- {x}: its trusted initializer, an opaque body')
        elif kind == 'trusted' and x in cfg.get('trusted', {}):
            # (2026-11-07) a trusted initializer with steps of its own (`os.Stderr`'s model)
            A(f'  -- {x}: its trusted initializer')
            for l in cfg['trusted'][x]:
                A('  ' + hdsub(l))
        elif kind == 'trusted':
            A(f'  wp_call  -- {x}: its trusted initializer does nothing')
        elif kind == 'opaqueinitfn':
            A(f'  wp_apply (initFuncsOk {x} (by mem_tac))')
        elif kind == 'initfn' and x in opaque_initfn:
            A(f'  -- the trusted {x}: its `Assumptions` field unfolds it to its opaque body, of axiom `{opaque_initfn[x]["name"]}`')
            if 'apply' in opaque_initfn[x]:
                for l in opaque_initfn[x]['apply']:
                    A('  ' + hdsub(l))
            else:
                A('  wp_func_call')
                A(f'  wp_apply {opaque_initfn[x]["name"]}')
        elif kind == 'initfn' and x in cfg.get('initfn_apply', {}):
            # (dsv-retire-3, 2026-11-26) a translated `init` with a spec of its own (a loop: zerolog's
            # `internal/json`), applied instead of stepped into
            A(f'  -- the translated {x}, by its spec')
            for l in cfg['initfn_apply'][x]:
                A('  ' + hdsub(l))
        elif kind == 'initfn':
            A(f'  -- the translated {x}')
            A('  wp_func_call')
            A('  wp_call')
            A('  try wp_auto')
            # the hand-written steps of its body (`after`, keyed by the function's name)
            for l in cfg.get('after', {}).get(x, []):
                A('  ' + hdsub(l))
        elif kind == 'alloc':
            # (a quoted name, `«α»`, is no Iris hypothesis name: `Hα`)
            A(f'  wp_apply wp_GlobalAlloc (V := {cfg.get("alloc_types", {}).get(x, "TODO")}) {x} _ as H{x.strip("«»")}')
        else:
            A(f'  -- translated initializer of {x}')
            # (2026-10-23) steps before a translated initializer too (a constant to unfold)
            # (the store's match keeps the closing parentheses: `X))`)
            for l in before.pop(x.rstrip(')'), []):
                A('  ' + hdsub(l))
    for l in before.pop('$inits', []) + before.pop('$end', []):
        A('  ' + hdsub(l))
    if form == 'self' and cfg.get('regs_consumed'):
        pass  # (#94) the rights `HR` went to the opaque `init`'s axiom (`regs_consumed`)
    elif form == 'self':
        # (prom-registry) the rights left after the registrations: the other IDs' (`regKeys`)
        A('  icases (EtcdGrove.prometheus.idToks_names_nil (GF := GF) _ _).1 $$ HR with HRK' if p in REG_KEYS
          else '  iclear HR')
    assert not before, (p, 'steps keyed by no initializer of the package (re-key them to the next item)', before)
    if ran_dep:
        A(f'  iframe Hd{pk.index(ran_dep) + 1}')
    fin = cfg.get('finish', ['iframe Hown', '@tracing', 'is_pkg_init_finish'] if p in TRACING else ['iframe Hown', 'is_pkg_init_finish'])
    assert ('@tracing' in fin) == (p in TRACING), (p, 'a `TRACING` package has the steps `@tracing` in its `finish`')
    for l in [s for l in fin for s in (tracing_steps(imps) if l == '@tracing' else [l])]:
        A('  ' + hdsub(l))
    A('')
    if ran_dep:
        A('/-- The `_res` form, from `wp_initialize\'_ran`. -/')
        A('theorem wp_initialize\'_res (get_is_pkg_init : GoString → IProp GF)')
        A(f'    (Hinit : GetIsPkgInitProp {st} get_is_pkg_init) :')
        A(f'    {{{{ EtcdGrove.ownInitResL get_is_pkg_init ({rres}) }}}}')
        A(f'      (App (Val initialize\') (Val #()))')
        A(f'    {{{{ RET #(); EtcdGrove.ownInitResL get_is_pkg_init ({rres}) ∗')
        A(f'        isPkgInit (PROP := IProp GF) {st} }}}} :=')
        A('  EtcdGrove.initResL_of_ran _ _ _ _ _ _ (wp_initialize\'_ran get_is_pkg_init Hinit)')
        A('')
    if form == 'lb' and self_off:
        A('/-- The `_lb` form, from `wp_initialize\'_done`. -/')
        A('theorem wp_initialize\'_lb (get_is_pkg_init : GoString → IProp GF)')
        A(f'    (Hinit : GetIsPkgInitProp {st} get_is_pkg_init) (σ0 : GMap GoString Bool) :')
        A('    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}')
        A(f'      (App (Val initialize\') (Val #()))')
        A('    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗')
        A(f'        isPkgInit (PROP := IProp GF) {st} }}}} :=')
        A('  EtcdGrove.lb_of_done _ _ _ _ (wp_initialize\'_done get_is_pkg_init Hinit) σ0')
        A('')
    if form == 'lb':
        A('/-- Perennial\'s form, from `wp_initialize\'_lb`. -/')
    else:
        A('/-- Perennial\'s form with the rights to register the closure\'s metric names (decision D16),')
        A('from `wp_initialize\'_res`. -/')
    A(f'theorem wp_initialize\' (get_is_pkg_init : GoString → IProp GF)')
    A(f'    (Hinit : GetIsPkgInitProp {st} get_is_pkg_init) :')
    if form == 'lb':
        A('    {{ ownInitializing get_is_pkg_init }}')
    else:
        A('    {{ ownInitializing get_is_pkg_init ∗ EtcdGrove.prometheus.regsFree (GF := GF) regQs }}')
    A(f'      (App (Val initialize\') (Val #()))')
    A('    {{ RET #(); ownInitializing get_is_pkg_init ∗')
    A(f'        isPkgInit (PROP := IProp GF) {st} }}}} :=')
    if form == 'lb':
        A('  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize\'_lb get_is_pkg_init Hinit)')
    else:
        A('  EtcdGrove.wp_init_of_regResL _ _ _ _ (wp_initialize\'_res get_is_pkg_init Hinit)')
    A('')
    A('')
    A(f'end {p}')
    A('')
    A('end init')
    A('')
    A('end Perennial')
    path = f'Proof/{dirof(p)}/Init.lean'
    if not sp:
        return [(path, '\n'.join(lines) + '\n')]
    # (import tiers, 2026-11-19) split: `Init` (defs tier) keeps the facts and the trust-boundary
    # axioms, `InitLinked` (linking) the `wp_initialize'` proof, which applies other packages'
    # `wp_initialize'` and functions' `wp_proof`s (CLAUDE.md, "Import tiers")
    head = lines[:i_imports]
    prelude = lines[j_imports:]
    k = prelude.index('open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode') + 2
    body_start = i_init - j_imports
    assert head[1:3] == [f'Package initialization of `{p}`', '(item 8, 2026-10-17): its `wp_initialize\'`.'] \
        and head[-3:] == ['-/', 'module', ''], head
    facts = (head[:2] + ['(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize\'` is in',
                         '`InitLinked.lean` (2026-11-19: the proof applies other packages\' `wp_initialize\'` and',
                         'functions\' proofs, so it is a linking module, CLAUDE.md "Import tiers").']
             + head[3:-3] + ['-/', 'module', '']
             + [f'public import {m}' for m in facts_mods]
             + prelude[:body_start] + ['end Perennial'])
    linked = (['/-', f'Package initialization of `{p}`: its `wp_initialize\'` (item 8, 2026-10-17;',
               'split from its facts and trust-boundary axioms, `Init.lean`, 2026-11-19: this proof',
               'applies other packages\' `wp_initialize\'` and functions\' proofs, so it is a linking',
               'module, CLAUDE.md "Import tiers"). Generated by `etc/gen-init.py`.', '-/', 'module', '']
              + [f'public import {m}' for m in linked_mods]
              + prelude[:k] + prelude[body_start:])
    return [(path, '\n'.join(facts) + '\n'),
            (f'Proof/{dirof(p)}/InitLinked.lean', '\n'.join(linked) + '\n')]



def packages():
    seen = set(); st = list(ROOTS)
    while st:
        q = st.pop()
        if q in seen: continue
        seen.add(q); st += inv[q]['imports']
    out = []
    for p in sorted(seen):
        if inv[p]['perennial'] and p not in PERENNIAL_HERE: continue
        if p in RAFT_INIT or p == 'k8s_io.utils.third_party.forked.golang.btree' or p in NOT_YET:
            continue
        out.append(p)
    return out


def code_module(q):
    f = inv[q]['file']
    root = os.path.dirname(os.path.dirname(PERENNIAL_CODE)) + '/'
    if f.startswith(root):
        f = f[len(root):]
    # the package's module, not the chunk holding `info'` when goose split the translation (a part's
    # copy of the translation, `<part>.<module>`, may be split differently or not at all: RaftNoAx's
    # raftpb, 2026-12-16)
    f = re.sub(r'/chunk\d+\.lean$', '.lean', f)
    # (a Lean keyword as a component is escaped: `Perennial.Code.«unsafe»`)
    return '.'.join(f'«{c}»' if c == 'unsafe' else c for c in f[:-len('.lean')].split('/'))


EXT_DOC = """/-
The package initializers whose `wp_initialize'` is not generated here, and their `_lb` forms
(decision D19e). Generated by `etc/gen-init.py`; do not edit.

One module for every tree (the main tree and the parts; L1, 2026-11-24): `ExternalInit p init`
registers the initializer `init` of the package `p` as external. This module registers Perennial's
packages, those any tree's generated initializers name; a tree registers the others in a module of
its own, which imports this one (the main tree: raft's, protobuf's `proto` and the B-tree's,
`Proof/runtime/PkgInitExtRaft.lean`; `Dsverify/`: its own translations', `PkgInitDsv.lean`), so that
a part that does not import raft shares this module with the main tree. (Until 2026-11-24
`ExternalInit` was an inductive listing the main tree's packages, and the parts `Net/` and
`Dsverify/` had copies of this module, and of every package initializer that imported it.)

`initLb_of_spec`: if the initializer `init` of the package `p`, a registered one, meets Perennial's
spec (`{{ ownInitializing g }} init #() {{ ownInitializing g ∗ isPkgInit p }}`), then it also keeps
every package initialized before initialized (`ownInitLb g σ0`, for every `σ0`). Perennial's
`initLb_of_initSpec`: `ownInitializing`'s package map is a monotone ghost map (Perennial
`1aab4c42b`), so any proof that keeps `ownInitializing g` keeps its lower bound (`ownInitLb g σ0` is
Perennial's `ownInitializingLb g σ0`). (Until 2026-11-07 a trust-boundary axiom: Perennial's
theorems returned an arbitrary map.) The `ExternalInit` premise is not needed by the proof (any
initializer meeting the spec would do): it documents which initializers the generated proofs take
from elsewhere.
-/"""

EXT_RAFT_DOC = """/-
The main tree's registrations of external package initializers (`ExternalInit`,
`Proof/runtime/PkgInitExt.lean`) whose translations are not Perennial's: raft's, protobuf's `proto`
and the B-tree's (their `wp_initialize'` are hand-written: `Proof/go_etcd_io/raft/v3/Init.lean`,
`Proof/k8s_io/utils/third_party/forked/golang/btree/initialize.lean`). A module of its own so that
`PkgInitExt` imports no translation of this repository: the parts that do not import raft share it,
and the parts with a raft of their own (`RaftWitness/`, `RaftNoAx/`, `RaftTla/`, `KvRaft/`) have a
copy of this module over theirs. Generated by `etc/gen-init.py`; do not edit.
-/"""

EXT_DSV_DOC = """/-
The part `Dsverify/`'s registrations of external package initializers (`ExternalInit`,
`Proof/runtime/PkgInitExt.lean`) whose translations are not Perennial's: the packages whose
`wp_initialize'` is a trust-boundary axiom of the part (`etc/dsv/<kit>.py`'s `HYP_INITS`)
translated by this repository (the part's own translations, or `Net/`'s). Generated by
`etc/gen-init.py` (`dsv_inits`); do not edit. (Until 2026-11-24 this module declared a variant of
`initLb_of_spec` without the `ExternalInit` premise, the part importing `Net/`'s copy of
`PkgInitExt`.)
-/"""


def ext_ns(L):
    return L + ['', '@[expose] public section', '', 'set_option linter.unusedSectionVars false', '',
                'noncomputable section', '', 'namespace Perennial', 'namespace EtcdGrove', '',
                'open Iris Iris.BI Iris.ProgramLogic Iris.Std', '']


def ext_regs(pkgs):
    return [f'theorem ExternalInit.{ext_ctor(q)} [GooseExts] [GoGlobalContext] :\n'
            f'    ExternalInit pkg_id.{q} _root_.Perennial.{q}.initialize\' := ⟨⟩'
            for q in sorted(pkgs)]


def gen_ext():
    """The shared `PkgInitExt` (`ExternalInit`, Perennial's packages' registrations and
    `initLb_of_spec`), and the main tree's `PkgInitExtRaft`."""
    exts = EXT_SHARED
    mods = sorted(set(exts.values()))
    L = [EXT_DOC, 'module', '', 'public import Proof.runtime.PkgInit']
    L += [f'public import {m}' for m in mods]
    L = ext_ns(L)
    L += ['/-- The registered initializers of the packages whose `wp_initialize\'` is not',
          'generated here (see the file header). -/',
          'structure ExternalInit [GooseExts] [GoGlobalContext] (p : GoString) (init : val) : Prop', '']
    L += ['\n'.join(ext_regs(exts)), '']
    L += ['section ax',
          'variable [GooseExts] [GooseSemantics] [GooseInterp]',
          'variable [go_gctx : GoGlobalContext]',
          'variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]',
          'variable [sem : go.Semantics]',
          '',
          '/-- A registered initializer keeps the initialized packages (see the file header). -/',
          'theorem initLb_of_spec (p : GoString) (init : val) (_hext : ExternalInit p init)',
          '    [IsPkgInit (IProp GF) p] [GetIsPkgInitWf (IProp GF) p]',
          '    (Hstd : ∀ (get_is_pkg_init : GoString → IProp GF),',
          '      GetIsPkgInitProp p get_is_pkg_init →',
          '      {{ ownInitializing get_is_pkg_init }} (App (Val init) (Val #()))',
          '      {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) p }}) :',
          '    ∀ (get_is_pkg_init : GoString → IProp GF), GetIsPkgInitProp p get_is_pkg_init →',
          '    ∀ σ0, {{ ownInitLb get_is_pkg_init σ0 }} (App (Val init) (Val #()))',
          '      {{ RET #(); ownInitLb get_is_pkg_init σ0 ∗ isPkgInit (PROP := IProp GF) p }} :=',
          '  fun g hg σ0 => initLb_of_initSpec init g _ (Hstd g hg) σ0',
          '',
          'end ax',
          '',
          'end EtcdGrove',
          'end Perennial']
    return [('Proof/runtime/PkgInitExt.lean', '\n'.join(L) + '\n'),
            ext_local('Proof/runtime/PkgInitExtRaft.lean', EXT_RAFT_DOC, EXT_MAIN)]


EXT_PATHS = {'Proof/runtime/PkgInitExt.lean'}  # the registrations modules (`gen_ext`, `ext_local`)


def ext_local(path, doc, exts):
    """A tree's registrations module (`path`) of the external initializers `exts` (package -> its
    translation's module)."""
    EXT_PATHS.add(path)
    L = [doc, 'module', '', 'public import Proof.runtime.PkgInitExt']
    L += [f'public import {m}' for m in sorted(set(exts.values()))]
    L = ext_ns(L)
    L += ['\n'.join(ext_regs(exts)), '', 'end EtcdGrove', 'end Perennial']
    return path, '\n'.join(L) + '\n'


# The programs whose closed theorem needs the package table of their import closure (item 9,
# D19r, 2026-10-18): the root package and the module of the generated table.
# (net-swap, 2026-11-22) etcd/all's, k8s/all's and leaseexpiryN's tables went with their closed theorems;
# (2026-11-23, etcd-grove#28) restored with them, as `*_single_process` (`notes/single-process-restore.md`)
PROGRAMS = {'github_com.mit_pdos.etcd_grove.examples.etcd.all':
            'Proof/github_com/mit_pdos/etcd_grove/examples/etcd/all/PkgTable.lean',
            'github_com.mit_pdos.etcd_grove.examples.lib.lintest.counter':
            'Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/counter/PkgTable.lean',
            'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkv':
            'Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkv/PkgTable.lean',
            'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvcompact':
            'Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvcompact/PkgTable.lean',
            'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvsnap':
            'Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvsnap/PkgTable.lean',
            'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvrw':
            'Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvrw/PkgTable.lean',
            'github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvappend':
            'Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvappend/PkgTable.lean',
            # (2026-11-23, etcd-grove#28) k8s_safe_single_process's table, restored (leaseexpiryN's went with
            # its theorem, 2026-11-27, rule 41)
            'github_com.mit_pdos.etcd_grove.examples.k8s.all':
            'Proof/github_com/mit_pdos/etcd_grove/examples/k8s/all/PkgTable.lean'}
# (F1 Prove, 2026-11-10) mvcc's full tester, for its closed theorem (`mvccfull_adequate`)
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.mvccfull'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/mvccfull/PkgTable.lean'
# (2026-11-23) putget_safe's package (both machines' boot programs run its initializer), for its
# distributed theorem (notes/putget-dist-plan.md)
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.etcd.dist.putget'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/putget/PkgTable.lean'
# (2026-11-24) etcd_safe's programs (notes/etcd-dist-plan.md D2): the member machines' (`server`) and the
# orchestrators' and client machines' (`client`)
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.etcd.dist.server'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/server/PkgTable.lean'
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.etcd.dist.client'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/PkgTable.lean'
# The standalone backup client initializes its own imports, including snapshot.
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/backup/PkgTable.lean'
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/readlaunch/PkgTable.lean'
# (2026-11-24) putgetK_safe's package (every machine's boot program runs its initializer), for its
# distributed theorem (notes/putget-dist-plan.md §13)
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.etcd.dist.putgetk'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/putgetk/PkgTable.lean'
# (2026-11-29, notes/k8s-dist-k12-scope.md S3) k8s_robust_nocrash's orchestrators' and client machines'
# package (their boot programs run its initializer; the members' are etcd-dist's `server`)
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.k8s.dist'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/k8s/dist/PkgTable.lean'
# (grpcdriver, 2026-11-24) gRPC's robustness driver's two commands (each machine's boot program runs its
# command's initializer), for grpcdriver_robust
for _c in ['server', 'client']:
    PROGRAMS[f'github_com.mit_pdos.etcd_grove.examples.lib.grpcdriver.cmd.{_c}'] = \
        f'Proof/github_com/mit_pdos/etcd_grove/examples/lib/grpcdriver/cmd/{_c}/PkgTable.lean'
# (2026-11-19) Kubernetes' conditional authorization's driver, for its closed theorem
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.k8s.authz'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/k8s/authz/PkgTable.lean'
# (#33 S4) the Antithesis harness, for its closed theorem
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.raft.antithesis'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/PkgTable.lean'

# (2026-12-07, #88 W4) bbolt's etcd-API workload's machines (both boot programs run its initializer), for
# bbolt_etcd_robust
PROGRAMS['github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi'] = \
    'Proof/github_com/mit_pdos/etcd_grove/examples/bbolt/etcdapi/PkgTable.lean'

# (fmt1-errno, 2026-11-24) the osfs examples' boot programs, for their closed (crash) theorems
for _ex in ['crashlog', 'walfs', 'bboltfs']:
    PROGRAMS[f'github_com.mit_pdos.etcd_grove.examples.osfs.{_ex}'] = \
        f'Proof/github_com/mit_pdos/etcd_grove/examples/osfs/{_ex}/PkgTable.lean'

# (2026-12-25) the deployment server with etcd's own `main`: until `dist.server` imports `etcdmain`, a table of both
DIST_SERVER = 'github_com.mit_pdos.etcd_grove.examples.etcd.dist.server'
WITH_MAIN_DOC = """**With `go_etcd_io.etcd.server.v3.etcdmain`'s closure too**, which the server's package does not import yet: the table of a deployed member's program
that runs etcd's own `main`. When the server imports `etcdmain`, its own table is this one, and this file goes."""

TABLE_DOC = """/-
The package table of the program of `{p}`
(item 9, D19r, 2026-10-18): `getIsPkgInit`, each package of its import closure mapped to its
`isPkgInit`, what `ownInitializing` hands out for an initialized package, and `getIsPkgInit_wf`,
the program's `GetIsPkgInitProp`, proved package by package in import order (each package's proof
uses its imports', so the import DAG is not unfolded as a tree). Generated by `etc/gen-init.py`;
do not edit.
-/"""


def table_vars(cl):
    """The section variables of a package table whose closure is `cl` (`SPECIAL`'s `table_vars`: a
    package fact's own parameters, as the compactor registry's name)."""
    vs = []
    for q in sorted(cl):
        for v in SPECIAL.get(q, {}).get('table_vars', []):
            if v not in vs:
                vs.append(v)
    return vs


def gen_table(p, path, also=None):
    """`also`: (package, namespace, sentence for the header), a second program root whose closure the table has too."""
    cl = closure(p) | (closure(also[0]) if also else set())
    order, seen = [], set()

    def visit(q):
        if q in seen:
            return
        seen.add(q)
        for d in pkginfo_imports(q):
            visit(d)
        order.append(q)
    visit(p)
    if also:
        visit(also[0])
    assert seen == cl, (p, seen ^ cl)
    ns = also[1] if also else p
    doc = TABLE_DOC.replace('{p}', plain(p))
    if also:
        doc = doc.replace('Generated by `etc/gen-init.py`;\ndo not edit.', 'Generated by `etc/gen-init.py`;\ndo not edit.\n\n' + also[2])
    L = [doc, 'module', '',
         f'public import Proof.{plain(p)}.Init'] + ([f'public import Proof.{plain(also[0])}.Init'] if also else []) + ['',
         '@[expose] public section', '', 'set_option linter.unusedSectionVars false',
         'set_option maxRecDepth 100000', '',
         'noncomputable section', '', 'namespace Perennial', f'namespace {ns}', '',
         'open Iris Iris.BI Iris.ProgramLogic Iris.Std', '',
         'section table',
         'variable [GooseExts] [GooseSemantics] [GooseInterp]',
         'variable [go_gctx : GoGlobalContext]',
         'variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]',
         'variable [sem : go.Semantics]',
         f'variable [package_sem : _root_.Perennial.{p}.Assumptions]'] + \
        ([f'variable [_root_.Perennial.{also[0]}.Assumptions]'] if also else []) + \
        [f'variable {v}' for v in table_vars(cl)] + ['',
         '/-- Every package of the program\'s import closure, with its `isPkgInit`. -/',
         'def pkgInitTable : List (GoString × IProp GF) :=']
    rows = [f'(pkg_id.{q}, isPkgInit (PROP := IProp GF) pkg_id.{q})' for q in sorted(order)]
    L.append('  [' + ',\n   '.join(rows) + ']')
    L += ['',
          '/-- `get_is_pkg_init` for the program: a package\'s entry in `pkgInitTable`. -/',
          'def getIsPkgInit (s : GoString) : IProp GF :=',
          '  ((pkgInitTable (GF := GF)).lookup s).getD iprop(True)', '']
    # (#81 K-a1, 2026-12-04) each entry's `rfl` is a lookup in the table, so the proof is quadratic in
    # its size: k8s/all's 280 packages pass the default heartbeats, k8s/dist's 289 (since
    # `encoding/proto` imports `protoadapt`) did not
    if len(order) > 250:
        L.append('set_option maxHeartbeats 1000000 in')
    goal = f'GetIsPkgInitProp pkg_id.{p} (getIsPkgInit (GF := GF))'
    if also:
        goal += f' ∧\n    GetIsPkgInitProp pkg_id.{also[0]} (getIsPkgInit (GF := GF))'
    L += [f'theorem getIsPkgInit_wf : {goal} := by']
    names = {q: f'h{i}' for i, q in enumerate(order)}
    for q in order:
        deps = pkginfo_imports(q)
        L.append(f'  have {names[q]} : GetIsPkgInitProp pkg_id.{q} (getIsPkgInit (GF := GF)) := by')
        L.append('    refine And.intro ?_ ?_')
        L.append('    · rfl')
        L.append('    exact ' + ('⟨' + ', '.join([names[d] for d in deps] + ['True.intro']) + '⟩'
                                   if deps else 'True.intro'))
    L.append(f'  exact ⟨{names[p]}, {names[also[0]]}⟩' if also else f'  exact {names[p]}')
    L += ['', 'end table', '', f'end {ns}', 'end Perennial']
    return path, '\n'.join(L) + '\n'


# The parallel tree `RaftWitness/` (raft's witness experiment, notes/raft-witness.md) imports the
# initializers of these packages, which reached raft through `PkgInitExt` until 2026-11-24 (raft's
# `initialize'` is an `ExternalInit`, registered since in `PkgInitExtRaft`, of which the part has a
# copy; the copies of these packages' `Init.lean` remain, until a cleanup); no module may import
# both raft trees (the same declarations), so the part
# has its own copies: the same files, at `RaftWitness/<path>`, whose imports of these modules and
# of raft's translation are the part's.
PART_ROOT = 'RaftWitness'
PART_INITS = ['github_com.anishathalye.porcupine', 'github_com.mit_pdos.etcd_grove.examples.lib.lintest',
              'google_golang_org.protobuf.internal.impl', 'google_golang_org.protobuf.internal.pragma',
              # (2026-12-28) `impl`'s new import (the generated `String()`s)
              'google_golang_org.protobuf.encoding.prototext',
              'google_golang_org.protobuf.reflect.protoreflect',
              'google_golang_org.protobuf.runtime.protoimpl',
              # (2026-11-03) `os`'s, now generated (raft's `Init.lean` imports it), and its imports'
              'os', 'syscall', 'io.fs',
              # (2026-11-07) `os`'s translated initializers' imports
              'internal.poll', 'internal.syscall.unix',
              # (2026-11-25, Go model overlays at Perennial e9a45a420) `os`'s new import, whose
              # `Init.lean` imports `PkgInitExt`: filepathlite (`os` no longer imports `runtime`:
              # Code/os.toml, rawConn)
              'internal.filepathlite',
              # (#37 stage S3b, 2026-12-02) `proto`'s new import (the model's `Unmarshal` reads
              # `protowire.DefaultRecursionLimit`; raftpb's other new import, pbcodec, has an `Init.lean`
              # that reaches no raft, which the parts import as it is)
              'google_golang_org.protobuf.encoding.protowire']


def part_paths(inits):
    return ({f'Proof/{dirof(p)}/Init.lean' for p in inits}
            | {f'Proof/{dirof(p)}/InitLinked.lean' for p in inits if split(p)}
            | {'Proof/runtime/PkgInitExtRaft.lean'})


# Every such part: its packages, and the module prefixes (besides its copies of these files) whose
# imports are the part's. The part `RaftNoAx/` (raft without hand-written axioms,
# notes/raft-noax-part.md): its other copies (etc/copy-part.py) are raft's proofs, and the
# translations raft's and walpb's (etc/goose.py). (Until 2026-11-24 also kvdurable's, kvreconf's and
# their initializers, durable's and trusted_proph's: retired.)
PARTS = {
    PART_ROOT: (PART_INITS, ['Code.go_etcd_io.raft']),
    'RaftNoAx': (PART_INITS,
                 ['Code.go_etcd_io.raft', 'GeneratedProof.go_etcd_io.raft', 'Spec.go_etcd_io.raft',
                  'Proof.go_etcd_io.raft', 'Code.go_etcd_io.etcd.server.v3.storage.wal.walpb']),
}
PART_PATHS = part_paths(PART_INITS)


def part_copy(path, txt, root=PART_ROOT):
    """The part `root`'s copy of the generated file `path`."""
    inits, prefixes = PARTS[root]
    mods = {p[:-len('.lean')].replace('/', '.') for p in part_paths(inits)}
    def imp(m):
        x = m.group(2)
        if x in mods or any(x == q or x.startswith(q + '.') for q in prefixes):
            x = root + '.' + x
        return m.group(1) + x
    txt = re.sub(r'(?m)^(public import )(\S+)', imp, txt)
    i = txt.index('\nmodule\n') + 1
    note = (f'-- The copy for the parallel tree `{root}/` of `{path}` (`PART_INITS` in\n'
            f'-- `etc/gen-init.py`): the same, but its imports of the copied modules and of raft are the part\'s.\n')
    return f'{root}/{path}', txt[:i] + note + txt[i:]

# The part `PorcupineDag/` (porcupine's pull request #46, the DAG search; notes/porcupine-dag-plan.md):
# the same Go path as v1.3.1's porcupine, translated into a module root of its own. Its package's
# initializer is generated as the main tree's, from the part's translation (`DAG_ROOT/Code`) and
# the part's instance (`DAG_ROOT/Proof`), with the imports of the part's modules prefixed; and the
# closures its fact names (func literals of its variables' initializers, which capture nothing),
# extracted from the translation into `Closures.lean`.
DAG_ROOT = 'PorcupineDag'
DAG_PKG = 'github_com.anishathalye.porcupine'
# name -> (variable, the `Let` binding of a composite literal's field, or None for the whole
# initializer), and the doc
DAG_CLOSURES = [
    ('rtV', 'RealTime', None, '`RealTime`: the real-time oracle.'),
    ('glV', 'GeneralLikely', None, '`GeneralLikely`: the call-order oracle.'),
    ('rvInitV', 'RVal', '$v0', '`RVal.Init`: the model\'s `Init`.'),
    ('rvStepV', 'RVal', '$v1', '`RVal.Step`: the model\'s `StepContext`.'),
]
DAG_SPECIAL = dict(
    doc="""Its fact (`linInit`, `Base.lean`): `Linearizability` holds the consistency value whose
oracles slice holds `RealTime` and `GeneralLikely` and whose validity is `RVal` (the closures of
`Closures.lean`). Its initializer runs its variables' translated initializers (func literals,
slice and struct literals).""",
    imports=[],
    alloc_types={'GeneralLikely': 'GoFunc', 'RealTime': 'GoFunc',
                 'LinearizabilityOracles': 'GoSlice', 'RealTimeWrites': 'GoFunc',
                 'OrderedSequentialConsistencyOracles': 'GoSlice', 'RVal': 'Validity',
                 'Linearizability': 'Consistency', 'OrderedSequentialConsistency': 'Consistency'},
    finish=[
        # `LinearizabilityOracles`, then `OrderedSequentialConsistencyOracles`: slice literals of
        # the globals' closures
        'wp_apply wp_slice_literal (l := [rtV, glV])', 'isplitr', '· ipureintro; rfl',
        'iintro %s1 ⟨S1, -⟩', 'try wp_auto',
        'wp_apply wp_slice_literal (l := [_, _])', 'isplitr', '· ipureintro; rfl',
        'iintro %s2 ⟨S2, -⟩', 'try wp_auto',
        # `RVal`: a struct literal of two func literals, folded to their names
        'rw [← rvInitV_val, ← rvStepV_val]', 'try wp_auto',
        'ipersist HLinearizability', 'ipersist S1', 'iframe Hown', 'imodintro', 'isplitr',
        '· ipureintro', '  exact isPanic_intoVal _', 'is_pkg_init_finish', 'imodintro',
        'unfold linInit', 'iexists _', 'iframe HLinearizability', 'unfold isLinearizability',
        'iframe S1', 'ipureintro', 'rfl'],
)


# The trace checker (`examples/raft/tracecheck/etcdraft`, 2026-11-09, layer C): its fact
# (`etcdraftInit`, `Base.lean`) is that `Invariants` holds the seven named closures of
# `Closures.lean` (each calls its `State` method), read-only; `State.Violated`'s proof reads it.
TC_PKG = 'github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.etcdraft'
TC_CLOSURES = [(f'{n[0].lower()}{n[1:]}V', 'Invariants', f'$v{2 * k + 1}', f'`{n}`\'s closure: `s.{n}()`.')
               for k, n in enumerate(['LogInv', 'MoreThanOneLeaderInv', 'ElectionSafetyInv', 'LogMatchingInv',
                                      'QuorumLogInv', 'LeaderCompletenessInv', 'CommittedIsDurableInv'])]
SPECIAL[TC_PKG] = dict(
    doc="""Its fact (`etcdraftInit`, `Base.lean`): `Invariants` holds the seven named invariants of
`Traceetcdraft.cfg`, in order, each with its closure of `Closures.lean` (read-only), and the three
tables their literals (read-only maps). Its initializer
runs its variables' translated initializers (`Invariants`' slice literal of func literals, the
tables' map literals, `EmptyBag`'s struct literal).""",
    alloc_types={'Invariants': 'GoSlice', 'RaftMsgType': 'Loc', 'RaftMsgSubtype': 'Loc',
                 'ReceiveMessageTraceNames': 'Loc', 'EmptyBag': 'Bag'},
    before={
        # a slice literal of struct literals whose closures fold to `Closures.lean`'s
        'Invariants': ['try wp_auto',
                       'rw [' + ', '.join(f'← {c[0]}_val' for c in TC_CLOSURES) + ']',
                       'try wp_auto', 'wp_apply wp_slice_literal (l := invariantsV)', 'isplitr',
                       '· ipureintro; rfl', 'iintro %sl ⟨Hsl, -⟩', 'try wp_auto'],
        # the tables: map literals
        'RaftMsgType': [
            'wp_apply (wp_map_make1 (K := GoString) (V := MsgType) go.string MsgType.ty) as %m1 Hm1',
            'try wp_auto',
            'repeat (wp_apply (wp_mapInsert (K := GoString) (V := MsgType) go.string) $$ Hm1 as Hm1; try wp_auto)'],
        'RaftMsgSubtype': [
            'wp_apply (wp_map_make1 (K := GoString) (V := GoString) go.string go.string) as %m2 Hm2',
            'try wp_auto',
            'repeat (wp_apply (wp_mapInsert (K := GoString) (V := GoString) go.string) $$ Hm2 as Hm2; try wp_auto)'],
        'ReceiveMessageTraceNames': [
            'wp_apply (wp_map_make1 (K := GoString) (V := Bool) go.string go.bool) as %m3 Hm3',
            'try wp_auto',
            'repeat (wp_apply (wp_mapInsert (K := GoString) (V := Bool) go.string) $$ Hm3 as Hm3; try wp_auto)'],
        'EmptyBag': ['try wp_auto']},
    finish=['ipersist HInvariants', 'ipersist Hsl', 'ipersist HRaftMsgType', 'ipersist HRaftMsgSubtype',
            'ipersist HReceiveMessageTraceNames',
            'imod ownMap_persist _ _ _ $$ Hm1 with #Hm1', 'imod ownMap_persist _ _ _ $$ Hm2 with #Hm2',
            'imod ownMap_persist _ _ _ $$ Hm3 with #Hm3',
            'iframe Hown', 'imodintro', 'isplitr', '· ipureintro',
            '  exact isPanic_intoVal _', 'is_pkg_init_finish', 'imodintro', 'unfold etcdraftInit',
            'isplitr', '· iexists _; iframe HInvariants; iexact Hsl',
            'isplitr', '· iexists m1; iframe HRaftMsgType; iExactEq Hm1; rfl',
            'isplitr', '· iexists m2; iframe HRaftMsgSubtype; iExactEq Hm2; rfl',
            'iexists m3; iframe HReceiveMessageTraceNames; iExactEq Hm3; rfl'],
)

def sexp_end(s, i):
    """The index after the parenthesized term starting at `s[i] == '('` (strings skipped)."""
    assert s[i] == '(', s[i:i + 20]
    depth = 0
    j = i
    while j < len(s):
        ch = s[j]
        if ch == '"':
            j += 1
            while s[j] != '"':
                j += 2 if s[j] == '\\' else 1
        elif ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0:
                return j + 1
        j += 1
    raise ValueError('unbalanced')


def dag_initializer(body, var):
    """The initializer term of `var` in `initialize'`'s body: the `Let "$r0"` bound around its
    store."""
    store = body.index(f'(GlobalVarAddr {var}))) (Val #())) (Var "$r0")')
    best = None
    for m in re.finditer(r'\(Let "\$r0" ', body):
        if m.start() < store and sexp_end(body, m.start()) > store:
            best = m.start()
    k = best + len('(Let "$r0" ')
    return body[k:sexp_end(body, k)]


def gen_closures(root, pkg, closures, fact, cfg_name):
    """`Closures.lean`: the func literals `pkg`'s package fact names, from the translation (of the
    part `root`, or of the main tree when `root` is empty)."""
    pre = root + '/' if root else ''
    mpre = root + '.' if root else ''
    t = read_translation(f'{pre}Code/{dirof(pkg)}.lean')
    i = t.find("noncomputable def initialize'")
    body = t[i:t.find("\n\n", i)]
    L = ['/-',
         f'The closures `{pkg}`\'s package fact names (`{fact}`, `Base.lean`): the func literals',
         'of its variables\' initializers, as the translation\'s `initialize\'` has them (they capture',
         f'nothing). Generated by `etc/gen-init.py` (`{cfg_name}`) from',
         f'`{pre}Code/{dirof(pkg)}.lean`; do not edit.',
         '-/', 'module', '', f'public import {mpre}Code.{pkg}', '',
         '@[expose] public section', '', 'set_option maxRecDepth 100000', '',
         'open Iris', '',
         'namespace Perennial', 'noncomputable section', '', f'namespace {pkg}', '']
    for name, var, field, doc in closures:
        init = dag_initializer(body, var)
        if field is not None:
            k = init.index(f'(Let "{field}" ') + len(f'(Let "{field}" ')
            init = init[k:sexp_end(init, k)]
        m = re.match(r'\(Lam "([^"]*)"\n', init)
        assert m and init.endswith(')'), (name, init[:60])
        arg = m.group(1)
        inner = init[m.end():-1]
        L.append(f'/-- {doc} -/')
        L.append(f'noncomputable def {name} [GooseExts] [GoGlobalContext] : GoFunc :=')
        L.append(f'  func.mk BAnon "{arg}"')
        L.append('  ' + inner.replace('\n', '\n  '))
        L.append('')
        L.append(f'/-- `{name}` as the value its func literal evaluates to (to fold it in a goal). -/')
        L.append(f'theorem {name}_val [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]\n    [go.Semantics] :')
        L.append(f'    (#{name} : val) = RecV BAnon "{arg}"')
        L.append('  ' + inner.replace('\n', '\n  ') + ' := by')
        L.append('  rw [go.intoVal_unfold GoFunc]; rfl')
        L.append('')
    L += [f'end {pkg}', '', 'end', 'end Perennial']
    return f'{pre}Proof/{dirof(pkg)}/Closures.lean', '\n'.join(L) + '\n'


def dag_closures():
    """`Closures.lean` of the part `PorcupineDag/`."""
    return gen_closures(DAG_ROOT, DAG_PKG, DAG_CLOSURES, 'linInit', 'DAG_CLOSURES')


def dag_init():
    """The part's `Init.lean` (and `InitLinked.lean`, if split), generated as the main tree's from
    the part's files."""
    global inv, inst, CFG_OVERRIDE
    saved = inv, inst, CFG_OVERRIDE
    try:
        inv = inventory(f'{DAG_ROOT}/Code')
        inst = instances(f'{DAG_ROOT}/Proof/')
        CFG_OVERRIDE = {DAG_PKG: DAG_SPECIAL}
        raw = gen(DAG_PKG, DAG_SPECIAL)
    finally:
        inv, inst, CFG_OVERRIDE = saved
    return [(f'{DAG_ROOT}/{path}',
             re.sub(r'(?m)^(public import )(Proof\.' + re.escape(plain(DAG_PKG)) + r'\.)', r'\1' + DAG_ROOT + r'.\2', txt))
            for path, txt in raw]



# The part `RaftTla/` (raft's `with_tla` build, etc/gen-raft-tla.py): the closed trace-check program
# (`examples/raft/tracecheck`) runs that build, so its `Init.lean` and `PkgTable.lean` are generated
# from the part's translations over the main tree's (the part translates raft's own package and the
# program; everything else is the main tree's), with the imports redirected as etc/gen-raft-tla.py
# redirects those of the modules it copies.
TLA_ROOT = 'RaftTla'
TLA_PROGRAM = 'github_com.mit_pdos.etcd_grove.examples.raft.tracecheck'


def tla_outs():
    """The part's generated `Init.lean` and `PkgTable.lean` of the trace-check program."""
    global inv, inst
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        'gen_raft_tla', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gen-raft-tla.py'))
    grt = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(grt)
    redirect = grt.plan()[4]
    global EXT_RECORD
    saved = inv, inst, EXT_RECORD
    try:
        EXT_RECORD = {}  # (the part's `PkgInitExtRaft` is etc/gen-raft-tla.py's copy of the main tree's)
        inv = dict(inv)
        inv.update({q: d for q, d in inventory(f'{TLA_ROOT}/Code').items() if not d['perennial']})
        inst = dict(inst)
        inst.update(instances(f'{TLA_ROOT}/Proof/'))
        outs = gen(TLA_PROGRAM, SPECIAL.get(TLA_PROGRAM)) + [
                gen_table(TLA_PROGRAM, f'Proof/{dirof(TLA_PROGRAM)}/PkgTable.lean')]
    finally:
        inv, inst, EXT_RECORD = saved
    def imp(m):
        return m.group(1) + redirect(m.group(2))
    return [(f'{TLA_ROOT}/{path}', re.sub(r'(?m)^(public import )(\S+)', imp, txt)) for path, txt in outs]


# The part `WalTester/` (notes/wal-lean-integration.md): the WAL tester and `examples/lib/durable` with
# its bodies, whose Go path the main tree's trusted `durable` has too. Their initializers are generated
# as the main tree's, from the part's translation (`WT_ROOT/Code`, over the main tree's for the rest)
# and instances (`WT_ROOT/Proof`, over the main tree's), with the imports of the part's modules
# prefixed. The Perennial packages only they import join the main `PkgInitExt` (`gen_ext`).
WT_ROOT = 'WalTester'
WT_PKGS = ['github_com.mit_pdos.etcd_grove.examples.lib.durable',
           'github_com.mit_pdos.etcd_grove.examples.etcd.wal']
WT_PROGRAM = 'github_com.mit_pdos.etcd_grove.examples.etcd.wal'


def wt_inventory():
    """The part's translation over the main tree's (the part's inventory lists Perennial's packages too,
    which the main tree may translate itself: `os`)."""
    out = dict(inv)
    for q, d in inventory(f'{WT_ROOT}/Code').items():
        if not d['perennial']:
            out[q] = d
    return out


def wt_inits():
    """The part's `Init.lean` files."""
    global inv, inst, CFG_OVERRIDE
    saved = inv, inst, CFG_OVERRIDE
    raw = []
    try:
        inv = wt_inventory()
        inst = {**inst, **{k: [(f'{WT_ROOT}/Proof/' + f, fact) for f, fact in v]
                           for k, v in instances(f'{WT_ROOT}/Proof/').items()}}
        CFG_OVERRIDE = WT_SPECIAL
        for p in WT_PKGS:
            raw += gen(p, WT_SPECIAL.get(p, SPECIAL.get(p)))
        # (2026-11-24, wal-open) the tester's package table, for its crash-safety theorem's initializer
        raw.append(gen_table(WT_PROGRAM, f'Proof/{dirof(WT_PROGRAM)}/PkgTable.lean'))
    finally:
        inv, inst, CFG_OVERRIDE = saved
    part_mods = {path[:-len('.lean')].replace('/', '.') for path, _ in raw}

    def imp(m):
        x = m.group(2)
        if x.startswith(f'Proof.{WT_ROOT}.'):
            x = x[len('Proof.'):]
        elif os.path.exists(f'{WT_ROOT}/{x.replace(".", "/")}.lean') or x in part_mods:
            x = f'{WT_ROOT}.{x}'
        return m.group(1) + x
    return [(f'{WT_ROOT}/{path}', re.sub(r'(?m)^(public import )(\S+)', imp, txt)) for path, txt in raw]


sys.path.insert(0, os.path.join(ROOT, 'etc'))
import goose as _goose  # noqa: E402


# The part `Net/` (the net extension's `net` and the programs over it, `examples/net/`; project
# net): `net` is a Go path the main tree translates too (names only), so the part's packages'
# initializers are generated as `LinuxFs/`'s, from the part's translation and instances, with the
# imports of the part's modules prefixed, and a `PkgInitExt` without raft.
NET_ROOT = 'Net'
NET_PKGS = ['net', 'github_com.mit_pdos.etcd_grove.examples.net.wire'] + \
    [f'github_com.mit_pdos.etcd_grove.examples.net.{p}' for p in
     ['echo', 'framed', 'acceptloop', 'duplex', 'halfclose', 'shutdown', 'preface']]
# The library models' Go code (`models/`, project models, phase 5 of
# notes/dsverify-net-port-plan.md).
NET_PKGS += ['models_lab.pbcodec', 'models_lab.jsoncodec', 'models_lab.pbtext']
# (2026-11-22, notes/remote-port-plan.md) clients on machines of their own (`examples/lib/remote`).
NET_PKGS += ['github_com.mit_pdos.etcd_grove.examples.lib.remote']
# (2026-12-01, notes/scw.md) generic support for the self-checking workloads (`examples/lib/scw`), which
# vr's, paxos's and swiftpaxos's workloads import.
NET_PKGS += ['github_com.mit_pdos.etcd_grove.examples.lib.scw']
# (2026-11-22) its counter instance (R4) and the instance's four commands, programs of the part.
REMOTE_NODES = ['orch', 'client0', 'client1', 'server']
NET_PKGS += ['github_com.mit_pdos.etcd_grove.examples.lib.remote.counter'] + \
    [f'github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.cmd.{n}' for n in REMOTE_NODES]
# Each example's nodes, a command each (`examples/net/<ex>/cmd/<node>`): the programs.
NET_NODES = {'echo': ['server', 'client', 'junk'], 'framed': ['server', 'client', 'junk'],
            'acceptloop': ['server', 'client'], 'duplex': ['server', 'client'],
            'halfclose': ['server', 'client'], 'preface': ['server', 'client', 'junk'],
            'shutdown': ['node'], 'rpcdriver': ['server', 'client'],
            'httpdriver': ['server', 'client']}
# (2026-11-24) net/rpc's driver (notes/library-drivers.md): its package and its service's
NET_PKGS += ['github_com.mit_pdos.etcd_grove.examples.net.rpcdriver',
             'github_com.mit_pdos.etcd_grove.examples.net.rpcdriver.service']
# its fact is `True` (`Base.lean`): its variables (`reached`, a function value, and `failMsgs`, a
# slice literal) are allocated and stored
NET_SPECIAL['github_com.mit_pdos.etcd_grove.examples.net.rpcdriver'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variables, initializes its imports (net/http's
by its proof, `Net/Proof/net/http/Init.lean`; net/rpc's by its proof,
`Net/Proof/net/rpc/InitLinked.lean`) and stores
`reached`'s function value and `failMsgs`'s slice literal.''',
    alloc_types=_ALLOC_ANY,
    before={'reached': ['try wp_auto'],
            'failMsgs': ['try wp_auto',
                         'wp_apply (wp_slice_literal (l := [go!"driver: no such key", go!"driver: not leader", go!"driver: x"]));'
                         ' isplitr; (· ipureintro; rfl); iintro %sf -',
                         'try wp_auto']})
# (2026-11-24) net/http's driver (notes/library-drivers.md): its fact is `True`; its one variable,
# `reached`, a function value, is allocated and stored
NET_PKGS += ['github_com.mit_pdos.etcd_grove.examples.net.httpdriver']
NET_SPECIAL['github_com.mit_pdos.etcd_grove.examples.net.httpdriver'] = dict(
    doc='''Its fact is `True`. Its initializer allocates its variable, initializes its imports (net/http's by
its proof, `Net/Proof/net/http/Init.lean`) and stores `reached`'s function value.''',
    alloc_types=_ALLOC_ANY,
    before={'reached': ['try wp_auto']})
# (#61, 2026-12-16) net/http's imports in the part (until then reached only by net/http's interim
# axiom): `net/textproto`, `mime/multipart`, `net/http/internal/ascii` (facts `True`), httpguts (its
# fact `tokenTable`: `isTokenTable` holds `fieldByte`, by evaluation of the array literal) and
# `net/http/internal` (its fact `internalInit`: `ErrBodyNotAllowed`, `ErrAbortHandler`, read by
# net/http's initializer).
NET_PKGS += ['net.textproto', 'mime.multipart', 'net.http.internal.ascii',
             'vendor.golang_org.x.net.http.httpguts', 'net.http.internal']
# (the part's textproto is not the main tree's: its variables skipped, its fact `True`; not
# `SPECIAL['net.textproto']`)
NET_SPECIAL['net.textproto'] = dict(
    doc='''Its fact is `True`. Its initializer allocates `commonHeader` and `commonHeaderOnce` (no initializer:
`initCommonHeader` fills the map, under the `sync.Once`) and initializes `sync` (#61, 2026-12-16; its
other variables skipped, `Net/Code/net/textproto.toml`).''',
    alloc_types={'commonHeaderOnce': '_root_.Perennial.sync.Once', 'commonHeader': 'Loc'})
NET_SPECIAL['vendor.golang_org.x.net.http.httpguts'] = dict(
    doc='''Its fact (`tokenTable`, `httpguts/TokenTable.lean`): `isTokenTable` holds, for each byte `c`,
`net.http.fieldByte c`, read-only for good. Its initializer allocates `isTokenTable` and `validHostByte`
and stores their array literals (#61, 2026-12-16: until then its fact was `True`).''',
    alloc_types={'isTokenTable': 'GoArray Bool 256', 'validHostByte': 'GoArray Bool 256'},
    before={'isTokenTable': ['try wp_auto'], 'validHostByte': ['try wp_auto']},
    finish=['ipersist HisTokenTable'] + FIN_PRE + ['unfold tokenTable', 'iexists _; iframe HisTokenTable',
            'ipureintro', 'set_option maxRecDepth 100000 in decide'],
)
NET_SPECIAL['net.http.internal'] = newvars_cfg(dict(
    doc='''Its fact (`internalInit`, `internal/Base.lean`): `ErrBodyNotAllowed` and `ErrAbortHandler` hold
their `errors.New` errors (`errorsNewVar`). Its initializer allocates them, initializes its imports and runs
their translated initializers (#61, 2026-12-16: net/http's initializer reads them).''',
    finish=['ipersist HErrBodyNotAllowed', 'ipersist HErrAbortHandler'] + FIN_PRE + [
            'unfold net.http.internal.internalInit EtcdGrove.errorsNewVar',
            'isplitl []', '· iexists _; iframe HErrBodyNotAllowed; iexact MErrBodyNotAllowed',
            'iexists _; iframe HErrAbortHandler; iexact MErrAbortHandler'],
), ['ErrBodyNotAllowed', 'ErrAbortHandler'])
# (rpc-driver, 2026-11-24) The part's packages whose `wp_initialize'` is hand-written in their
# `Net/Proof/<pkg>/Init.lean` (its fact in `PkgInit.lean`), not generated: net/http's model (#61,
# 2026-12-16: proved, with its first-run `InitFirst.lean`; until then both interim trust-boundary
# axioms, and net/rpc's too until 2026-11-28, below). The generated initializers importing them take them as external
# (`ExternalInit`, registered in the part's `Proof/runtime/PkgInitNet.lean`), their imports those
# of the translation (the programs' tables hold their closures: the main tree's `bufio`, `net/url`,
# `path`, `crypto/tls`, ..., with the main tree's facts). `Dsverify/` keeps them as hypotheses
# (`InitHyp`) over the same facts.
NET_HAND_INITS = ['net.http']
# (issue #61, 2026-11-28) The part's packages whose `wp_initialize'` is proved by hand in a linking
# module (the module, unprefixed): net/rpc's model, `Net/Proof/net/rpc/InitLinked.lean` (from
# `InitFirst.lean`'s `wp_initialize'_of` and `NewServer`'s proof; until then in `NET_HAND_INITS`).
# External as the axiom packages are; the generated initializers importing them are split
# (`split`: the module is a linking one).
NET_LINKED_INITS = {'net.rpc': 'Proof.net.rpc.InitLinked'}
NET_EXT_INITS = NET_HAND_INITS + list(NET_LINKED_INITS)
NET_EXT_MOD = 'Proof.runtime.PkgInitNet'
EXT_NET_DOC = """/-
The part `Net/`'s registrations of external package initializers (`ExternalInit`,
`Proof/runtime/PkgInitExt.lean`) whose translations are not Perennial's: net/rpc's and net/http's
models, whose `wp_initialize'` is hand-written: net/http's proved (`Net/Proof/net/http/Init.lean`;
`NET_HAND_INITS`), net/rpc's proved (`Net/Proof/net/rpc/InitLinked.lean`;
`NET_LINKED_INITS`). Generated by `etc/gen-init.py` (`net_inits`); do not edit.
-/"""
NET_PKGS += [f'github_com.mit_pdos.etcd_grove.examples.net.{ex}.cmd.{n}'
            for ex, ns in NET_NODES.items() for n in ns]
# The part's programs whose adequacy theorem needs the package table of their import closure (as
# `PROGRAMS`): the root package and the table's file under `NET_ROOT`.
NET_PROGRAMS = {f'github_com.mit_pdos.etcd_grove.examples.net.{ex}.cmd.{n}':
               f'Proof/github_com/mit_pdos/etcd_grove/examples/net/{ex}/cmd/{n}/PkgTable.lean'
               for ex, ns in NET_NODES.items() for n in ns}
NET_PROGRAMS.update({f'github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.cmd.{n}':
                     f'Proof/github_com/mit_pdos/etcd_grove/examples/lib/remote/counter/cmd/{n}/PkgTable.lean'
                     for n in REMOTE_NODES})


# The main tree's packages the part's `net` imports (`os`, and the packages `os` imports): their
# translations and `IsPkgInit` instances are the main tree's, their `Init.lean` copies in the part.
NET_MAIN = ['os', 'syscall', 'internal.poll', 'io.fs', 'internal.syscall.unix',
            'internal.filepathlite']
# ((Go model overlays S5) the models' internal/gomodel, which syscall's and os's import, is Perennial's:
# no `Init.lean` of its own, here or in the part.)
# (2026-11-22) and the main tree's packages `examples/lib/remote` imports: lintest's driver and
# porcupine (their `Init.lean` import the main tree's `PkgInitExt`, which the part's replaces).
NET_MAIN += ['github_com.anishathalye.porcupine', 'github_com.mit_pdos.etcd_grove.examples.lib.lintest',
             'github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient',
             'github_com.mit_pdos.etcd_grove.examples.lib.lintest.counter']


IMPORT_RE = r'(?m)^(public import )(\S+)'


def shared_inits(raw, main_txt, resolve):
    """(L1, 2026-11-24) The part's generated files (`raw`: path under the part -> text, its imports
    not yet redirected) that are the main tree's: with its imports redirected (`resolve(txt,
    shared)`, given the files already found shared, whose modules are then the main tree's), the
    file is the text the main tree generates at the same path (`main_txt`). The part imports the
    main tree's file instead of generating a copy: one `Init.lean` per Go package."""
    shared, changed = set(), True
    while changed:
        changed = False
        for path, txt in raw:
            if path not in shared and main_txt.get(path.split('/', 1)[1]) == resolve(txt, shared):
                shared.add(path)
                changed = True
    return shared


NET_GEN, NET_SHARED = set(), set()  # `Net/`'s generated paths (under the part), and which are shared


def net_has(f, shared=frozenset()):
    """Whether the module of the file `f` (a path in the main tree's layout) is `Net/`'s: a file of
    the part this script does not write, or one it writes that is not the main tree's."""
    g = f'{NET_ROOT}/{f}'
    if g in NET_GEN:
        return g not in shared and g not in NET_SHARED
    return os.path.exists(g)


def net_prefix(txt, shared=frozenset()):
    """`txt` with its imports of the part's modules (`net_has`) prefixed."""
    def imp(m):
        x = m.group(2)
        if net_has(x.replace('.', '/') + '.lean', shared):
            x = f'{NET_ROOT}.{x}'
        return m.group(1) + x
    return re.sub(IMPORT_RE, imp, txt)


def net_inits(main_txt):
    """The part's `Init.lean` files (those that are not the main tree's, `main_txt`: path -> text)
    and its programs' `PkgTable.lean`; and the paths of the shared ones (stale if on disk)."""
    global inv, inst, CFG_OVERRIDE, EXT_RECORD, EXT_LOCAL_MOD
    saved = inv, inst, CFG_OVERRIDE
    saved_ext = EXT_RECORD, EXT_LOCAL_MOD
    ext_net = {}
    try:
        CFG_OVERRIDE = NET_SPECIAL
        EXT_RECORD, EXT_LOCAL_MOD = ext_net, NET_EXT_MOD
        inv = inventory(f'{NET_ROOT}/Code')
        inst = instances(f'{NET_ROOT}/Proof/')
        # (v3, 2026-11-14) the main tree's `os` and the packages it imports, which `net` imports
        # (`etc/goose.py`'s net lean roots): their translations and instances are the main tree's
        for p in NET_MAIN:
            inv[p] = saved[0][p]
            if p in saved[1]:  # (runtime's instance is Perennial's)
                inst[p] = saved[1][p]
        # (rpc-driver) the axiom packages' closures: the main tree's packages the part lacks
        st = [q for p in NET_EXT_INITS for q in inv[p]['imports']]
        while st:
            q = st.pop()
            if q in inv or q not in saved[0]:
                continue
            inv[q] = saved[0][q]
            if q in saved[1]:
                inst[q] = saved[1][q]
            st += inv[q]['imports']
        # and the axiom and linked packages themselves: external here
        for p in NET_EXT_INITS:
            inv[p] = dict(inv[p], perennial=True)
        INIT_MODULE_OVERRIDE.update(NET_LINKED_INITS)
        # their `Init.lean` (the main tree's, `shared_inits`, since L1: until then copies, over a
        # copy of `PkgInitExt` without raft)
        raw = [(f'{NET_ROOT}/{path}', txt) for p in NET_MAIN for path, txt in gen(p, SPECIAL.get(p))]
        raw += [(f'{NET_ROOT}/{path}', txt) for p in NET_PKGS
                if os.path.exists(f'{NET_ROOT}/Code/{dirof(p)}.lean')
                for path, txt in gen(p, NET_SPECIAL.get(p, SPECIAL.get(p)))]
        tables = [(f'{NET_ROOT}/{path}', txt) for path, txt in
                  (gen_table(p, path) for p, path in NET_PROGRAMS.items())]
    finally:
        inv, inst, CFG_OVERRIDE = saved
        EXT_RECORD, EXT_LOCAL_MOD = saved_ext
        INIT_MODULE_OVERRIDE.clear()

    def axiom_fix(txt):
        # a hand-written package's `wp_initialize'` is the part's hand-written `Init.lean`'s
        for p in NET_HAND_INITS:
            txt = txt.replace(f'public import Perennial.Proof.{p}.Link\n', f'public import Proof.{p}.Init\n')
        return txt
    raw = [(path, axiom_fix(txt)) for path, txt in raw]
    ext_path = f'{NET_ROOT}/{NET_EXT_MOD.replace(".", "/")}.lean'
    NET_GEN.update(path for path, _ in raw + tables)
    NET_GEN.add(ext_path)
    NET_SHARED.update(shared_inits(raw, main_txt, net_prefix))
    outs = [(path, net_prefix(txt)) for path, txt in raw + tables if path not in NET_SHARED]
    outs.append(ext_local(ext_path, EXT_NET_DOC, ext_net))
    return outs, sorted(NET_SHARED)


# The part `KvRaft/` (kvraft's proof, notes/kvraft-part.md): raft-noax's raft, the net extension's `net`
# (`Net/`'s) and the bodied `durable` over fsExt (`WalTester/`'s), in one closure. Each of its source
# parts has its own `PkgInitExt` and its own copies of `os`'s initializers over it (`Net/`: without
# raft; `RaftNoAx/`: with its raft), and `RaftNoAx/` and `WalTester/` both have a `durable`
# initializer (the trusted one's, the bodied one's): the part's are generated here, as the main
# tree's, from the part's translation (`KvRaft/Code` over the main tree's) and instances
# (`KvRaft/Proof/`, etc/copy-part.py's copies, over the main tree's), with `net`'s and `durable`'s
# configurations those of `Net/` and `WalTester/`, the imports of the part's modules prefixed, and a
# `PkgInitExt` that is the main tree's with the part's raft; kvraft's and kvcheck's own, and their
# programs' `PkgTable`s (`KVRAFT_PROGRAMS`).
# etc/copy-part.py does not copy these (`kvraft_paths`).
KVRAFT_ROOT = 'KvRaft'
KVRAFT_INITS = PART_INITS + ['net', 'github_com.mit_pdos.etcd_grove.examples.lib.durable',
                            # (`durable`'s imports that `os` does not import)
                            'internal.filepathlite', 'path.filepath']
# (2026-11-22) kvraft's and kvcheck's own (the two programs of the top-level theorem), and their tables;
# (2026-12-02) kvsimple's (its two programs, notes/scw-raft-simple.md)
KVRAFT_PKG = 'github_com.mit_pdos.etcd_grove.examples.raft.kvraft'
KVRAFT_INITS += [KVRAFT_PKG, f'{KVRAFT_PKG}.kvcheck', f'{KVRAFT_PKG}.kvsimple']
KVRAFT_PROGRAMS = {KVRAFT_PKG: f'Proof/{KVRAFT_PKG.replace(".", "/")}/PkgTable.lean',
                  f'{KVRAFT_PKG}.kvcheck': f'Proof/{KVRAFT_PKG.replace(".", "/")}/kvcheck/PkgTable.lean',
                  f'{KVRAFT_PKG}.kvsimple': f'Proof/{KVRAFT_PKG.replace(".", "/")}/kvsimple/PkgTable.lean'}
KVRAFT_SPECIAL = {**NET_SPECIAL, **WT_SPECIAL}
# kvraft's fact is `True` (`Base.lean`): its one variable, `StatNames` (stats.go), an array literal no
# proof reads, is allocated and stored
KVRAFT_SPECIAL[KVRAFT_PKG] = dict(alloc_types=_ALLOC_ANY, before={'StatNames': ['try wp_auto']})
_KVRAFT_RAW = []
EXT_KVRAFT = {}  # the part's `PkgInitExtRaft`'s registrations (its raft, raft-noax's)


def kvraft_raw():
    """The part's `Init.lean` files, unprefixed: (path under the part, text)."""
    global inv, inst, CFG_OVERRIDE, EXT_RECORD
    if _KVRAFT_RAW:
        return _KVRAFT_RAW[0]
    saved = inv, inst, CFG_OVERRIDE, EXT_RECORD
    try:
        EXT_RECORD = EXT_KVRAFT
        inv = dict(inv)
        for q, d in inventory(f'{KVRAFT_ROOT}/Code').items():
            if not d['perennial']:
                inv[q] = d
        inst = {**inst, **instances(f'{KVRAFT_ROOT}/Proof/')}
        CFG_OVERRIDE = KVRAFT_SPECIAL
        raw = [o for p in KVRAFT_INITS
               for o in gen(p, KVRAFT_SPECIAL.get(p, SPECIAL.get(p)))]
        raw += [gen_table(p, path) for p, path in KVRAFT_PROGRAMS.items()]
    finally:
        inv, inst, CFG_OVERRIDE, EXT_RECORD = saved
    _KVRAFT_RAW.append(raw)
    return raw


def kvraft_paths():
    """The paths (relative to the part) this script writes for the part."""
    return {path for path, _ in kvraft_raw()} | {'Proof/runtime/PkgInitExtRaft.lean'}


def kvraft_inits():
    """The part's `Init.lean` files and `PkgInitExtRaft.lean` (its registrations, `EXT_KVRAFT`)."""
    raw = kvraft_raw()
    made = {f'{KVRAFT_ROOT}/{path}' for path, _ in raw}

    def imp(m):
        x = m.group(2)
        f = f'{KVRAFT_ROOT}/{x.replace(".", "/")}.lean'
        if os.path.exists(f) or f in made or x == 'Proof.runtime.PkgInitExtRaft':
            x = f'{KVRAFT_ROOT}.{x}'
        return m.group(1) + x
    outs = [(f'{KVRAFT_ROOT}/{path}', re.sub(r'(?m)^(public import )(\S+)', imp, txt)) for path, txt in raw]
    path, ext = ext_local('Proof/runtime/PkgInitExtRaft.lean', EXT_RAFT_DOC, EXT_KVRAFT)
    i = ext.index('\nmodule\n') + 1
    note = (f'-- The part `{KVRAFT_ROOT}/`\'s `Proof/runtime/PkgInitExtRaft.lean` (`etc/gen-init.py`):\n'
            f'-- the registrations its generated initializers name, its raft the part\'s (raft-noax\'s).\n')
    outs.append((f'{KVRAFT_ROOT}/{path}', ext[:i] + note + ext[i:]))
    return outs


# Parts generated over `Net/` (`Net/`'s translation and instances, with the part's own added; the
# main tree's lintest and porcupine, `NET_MAIN`): a part's packages, the `Init.lean` of each, and its
# programs' `PkgTable`s, the imports of the part's modules prefixed with its root and of `Net/`'s
# `Net.`. A part is described by a `Part` entry (`part_raw` generates one entry's files, in a context
# of its own; `part_inits` a root's, of one or more entries). Two kinds of roots:
#
# - the plain parts, `PLAIN_PARTS` (vr's form, notes/vr-plain-plan.md): one example per root, its
#   entry written here; a new one adds an entry;
# - `Dsverify/` (the dsverify kits ported onto the net extension, notes/dsv-paxos.md): one root for
#   every kit, each kit configuring its own generation in its own file, `etc/dsv/<kit>.py` (format:
#   etc/dsv/README.md; `goose.dsv_kits()` loads them), which `kit_part` turns into an entry.
DSV_ROOT = 'Dsverify'
DSV_KITS = _goose.DSV_KITS
# an exported challenge's left-out examples (the module docstring): not generated
_CHALLENGE = open('CHALLENGE.txt').read() if os.path.exists('CHALLENGE.txt') else ''
LEFT_KITS = set(re.findall(r'(?m)^left-kit: (\S+)$', _CHALLENGE))
LEFT_PARTS = set(re.findall(r'(?m)^left-part: (\S+)$', _CHALLENGE))


@dataclasses.dataclass
class Part:
    """One part's generation.

    - `name`: names the entry (in messages, and as the key of its configurations);
    - `root`: the part's module root (its directory);
    - `pkgs`: the packages whose `Init.lean` is generated (those translated at the root);
    - `programs`: a program package -> the path, under the root, of its `PkgTable.lean`;
    - `main`: the main tree's packages it uses (their `Init` the part's), `main_gen` those of them
      generated with the part's (default `main`);
    - `hyp_inits`: the packages whose `wp_initialize'` is a hypothesis (`part_hyp_fix`), and
      `hyp_imports` their imports as their `GetIsPkgInitWf` sees them: 'all', 'known' (those in the
      inventory), 'none', or a dict, per package (default 'all');
    - `own`: main-tree packages the part translates itself (a configuration of the main tree's is
      not used for them, but the part's own, `special`);
    - `init_class_hyps`: a package -> a class (`part_class_hyps`);
    - `special`: `g -> {package: configuration}` (`g`: this file's globals), added to `SPECIAL`;
    - `where`: where the entry is written (for messages)."""
    name: str
    root: str
    pkgs: list
    programs: dict = dataclasses.field(default_factory=dict)
    main: list = dataclasses.field(default_factory=list)
    main_gen: list = None
    hyp_inits: list = dataclasses.field(default_factory=list)
    hyp_imports: object = 'all'
    own: tuple = ()
    init_class_hyps: dict = dataclasses.field(default_factory=dict)
    special: object = None
    where: str = 'etc/gen-init.py'

    def __post_init__(self):
        if self.main_gen is None:
            self.main_gen = list(self.main)


def kit_part(k):
    """A dsverify kit (a module of `etc/dsv/<kit>.py`) as a `Part` of `Dsverify/`."""
    return Part(name=k.KIT, root=DSV_ROOT, pkgs=list(getattr(k, 'PKGS', [])),
                programs=dict(getattr(k, 'PROGRAMS', {})), main=list(getattr(k, 'MAIN', [])),
                main_gen=list(getattr(k, 'MAIN_GEN', getattr(k, 'MAIN', []))),
                hyp_inits=list(getattr(k, 'HYP_INITS', [])),
                hyp_imports=getattr(k, 'HYP_IMPORTS', 'all'), own=tuple(getattr(k, 'OWN', ())),
                init_class_hyps=dict(getattr(k, 'INIT_CLASS_HYPS', {})),
                special=getattr(k, 'special', None), where=f'etc/dsv/{k.KIT}.py')


# the `hyp_inits` packages whose `wp_initialize'` stays a premise of the statement (the class
# `InitHyp`, which the generated sections take as an instance) instead of a trust-boundary axiom:
# their `axiom`-skill reviews refuted the axiom (dsv-fix3, 2026-11-25:
# notes/axiom-review/dsv-inits/github-com-go-redis-redis-v8.md, google-golang-org-grpc.md)
DSV_PREMISE_INITS = ['github_com.go_redis.redis.v8', 'google_golang_org.grpc']

# (2026-12-01, mit-pdos/etcd-grove#76, the project lead's decision on notes/rabia-plain-plan.md §7 Q1)
# the `DSV_PREMISE_INITS` packages whose `wp_initialize'` is, outside `Dsverify/`, a trust-boundary
# axiom taking the plain condition below as its first hypothesis (go-redis's: its `crypto/tls`
# closure's `crypto/internal/fips140` initializer panics unless the `fips140` GODEBUG setting is
# unset, `off`, or one of `on`/`only`/`debug`, which the models do not describe;
# notes/axiom-review/go-redis-init-fips.md). A plain part's generated `Init.lean` whose package's
# closure holds one takes the condition as the section hypothesis `hfips` (`include`d, so every
# theorem of the section takes it, first) and passes it on. `Dsverify/` (quepaxa, still a kit) keeps
# the class `InitHyp`, its statement's premise, and calls the class's field.
FIPS_INITS = ['github_com.go_redis.redis.v8']
FIPS_COND = ('_root_.Perennial.crypto.fips140.godebugFips140 = go!"" ∨ '
             '_root_.Perennial.crypto.fips140.godebugFips140 = go!"off"')


def part_hyp_fix(root, path, txt, need):
    """A generated file of the part at `root` whose package's closure holds a hypothesis package
    (`need`: the package directory -> its hypothesis packages): its import of that package's
    initialization is the part's `Init.lean`, whose `wp_initialize'` is a trust-boundary axiom
    (dsv-fix3, mit-pdos/etcd-grove#8 2026-11-25T02:20:53Z: until then the class `InitHyp`, which
    the file's sections took as an instance), or, for the `DSV_PREMISE_INITS`, still the class
    `InitHyp`, which the file's sections take as an instance."""
    d = os.path.dirname(path)[len(f'{root}/Proof/'):]
    for q in need.get(d, []):
        # (2026-12-01) the main tree's hand-written `Init.lean` when the part has none (encoding/gob's,
        # shared by the kits swiftpaxos and quepaxa: mit-pdos/etcd-grove#76)
        mod = (f'{root}.Proof.{q}.Init' if os.path.exists(f'{root}/Proof/{dirof(q)}/Init.lean')
               or not os.path.exists(f'Proof/{dirof(q)}/Init.lean') else f'Proof.{q}.Init')
        txt = txt.replace(f'public import Perennial.Proof.{q}.Link\n', f'public import {mod}\n')
        if f'public import {mod}\n' not in txt:
            txt = re.sub(r'(?m)^(public import .*\n)(?!public import)',
                         lambda m: m.group(1) + f'public import {mod}\n', txt, count=1)
        if q in FIPS_INITS and root != DSV_ROOT:
            # (quepaxa-plain, 2026-12-02) a split package's `wp_initialize'` is in its `InitLinked.lean`
            if path.endswith(('/Init.lean', '/InitLinked.lean')):
                txt = re.sub(r'(?m)^(variable \[sem : go\.Semantics\].*)$',
                             lambda m: m.group(1) + f'\nvariable (hfips : {FIPS_COND})\ninclude hfips', txt)
                txt = txt.replace(f"_root_.Perennial.{q}.wp_initialize' _ ",
                                  f"(_root_.Perennial.{q}.wp_initialize' hfips) _ ")
                txt = txt.replace("(wp_initialize'_lb get_is_pkg_init Hinit)",
                                  "(wp_initialize'_lb hfips get_is_pkg_init Hinit)")
                # (env80) after `binlog_fix`'s `hbinlog`: `hfips` comes first
                txt = txt.replace("(wp_initialize'_lb hbinlog get_is_pkg_init Hinit)",
                                  "(wp_initialize'_lb hfips hbinlog get_is_pkg_init Hinit)")
                # the part's packages whose closure holds `q`: their `wp_initialize'_lb` takes `hfips`
                txt = re.sub(r"_root_\.Perennial\.([\w.«»]+)\.wp_initialize'_lb (hbinlog )?_ ",
                             lambda m: m.group(0) if q not in need.get(dirof(m.group(1)), [])
                             else f"_root_.Perennial.{m.group(1)}.wp_initialize'_lb hfips {m.group(2) or ''}_ ", txt)
        elif q in DSV_PREMISE_INITS:
            txt = re.sub(r'(?m)^(variable \[sem : go\.Semantics\].*)$',
                         lambda m: m.group(1) + f'\nvariable [_root_.Perennial.{q}.InitHyp GF]', txt)
            if q in FIPS_INITS:
                txt = txt.replace(f"_root_.Perennial.{q}.wp_initialize' _ ",
                                  f"_root_.Perennial.{q}.InitHyp.wp_init _ ")
    return txt


def part_class_hyps(path, txt, classes):
    """(#47, 2026-11-29) A part's `init_class_hyps` (package -> a class, a `Prop` over the section's
    variables): the `Init.lean` (and `InitLinked.lean`) of the package and of every package whose
    closure holds it take the class as an instance (a section variable after `package_sem`), so
    that the initializer's proof names only the statement of a function it runs (vr's
    `SetFrameDecoder`), whose proof (the class's instance) a challenge does not give."""
    if not classes or not path.endswith(('/Init.lean', '/InitLinked.lean')):
        return txt
    add = ''.join(f'\nvariable [{c}]' for c in classes)
    txt, n = re.subn(r'(?m)^(variable \[package_sem : .*)$', lambda m: m.group(1) + add, txt)
    assert n, path
    return txt


def part_special(parts):
    """The parts' `special(g)` configurations, added to `SPECIAL` (a package configured twice is
    an error)."""
    g = types.SimpleNamespace(**globals())
    root_of = {}
    for k in parts:
        for p, cfg in (k.special(g) if k.special else {}).items():
            if p in SPECIAL and p in PART_CFG and root_of[PART_CFG[p]] != k.root:
                # (EPaxos*, 2026-12-02) a part at another root that translates the same Go package
                # (`EpaxosStar/`, a copy of `Epaxos/`'s tree changed by the EPaxos* series): its own
                # configuration, for its own generation only
                PART_OWN_CFG[(k.name, p)] = cfg
                continue
            if p in SPECIAL and p in k.own:
                # (dsv-retire-2, 2026-11-25) the part's own translation of a package the main tree
                # configures too (grpc's `codes` and `internal`): the part's configuration, for its
                # own generation only
                PART_OWN_CFG[(k.name, p)] = cfg
                continue
            if p in SPECIAL:
                sys.exit(f'gen-init: {k.where} ({k.name}) configures {p}, which already has a configuration')
            SPECIAL[p] = cfg
            PART_CFG[p] = k.name
            root_of[k.name] = k.root


# vr (notes/vr-plain-plan.md): its own part `Vr/` (etc/goose.py's project vr): go-vsr's packages,
# and the driver `vsrnet` (every machine's program: `vsrnet`'s initialization, then its entry point;
# its package table, `PkgTable.lean`). `log/slog` (the model) is the main tree's. `encoding/json` is the main
# tree's (`main`); its `wp_initialize'` is proved (J1, mit-pdos/etcd-grove#24), its `Init.lean`
# generated with the part's (`main_gen`) and shared with the main tree's (`shared_inits`).
VR_PKG = 'github_com.tangledbytes.go_vsr'


def vr_special(g):
    """Configurations of vr's packages (`g`: this file's globals)."""
    SPECIAL, newvars_cfg, FIN_PRE, DSV_VR = {}, g.newvars_cfg, g.FIN_PRE, VR_PKG
    # their package variables: `events`' error, mutex and frame decoder (`nil` until `vsrwire`'s `init`
    # sets it) and `network`'s error (translated `errors.New` calls; the facts are `True` for now)
    SPECIAL[f'{DSV_VR}.pkg.events'] = newvars_cfg(dict(
        doc='''Its fact (`hookKnownFull`, `Base.lean`): the frame-decoder hook's lock, with its flag.
Its initializer allocates its variables (`ErrInvalidEventType`, an `errors.New` call;
`frameDecoderMu`, a new mutex guarding `frameDecoder`, `nil`, and the flag, unset) and
initializes its imports.''',
        imports=['Perennial.Ghost.MonoList'],
        alloc_types={'frameDecoderMu': 'Loc', 'frameDecoder': 'GoFunc'},
        finish=['imod (mono_list_own_alloc (GF := GF) ([] : List Unit)) with ⟨%γh, Ha, -⟩',
                'imod _root_.Perennial.sync.init_Mutex (hookLockInvFull (GF := GF) γh) ⊤ _ $$ «$r0» [HframeDecoder Ha] with #Hmu',
                '· inext; iunfold hookLockInvFull; iexists _; iframe HframeDecoder; ileft; iframe Ha; ipureintro; rfl',
                'imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HframeDecoderMu with #HframeDecoderMu'] +
               FIN_PRE[:6] + ['imodintro', 'iunfold hookKnownFull', 'iexists γh', 'iunfold hookState',
                              'iexists _', 'iframe HframeDecoderMu', 'iexact Hmu']),
        ['ErrInvalidEventType'])
    SPECIAL[f'{DSV_VR}.examples.vsrwire'] = dict(
        doc='''Its fact (`events.frameDecoderSet`, `Base.lean`): the hook set for good. Its
initializer initializes its imports and runs its `init()`, which sets `events`' frame-decoder hook
to `decodeFrame`: the class `SetFrameDecoderHyp` (`Base.lean`; `INIT_CLASS_HYPS`), the call's
spec, whose instance is vr's proof (`pkg/events/SetFrameDecoder.lean`).''',
        after={'init.«0»': [f'wp_apply (_root_.Perennial.{DSV_VR}.examples.vsrwire.SetFrameDecoderHyp.wp (GF := GF)) as #Hset',
                            'try wp_auto']},
        finish=FIN_PRE[:6],
    )
    net_msg = 'network: no connection to the source address'
    SPECIAL[f'{DSV_VR}.pkg.network'] = newvars_cfg(dict(
        doc='''Its fact (`Base.lean`): `ErrNoConn` holds `errors.New(...)` for good (`errors.newVar`).
Its initializer allocates `ErrNoConn` (an `errors.New` call) and initializes its imports.''',
        finish=['try wp_auto', 'ipersist HErrNoConn'] + FIN_PRE[:6] +
               ['imodintro', 'iunfold _root_.Perennial.errors.newVar', 'iexists xErrNoConn',
                'iframe HErrNoConn SErrNoConn MErrNoConn']), ['ErrNoConn'])
    SPECIAL[f'{DSV_VR}.pkg.network']['before']['ErrNoConn'] = [
        'try wp_auto',
        'wp_apply _root_.Perennial.errors.wp_New_errorString as %xErrNoConn ⟨#SErrNoConn, #MErrNoConn⟩']

    return SPECIAL


# swiftpaxos (notes/swiftpaxos-plain-plan.md): the configurations of its packages (until 2026-12-01
# `etc/dsv/swiftpaxos.py`'s `special`, unchanged).
SWIFT_PKG = 'github_com.imdea_software.swiftpaxos'
GODS = [f'github_com.emirpasic.gods.{p}' for p in
        ['utils', 'containers', 'maps', 'trees', 'trees.redblacktree', 'maps.treemap']]


def swift_special(g):
    """Configurations of swiftpaxos's packages (`g`: this file's globals)."""
    SPECIAL, newvars_cfg, FIN_PRE, SWIFT = {}, g.newvars_cfg, g.FIN_PRE, SWIFT_PKG
    # (uuid-real, 2026-12-02) google/uuid v1.3.1 (until then its model, models/uuid, whose one variable
    # was the array literal `xvalues`): its fact, `rander` and `poolEnabled` hold `crypto/rand.Reader`'s
    # value and `false` for good (`Base.lean`); `crypto/rand`'s initializer takes the `fips140`
    # condition (Perennial's crypto/rand plan, decision Q1), so this one does too (`rand_fips_fix`)
    SPECIAL['github_com.google.uuid'] = dict(
        doc='''Its fact (`Base.lean`): `rander` holds the default reader (`crypto/rand.Reader`'s value) and
`poolEnabled` holds `false`, for good (only the untranslated `SetRand`, `EnableRandPool` and
`DisableRandPool` write them). Its initializer allocates its variables, initializes its imports
(`encoding/binary`, `sync`, `time`, `io`, `crypto/rand`) and runs its variables' translated
initializers (`timeNow = time.Now`, `xvalues`' array literal, `rander = rand.Reader`, `poolEnabled =
false`, `poolPos = randPoolSize`). It takes the condition on `GODEBUG`'s `fips140` setting
(`hfips`) that `crypto/rand`'s initializer takes (Perennial's `crypto.rand.initialize'.spec`: it runs
`crypto/internal/fips140`'s). (google/uuid v1.3.1 since 2026-12-02; until then its model, models/uuid,
whose one variable was `xvalues`; until dsv-retire-2, 2026-11-25, names only, its `wp_initialize'` a
trust-boundary axiom.)''',
        alloc_types={'xvalues': 'GoArray w8 256', 'Nil': 'github_com.google.uuid.UUID',
                     'nodeMu': '_root_.Perennial.sync.Mutex', 'ifname': 'GoString',
                     'nodeID': 'GoArray w8 6', 'zeroID': 'GoArray w8 6',
                     'timeMu': '_root_.Perennial.sync.Mutex', 'lasttime': 'w64', 'clockSeq': 'w16',
                     'timeNow': 'GoFunc', 'rander': 'GoInterface', 'poolEnabled': 'Bool',
                     'poolMu': '_root_.Perennial.sync.Mutex', 'poolPos': 'w64',
                     'pool': 'GoArray w8 256'},
        before={'timeNow': ['ihave #HcrR := _root_.Perennial.crypto.rand.isInitialized_access $$ {Hd:crypto.rand}',
                            'iunfold _root_.Perennial.crypto.rand.isInitialized at HcrR'],
                'xvalues': ['try wp_auto']},
        finish=['ipersist Hrander', 'ipersist HpoolEnabled', 'iframe Hown', 'is_pkg_init_finish'],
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


# rabia (notes/rabia-plain-plan.md): the configurations of its packages (until 2026-12-01
# `etc/dsv/rabia.py`'s `special`, unchanged).
RABIA_PKG = 'rabia'


GG_WHY = """Go runs them at program start (gogo/protobuf v1.3.2), and rabia's program starts (the variables'
initializers are the package's maps, errors, extension descriptors and descriptor bytes, the same at every
start; `RegisterType` logs a duplicate, `RegisterFile` is a map store, and the only panic,
`RegisterExtension`'s on a field number already registered for the same type, is unreachable: gogoproto's
numbers are its own, each registered once), so each returns without panicking; they write only `proto`'s
registries and the packages' own variables, names-only and not allocated in the model (rabia's registration
specs, the hypotheses `proto.Hyps`, frame nothing of them)."""


def rabia_special(g):
    """Configurations of rabia's packages (`g`: this file's globals)."""
    SPECIAL, newvars_cfg, FIN_PRE = {}, g.newvars_cfg, g.FIN_PRE
    SPECIAL['rabia.internal.config'] = dict(
        doc='''Its fact (`Base.lean`): `Conf`'s invariant `confInv`, as initialized. Its initializer
allocates `Conf` and initializes its imports.''',
        alloc_types={'Conf': 'rabia.internal.config.Config'},
        finish=['imod (inv_alloc _root_.Perennial.rabia.internal.config.confN ⊤ '
                '(_root_.Perennial.rabia.internal.config.confInv (GF := GF))) $$ [HConf] with #Hcinv',
                '· inext; iunfold _root_.Perennial.rabia.internal.config.confInv; ileft; iexact HConf'] +
               FIN_PRE[:6])
    # rabia's `message` (message.pb.go's variables and two `init`s): the errors (`errors.New`, verb-less
    # `fmt.Errorf`), the `MsgType` maps, the file descriptor's slice, and gogo proto's `Register*` calls,
    # whose specs are the fields of the hypothesis `proto.Hyps` (names only here: notes/dsv-rabia.md),
    # carried by every package above (`vars`)
    _DSV_MSG = 'rabia.internal.message'
    _DSV_IMI = '_root_.Perennial.github_com.gogo.protobuf.proto.InternalMessageInfo'
    _DSV_PH = '_root_.Perennial.github_com.gogo.protobuf.proto.Hyps'
    # the file descriptor literal's length (its elements in the translated initializer)
    _dsv_mc = read_translation('Rabia/Code/rabia/internal/message.lean')
    _dsv_i = _dsv_mc.index('(App (Val (GoInstruction (GoStore (go.GoType.SliceType go.byte)))) (Pair (App (Val '
                           '(GoInstruction (GlobalVarAddr fileDescriptor_33c57e4bae7b9afd')
    _dsv_j = _dsv_mc.rindex('CompositeLiteral (go.GoType.SliceType go.byte)', 0, _dsv_i)
    _DSV_FDLEN = _dsv_mc[_dsv_j:_dsv_i].count('(ElementExpression go.byte ')
    assert _DSV_FDLEN > 0, _DSV_FDLEN
    SPECIAL[_DSV_MSG] = newvars_cfg({
        'alloc_types': {'MsgType_name': 'Loc', 'MsgType_value': 'Loc',
                        'fileDescriptor_33c57e4bae7b9afd': 'GoSlice', 'xxx_messageInfo_Msg': _DSV_IMI,
                        'xxx_messageInfo_ConsensusObj': _DSV_IMI, 'xxx_messageInfo_Command': _DSV_IMI},
        'before': {
            'MsgType_name': ['try wp_auto',
                             'wp_apply (wp_map_make1 (K := w32) (V := GoString)) as %mName Hm',
                             'repeat (wp_apply wp_mapInsert $$ Hm as Hm)'],
            'MsgType_value': ['try wp_auto',
                              'wp_apply (wp_map_make1 (K := GoString) (V := w32)) as %mVal Hm2',
                              'repeat (wp_apply wp_mapInsert $$ Hm2 as Hm2)'],
            # (perf 2026-12-14) the descriptor's bytes through `EtcdGrove.wp_slice_literal_size`
            # (`pre`): with the size a literal, `wp_pures` steps the array literal in one step, where
            # `wp_slice_literal`'s `wp_auto` stepped its `ArraySet` chain one byte at a time (90s of 113s)
            'fileDescriptor_33c57e4bae7b9afd': [
                'try wp_auto',
                f'wp_apply EtcdGrove.wp_slice_literal_size (V := w8) (t := go.byte) {_DSV_FDLEN} _ _ (by rfl)',
                'isplitr',
                '· ipureintro; first | rfl | (with_unfolding_all rfl) | simp | decide',
                'iintro %fdp ⟨Hfds, _⟩'],
        },
        'after': {
            # (#24) the package state out of `Hown` for the `Register*` calls (`proto.Hyps`; each
            # `RegisterType` on a typed `nil` pointer, not the `nil` interface, dsv-fix3), and
            # `MsgType_value`'s points-to for `RegisterEnum` (consumed: called once, here)
            'init.«0»': ['iunfold EtcdGrove.ownInitLb at Hown',
                         'icases Hown with ⟨%σg, Hg, #Hok, %Hle⟩',
                         f'wp_apply ({_DSV_PH}.RegisterEnum (GF := GF)) $$ [$Hg $HMsgType_value] as Hg',
                         'try wp_auto',
                         f'wp_apply ({_DSV_PH}.RegisterType (GF := GF)) $$ [$Hg] as Hg',
                         '· ipureintro; first | exact nofun | simp',
                         'try wp_auto',
                         f'wp_apply ({_DSV_PH}.RegisterType (GF := GF)) $$ [$Hg] as Hg',
                         '· ipureintro; first | exact nofun | simp',
                         'try wp_auto',
                         f'wp_apply ({_DSV_PH}.RegisterType (GF := GF)) $$ [$Hg] as Hg',
                         '· ipureintro; first | exact nofun | simp',
                         'try wp_auto'],
            'init.«1»': [f'wp_apply ({_DSV_PH}.RegisterFile (GF := GF)) $$ [$Hg] as Hg',
                         'try wp_auto',
                         'ihave Hown : EtcdGrove.ownInitLb get_is_pkg_init σ0 $$ [Hg]',
                         '· iunfold EtcdGrove.ownInitLb; iexists σg; iframe Hg Hok; ipureintro; exact Hle'],
        },
        # (#24) gogo proto's `Register*` specs (`proto/Spec.lean`), a premise of their own
        'imports': ['Rabia.Proof.github_com.gogo.protobuf.proto.Spec'],
        # (perf 2026-12-14) Perennial's `strconv` initializer's `wp_slice_literal_size` (private there)
        'pre': ['section sliceLiteralSize',
                'variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]',
                'variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]',
                '',
                '/-- `wp_slice_literal` with the literal\'s size given as `n` (`go.arrayLiteralSize kvs = n`, by',
                '`rfl` for a concrete literal): the array literal\'s WP is then over `go.ArrayType n t` with `n` a',
                'literal, which `wp_pures` steps in one step (`pure_wp_array_lit`), where it would step the',
                '`ArraySet` chain of the long literal one element at a time (Perennial\'s `strconv` initializer). -/',
                'theorem EtcdGrove.wp_slice_literal_size {s : Stuckness} {E : CoPset} {V : Type} [ZeroVal V]',
                '    [TypedPointsto (GF := GF) V] {st t : go.GoType} [IntoValTyped (GF := GF) V t]',
                '    [st ↓u go.SliceType t] (n : Int) (l : List V) (kvs : List keyed_element)',
                '    (hn : go.arrayLiteralSize kvs = n) (Φ : val → IProp GF) :',
                '    WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType n t))))',
                '          (Val (LiteralValueV kvs))) @ s; E',
                '      {{ v, ⌜v = #(array.mk n l)⌝ ∗',
                '        (∀ sl_ptr : Loc,',
                '          (slice.mk sl_ptr (W64 n) (W64 n) ↦* l ∗',
                '            ownSliceCap V (slice.mk sl_ptr (W64 n) (W64 n)) (DFrac.own 1)) -∗',
                '          Φ #(slice.mk sl_ptr (W64 n) (W64 n))) }} ⊢',
                '    WP (App (Val (GoInstruction (CompositeLiteral st))) (Val (LiteralValueV kvs))) @ s; E {{ Φ }} := by',
                '  subst hn',
                '  exact wp_slice_literal l kvs Φ',
                '',
                'end sliceLiteralSize',
                ''],
        'vars': [f'[{_DSV_PH} GF]'],
        'rec_depth': 100000,
        'heavy': True,
        # its fact (`message/Base.lean`'s `msgFact`): the framing's two errors, non-`nil`
        'finish': ['ipersist HerrFrameTooLarge', 'ipersist HerrFrameTooLong'] + FIN_PRE[:6] +
                  ['iunfold _root_.Perennial.rabia.internal.message.msgFact',
                   'iexists _, _', 'iframe HerrFrameTooLarge HerrFrameTooLong',
                   'ipureintro', 'simp [interface.mkOk]'],
    }, ['errFrameTooLong', 'errFrameTooLarge', 'ErrInvalidLengthMessage', 'ErrIntOverflowMessage',
        'ErrUnexpectedEndOfGroupMessage'],
       errorf={'ErrInvalidLengthMessage': 'proto: negative length found during unmarshaling',
               'ErrIntOverflowMessage': 'proto: integer overflow',
               'ErrUnexpectedEndOfGroupMessage': 'proto: unexpected end of group'})

    # (dsv-retire-3, 2026-11-26) zerolog's `internal/json`: `JSONMarshalFunc` (no initializer, so
    # `nil`; zerolog's `init` sets it) and `noEscapeTable` (a zero `[256]bool`, then `init.0`'s loop)
    ZJ, ZL = 'github_com.rs.zerolog.internal.json', 'github_com.rs.zerolog'
    SPECIAL[ZJ] = dict(
        doc='''Its fact (`jsonInit`, `Base.lean`): the invariant of its hook cell `JSONMarshalFunc`
(`hookCell`, `Proof/runtime/InitInv.lean`), which zerolog's initializer, holding its package state, opens
for a plain store, and `noEscapeTable`, read-only for good. Its initializer allocates both (no
initializer for `JSONMarshalFunc`, so `nil`; a zero array for the table), initializes its imports and
runs its translated `init`, whose loop fills the table (`wp_init0`, `InitLoop.lean`). (dsv-retire-3,
2026-11-26: until then names only, zerolog's `wp_initialize'` a trust-boundary axiom.)''',
        alloc_types={'JSONMarshalFunc': 'GoFunc', 'noEscapeTable': 'GoArray Bool 256'},
        initfn_apply={'init.«0»': ['wp_apply (wp_init0 _) $$ HnoEscapeTable as ⟨%tb, HnoEscapeTable⟩',
                                  'try wp_auto']},
        imports=['Rabia.Proof.github_com.rs.zerolog.internal.json.InitLoop'],
        finish=['imod (EtcdGrove.grpcInternal.hookCell_alloc (hG := hG) (V := GoFunc) ⊤ _ _) '
                '$$ HJSONMarshalFunc with #CJSONMarshalFunc', 'ipersist HnoEscapeTable']
        + g.FIN_PRE[:6] + ['try imodintro', f'unfold _root_.Perennial.{ZJ}.jsonInit',
                           'iframe CJSONMarshalFunc', 'iexists _', 'iexact HnoEscapeTable'],
    )
    # (dsv-retire-3) zerolog's fact (`zerologInit`, `Base.lean`): `gLevel`'s cell into its invariant,
    # `eventPool` into a `sync.Pool` of events, the variables the fact keeps read-only (made at the end of
    # `init.0`, while the goal is still a WP), and the fact itself after `is_pkg_init_finish`
    ZL_FACT = ['-- the fact (`zerologInit`, `Base.lean`)', 'imod inv_alloc _root_.Perennial.github_com.rs.zerolog.gLevelN ⊤ (iprop(∃ v : w32, pgl ↦ v)) $$ [HgCell] with #IgCell', '· inext; iexists _; iexact HgCell', 'imod sync.init_Pool pep _ iprop(True) _root_.Perennial.github_com.rs.zerolog.eventElem ⊤ ?_ $$ [HepCell] with #Hpool', 'rotate_left', '· iframe HepCell', '  iapply sync.newSpec_of_true', '  iright', '  wp_start', '  dsimp only', '  wp_auto', '  wp_apply (wp_slice_make3 (V := w8) (W64 0) (W64 500) (by decide)) as %sb ⟨Hsb, Hcap, -⟩', '  wp_alloc le as Hle', '  wp_auto', '  iapply HΦ', '  unfold _root_.Perennial.github_com.rs.zerolog.eventElem', '  iexists le, _, _', '  iframe Hle', '  isplitr', '  · ipureintro; rfl', '  iframe', 'ipersist HgLevel', 'ipersist HLevelFieldName', 'ipersist HMessageFieldName', 'ipersist HLevelTraceValue', 'ipersist HLevelDebugValue', 'ipersist HLevelInfoValue', 'ipersist HLevelWarnValue', 'ipersist HLevelErrorValue', 'ipersist HLevelFieldMarshalFunc', 'ipersist Henc', 'ipersist HeventPool']
    ZL_FIN = ['try imodintro', 'unfold _root_.Perennial.github_com.rs.zerolog.zerologInit', 'isplitl []', '· iexists pgl; iframe #', 'isplitl []', '· iexact HLevelFieldName', 'isplitl []', '· iexists _; iframe HLevelFieldMarshalFunc', '  unfold _root_.Perennial.github_com.rs.zerolog.marshalSpec', '  iintro %lv', '  wp_start as %hlv', '  haveI : go.NotInterface go.int8 := ⟨by simp [go.int8]⟩', '  simp only [_root_.Perennial.github_com.rs.zerolog.fiveLevels, List.mem_cons, List.not_mem_nil,', '    _root_.or_false] at hlv', '  rcases hlv with rfl | rfl | rfl | rfl | rfl', '  all_goals (repeat (first | wp_method_call | wp_call | wp_auto))', '  all_goals (simp (config := { decide := true }) only', '    [_root_.Perennial.github_com.rs.zerolog.levelString, ↓reduceIte]; iapply HΦ; itrivial)', 'isplitl []', '· iexact Henc', 'isplitl []', '· iexists pep, _; iframe #; ipureintro; simp [func.nil]', 'isplitl []', '· iexact HDis', 'iexact HMessageFieldName', 'rfl']
    SPECIAL[ZL] = dict(
        doc='''Its fact (`zerologInit`, `Base.lean`): `gLevel`'s cell in an invariant, `LevelFieldName`,
`LevelFieldMarshalFunc` with its spec on the five levels, `enc`, `eventPool`'s `sync.Pool` of events,
`ioutil.Discard`'s value and `MessageFieldName`, read-only for good. Its initializer allocates its translated variables, initializes its imports,
runs their translated initializers (constants, function literals, `sync.Pool` literals, `new(int32)`)
and its two translated `init`s: `init.0` (`ctx.go`: `SetGlobalLevel(TraceLevel)`, `disabledLogger =
&Nop()`) and `init.1` (`encoder_json.go`), which stores a closure in `internal/json`'s
`JSONMarshalFunc`, another package's variable: through `internal/json`'s invariant, lending the
initializer's package state (`EtcdGrove.grpcInternal.wp_store_hook`). (dsv-retire-3, 2026-11-26: until
then names only, its `wp_initialize'` a trust-boundary axiom.)''',
        alloc_types={'arrayPool': 'Loc', 'consoleBufPool': '_root_.Perennial.sync.Pool',
                     'th': f'_root_.Perennial.{ZL}.timestampHook', 'disabledLogger': 'Loc',
                     'enc': f'_root_.Perennial.{ZJ}.Encoder', 'eventPool': 'Loc',
                     **{x: 'GoString' for x in ['TimestampFieldName', 'LevelFieldName', 'LevelTraceValue',
                                                'LevelDebugValue', 'LevelInfoValue', 'LevelWarnValue',
                                                'LevelErrorValue', 'LevelFatalValue', 'LevelPanicValue',
                                                'MessageFieldName', 'ErrorFieldName', 'CallerFieldName',
                                                'ErrorStackFieldName', 'TimeFieldFormat']},
                     **{x: 'GoFunc' for x in ['LevelFieldMarshalFunc', 'CallerMarshalFunc', 'ErrorStackMarshaler',
                                              'ErrorMarshalFunc', 'InterfaceMarshalFunc', 'TimestampFunc',
                                              'ErrorHandler']},
                     'CallerSkipFrameCount': 'w64', 'DurationFieldUnit': 'w64', 'DurationFieldInteger': 'Bool',
                     'gLevel': 'Loc', 'disableSampling': 'Loc', 'Often': 'w32', 'Sometimes': 'w32',
                     'Rarely': 'w32'},
        imports=['Rabia.Proof.github_com.rs.zerolog.NewNil'],
        # the translated variable initializers: constants, function literals (`recv_eq_func_mk`), the
        # `sync.Pool` literals, `new(int32)`s
        before={'arrayPool': ['repeat (first | (rw [recv_eq_func_mk BAnon BAnon]; wp_auto) | (wp_func_lits; wp_auto) | wp_auto)'],
                # `gLevel`'s cell (`new(int32)`, shadowed by `disableSampling`'s), named for `SetGlobalLevel`
                # and `eventPool`'s `sync.Pool` (`new(Pool)`'s cell), for the fact
                '$inits': ['rename_i _ pep pgl', 'irename: (pgl ↦ (_ : w32) : IProp GF) => HgCell',
                           'irename: (pep ↦ (_ : _root_.Perennial.sync.Pool) : IProp GF) => HepCell']},
        after={'init.«0»': [
            "-- `SetGlobalLevel(TraceLevel)`: the atomic store into `gLevel`'s cell, owned here",
            'unfold TraceLevel',
            'wp_func_call',
            'wp_call',
            'try wp_auto',
            'wp_apply_core sync.atomic.wp_StoreInt32 $$ [] [-]',
            '· iexact {Hd:sync.atomic}',
            'iapply fupd_mask_intro Std.LawfulSet.empty_subset',
            'iintro Hmask',
            'inext',
            'iexists _',
            'iframe HgCell',
            'iintro HgCell',
            'imod Hmask with -',
            'imodintro',
            'try wp_auto',
            "-- `Nop()`: `New(nil).Level(Disabled)`; `New(nil)` reads `ioutil.Discard` (io/ioutil's fact)",
            'ihave #HDis : (globalAddr _root_.Perennial.io.ioutil.Discard ↦□ interface.mkOk _root_.Perennial.io.discard.ty #_root_.Perennial.io.discard.mk : IProp GF) $$ []',
            '· iapply isPkgInit_access $$ {Hd:io.ioutil}',
            'wp_apply (Nop.wp_proof _) $$ HDis as %lnop -',
            'try wp_auto'] + ZL_FACT,
            'init.«1»': [
            f'ihave #Hfj : (_root_.Perennial.{ZJ}.jsonInit (hG := hG) : IProp GF) $$ []',
            f'· iapply isPkgInit_access $$ {{Hd:{ZJ}}}',
            'try wp_auto',
            f'unfold _root_.Perennial.{ZJ}.jsonInit',
            'icases Hfj with ⟨#Hfc, -⟩',
            'wp_apply (EtcdGrove.grpcInternal.wp_store_hook (hG := hG) (V := GoFunc) _ _ _ _) $$ [Hfc Hown] as Hown',
            '· iframe Hown Hfc',
            'try wp_auto']},
        finish=g.FIN_PRE[:6] + ZL_FIN,
    )
    # (etcd-grove#94, the init-pin batch, 2026-12-15) gogo's `proto` and `gogoproto` (names only): their
    # `Init.lean` generated (until then hand-written, `wp_initialize'` a trust-boundary axiom, `hyp_inits`)
    SPECIAL['github_com.gogo.protobuf.proto'] = g.initpin_cfg(
        'github_com.gogo.protobuf.proto', 'Rabia/TrustedCode/github_com/gogo/protobuf/proto.lean', [
            ('0', '`duration_gogo.go:47`\'s, `RegisterType` of `duration`'),
            ('1', '`timestamp_gogo.go:47`\'s, `RegisterType` of `timestamp`'),
            ('2', '`wrappers_gogo.go:103`\'s, `RegisterType` of the nine wrapper types')], GG_WHY)
    SPECIAL['github_com.gogo.protobuf.gogoproto'] = g.initpin_cfg(
        'github_com.gogo.protobuf.gogoproto', 'Rabia/TrustedCode/github_com/gogo/protobuf/gogoproto.lean', [
            ('0', '`gogo.pb.go:708`\'s, `proto.RegisterExtension` of the package\'s 76 extensions'),
            ('1', '`gogo.pb.go:787`\'s, `proto.RegisterFile("gogo.proto", ...)`')], GG_WHY,
        extra=''' (Go initializes `proto`, which `gogoproto` imports, before them; the translation, which
translates no import, does not.)''')
    return SPECIAL


PAXOS_PKG = 'github_com.xiang90.paxos'


# chord (notes/chord-plain-plan.md): its own part `Chord/` (etc/goose.py's project chord): go-chord's
# package and the workload `chordnet`. go-chord's one package variable is the codec's `errDecode`.
CHORD_PKG = 'github_com.armon.go_chord'


def chord_special(g):
    """Configurations of chord's packages (`g`: this file's globals)."""
    SPECIAL, FIN_PRE = {}, g.FIN_PRE
    _xs = ['errDecode']
    SPECIAL[CHORD_PKG] = dict(
        doc='''Its fact (`Base.lean`): its error variable (`errDecode`, a translated `errors.New` call)
holds `errors.New` of its message (`errors.newVar`). Its initializer allocates it, initializes its
imports and runs its translated initializer.''',
        imports=['Perennial.Proof.errors.NewVar'],
        alloc_types={x: 'GoInterface' for x in _xs},
        before=dict({x: ['try wp_auto', f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨#S{x}, #M{x}⟩']
                     for x in _xs}, **{'$end': ['try wp_auto']}),
        finish=[f'ipersist H{x}' for x in _xs] + FIN_PRE[:6] + ['imodintro',
               'unfold _root_.Perennial.errors.newVar'] +
               [f'iexists _; iframe H{_xs[-1]} S{_xs[-1]} M{_xs[-1]}'])
    return SPECIAL


# craq (notes/craq-plain-plan.md): its own part `Craq/` (etc/goose.py's project craq): go-craq's
# packages and the driver `craqnet` (every machine's program: `craqnet`'s initialization, then its entry
# point; its package table, `PkgTable.lean`). net/rpc's and net/http's initializers are `Net/`'s (external;
# their `wp_initialize'` and first-run `wp_init_first` Net's proofs, `NET_HAND_INITS`). Until
# 2026-12-01 the kit `etc/dsv/craq.py`.
CRAQ_PKG = 'github_com.despreston.go_craq'


def craq_special(g):
    """Configurations of craq's packages (`g`: this file's globals)."""
    SPECIAL, FIN_PRE, DSV_CRAQ = {}, g.FIN_PRE, CRAQ_PKG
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


# epaxos (notes/epaxos-plain-plan.md): the configurations of its packages (until 2026-12-01
# `etc/dsv/epaxos.py`'s `special`, unchanged).
EPAXOS_PKG = 'github_com.imdea_software.swiftpaxos_epaxos'
EPAXOS_GODS = [f'github_com.emirpasic.gods.{p}' for p in
               ['utils', 'containers', 'maps', 'trees', 'trees.redblacktree', 'maps.treemap']]


def epaxos_special(g):
    """Configurations of epaxos's packages (`g`: this file's globals)."""
    SPECIAL, newvars_cfg, EP = {}, g.newvars_cfg, EPAXOS_PKG
    SPECIAL[f'{EP}.dlog'] = dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates `DLOG` and stores
`false`.''',
        alloc_types={'DLOG': 'Bool'})
    SPECIAL[f'{EP}.replica.defs'] = dict(
        doc='''Its fact is `LatencyConf ↦□ ""` (no code writes it). Its initializer initializes its
imports, allocates `LatencyConf`, `Storage` and `StoreFilname` and stores their string constants.''',
        alloc_types={'LatencyConf': 'GoString', 'Storage': 'GoString', 'StoreFilname': 'GoString'},
        finish=['ipersist HLatencyConf', 'iframe Hown', 'is_pkg_init_finish'])
    SPECIAL[f'{EP}.replica'] = newvars_cfg(dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates its two error
variables and runs their translated initializers (`quorum.go`: `errors.New` calls).'''),
        ['NO_QUORUM_FILE', 'THREE_QUARTERS'])
    SPECIAL[f'{EP}.epaxos'] = newvars_cfg(dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates
`errVarintOverflow` (an `errors.New` call, `varint.go`) and `deferMap` (`make(map[uint64]uint64)`,
`epaxos.go`) and runs their translated initializers.''',
        alloc_types={'deferMap': 'GoMap'}), ['errVarintOverflow'])
    SPECIAL[f'{EP}.epaxos']['before']['errVarintOverflow'] = [
        'try wp_auto', 'wp_apply (wp_map_make1 (K := w64) (V := w64) go.uint64 go.uint64) as %mdm Hdm',
        'try wp_auto'] + SPECIAL[f'{EP}.epaxos']['before']['errVarintOverflow']
    return SPECIAL


def epaxos_star_special(g):
    """Configurations of EPaxos*'s packages (`EpaxosStar/`, the same Go paths as epaxos's): epaxos's,
    but for `epaxos`, whose `deferMap` (TryPreAccept's) the EPaxos* series removed."""
    SPECIAL = epaxos_special(g)
    SPECIAL[f'{EPAXOS_PKG}.epaxos'] = g.newvars_cfg(dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates
`errVarintOverflow` (an `errors.New` call, `varint.go`) and runs its translated initializer.'''),
        ['errVarintOverflow'])
    return SPECIAL


GRYFF = 'gryff'
GRYFF_SRC = ['fastrpc', 'dlog', 'state', 'stats', 'clientproto', 'genericsmrproto', 'masterproto',
             'epaxosproto', 'gryffproto', 'bitvec', 'bloomfilter', 'genericsmr', 'gryffcommon',
             'gryff', 'masterlib', 'serverlib']


def gryff_special(g):
    """Configurations of gryff's packages (`g`: this file's globals; until 2026-12-01 the kit
    `etc/dsv/gryff.py`'s `special`, unchanged)."""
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
of the prophecy patch `etc/proph-patches/gryff/01-trace-prophecy.patch`, notes/dsv-gryff.md). The variables and the prophecy are dropped here: a replica node keeps them
from its own boot (`Gryff/Proof/gryff/Boot/Defs.lean`, `examples/gryffnet/Boot.lean`; notes/dsv-gryff.md, "Package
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


def gryff_star_special(g):
    """Configurations of gryff-star's packages (`GryffStar/`, the same Go paths as gryff's,
    notes/epaxos-optimized-quorum-plan.md §13-14): gryff's, but for `gryff`, whose `tpa`, `paokr`, `aokr`
    and `deferMap` (TryPreAccept's and the short PreAcceptOK's) the G0 series removed, and which has no
    `init()` yet (no prophecy patch: G2.0 ports gryff's)."""
    SPECIAL = gryff_special(g)
    SPECIAL[f'{GRYFF}.src.gryff'] = dict(
        doc='''Its fact is `True`. Its initializer initializes its imports, allocates its variables and stores
`stack` (`make([]*Instance, 0, 100)`) and `cpcounter` (0). The variables are dropped here: a replica node
keeps them from its own boot (as gryff's, `Gryff/Proof/gryff/Boot/Defs.lean`).''',
        alloc_types={'ecs': 'src.epaxosproto.CommitShort', 'ec': 'src.gryffproto.ECommit',
                     'ea': 'src.gryffproto.EAccept', 'pa': 'src.gryffproto.PreAccept',
                     'happy': 'w64', 'slow': 'w64', 'weird': 'w64', 'conflicted': 'w64',
                     'cpcounter': 'w64', 'cpMarker': 'GoSlice', 'bf_PT': 'w32', 'stack': 'GoSlice'},
        before={'stack': ['try wp_auto',
                          'wp_apply (wp_slice_make3 (V := Loc) (W64 0) (W64 100) (by decide)) as %stk -',
                          'try wp_auto']})
    return SPECIAL


# hashicorp raft (notes/hraft-plain-plan.md): its own part `Hraft/` (etc/goose.py's project hraft):
# raft's package, the snapshot store, the driver `hraftnet` (with its transport, service, disk and
# restartable server `rserver`) and the traced deployment of Antithesis's model (`antithesis`, its
# checker, tracer and collector); every machine runs `hraftnet`'s, `rserver`'s or `antithesis`'s
# initialization, then its entry point over the deployment value (their package tables,
# `PkgTable.lean`). net/rpc's and net/http's initializers are `Net/`'s (external; their
# `wp_initialize'` and first-run `wp_init_first` Net's proofs, `NET_HAND_INITS`), as craq's.
# `examples/lib/durable` is translated with its bodies into the part (its own translation of a package
# the main tree keeps trusted): its configuration is WalTester's. Until 2026-12-01 the kit
# `etc/dsv/hraft.py` (notes/dsv-hraft.md).
HRAFT = 'github_com.hashicorp.raft'
_DURABLE = 'github_com.mit_pdos.etcd_grove.examples.lib.durable'


# raft's `errors.New` package variables, with their messages (api.go, kept.go, replication.go,
# encoding.go), and snapstore's
HRAFT_ERRS = dict(
    ErrLeader="node is the leader",
    ErrNotLeader="node is not the leader",
    ErrNotVoter="node is not a voter",
    ErrLeadershipLost="leadership lost while committing log",
    ErrAbortedByRestore="snapshot restored while committing log",
    ErrRaftShutdown="raft is already shutdown",
    ErrEnqueueTimeout="timed out enqueuing operation",
    ErrNothingNewToSnapshot="nothing new to snapshot",
    ErrUnsupportedProtocol="operation not supported with current protocol version",
    ErrCantBootstrap="bootstrap only works on new clusters",
    ErrLeadershipTransferInProgress="leadership transfer in progress",
    ErrIncompatibleLogStore="log store does not implement some required methods or malformed",
    ErrTransportShutdown="transport shutdown",
    ErrPipelineShutdown="append pipeline closed",
    ErrLogNotFound="log not found",
    ErrPipelineReplicationNotSupported="pipeline replication not supported",
    errShortBuffer="encoding: short buffer",
)
HRAFT_SNAP_ERRS = dict(ErrNoSnapshot="snapstore: no such snapshot", ErrClosed="snapstore: sink closed")
# the disk's (codec.go, disk.go, snap.go)
HRAFT_DISK_ERRS = dict(ErrCorrupt="disk: corrupt file", ErrNotFound="not found", ErrMissing="disk: missing file",
                 ErrNoSnapshot="disk: no such snapshot", ErrClosed="disk: sink closed")


# raft's three stable-store keys (raft.go), with the bytes they hold
HRAFT_KEYS = dict(keyCurrentTerm="CurrentTerm", keyLastVoteTerm="LastVoteTerm", keyLastVoteCand="LastVoteCand")
# `RaftErr`'s constructors (`Base.lean`), in `RaftErr.all`'s order, with their variables
HRAFT_ERR_CODES = dict(
    leader="ErrLeader", notLeader="ErrNotLeader", notVoter="ErrNotVoter",
    leadershipLost="ErrLeadershipLost", abortedByRestore="ErrAbortedByRestore",
    raftShutdown="ErrRaftShutdown", enqueueTimeout="ErrEnqueueTimeout",
    nothingNewToSnapshot="ErrNothingNewToSnapshot", unsupportedProtocol="ErrUnsupportedProtocol",
    cantBootstrap="ErrCantBootstrap", leadershipTransferInProgress="ErrLeadershipTransferInProgress",
    incompatibleLogStore="ErrIncompatibleLogStore", shortBuffer="errShortBuffer",
    transportShutdown="ErrTransportShutdown", pipelineShutdown="ErrPipelineShutdown",
    logNotFound="ErrLogNotFound", pipelineReplicationNotSupported="ErrPipelineReplicationNotSupported")


def hraft_raft_cfg(FIN_PRE):
    """raft's configuration: its fact is the lab's `pkgGlobals` (`Base.lean`): the error variables
    pairwise distinct (`errVals`), the keys' read-only bytes, `nextObserverID`'s invariant. The
    proof is the lab's `initialize.lean` (dsverify-lab examples/hraft/proof 241f27e), its lemmas in
    `InitLemmas.lean`: each `errors.New` by `errors.New.wp_proofExcl`, which keeps three quarters of the new
    `errorString`'s field (`exclS`), whence the variables' values are pairwise distinct
    (`exclS_nodup`)."""
    errs = list(HRAFT_ERRS)
    assert sorted(errs) == sorted(HRAFT_ERR_CODES.values())
    before = {x: ['try wp_auto', f'wp_apply errors.New.wp_proofExcl as %x{x} ⟨#S{x}, #E{x}, X{x}⟩'] for x in errs}
    # inmem_store.go's `var _ CommitTrackingLogStore = &InmemCommitTrackingStore{}` (an allocation)
    before['ErrTransportShutdown'] = ['try wp_auto', 'wp_alloc_anon'] + before['ErrTransportShutdown']
    # progress.go's `var _ ReadCloserWrapper = &countingReadCloser{}`, then raft.go's three keys
    before['keyCurrentTerm'] = ['try wp_auto', 'wp_alloc_anon', 'try wp_auto'] + [
        l for k, b in HRAFT_KEYS.items()
        for l in [f'wp_apply wp_string_to_bytes go!"{b}" as %s{k} ⟨S{k}, -⟩', 'try wp_auto']]
    before['$end'] = ['try wp_auto']
    codes = list(HRAFT_ERR_CODES.items())
    finish = [f'ipersist H{x}' for x in errs] + \
        [l for k in HRAFT_KEYS for l in [f'ipersist S{k}', f'ipersist H{k}']] + [
        'imod inv_alloc nextObserverIDN ⊤ (∃ n : w64, globalAddr nextObserverID ↦ n) $$ [HnextObserverID]',
        '  with #Hobs',
        '· inext; iexists _; iexact HnextObserverID',
        'let g : RaftErr → Loc := fun c =>',
        '  match c with'] + [f'    | .{c} => x{x}' for c, x in codes] + [
        'ihave %Hnd := exclS_nodup g RaftErr.all $$ [' + ' '.join(f'X{x}' for _, x in codes) + ']',
        '· simp only [RaftErr.all, g]',
        '  iframe',
        'have Hinj : Function.Injective',
        '    (fun c => interface.mkOk (go.GoType.PointerType errors.errorString.ty) #(g c)) := by',
        '  intro a b h',
        '  have h1 : g a = g b := by',
        '    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h',
        '    exact go.intoVal_inj h.2',
        '  have hall : ∀ c, c ∈ RaftErr.all := by intro c; cases c <;> simp [RaftErr.all]',
        '  exact nodup_map_inj g Hnd (hall a) (hall b) h1'] + FIN_PRE[:6] + [
        'imodintro',
        'unfold pkgGlobals',
        'isplitr',
        '· iexists (fun c => interface.mkOk (go.GoType.PointerType errors.errorString.ty) #(g c))',
        '  unfold errVals',
        '  isplitr',
        '  · ipureintro; exact Hinj',
        '  iapply (bigSepL_all _).2',
        '  simp only [g, RaftErr.var, RaftErr.msg]',
        '  iframe #'] + [
        l for _, x in codes[:-1]
        for l in ['  isplitr', f'  · iunfold errors.newVar; iexists _; iframe H{x} S{x} E{x}']] + [
        f'  iunfold errors.newVar; iexists _; iframe H{codes[-1][1]} S{codes[-1][1]} E{codes[-1][1]}'] + [
        l for k in HRAFT_KEYS for l in ['isplitr', f'· iexists s{k}; iframe #']] + ['iexact Hobs']
    return dict(
        doc='''Its fact (`pkgGlobals`, `Base.lean`, the lab's): its error variables (translated `errors.New`
calls) hold pairwise distinct errors, each `errors.newVar` of its message (`errVals`), the three
stable-store keys read-only bytes, and `nextObserverID` an invariant. Its initializer allocates its
variables, initializes its imports and runs their translated initializers; the proof is the lab's
`initialize.lean` (its lemmas: `InitLemmas.lean`).''',
        imports=['Perennial.Proof.errors.NewVar', 'Hraft.Proof.github_com.hashicorp.raft.InitLemmas'],
        alloc_types=dict({x: 'GoInterface' for x in errs}, **{k: 'GoSlice' for k in HRAFT_KEYS},
                         nextObserverID='w64'),
        before=before,
        finish=finish)


def hraft_special(g):
    """Configurations of hraft's packages (`g`: etc/gen-init.py's globals). raft's fact is the
    lab's `pkgGlobals` (`raft_cfg`); snapstore's is its `errors.New` variables' `errors.newVar`s,
    as craq's."""
    SPECIAL, FIN_PRE = {}, g.FIN_PRE

    def errs_cfg(xs, extra_alloc):
        return dict(
            doc=f'''Its fact (`Base.lean`): its error variables ({", ".join("`" + x + "`" for x in xs)}, translated
`errors.New` calls) each hold `errors.New` of their message (`errors.newVar`). Its initializer
allocates its variables, initializes its imports and runs their translated initializers.''',
            imports=['Perennial.Proof.errors.NewVar'],
            alloc_types=dict({x: 'GoInterface' for x in xs}, **extra_alloc),
            before=dict({x: ['try wp_auto', f'wp_apply _root_.Perennial.errors.wp_New_errorString as %x{x} ⟨#S{x}, #M{x}⟩']
                         for x in xs}, **{'$end': ['try wp_auto']}),
            finish=[f'ipersist H{x}' for x in xs] + FIN_PRE[:6] + ['imodintro',
                   'unfold _root_.Perennial.errors.newVar'] +
                   [l for x in xs[:-1] for l in ['isplitr', f'· iexists _; iframe H{x} S{x} M{x}']] +
                   [f'iexists _; iframe H{xs[-1]} S{xs[-1]} M{xs[-1]}'])

    SPECIAL[HRAFT] = hraft_raft_cfg(FIN_PRE)
    # snapstore's fact is the lab's `isInit` (its conjuncts named): unfolded before the conjuncts
    SPECIAL[f'{HRAFT}.examples.snapstore'] = errs_cfg(list(HRAFT_SNAP_ERRS), {})
    fin = SPECIAL[f'{HRAFT}.examples.snapstore']['finish']
    i = fin.index('unfold _root_.Perennial.errors.newVar')
    fin[i:i] = ['unfold isInit']
    # (hraft_robust R3) the disk's fact: its error variables' `errors.newVar`s
    SPECIAL[f'{HRAFT}.examples.hraftnet.disk'] = errs_cfg(list(HRAFT_DISK_ERRS), {})
    fin = SPECIAL[f'{HRAFT}.examples.hraftnet.disk']['finish']
    i = fin.index('unfold _root_.Perennial.errors.newVar')
    fin[i:i] = ['unfold isInit']
    SPECIAL[_DURABLE] = g.WT_SPECIAL[_DURABLE]
    return SPECIAL


# The plain parts, one entry each (notes/vr-plain-plan.md).
def quepaxa_special(g):
    """Configurations of quepaxa's packages (`g`: this file's globals)."""
    SPECIAL = {}
    # (dsv-quepaxa) QuePaxa's replica: its translated gRPC service descriptor (the fact keeps nothing yet;
    # the lab's `srcState` is the descriptor's points-to, for the recorder's `RegisterService`)
    # (dsv-quepaxa) QuePaxa's replica: its translated gRPC service descriptor; the fact `srcState`
    # (`Dsverify/Proof/raxos/replica/src/Base.lean`, the lab's `PkgState.lean`) is the descriptor's
    # points-to, for the recorder's `RegisterService` (`descOk`)
    SPECIAL['raxos.replica.src'] = dict(
        doc='''Its fact (`srcState`, `Base.lean`): `Consensus_ServiceDesc` holds, read-only for good,
the descriptor of service `Consensus` (its three methods with their generated handlers, no
streams (an empty slice, read-only), its `HandlerType` the typed nil `(*ConsensusServer)(nil)`), and grpc's `EnableTracing` is `false`
for good (`tracingOff`; #102, 2026-12-25). Its initializer allocates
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
                           'isplitr', '· ipureintro; rfl', 'iintro %sl ⟨Hsl, -⟩',
                           'try wp_auto',
                           'ipersist HConsensus_ServiceDesc', 'ipersist Hml', 'ipersist Hsl']},
        finish=['iframe Hown', 'imodintro', '@tracing',
                'is_pkg_init_finish', 'unfold srcState', 'try imodintro', 'iexists _',
                'iframe HConsensus_ServiceDesc', 'isplitr', '· ipureintro; exact ⟨rfl, rfl, rfl⟩',
                'isplitr', '· iexact Hml', 'iexact Hsl'],
    )
    # (etcd-grove#94, the init-pin batch, 2026-12-15) yaml.v2 (names only): its `Init.lean` generated
    # (until then hand-written, `wp_initialize'` a trust-boundary axiom, `hyp_inits`)
    SPECIAL['gopkg_in.yaml_v2'] = g.initpin_cfg(
        'gopkg_in.yaml_v2', 'QuePaxa/TrustedCode/gopkg_in/yaml_v2.lean', [
            ('0', '`resolve.go:20`\'s, `resolveTable` and `resolveMap` filled from constants')],
        """Go runs them at program start (yaml.v2 v2.4.0), and quepaxa's program starts (the variables'
initializers are the package's tables, maps, regular expressions and errors, the same at every start; the
`init` stores at constant indices below 128 into a 256-byte slice and into a fresh map), so each returns
without panicking; they write only the package's own variables, names-only and not allocated in the model
(no proof owns them).""")
    return SPECIAL


PLAIN_PARTS = [
    Part(
        name='vr', root='Vr',
        pkgs=[f'{VR_PKG}.pkg.{p}' for p in ['assert', 'log', 'ipv4port', 'events', 'queue', 'time',
                                             'network', 'client', 'replica']]
        + [f'{VR_PKG}.examples.{p}' for p in ['vsrwire', 'vsrkv', 'vsrnet']],
        programs={f'{VR_PKG}.examples.vsrnet':
                  f'Proof/{VR_PKG.replace(".", "/")}/examples/vsrnet/PkgTable.lean'},
        main=['encoding.json', 'log.slog'],
        # (#47, 2026-11-29) `vsrwire`'s `init()` calls `events.SetFrameDecoder`: its generated
        # `Init.lean`, and those of the packages above it, take that call's spec as the class
        # `SetFrameDecoderHyp` (`examples/vsrwire/Base.lean`; `part_class_hyps`), whose instance is
        # the proof (`pkg/events/SetFrameDecoder.lean`)
        init_class_hyps={f'{VR_PKG}.examples.vsrwire':
                         f'_root_.Perennial.{VR_PKG}.examples.vsrwire.SetFrameDecoderHyp (GF := GF)'},
        special=vr_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # swiftpaxos (notes/swiftpaxos-plain-plan.md): its own part `SwiftPaxos/` (etc/goose.py's project
    # swiftpaxos): the fork's packages, google/uuid, and the driver `swiftnet` (every machine's
    # program; its package table, `PkgTable.lean`). Not `client`, `swift`, `concurrent-map` and the
    # driver, whose first initialization hands the node's boot thread owned resources (the mutable
    # globals `swift.MaxDescRoutines`, `useFastAckPool`, `concurrent-map`'s `SHARD_COUNT`, and
    # `client`'s node ghost: `swift.mutGlobalsInit`, `client.freshAt`), which Perennial's
    # `wp_initialize'` cannot return: their initializations are hand-written first-run proofs
    # (`BootLinked.lean`, over the main tree's `Proof/runtime/PkgInitFirst.lean`). gods, os/signal
    # and encoding/gob are the main tree's (`main`); encoding/gob's `wp_initialize'` is proved over its
    # init axioms (#94, the init-pin batch, 2026-12-15; until then a hand-written trust-boundary axiom,
    # `hyp_inits`). (Until 2026-12-01
    # the kit `etc/dsv/swiftpaxos.py`, into `Dsverify/`.)
    Part(
        name='swiftpaxos', root='SwiftPaxos',
        pkgs=['github_com.google.uuid'] +
        [f'{SWIFT_PKG}.{p}' for p in ['rpc', 'dlog', 'config', 'state', 'hook', 'replica.defs',
                                      'replica', 'master']],
        programs={f'{SWIFT_PKG}.examples.swiftnet':
                  f'Proof/{SWIFT_PKG.replace(".", "/")}/examples/swiftnet/PkgTable.lean'},
        # the main tree's packages its closure adds to `NET_MAIN` (bufio, encoding/hex, encoding/json,
        # net/http's; gods, os/signal, encoding/gob's names)
        main=['bufio', 'encoding.hex', 'encoding.json', 'path', 'internal.bytealg', 'net.url',
              'crypto.tls', 'os.signal', 'encoding.gob'] + GODS,
        main_gen=['bufio', 'encoding.hex', 'encoding.json', 'os.signal', 'encoding.gob'] + GODS,
        special=swift_special,
        # (real start-up, 2026-12-24) its own google/uuid (v1.3.1): the main tree translates etcd's (v1.6.0) too
        own=('github_com.google.uuid',),
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # rabia (notes/rabia-plain-plan.md): its own part `Rabia/` (etc/goose.py's project rabia): Rabia's
    # packages, zerolog (with its bodies, its `Init.lean` generated with a proved `wp_initialize'`) and
    # the driver `rabianet` (every machine's program: `rabianet`'s initialization, then its entry
    # point; its package table, `PkgTable.lean`). gogo's `proto` and `gogoproto` (names only) are the
    # part's packages, their `wp_initialize'` proved over their init axioms (#94, the init-pin batch,
    # 2026-12-15; until then hand-written trust-boundary axioms, `hyp_inits`); go-redis's two packages are
    # hypotheses (the main tree's, project goredis; its `wp_initialize'` still the
    # class `InitHyp`, `DSV_PREMISE_INITS`: notes/rabia-plain-plan.md §7 Q1). os/signal and io/ioutil
    # (project dist-std) are the main tree's, their `Init.lean` generated with the part's and shared.
    # Not math/rand: Perennial proves its `wp_initialize'`. (Until 2026-12-01 the kit
    # `etc/dsv/rabia.py`, into `Dsverify/`, with the driver's twelve `cmd` packages.)
    Part(
        name='rabia', root='Rabia',
        pkgs=[f'{RABIA_PKG}.{p}' for p in ['internal.config', 'internal.message', 'internal.queue',
                                           'internal.ledger', 'internal.tcp', 'internal.logger',
                                           'internal.system', 'roles.server.layers.network',
                                           'roles.server.layers.consensus', 'roles.server.layers.proxy',
                                           'roles.server', 'examples.rabianet']]
        + ['github_com.rs.zerolog.internal.json', 'github_com.rs.zerolog',
           'github_com.gogo.protobuf.proto', 'github_com.gogo.protobuf.gogoproto'],
        programs={f'{RABIA_PKG}.examples.rabianet': 'Proof/rabia/examples/rabianet/PkgTable.lean'},
        main=['bufio', 'container.heap', 'path', 'path.filepath', 'internal.filepathlite',
              'encoding.json', 'os.signal', 'io.ioutil', 'github_com.go_redis.redis.v8',
              'github_com.go_redis.redis.v8.internal.proto'],
        hyp_inits=['github_com.go_redis.redis.v8', 'github_com.go_redis.redis.v8.internal.proto'],
        special=rabia_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # quepaxa (notes/quepaxa-plain-plan.md): its own part `QuePaxa/` (etc/goose.py's project quepaxa):
    # QuePaxa's packages, yaml.v2 (names only; its `wp_initialize'` proved over its init axioms, #94,
    # 2026-12-15; until then a hand-written trust-boundary axiom) and the driver `quepaxanet` (every machine's program:
    # `quepaxanet`'s initialization, then its entry point; its package table, `PkgTable.lean`). grpc (the
    # model with its bodies, its initializer proved), protobuf's runtime, bufio, io/ioutil, go-redis
    # (its `wp_initialize'` the main tree's axiom under the `fips140` condition, `FIPS_INITS`) and
    # encoding/gob (its `wp_initialize'` the main tree's, proved over its init axioms) are the main tree's. Not protobuf's
    # `proto`: its `wp_initialize'` is the main tree's, in raft's `Init`, which grpc's initializer reaches.
    # (Until 2026-12-02 the kit `etc/dsv/quepaxa.py`, into `Dsverify/`, with the driver's twelve `cmd`
    # packages.)
    Part(
        name='quepaxa', root='QuePaxa',
        pkgs=['gopkg_in.yaml_v2'] + [f'raxos.{p}' for p in ['common', 'configuration', 'proto',
                                                             'proto.client', 'replica.src',
                                                             'examples.quepaxanet']],
        programs={'raxos.examples.quepaxanet': 'Proof/raxos/examples/quepaxanet/PkgTable.lean'},
        main=['bufio',
              'google_golang_org.protobuf.reflect.protoreflect',
              'google_golang_org.protobuf.runtime.protoimpl', 'google_golang_org.protobuf.internal.impl',
              'google_golang_org.protobuf.internal.pragma',
              'encoding.gob', 'github_com.go_redis.redis.v8', 'io.ioutil',
              'google_golang_org.grpc', 'google_golang_org.grpc.codes', 'google_golang_org.grpc.status'],
        hyp_inits=['github_com.go_redis.redis.v8'],
        special=quepaxa_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # paxos (notes/paxos-plain-plan.md; until 2026-12-01 the kit etc/dsv/paxos.py): its own part `Paxos/`
    # (etc/goose.py's project paxos): the fork's package and the driver `paxosnet` (every machine's
    # program: `paxosnet`'s initialization, then its entry point; its package table, `PkgTable.lean`)
    Part(
        name='paxos', root='Paxos',
        pkgs=[PAXOS_PKG, f'{PAXOS_PKG}.examples.paxosnet'],
        programs={f'{PAXOS_PKG}.examples.paxosnet':
                  f'Proof/{PAXOS_PKG.replace(".", "/")}/examples/paxosnet/PkgTable.lean'},
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # chord (notes/chord-plain-plan.md): its own part `Chord/` (etc/goose.py's project chord): go-chord's
    # package and the workload `chordnet` (every machine's program: `chordnet`'s initialization, then its
    # entry point; its package table, `PkgTable.lean`)
    Part(
        name='chord', root='Chord',
        pkgs=[CHORD_PKG, f'{CHORD_PKG}.examples.chordnet'],
        programs={f'{CHORD_PKG}.examples.chordnet':
                  f'Proof/{CHORD_PKG.replace(".", "/")}/examples/chordnet/PkgTable.lean'},
        special=chord_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    Part(
        name='craq', root='Craq',
        pkgs=[f'{CRAQ_PKG}.{p}' for p in ['transport', 'store', 'store.kv', 'node', 'coordinator',
                                          'transport.netrpc', 'examples.craqnet']],
        programs={f'{CRAQ_PKG}.examples.craqnet':
                  f'Proof/{CRAQ_PKG.replace(".", "/")}/examples/craqnet/PkgTable.lean'},
        # the main tree's packages net/http's closure needs (as Net's rpcdriver)
        main=['bufio', 'path', 'internal.bytealg', 'net.url', 'crypto.tls'],
        main_gen=['bufio'],
        special=craq_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # epaxos (notes/epaxos-plain-plan.md): its own part `Epaxos/` (etc/goose.py's project epaxos):
    # the fork's packages and the driver `epaxosnet` (every machine's program; its package table,
    # `PkgTable.lean`). gods, bufio and encoding/json are the main tree's (`main`); net/rpc's and
    # net/http's initializers are `Net/`'s (external; their `wp_initialize'` and first-run
    # `wp_init_first` Net's proofs). (Until 2026-12-01 the kit `etc/dsv/epaxos.py`, into
    # `Dsverify/`, with the driver's seventeen commands' tables.)
    Part(
        name='epaxos', root='Epaxos',
        pkgs=[f'{EPAXOS_PKG}.{p}' for p in ['rpc', 'dlog', 'config', 'state', 'replica.defs', 'replica',
                                            'epaxos', 'master', 'examples.epaxosnet']],
        programs={f'{EPAXOS_PKG}.examples.epaxosnet':
                  f'Proof/{EPAXOS_PKG.replace(".", "/")}/examples/epaxosnet/PkgTable.lean'},
        # the main tree's packages its closure adds to `NET_MAIN` (bufio, encoding/json and net/http's)
        main=['bufio', 'encoding.json', 'path', 'internal.bytealg', 'net.url', 'crypto.tls'] + EPAXOS_GODS,
        main_gen=['bufio', 'encoding.json'] + EPAXOS_GODS,
        special=epaxos_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # EPaxos* (notes/epaxos-optimized-quorum-plan.md §7-8): its own part `EpaxosStar/` (etc/goose.py's
    # project epaxos-star), the epaxos fork with EPaxos*'s recovery under the same Go paths: epaxos's
    # entry under the part's root (its configurations `epaxos_special`, given once, `part_special`)
    Part(
        name='epaxos-star', root='EpaxosStar',
        pkgs=[f'{EPAXOS_PKG}.{p}' for p in ['rpc', 'dlog', 'config', 'state', 'replica.defs', 'replica',
                                            'epaxos', 'master', 'examples.epaxosnet']],
        programs={f'{EPAXOS_PKG}.examples.epaxosnet':
                  f'Proof/{EPAXOS_PKG.replace(".", "/")}/examples/epaxosnet/PkgTable.lean'},
        main=['bufio', 'encoding.json', 'path', 'internal.bytealg', 'net.url', 'crypto.tls'] + EPAXOS_GODS,
        main_gen=['bufio', 'encoding.json'] + EPAXOS_GODS,
        special=epaxos_star_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # gryff (notes/gryff-plain-plan.md; until 2026-12-01 the kit etc/dsv/gryff.py): its own part
    # `Gryff/` (etc/goose.py's project gryff): the fork's packages and the driver `gryffnet` (every
    # machine's program: `gryffnet`'s initialization, then its entry point; its package table,
    # `PkgTable.lean`)
    Part(
        name='gryff', root='Gryff',
        pkgs=[f'{GRYFF}.src.{p}' for p in GRYFF_SRC] + [f'{GRYFF}.examples.gryffnet'],
        programs={f'{GRYFF}.examples.gryffnet': f'Proof/{GRYFF}/examples/gryffnet/PkgTable.lean'},
        # the main tree's packages net/http's closure needs (as Net's rpcdriver)
        main=['bufio', 'path', 'internal.bytealg', 'net.url', 'crypto.tls'],
        main_gen=['bufio'],
        special=gryff_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # gryff-star (notes/epaxos-optimized-quorum-plan.md §13-14): its own part `GryffStar/` (etc/goose.py's
    # project gryff-star), gryff's fork with EPaxos*'s recovery under the same Go paths: gryff's entry under
    # the part's root (its configurations `gryff_star_special`, given once, `part_special`)
    Part(
        name='gryff-star', root='GryffStar',
        pkgs=[f'{GRYFF}.src.{p}' for p in GRYFF_SRC] + [f'{GRYFF}.examples.gryffnet'],
        programs={f'{GRYFF}.examples.gryffnet': f'Proof/{GRYFF}/examples/gryffnet/PkgTable.lean'},
        main=['bufio', 'path', 'internal.bytealg', 'net.url', 'crypto.tls'],
        main_gen=['bufio'],
        special=gryff_star_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
    # hashicorp raft (notes/hraft-plain-plan.md; until 2026-12-01 the kit etc/dsv/hraft.py): its own part
    # `Hraft/` (etc/goose.py's project hraft)
    Part(
        name='hraft', root='Hraft',
        pkgs=[HRAFT, f'{HRAFT}.examples.snapstore', f'{HRAFT}.examples.hraftnet.rpctransport',
              f'{HRAFT}.examples.hraftnet.service', f'{HRAFT}.examples.hraftnet',
              # hraft_robust: the durable stores and the restartable server machine
              f'{HRAFT}.examples.hraftnet.disk', _DURABLE, f'{HRAFT}.examples.hraftnet.rserver',
              # #68 H1: the antithesis checker; H2: the traced deployment
              f'{HRAFT}.examples.antithesis.check',
              f'{HRAFT}.examples.antithesis.tracer', f'{HRAFT}.examples.antithesis.collector',
              f'{HRAFT}.examples.antithesis'],
        # the machines' package tables (every machine runs `hraftnet`'s, `rserver`'s or `antithesis`'s
        # initializer, then its entry point over the deployment value)
        programs={f'{HRAFT}.examples.hraftnet':
                  f'Proof/{HRAFT.replace(".", "/")}/examples/hraftnet/PkgTable.lean',
                  f'{HRAFT}.examples.hraftnet.rserver':
                  f'Proof/{HRAFT.replace(".", "/")}/examples/hraftnet/rserver/PkgTable.lean',
                  f'{HRAFT}.examples.antithesis':
                  f'Proof/{HRAFT.replace(".", "/")}/examples/antithesis/PkgTable.lean'},
        # the main tree's packages net/http's closure needs (as craq's), and the bodied durable's
        # imports that os does not import
        main=['bufio', 'path', 'internal.bytealg', 'net.url', 'crypto.tls',
              'internal.filepathlite', 'path.filepath'],
        main_gen=['bufio'],
        own=(_DURABLE,),
        special=hraft_special,
        where="etc/gen-init.py's PLAIN_PARTS",
    ),
]


# (2026-12-01, mit-pdos/etcd-grove#76) gods (project gods: the model with its bodies) and os/signal
# (project dist-std), the main tree's, for swiftpaxos's part and the kits epaxos (gods) and rabia
# (os/signal): roots, so that their `Init.lean` are the main tree's (the kits' `MAIN_GEN` and the
# parts' `main_gen` share them). (encoding/gob is a root too since 2026-12-15, below; until then its
# `wp_initialize'` was a hand-written trust-boundary axiom, the parts' `hyp_inits`.) `GODS` is defined
# above, before `PLAIN_PARTS`.
ROOTS += GODS + ['os.signal']
# os/signal (dsv-retire-1-inits, 2026-11-25; until 2026-12-01 kit rabia's): the zero-valued
# `handlers`, `watchSignalLoopOnce`, `watchSignalLoop`, and `init.0` (`watchSignalLoop = loop`)
SPECIAL['os.signal'] = dict(
    doc='''Its fact is `True`. Its initializer allocates `handlers`, `watchSignalLoopOnce` and
`watchSignalLoop` (zero values), initializes its imports `os` and `sync`, and runs its `init`, which
stores the function value `loop` (not called) in `watchSignalLoop`.''',
    alloc_types={'handlers': '_root_.Perennial.os.signal.«struct#c69a5a71»',
                 'watchSignalLoopOnce': '_root_.Perennial.sync.Once',
                 'watchSignalLoop': 'GoFunc'})


def initpin_cfg(p, tc, inits, why_all, extra=''):
    """(etcd-grove#94, the init-pin batch, 2026-12-15) A names-only package (no import translated, so its
    `initialize'` initializes none) whose `wp_initialize'` was a hand-written trust-boundary axiom over
    its whole initializer, whose conclusion named its `init` functions' table entries (`@! init.«k»`), unpinned:
    now proved, over `opaqueInitsOk` (its names-only `X.init`s, goose's `opaque`s; with a witness) and,
    for each `init` (goose-`trusted`, its model the `opaque` body `init.«k».impl` in `tc`, pinned by its
    `Assumptions`), `init_k_implOk` with its witness. `inits`: `(k, what)`, the Go of each."""
    cfg = dict(opaque_witness=True, doc=f'''Its fact is `True`. It is translated names (and types) only, no import
translated, so its initializer initializes none of its imports; it runs the untranslated initializers of
its variables (`X.init`, `opaque`s of the translation), which the trust-boundary axiom `opaqueInitsOk` says
run without panicking, and its trusted `init` functions, whose models are `opaque` bodies
(`init.«k».impl`, `{tc}`), which the trust-boundary axioms `init_k_implOk` say return.
{why_all}{extra} Until 2026-12-15 the whole initializer was the hand-written trust-boundary axiom
`wp_initialize\'`, whose conclusion named the `init` functions\' table entries, which no class it took
pinned (pin gate, etcd-grove#94).''')
    for k, what in inits:
        opaque_initfn_cfg(cfg, p, what, why_all, x=f'init.«{k}»', tc=tc)
    return cfg


# (etcd-grove#94, the init-pin batch, 2026-12-15) encoding/gob (project dist-std, names and types
# only), the main tree's, for swiftpaxos's and quepaxa's parts: a root, its `Init.lean` generated
# (until then hand-written, its `wp_initialize'` a trust-boundary axiom, the parts' `hyp_inits`)
ROOTS.append('encoding.gob')
SPECIAL['encoding.gob'] = initpin_cfg('encoding.gob', 'TrustedCode/encoding/gob.lean', [
    ('0', '`decode.go:1285`\'s, `decOpTable`\'s `Int`, `Uint`, `Uintptr` entries by the word size'),
    ('1', '`type.go:280`\'s, the predefined wire types\' ids checked and the basic types registered'),
    ('2', '`type.go:940`\'s, `typeInfoMap.Store(typeInfoMapInit)`')],
    '''Go runs them at program start (go1.27.3\'s `encoding/gob`), and every program importing the package
starts (the variables\' initializers build the package\'s predefined wire types and operation tables, the
same at every start, whatever the environment; the `init`s\' checks hold for the same reason, its
`panic`s are unreachable on a 64-bit target), so each returns without panicking; they write only the
package\'s own variables, names-only and not allocated in the model (no proof owns them).''')


# (rabia-plain, 2026-12-01) io/ioutil (project dist-std: names only but `Discard`), the main tree's, for
# rabia's zerolog and quepaxa: a root, so that its `Init.lean` is the main tree's (the parts' `main`
# share it). Until then translated into `Dsverify/` (its configuration kit quepaxa's).
ROOTS.append('io.ioutil')
# (dsv-retire-1-inits) io/ioutil: `var Discard io.Writer = io.Discard`, its only initializer
SPECIAL['io.ioutil'] = dict(
    doc='''Its fact (`Base.lean`): `Discard` holds `io.Discard`'s value `discard{}`, read-only for good (dsv-retire-3,
2026-11-26: zerolog's `New(nil)` reads it; until then `True`). Its initializer allocates `Discard`,
initializes its import `io` and copies `io.Discard` (which io's fact holds, read-only) into `Discard`.''',
    alloc_types={'Discard': 'GoInterface'},
    before={'Discard': ['ihave #IO := _root_.Perennial.io.isInit_access $$ {Hd:io}',
                        'icases IO with ⟨-, -, -, -, -, -, -, -, -, -, #Hiod, -⟩',
                        'wp_auto']},
    finish=['ipersist HDiscard'] + FIN_PRE[:6] + ['try imodintro', 'try iexact HDiscard'])


# (vr-plain, 2026-12-01) `log/slog`, the main tree's (project slog: the model with its bodies), for
# vr's go-vsr; a root, so that its `Init.lean` is the main tree's (vr's `main_gen` shares it)
ROOTS.append('log.slog')
# log/slog (the model, translated with its bodies): its two variables, `DiscardHandler`
# (`discardHandler{}` as a `Handler`) and `defaultLogger` (a new `Logger` over `defaultHandler{}`)
SPECIAL['log.slog'] = dict(
    doc='''Its fact (`pkgState`, `Base.lean`): `DiscardHandler` holds `dhV` and `defaultLogger`
points to a `Logger` whose handler is `defHV`, both read-only for good. Its initializer allocates
the two variables, initializes its imports and runs their translated initializers (a conversion to
`Handler`; a new `Logger`).''',
    alloc_types={'DiscardHandler': 'GoInterface', 'defaultLogger': 'Loc'},
    finish=['try wp_auto', 'ipersist HDiscardHandler', 'ipersist HdefaultLogger',
            'iStructNamed «$r0»', 'ipersist handler'] + FIN_PRE[:6] +
           ['imodintro', 'iunfold _root_.Perennial.log.slog.pkgState', 'iframe HDiscardHandler',
            'iexists _', 'iframe HdefaultLogger handler'],
)


PART_CFG = {}  # a part-configured package -> its part
PART_OWN_CFG = {}  # (part, package) -> the part's configuration of its own translation of a main-tree package
part_special([kit_part(k) for k in DSV_KITS] + PLAIN_PARTS)


# (real start-up, 2026-12-24) the packages of etcd's `main` closure that generate or register gRPC and
# protobuf code: the grpc gateway's (`utilities`, `httprule`, `runtime`), etcd's three `gw` packages, the
# known types, googleapis' `httpbody`/`errdetails`, OpenTelemetry's OTLP messages, golang/protobuf's
# `jsonpb`. Roots until embed's translation imports them (its `imports` excludes them).
_GWU = 'github_com.grpc_ecosystem.grpc_gateway.v2.utilities'
_GWR = 'github_com.grpc_ecosystem.grpc_gateway.v2.runtime'
_OTLP = 'go_opentelemetry_io.proto.otlp'
_OTLPC = f'{_OTLP}.collector.trace.v1'
_GWS = ['go_etcd_io.etcd.api.v3.etcdserverpb.gw',
        'go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw',
        'go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.gw']
ROOTS += [*_GWS, _OTLPC, 'google_golang_org.genproto.googleapis.api.httpbody',
          'google_golang_org.genproto.googleapis.rpc.errdetails', 'github_com.golang.protobuf.jsonpb',
          'github_com.grpc_ecosystem.grpc_gateway.v2.internal.httprule',
          *(f'google_golang_org.protobuf.types.known.{x}' for x in ('emptypb', 'fieldmaskpb', 'wrapperspb'))]
# (real start-up, 2026-12-24) the smaller packages `embed` and `etcdmain` import
ROOTS += ['github_com.spf13.cobra', 'github_com.coreos.go_systemd.v22.daemon', 'github_com.grpc_ecosystem.go_grpc_middleware.v2.interceptors',
          'github_com.tmc.grpc_websocket_proxy.wsproxy', 'go_etcd_io.etcd.client.pkg.v3.srv',
          'go_etcd_io.etcd.client.pkg.v3.tlsutil', 'go_etcd_io.etcd.pkg.v3.debugutil', 'go_etcd_io.etcd.pkg.v3.flags',
          'go_etcd_io.etcd.pkg.v3.osutil', 'go_etcd_io.etcd.server.v3.etcdserver.api.v3client',
          'go_etcd_io.etcd.server.v3.proxy.grpcproxy.adapter', 'go_uber_org.zap.zapgrpc',
          'gopkg_in.natefinch.lumberjack_v2', 'go_etcd_io.etcd.server.v3.embed']

# (real start-up, 2026-12-25) etcd's `server/v3/etcdmain`: `rootCmd` and the help text, and the two `init` functions, which build the
# commands `gateway` and `grpc-proxy` with cobra and pflag (`etcdmain.wp_init_0`, `wp_init_1` of `CommandsLinked.lean`)
_ETCDMAIN = 'go_etcd_io.etcd.server.v3.etcdmain'
ROOTS.append(_ETCDMAIN)


def _sprintf_d(n, x):
    """The steps of `fmt.Sprintf("%d", n)`, whose text is `rx`."""
    return ['wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk go.int #(W64 %d)])' % n, 'isplitr', '· ipureintro; rfl',
            'iintro %%s%s ⟨S%s, -⟩' % (x, x), 'try wp_auto',
            'wp_apply EtcdGrove.fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%d"',
            '    [.dir none _root_.Perennial.fmt.verb_d] _ [interface.mkOk go.int #(W64 %d)] _ _' % n,
            '    (by fmt_encode) (by fmt_fits) (.int _ _ _ _ (.int _) .nil) $$ [$S%s] as %%r%s -' % (x, x), 'try wp_auto']

# the variables of the flags of `gateway start` and of `grpc-proxy start`, in the order of `gatewayVars` and `proxyVars` (`FlagVars.lean`)
_GATEWAY_VARS = ('gatewayListenAddr gatewayDNSCluster gatewayDNSClusterServiceName gatewayInsecureDiscovery '
                 'gatewayCA gatewayEndpoints gatewayRetryDelay ').split()
_PROXY_VARS = ('grpcProxyListenAddr grpcProxyDNSCluster grpcProxyDNSClusterServiceName '
               'grpcProxyMetricsListenAddr grpcProxyInsecureDiscovery grpcProxyEndpoints '
               'grpcProxyEndpointsAutoSyncInterval grpcProxyDialKeepAliveTime grpcProxyDialKeepAliveTimeout '
               'grpcProxyPermitWithoutStream grpcProxyAdvertiseClientURL grpcProxyResolverPrefix '
               'grpcProxyResolverTTL grpcProxyNamespace grpcProxyEnablePprof grpcProxyDataDir '
               'grpcMaxCallSendMsgSize grpcMaxCallRecvMsgSize grpcKeepAliveMinTime grpcKeepAliveInterval '
               'grpcKeepAliveTimeout grpcProxyCert grpcProxyKey grpcProxyCA grpcProxyInsecureSkipTLSVerify '
               'grpcProxyListenCert grpcProxyListenKey grpcProxyListenCA grpcProxyListenCipherSuites '
               'grpcProxyListenAutoTLS grpcProxyListenCRL selfSignedCertValidity grpcProxyListenTLSMinVersion '
               'grpcProxyListenTLSMaxVersion grpcProxyEnableOrdering grpcProxyLeasing grpcProxyEnableLogging '
               'grpcProxyDebug maxConcurrentStreams ').split()


def _init_steps(k, pred, xs):
    """The steps of `init.«k»`, which takes the variables `xs` as `pred` and adds a command to `rootCmd`."""
    hs = ' '.join('H' + x for x in xs)
    out = [f'wp_apply EtcdGrove.etcdmain.wp_init_{k} _ _ $$ [{hs} HrootCmd Hroot] as ⟨HrootCmd, Hroot⟩', f'· isplitl [{hs}]',
           f'  · iunfold EtcdGrove.etcdmain.{pred}']
    for x in xs[:-1]:
        # `proxyVars` keeps this one's value, nil
        out += [f'    isplitl [H{x}]', f'    · iexact H{x}' if x == 'grpcProxyListenCipherSuites' else f'    · iexists _; iexact H{x}']
    return out + [f'    iexists _; iexact H{xs[-1]}', '  · iframe HrootCmd Hroot', 'try wp_auto']


SPECIAL[_ETCDMAIN] = dict(
    doc="""Its fact is `etcdmainInit` (`PkgInit.lean`). Its two `init` functions add the commands `gateway` and `grpc-proxy` to `rootCmd`
(`CommandsLinked.lean`), over cobra's and pflag's bodies.""",
    imports=['Proof.go_etcd_io.etcd.server.v3.etcdmain.CommandsLinked', 'Proof.go_etcd_io.etcd.server.v3.etcdmain.FlagsLine',
             'Proof.go_etcd_io.etcd.server.v3.embed.Link', 'Proof.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__KnownFeatures',
             'Perennial.Proof.sort.Link', 'Proof.strings.Join', 'Proof.fmt.SprintfPure'],
    alloc_types=_ALLOC_ANY, rec_depth=100000, heavy=True,
    before={'ignored': [x.replace('(l := _)', '(l := EtcdGrove.etcdmain.ignoredNames)') for x in slice_lit_steps('ig')], 'rootCmd': slice_lit_steps('sf'),
            'flagsline': ['try wp_auto', 'ihave Hroot := EtcdGrove.cobra.ownCommand_new _ _ ⟨rfl, rfl⟩ rfl rfl rfl $$ «$r0»', 'try wp_auto'] + [
                'wp_apply _root_.Perennial.strconv.wp_Itoa', 'try wp_auto'] + [
                'wp_apply _root_.Perennial.time.Duration.wp_String', 'try wp_auto'] + [
                'wp_apply _root_.Perennial.time.Duration.wp_String', 'try wp_auto'] + [
                'wp_apply EtcdGrove.embed_config.features.wp_NewDefaultServerFeatureGate _ null $$ [] as %gp ⟨%hgp, Hgate⟩',
                '· ileft; ipureintro; rfl',
                'try wp_auto',
                'ihave Hgate := EtcdGrove.etcdmain.gateMaps_of_fresh gp $$ Hgate',
                'wp_apply EtcdGrove.featuregate.featureGate.KnownFeatures.wp_proof _root_.Perennial.fmt.wp_Sprintf _root_.Perennial.sort.wp_Strings gp (DFrac.own 1) _ _ '
                'EtcdGrove.etcdmain.knownLines_len $$ [Hgate] as %ksl %kl ⟨-, Hkl, %hkl⟩',
                '· iframe Hgate',
                'try wp_auto',
                'wp_apply EtcdGrove.strings.Join.wp_proof _root_.Perennial.strings.wp_Join ksl kl _ 200 (EtcdGrove.etcdmain.knownLines_le hkl) (by decide) $$ [$Hkl] as %js -',
                'try wp_auto'] + [
                'wp_apply _root_.Perennial.strconv.wp_FormatBool', 'try wp_auto'] + _sprintf_d(10, 'x3') + _sprintf_d(4, 'x4') + _sprintf_d(31, 'x5')},
    initfn_apply={'init.«0»': _init_steps(0, 'gatewayVars', _GATEWAY_VARS), 'init.«1»': _init_steps(1, 'proxyVars', _PROXY_VARS)},
    finish=[f'ipersist H{x}' for x in ('ignored', 'fallbackFlagExit', 'fallbackFlagProxy', 'dirMember', 'dirProxy', 'dirEmpty')] + ['ipersist Sig'] + FIN_PRE[:6] + [
        'imodintro', 'unfold etcdmainInit EtcdGrove.etcdmain.varsInit EtcdGrove.etcdmain.dirTypesInit', 'iframe #'])


def gw_pattern_steps(p):
    """The steps of `p`'s variables `x = runtime.MustPattern(runtime.NewPattern(1, ops, pool, verb))`, in
    a map: the ops and the pool are read off the translation, `NewPattern`'s check (`patRun`) evaluates."""
    t = read_translation(f'Code/{p.replace(".", "/")}.lean')
    t = t[t.index("noncomputable def initialize'"):]
    lits = []
    for m in re.finditer(r'\(FuncResolve _root_\.Perennial\.[\w.]*runtime\.NewPattern', t):
        b = t[t.rindex('(Let "$a0" (Val #(W64 1))', 0, m.start()):m.start()]
        ops, pool = b[b.index('"$a1"'):b.index('(Let "$a2"')], b[b.index('(Let "$a2"'):b.index('(Let "$a3"')]
        lits.append((re.findall(r'"\$v\d+" \(Val #\((W64 \d+)\)\)', ops),
                     re.findall(r'"\$v\d+" \(Val #\((go!"[^"]*")\)\)', pool)))
    names = re.findall(r'GlobalAlloc (\w+) _root_\.Perennial\.[\w.]*runtime\.Pattern\.ty\)', t)
    assert len(names) == len(lits) > 0 and all(o and c for o, c in lits), (p, len(names), len(lits))
    return {x: ['try wp_auto',
                f'wp_apply (wp_slice_literal (V := w64) [{", ".join(o)}]); isplitr; (· ipureintro; rfl); iintro %so ⟨So, -⟩',
                'try wp_auto',
                f'wp_apply (wp_slice_literal (V := GoString) [{", ".join(c)}]); isplitr; (· ipureintro; rfl); iintro %sc ⟨Sc, -⟩',
                'try wp_auto',
                f'wp_apply (EtcdGrove.gateway.NewPattern.wp_proof _ _ _ [{", ".join(o)}] [{", ".join(c)}] _ _ _ '
                '(Option.some_get (by decide)).symm) $$ [So Sc] as %to %tv -',
                '· iframe So Sc',
                'try wp_auto',
                'wp_apply EtcdGrove.gateway.MustPattern.wp_proof',
                'try wp_auto']
            for x, (o, c) in zip(names, lits)}


def gw_cfg(p, doc, before={}, alloc_types={}):
    t = read_translation(f'Code/{p.replace(".", "/")}.lean')
    pats = gw_pattern_steps(p)
    fwd = re.findall(r'GlobalAlloc (forward_\w+) ', t)
    return dict(
        doc=doc,
        alloc_types={**{x: f'_root_.Perennial.{_GWR}.Pattern' for x in pats}, **{x: 'GoFunc' for x in fwd}, **alloc_types},
        before={**pats, **before},
        imports=[f'Proof.{_GWR}.NewPattern', f'Proof.{_GWR}.MustPattern'])


for _p in _GWS:
    SPECIAL[_p] = gw_cfg(_p, """Its fact is `True`. Its initializer compiles the paths of the services' HTTP
routes (`runtime.MustPattern(runtime.NewPattern(1, ops, pool, ""))`, proved over the gateway's code) and
stores the forwarding functions (`runtime.ForwardResponseMessage`, not called).""")
SPECIAL[_GWS[0]]['rec_depth'] = 100000  # its 43 routes' steps nest too deep for the kernel's default
SPECIAL[_OTLPC] = gw_cfg(_OTLPC, """Its fact is `True`. Its initializer compiles the export route's path (as
etcd's `gw` packages), stores the forwarding function, sets the service descriptor
`TraceService_ServiceDesc` and runs its `init`, whose trusted model does nothing (its `TrustedCode`: the
file descriptor's registration).""",
    before=SPECIAL['google_golang_org.grpc.health.grpc_health_v1']['before'],
    alloc_types={'TraceService_ServiceDesc': 'google_golang_org.grpc.ServiceDesc'})
_OTT = f'{_OTLP}.trace.v1'
SPECIAL[_OTT] = dict(
    doc="""Its fact is `True`. Its initializer allocates the enums' name and value maps, runs their
translated initializers (map literals) and its `init`, whose trusted model does nothing (its `TrustedCode`:
the file descriptor's registration).""",
    alloc_types={f'{e}_{k}': 'Loc' for e in ('SpanFlags', 'Span_SpanKind', 'Status_StatusCode') for k in ('name', 'value')},
    before={x: s for e, n in (('SpanFlags', 4), ('Span_SpanKind', 6), ('Status_StatusCode', 3)) for x, s in (
        (f'{e}_name', map_lit_steps('Hn', 'w32', 'GoString', 'go.int32', 'go.string', n)),
        (f'{e}_value', map_lit_steps('Hv', 'GoString', 'w32', 'go.string', 'go.int32', n)))})
SPECIAL['github_com.golang.protobuf.jsonpb'] = dict(
    doc="""Its fact is `True`. Its initializer allocates `nonFinite` and runs its translated initializer,
a map literal over `math.NaN` and `math.Inf`.""",
    alloc_types={'nonFinite': 'Loc'},
    before={'nonFinite': ['try wp_auto', 'wp_apply _root_.Perennial.math.wp_NaN',
                          'wp_apply _root_.Perennial.math.wp_Inf as %y1 -',
                          'wp_apply _root_.Perennial.math.wp_Inf as %y2 -',
                          *map_lit_steps('Hnf', 'GoString', 'w64', 'go.string', 'go.float64', 3)]},
    imports=['Perennial.Proof.math.Link'])
_GWK = [('go.string', 24), ('go.bool', 1), ('go.float64', 14), ('go.float32', 13), ('go.int64', 6),
        ('go.int32', 5), ('go.uint64', 11), ('go.uint32', 10), ('(go.GoType.SliceType go.byte)', 23)]
SPECIAL[_GWR] = newvars_cfg(dict(
    doc="""Its fact is `True`. Its initializer allocates its variables and runs their translated initializers:
`DefaultContextTimeout`, `malformedHTTPHeaders` (a map literal), `convFromType` (a map from kinds to the
conversion functions' `reflect.ValueOf`), the two errors, `currentQueryParser` and `defaultMarshaler` (a literal of
literals of constants). Goose `[[skip]]`s the others (`runtime.toml` says why).""",
    alloc_types={'DefaultContextTimeout': 'w64', 'malformedHTTPHeaders': 'Loc', 'convFromType': 'Loc',
                 'currentQueryParser': 'GoInterface', 'defaultMarshaler': 'Loc'},
    before={'malformedHTTPHeaders': map_lit_steps('Hmh', 'GoString', 'Unit', 'go.string', '(go.GoType.StructType [])', 1),
            'convFromType': ['try wp_auto']
                + [f'wp_apply (_root_.Perennial.reflect.wp_ValueOf.1 (t := go.GoType.FunctionType (go.signature.Signature [go.string] false [{t}, go.error])) '
                   f'(u := go.GoType.FunctionType (go.signature.Signature [go.string] false [{t}, go.error])) 19 1 _ rfl ((_root_.Perennial.reflect.directIfaceN_of_kind 0 (rfl : go.kindOf (go.GoType.FunctionType (go.signature.Signature [go.string] false [{t}, go.error])) = some 19) (by decide) (by decide)).trans (by decide)))' for t, _ in _GWK]
                + map_lit_steps('Hcv', 'w64', '_root_.Perennial.reflect.Value', '_root_.Perennial.reflect.Kind.ty',
                                '_root_.Perennial.reflect.Value.ty', 9),
            'currentQueryParser': ['try wp_auto', 'repeat (wp_alloc_anon; try wp_auto)'],
            'defaultMarshaler': ['try wp_auto']},
    imports=['Perennial.Proof.reflect.Link']), ['ErrNotMatch', 'ErrInvalidPattern'])

# (real start-up, 2026-12-24) compress/flate, whose `NewReader` websocket's `flateReaderPool` names
SPECIAL['compress.flate'] = newvars_cfg(dict(
    doc=_START_DOC + """: `levels` and
`codegenOrder` (slice literals), the array literals of its code tables, `errWriterClosed`, and three `sync.OnceValue`s
of functions that are not called.""",
    before={'levels': slice_lit_steps('lv'), 'codegenOrder': slice_lit_steps('cg'),
            'huffOffset': FLIT_STEPS + ['wp_apply _root_.Perennial.sync.wp_OnceValue as %ho -', 'try wp_auto'],
            'fixedLiteralEncoding': ['try wp_auto', 'wp_apply _root_.Perennial.sync.wp_OnceValue as %fl -', 'try wp_auto'],
            'fixedOffsetEncoding': ['try wp_auto', 'wp_apply _root_.Perennial.sync.wp_OnceValue as %fo -', 'try wp_auto']},
    rec_depth=100000, heavy=True), ['errWriterClosed'])
SPECIAL['compress.flate']['alloc_types'] = _ALLOC_ANY
# (real start-up, 2026-12-24) the packages `runtime`'s `defaultMarshaler` needs: protojson's options' types
_PB = 'google_golang_org.protobuf'
SPECIAL[f'{_PB}.internal.errors'] = newvars_cfg(dict(
    doc=_START_DOC + """: `Error = errors.New("protobuf error")`.
`prefix` (`errors.go:26`) is a goose `[[skip]]`."""), ['Error'])
SPECIAL[f'{_PB}.reflect.protoregistry'] = dict(
    doc=_START_DOC + """: the string `conflictPolicy`, the
function value `ignoreConflict` (built, not called), the two empty registries `GlobalFiles` and `GlobalTypes`, and
`NotFound = errors.New("not found")` of protobuf's `internal/errors`, whose real code is proved.""",
    alloc_types=_ALLOC_ANY,
    before={'ignoreConflict': ['try wp_auto'],
            'NotFound': ['try wp_auto',
                         f'wp_apply (EtcdGrove.pberrors.New.wp_proof EtcdGrove.pberrors.format.wp_proof '
                         'go!"not found" [.lit go!"not found"] (by fmt_encode) (by fmt_fits) (by fmt_noquote)) as %xnf -',
                         'try wp_auto']},
    imports=[f'Proof.{_PB}.internal.errors.New', f'Proof.{_PB}.internal.errors.format'])
# (2026-12-28) `X`, which the generated `String()`s load
SPECIAL[f'{_PB}.runtime.protoimpl'] = dict(
    doc='''Its fact (`Proof/google_golang_org/protobuf/PkgInit.lean`): the address of `X` (an `impl.Export`, which
has no field) is not `nil`. Its initializer allocates it (the allocation gives its points-to, hence the
address) and initializes its imports.''',
    alloc_types={'X': 'google_golang_org.protobuf.internal.impl.Export'},
    finish=['ihave %Hnn := typedPointsto_not_null _ _ _ $$ HX'] + FIN_PRE[:6],
)
SPECIAL[f'{_PB}.encoding.protojson'] = newvars_cfg(dict(
    doc=_START_DOC + """: two `fmt.Errorf`s of
constant texts. `typeFieldDesc` (`encode.go:179`) is a goose `[[skip]]`."""),
    ['errEmptyObject', 'errMissingType'], errorf={'errEmptyObject': 'empty object',
                                                  'errMissingType': 'missing "@type" field'})


def part_raw(k, base, ext=None):
    """Part `k`'s generated files (paths under its root, imports not yet redirected), and the
    package directory -> hypothesis packages map of `part_hyp_fix`. `base`: the main tree's
    (`inv`, `inst`), and the inventory and instances of `Net/` and of the part's root. `ext`: the
    dict its registrations go to (default a new one)."""
    global inv, inst, CFG_OVERRIDE, RAFT_INIT, pkginfo_imports, EXT_RECORD, EXT_LOCAL_MOD
    main_inv, main_inst, net_inv, net_inst, part_inv, part_inst = base
    root, pkgs, programs = k.root, k.pkgs, k.programs
    hyp = list(k.hyp_inits)
    hyp_imports = k.hyp_imports
    # (a dict: per package, `'all'` for a package it does not list)
    hyp_mode = (lambda q: hyp_imports.get(q, 'all')) if isinstance(hyp_imports, dict) \
        else (lambda q: hyp_imports)
    hyp_none = [q for q in hyp if hyp_mode(q) == 'none']
    main = list(k.main)
    main_gen = list(k.main_gen)
    own = set(k.own)
    saved = inv, inst, CFG_OVERRIDE, RAFT_INIT, pkginfo_imports, set(PERENNIAL_HERE)
    saved_ext = EXT_RECORD, EXT_LOCAL_MOD
    saved_pi = pkginfo_imports
    try:
        EXT_RECORD, EXT_LOCAL_MOD = ({} if ext is None else ext), 'Proof.runtime.PkgInitDsv'

        CFG_OVERRIDE = NET_SPECIAL
        RAFT_INIT = RAFT_INIT - set(main)  # a `main` package's `Init` is the part's
        if hyp_none:
            # a hypothesis package's imports, as its `GetIsPkgInitWf` sees them: none (its
            # `Init.lean`), so the programs' tables stop there
            pkginfo_imports = lambda q: [] if q in hyp_none else saved_pi(q)
        inv, inst = dict(net_inv), dict(net_inst)
        _PART_KEEP.append(inv)  # (`split`'s cache is keyed by `id(inv)`)
        for p in NET_MAIN:
            inv[p] = main_inv[p]
            if p in main_inst:  # (runtime's instance is Perennial's)
                inst[p] = main_inst[p]
        # the main tree's packages `main` (always the main tree's inventory), and those of their
        # imports that `Net/` lacks
        st, seen = list(main), set()
        while st:
            p = st.pop()
            if p in seen or p not in main_inv or (p not in main and (p in inv or p in inst)):
                continue
            seen.add(p)
            inv[p] = main_inv[p]
            if p in main_inst:
                inst[p] = main_inst[p]
            st += main_inv[p]['imports']
        # (grpc-model, 2026-12-02) an import that has an instance here but no inventory entry (e.g.
        # `path`, which the main tree's `net/url` imports since grpc translates its call path): its
        # entry, so that `closure` can follow it
        _miss = [q for d in list(inv.values()) for q in d['imports'] if q not in inv and q in main_inv]
        while _miss:
            for q in _miss:
                inv[q] = main_inv[q]
            _miss = [q for d in list(inv.values()) for q in d['imports'] if q not in inv and q in main_inv]
        for q, d in part_inv.items():
            if not d['perennial']:
                inv[q] = d
        # the packages whose `wp_initialize'` is a hypothesis (`<root>/Proof/<pkg>/Init.lean`'s
        # class `InitHyp`): external here, their imports as `hyp_imports` says
        for q in hyp:
            inv[q] = dict(inv[q], perennial=True)
            if hyp_mode(q) == 'none':
                inv[q]['imports'] = []
            elif hyp_mode(q) == 'known':
                inv[q]['imports'] = [i for i in inv[q]['imports'] if i in inv]
        # (dsv-fix2, 2026-11-25) net/rpc's and net/http's models, when not a hypothesis of the
        # part: external, their `wp_initialize'` `Net/`'s proofs (`NET_HAND_INITS`), as in
        # `Net/`'s programs
        netax = [q for q in NET_EXT_INITS if q not in hyp and q in inv]
        for q in netax:
            inv[q] = dict(inv[q], perennial=True)
        INIT_MODULE_OVERRIDE.update({q: m for q, m in NET_LINKED_INITS.items() if q in netax})
        PERENNIAL_HERE.difference_update(hyp + netax)
        gen_pkgs = [p for p in pkgs if os.path.exists(f'{root}/Code/{dirof(p)}.lean')] + main_gen
        gen_pkgs = [p for p in dict.fromkeys(gen_pkgs) if p not in hyp and p not in netax]
        need = {dirof(p): [q for q in hyp if q in closure(p)] for p in pkgs + main_gen if p in inv}
        inst.update(part_inst)
        chyp = k.init_class_hyps
        raw = [(f'{root}/{path}', part_class_hyps(path, txt, [c for q, c in chyp.items() if q in closure(p)]))
               for p in gen_pkgs
               for path, txt in gen(p, PART_OWN_CFG[(k.name, p)] if (k.name, p) in PART_OWN_CFG
                                    else None if p in own and PART_CFG.get(p) != k.name
                                    else SPECIAL.get(p))]
        for p, path in programs.items():
            path, txt = gen_table(p, path)
            raw.append((f'{root}/{path}', txt))
        # the axiom packages' `wp_initialize'`: `Net/`'s hand-written `Init.lean`
        for q in netax:
            raw = [(path, txt.replace(f'public import Perennial.Proof.{q}.Link\n',
                                      f'public import Net.Proof.{q}.Init\n')) for path, txt in raw]
    finally:
        INIT_MODULE_OVERRIDE.clear()
        inv, inst, CFG_OVERRIDE, RAFT_INIT, pkginfo_imports, here = saved
        EXT_RECORD, EXT_LOCAL_MOD = saved_ext
        PERENNIAL_HERE.clear()
        PERENNIAL_HERE.update(here)
    return raw, need


_PART_KEEP = []


def part_inits(main_txt, root, parts, always_ext=False):
    """The `Init.lean` files and the programs' `PkgTable.lean` of the parts `parts`, all at `root`
    (but those that are the main tree's, `shared_inits`; after `net_inits`), and their registrations
    (`<root>/Proof/runtime/PkgInitDsv.lean`, when they have any or `always_ext`); and the paths of
    the shared ones."""
    base = (inv, inst, inventory(f'{NET_ROOT}/Code'), instances(f'{NET_ROOT}/Proof/'),
            inventory(f'{root}/Code'), instances(f'{root}/Proof/'))
    ext = {}
    raw, need, by = [], {}, {}
    for k in parts:
        assert k.root == root, (k.name, k.root, root)
        r, n = part_raw(k, base, ext)
        for path, txt in r:
            if path in by:
                if by[path][1] != txt:
                    sys.exit(f'gen-init: parts {by[path][0]} and {k.name} generate {path} differently')
                continue
            by[path] = (k.name, txt)
            raw.append((path, txt))
            need[path] = n
    gen_paths = {path for path, _ in raw} | {f'{root}/Proof/runtime/PkgInitDsv.lean'}

    def part_has(f, shared):
        g = f'{root}/{f}'
        if g in gen_paths:
            return g not in shared
        return os.path.exists(g)

    def hyp(path):
        return need[path].get(os.path.dirname(path)[len(f'{root}/Proof/'):], [])
    def resolve(txt, shared):
        def imp(m):
            x = m.group(2)
            f = x.replace('.', '/') + '.lean'
            if part_has(f, shared):
                x = f'{root}.{x}'
            elif net_has(f):
                x = f'{NET_ROOT}.{x}'
            return m.group(1) + x
        return re.sub(IMPORT_RE, imp, txt)
    shared = shared_inits([(p, t) for p, t in raw if not hyp(p)], main_txt, resolve)
    outs = [(path, part_hyp_fix(root, path, resolve(txt, shared), need[path]))
            for path, txt in raw if path not in shared]
    if always_ext or ext:
        outs.append(ext_local(f'{root}/Proof/runtime/PkgInitDsv.lean', EXT_DSV_DOC, ext))
    return outs, sorted(shared)


def dsv_inits(main_txt):
    """`Dsverify/`'s generated files (`part_inits` of every kit, with the part's registrations
    module `PkgInitDsv.lean` always), and the stale ones."""
    kits = [kit_part(k) for k in DSV_KITS if k.KIT not in LEFT_KITS]
    if not kits:
        return [], []  # (a challenge that ships no kit: nothing of `Dsverify/` is generated)
    return part_inits(main_txt, DSV_ROOT, kits, always_ext=True)


def main(argv):
    check = '--check' in argv
    pkgs = [a for a in argv if not a.startswith('--')] or packages()
    bad = []
    outs = [o for p in pkgs for o in gen(p, SPECIAL.get(p))]
    full = not [a for a in argv if not a.startswith('--')]
    stale = []
    if full:
        outs += [gen_table(p, path) for p, path in PROGRAMS.items()]
        outs.append(gen_table(DIST_SERVER, f'Proof/{dirof(DIST_SERVER)}/MainPkgTable.lean',
                              also=('go_etcd_io.etcd.server.v3.etcdmain', DIST_SERVER + '.withMain', WITH_MAIN_DOC)))
        outs += [dag_closures()] + dag_init() + [
                 gen_closures('', TC_PKG, TC_CLOSURES, 'etcdraftInit', 'TC_CLOSURES')]
        outs += tla_outs()
        outs += wt_inits()
        main_txt = dict(outs)
        o, st = net_inits(main_txt)
        outs += o
        stale += st
        outs += kvraft_inits()
        o, st = dsv_inits(main_txt)
        outs += o
        stale += st
        for part in PLAIN_PARTS:
            if part.name in LEFT_PARTS:
                continue
            o, st = part_inits(main_txt, part.root, [part])
            outs += o
            stale += st
        # (after every tree's generation: the registrations are those the generated files name)
        outs += gen_ext()
    # the extensions the imported results need (`etc/link_exts.py`: errors' initializer steps
    # `reflectExt`, so an initializer proof that runs it takes `[HasExt reflectExt]`)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import link_exts  # noqa: E402
    # (the initializer proofs only: a package table's definitions would take the binder too)
    outs = [(path, txt if path.endswith(('PkgTable.lean', 'BootTable.lean')) else
             link_exts.add_ext_binders(txt, '.', os.environ.get('PERENNIAL_DIR', '.lake/packages/perennial')))
            for path, txt in outs]
    outs += [part_copy(path, txt, root) for root, (inits, _) in PARTS.items()
             for path, txt in outs if path in part_paths(inits)]
    if '--list' in argv:
        for path, _ in outs:
            print(path)
        return
    # an exported challenge's left-out generated files (the module docstring): skipped while absent
    if _CHALLENGE:
        left = set(re.findall(r'(?m)^left-gen-init: (\S+)$', _CHALLENGE))
        outs = [(path, txt) for path, txt in outs if not (path in left and not os.path.exists(path))]
    # the files of the parts' that are now the main tree's (`shared_inits`), and the parts' former
    # copies of `PkgInitExt` (L1, 2026-11-24): stale, to delete
    if full:
        stale += [f'{r}/Proof/runtime/PkgInitExt.lean' for r in (NET_ROOT, KVRAFT_ROOT, *PARTS)]
    for path in stale:
        if os.path.exists(path):
            if check:
                bad.append(path)
            print(f'gen-init: stale (delete it: git rm {path})', file=sys.stderr)
    for path, txt in outs:
        old = open(path).read() if os.path.exists(path) else None
        if old == txt:
            continue
        if (LEFT_KITS or LEFT_PARTS) and path in EXT_PATHS and old is not None and \
                set(txt.splitlines()) <= set(old.splitlines()):
            # a challenge's registrations module: the left-out examples' registrations stay (the shipped
            # examples' files name a subset of them)
            continue
        if check:
            bad.append(path)
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            open(path, 'w').write(txt)
            print('wrote', path)
    if check:
        for b in bad:
            print('gen-init: differs from the generated:', b)
        if bad:
            sys.exit(1)
        print(f'gen-init: {len(pkgs)} files up to date')


if __name__ == '__main__':
    main(sys.argv[1:])
