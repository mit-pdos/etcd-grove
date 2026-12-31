/-
Lean-first (no Rocq counterpart).

Package initialization instances for `k8s.io/apiserver/pkg/storage/etcd3` (the Kubernetes etcd3
store, `notes/k8s-etcd3-plan.md`), `k8s.io/apiserver/pkg/storage` and the packages they import
that have none yet (in import order): `isPkgInit` of a package includes `isPkgInit` of everything it imports, so
every one needs an instance. The k8s, otel, grpc and klog packages are translated with bodies
(`storage/etcd3`, `storage`) or names- or types-only (`Code/k8s_io/**.toml`, project
`k8s-apiserver` of `etc/goose.py`); the standard-library `encoding/base64`, `encoding/json`,
`iter` and `path` are not translated by Perennial (`notes/perennial-changes.md`; `encoding/base64`'s instance is in its own `Base.lean`). Every fact is
`True` but `etcd3`'s own (the compactor registry, `registryFact`, `RegistryDefs.lean`), the store's metrics package's (`metricsInit`: `ErrTransactionConflict`, which
`txnError` returns for a failed comparison, holds `errors.New("transaction conflict")`) and `util/feature`'s
(`featureInit`: its two variables hold one gate) and `features`' (`featuresInit`, sweep repairs 1,
B5: the gate, its features registered, with `Enabled`'s and `Set(false)`'s specs,
`k8sfeature.featureGateOk`; the gate is names-only, `component-base/featuregate`) and
`storage/feature`'s (`checkerInit`: `CheckClient` on `DefaultFeatureSupportChecker`'s checker,
which `etcd3.New` calls, returns; names-only, it starts goroutines that poll each endpoint's
`Status`, reads; stated as the call's own WP, the variable's load included, since the interface
type is axiomatized: its methods name `storage.Feature`, an alias, Goose's gap G1 of
`notes/k8s-etcd3-goose.md`) and `storage`'s (`storageInit`: `RequestWatchProgress` and
`tooLargeResourceVersionCauseMsg`, `NewTooLargeResourceVersionError`'s, hold strings, and `Everything`,
which `createWatchChan` reads, a predicate with no shard selector and the selectors of
`labels.Everything()` and `fields.Everything()`, whose `Empty()` is `true`: `everythingOk`) and
apimachinery's `util/validation/field`'s (`fieldInit`, 2026-11-19: `omitValue`'s address is not
`nil`, for `(*Error).ErrorBody`'s load of it) and `labels`' (`labelsInit`, #25: its shared selectors,
read-only, for `Everything` and `MatchesNothing`). As in the cache's `Base.lean`, these
are assumptions about package initialization only once an `Init.lean` proves a package's
`wp_initialize'` from them (none does yet: the packages are not in `etc/gen-init.py`'s `ROOTS`).
-/
module

public import Proof.encoding.csv.Base
public import GeneratedProof.k8s_io.apiserver.pkg.storage.etcd3
public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Base
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Perennial.Proof.strings.Base
public import Proof.go_etcd_io.raft.v3.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.encoding.base64.Base
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.RegistryDefs
public import Proof.k8s_io.apiserver.pkg.util.feature.Gate
public import Perennial.Proof.context.Base
public import Proof.math.rand.Base
public import Proof.path.PkgInit
public import Proof.flag.PkgInit
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.bytes.BufferBasics
public import Perennial.Proof.sync.PoolDefs
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.strconv.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

namespace EtcdGrove.apierrors
variable [GooseExts]

/-- `errors.go:49-67`'s `knownReasons` (`StatusReasonUnknown`, `""`, is commented out there), in the
map literal's order. -/
def knownReasons : List GoString :=
  [go!"Unauthorized", go!"Forbidden", go!"NotFound", go!"AlreadyExists", go!"Conflict",
   go!"Gone", go!"Invalid", go!"ServerTimeout", go!"StorageReadError", go!"Timeout",
   go!"TooManyRequests", go!"BadRequest", go!"MethodNotAllowed", go!"NotAcceptable",
   go!"RequestEntityTooLarge", go!"UnsupportedMediaType", go!"InternalError", go!"Expired",
   go!"ServiceUnavailable"]

/-- The map `knownReasons` holds: its literal's entries inserted in order (prove-k8s2). Irreducible,
so that the proof automation does not compute lookups in it; `knownReasonsMap_lookup` states them. -/
@[irreducible] def knownReasonsMap : GMap GoString Unit :=
  knownReasons.foldl (fun m r => <[r := ()]> m) ∅

end EtcdGrove.apierrors

namespace k8s_io.apiserver.pkg.storage.etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The store's metrics package's fact: `ErrTransactionConflict` holds the error
`errors.New("transaction conflict")` (`metrics.go:42` at the apiserver pin `9c4ec15b8038`), for
good: a `*errorString` whose `Error()` returns that message. (Premise fixes 3, 2026-11-10: it was
some error; `txnError`'s result must be one grpc's `status` accepts, `statusErrOk`, for
`metrics.RecordEtcdRequest`.) -/
abbrev metricsInit : IProp GF :=
  EtcdGrove.errorsNewVar k8s_io.apiserver.pkg.storage.etcd3.metrics.ErrTransactionConflict
    go!"transaction conflict"

/-- `util/validation/field`'s fact (2026-11-19): the variable `omitValue` (of the field-less struct
type `OmitValueType`, whose points-to is otherwise empty) has an address that is not `nil`, as
every allocated variable's: what `(*Error).ErrorBody`'s load of it, in its comparison
`e.BadValue == omitValue`, needs (`field/ErrorMethods.lean`). -/
abbrev fieldInit : IProp GF :=
  iprop(⌜globalAddr k8s_io.apimachinery.pkg.util.validation.field.omitValue ≠ null⌝)

/-- apimachinery's `labels`' fact (#25, 2026-11-21): its shared selectors, read-only for good (Go never
writes the unexported variables after their initializers, `selector.go:93`, `:115`):
`sharedEverythingSelector` holds `internalSelector{}` (an empty slice literal: length and capacity
`0`), which `Everything` returns, and `sharedNothingSelector` a `nothingSelector`, which
`MatchesNothing` compares with. -/
def labelsInit : IProp GF :=
  iprop((∃ p : Loc, globalAddr k8s_io.apimachinery.pkg.labels.sharedEverythingSelector ↦□
      interface.mkOk k8s_io.apimachinery.pkg.labels.internalSelector.ty #(slice.mk p (W64 0) (W64 0))) ∗
    (∃ v : val, globalAddr k8s_io.apimachinery.pkg.labels.sharedNothingSelector ↦□
      interface.mkOk k8s_io.apimachinery.pkg.labels.nothingSelector.ty v))

instance labelsInit_persistent : Persistent (labelsInit (GF := GF)) := by
  unfold labelsInit; infer_instance

/-- apimachinery's `util/wait`'s fact (#102, 2026-12-23): `jitterRand` holds `math/rand`'s `Float64`, read-only
for good (Go never writes the unexported variable after its initializer, but in its own test): what `Jitter` calls. -/
def waitInit : IProp GF :=
  iprop(globalAddr k8s_io.apimachinery.pkg.util.wait.jitterRand ↦□ (functions _root_.Perennial.math.rand.Float64 [] : GoFunc))

instance waitInit_persistent : Persistent (waitInit (GF := GF)) := by
  unfold waitInit; infer_instance

/-- `util/feature`'s fact: `DefaultMutableFeatureGate` and `DefaultFeatureGate` hold the same
feature gate, a `*featureGate` (`featuregate.NewFeatureGate()`'s, `feature_gate.go:352-355`; the dynamic
type since etcd-grove#94 dyn, 2026-12-15, so that `features`' registration axiom is about that type's
pinned methods), for good (Go never writes the variables after). (Sweep repairs 1, B5: until then
`DefaultFeatureGate`'s `Enabled` answered any `bool` for any feature, false of an unregistered one;
the gate's specs are now `features`' fact, `featuresInit`.) -/
abbrev featureInit : IProp GF :=
  iprop(∃ g : GoInterfaceOk,
    ⌜g.ty = go.GoType.PointerType k8s_io.component_base.featuregate.featureGate.ty⌝ ∗
    globalAddr k8s_io.apiserver.pkg.util.feature.DefaultMutableFeatureGate ↦□ GoInterface.ok g ∗
    globalAddr k8s_io.apiserver.pkg.util.feature.DefaultFeatureGate ↦□ GoInterface.ok g)

/-- `features`' fact (sweep repairs 1, B5): once its `init` registered its features with the
default gate, `DefaultFeatureGate` holds a gate with the specs of `k8sfeature.featureGateOk`
(`Enabled` of the queried features, `Set` of one to its `k8sSetValue`). -/
abbrev featuresInit : IProp GF :=
  iprop(∃ g : GoInterfaceOk,
    globalAddr k8s_io.apiserver.pkg.util.feature.DefaultFeatureGate ↦□ GoInterface.ok g ∗
    EtcdGrove.k8sfeature.featureGateOk g)

/-- **What `CheckClient` needs of its arguments** (sweep repairs 1, B5; revised after etcd-grove-81's
attack, `/shared/tmp/81-b5-attack`): `cl` a `*kubernetes.Client` whose embedded `*clientv3.Client` `c'`
holds, read-only, exactly the fields `CheckClient` relies on: the non-nil context `ctx` (`c.Ctx()`,
which the per-endpoint goroutines wait on), the embedded `Maintenance`, a non-nil `*maintenance`
(the goroutines call its `Status`), and the endpoints mutex `epMu`, non-nil (`Endpoints()` locks it).
Read-only (`↦□`): no party can write them afterwards, so a struct copy or an owner that later sets
`Maintenance` to nil cannot meet the guard (the attack's `maintnil` and `copy` cases, whose
`CheckClient` crashes). A nil client, a typed-nil one, or a zero `clientv3.Client` does not meet it
either (`notes/axiom-review/k8s-featureinit.md`). And (#102, 2026-12-25) `c'` dials with no proxy and no TLS (`clientDialsDirect`):
each `Status` makes a new gRPC connection to its endpoint (`Client.Dial`), which behind a proxy starts with `CONNECT`, and
with TLS with a ClientHello (`grpcCliPI_first`). Producer: `New`'s client (`isNewClient_ctxOk`). -/
def checkClientOk (ctx cl : val) : IProp GF :=
  iprop(∃ (kc c' mp mu : Loc) (h cx : GoInterface),
    ⌜cl = #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kubernetes.Client.ty) #kc) ∧
      ctx = #cx ∧ cx ≠ GoInterface.nil ∧ mp ≠ null ∧ mu ≠ null⌝ ∗
    kc ↦□ go_etcd_io.etcd.client.v3.kubernetes.Client.mk c' h ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"ctx" c' ↦□ cx ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Maintenance" c' ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp : GoInterface) ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"epMu" c' ↦□ mu ∗
    EtcdGrove.clientDialsDirect c')

/-- `storage/feature`'s fact: `CheckClient` on `DefaultFeatureSupportChecker`'s checker returns,
for a constructed client and its context (`checkClientOk`; see the file header) and any feature (a
`storage.Feature`, a string). (Sweep repairs 1, B5: until then for any arguments, false of a nil
client. etcd-grove#94 N9b, 2026-12-15: until then the feature was any `val`, a panic value `PanicV p`
included, whose call panics (`wp_unwind`): the fact claimed `▷ Φ #()` of a call that returns
`PanicV p`, false in every instance; `notes/axiom-review/pinN9b-k8s.md`.) Since N9b a theorem
(`storagefeature.checkerInit_of_pin`), no longer the init axiom's post. -/
abbrev checkerInit : IProp GF :=
  iprop(□ ∀ (ctx cl : val) (f : GoString) (Φ : val → IProp GF), checkClientOk ctx cl -∗ ▷ Φ #() -∗
    WP (App (App (App (App (Val (GoInstruction (MethodResolve
        k8s_io.apiserver.pkg.storage.feature.FeatureSupportChecker.ty go!"CheckClient")))
        (App (Val (GoInstruction (GoLoad k8s_io.apiserver.pkg.storage.feature.FeatureSupportChecker.ty)))
          (Val #(globalAddr k8s_io.apiserver.pkg.storage.feature.DefaultFeatureSupportChecker))))
        (Val ctx)) (Val cl)) (Val #f)) {{ Φ }})

/-- **`storage.Everything`'s value** (persistent): no shard selector, and a label and a field selector
whose `Empty()` is `true` (`labels.Everything()`, `fields.Everything()`; k8s 7f-5b H2). -/
def everythingOk (p : k8s_io.apiserver.pkg.storage.SelectionPredicate) : IProp GF :=
  iprop(⌜p.ShardSelector' = GoInterface.nil⌝ ∗
    (∃ i : GoInterfaceOk, ⌜p.Label' = interface.ok i⌝ ∗
      {{ True }} (App (Val #(methods i.ty go!"Empty" i.v)) (Val #())) {{ RET #true; True }}) ∗
    (∃ i : GoInterfaceOk, ⌜p.Field' = interface.ok i⌝ ∗
      {{ True }} (App (Val #(methods i.ty go!"Empty" i.v)) (Val #())) {{ RET #true; True }}))

instance everythingOk_persistent (p : k8s_io.apiserver.pkg.storage.SelectionPredicate) :
    Persistent (everythingOk (GF := GF) p) := by
  unfold everythingOk; infer_instance

/-- `storage`'s fact: `RequestWatchProgress` and `tooLargeResourceVersionCauseMsg` hold strings, and
`Everything` holds a predicate `everythingOk` (see the file header). -/
abbrev storageInit : IProp GF :=
  iprop(∃ (rw tl : GoString) (p : k8s_io.apiserver.pkg.storage.SelectionPredicate),
    globalAddr k8s_io.apiserver.pkg.storage.RequestWatchProgress ↦□ rw ∗
    globalAddr k8s_io.apiserver.pkg.storage.tooLargeResourceVersionCauseMsg ↦□ tl ∗
    globalAddr k8s_io.apiserver.pkg.storage.Everything ↦□ p ∗ everythingOk p)

instance k8s_io_apimachinery_pkg_runtime_schema_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.runtime.schema :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_runtime_schema_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.runtime.schema :=
  build_get_is_pkg_init_wf

/-- **logr's fact** (2026-12-28): `runtimeInfo`, what `New` hands to a sink's `Init`, is
`RuntimeInfo{CallDepth: 1}`, read-only for good (`logr.go:419`: "It must not be changed at run time"). -/
def logrInit : IProp GF :=
  iprop(globalAddr github_com.go_logr.logr.runtimeInfo ↦□ github_com.go_logr.logr.RuntimeInfo.mk (W64 1))

instance logrInit_persistent : Persistent (logrInit (GF := GF)) := by
  unfold logrInit; infer_instance

-- (logr: the target of klog's alias `Logger`, notes/k8s-clientgo-goose.md)
instance github_com_go_logr_logr_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.go_logr.logr :=
  define_is_pkg_init logrInit
instance github_com_go_logr_logr_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.go_logr.logr :=
  build_get_is_pkg_init_wf

-- (2026-12-28) klog's `internal/clock`: the clock its `init` stores in its flush daemon
instance k8s_io_klog_v2_internal_clock_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.klog.v2.internal.clock :=
  define_is_pkg_init iprop(True)
instance k8s_io_klog_v2_internal_clock_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.klog.v2.internal.clock :=
  build_get_is_pkg_init_wf

-- (klog-leaves, 2026-11-23) klog's `internal/severity`: types and constants only
instance k8s_io_klog_v2_internal_severity_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.klog.v2.internal.severity :=
  define_is_pkg_init iprop(True)
instance k8s_io_klog_v2_internal_severity_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.klog.v2.internal.severity :=
  build_get_is_pkg_init_wf

/-- klog's line buffer at `b` (`internal/buffer`'s `Buffer`), holding the bytes `bs`: its `bytes.Buffer`, and its scratch
array `Tmp`, of any contents (2026-12-28). -/
def klogBufferOwn (b : Loc) (bs : List w8) : IProp GF :=
  iprop(bytes.ownBuffer (structFieldRef k8s_io.klog.v2.internal.buffer.Buffer go!"Buffer" b) bs ∗
    ∃ t : GoArray w8 64, structFieldRef k8s_io.klog.v2.internal.buffer.Buffer go!"Tmp" b ↦ t)

/-- What the pool `buffers` holds: a `*Buffer` nobody else has, of any contents. -/
def klogPooled (x : GoAny) : IProp GF :=
  iprop(∃ (b : Loc) (bs : List w8),
    ⌜x = interface.mkOk (go.GoType.PointerType k8s_io.klog.v2.internal.buffer.Buffer.ty) #b⌝ ∗ klogBufferOwn b bs)

/-- **`internal/buffer`'s fact** (2026-12-28): `buffers` is a pool of line buffers, with a `New`. -/
def klogBufferInit : IProp GF :=
  iprop(∃ f : GoFunc, ⌜f ≠ func.nil⌝ ∗
    sync.isPool (globalAddr k8s_io.klog.v2.internal.buffer.buffers) f iprop(True) klogPooled)

instance klogBufferInit_persistent : Persistent (klogBufferInit (GF := GF)) := by
  unfold klogBufferInit; infer_instance

instance k8s_io_klog_v2_internal_buffer_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.klog.v2.internal.buffer :=
  define_is_pkg_init klogBufferInit
instance k8s_io_klog_v2_internal_buffer_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.klog.v2.internal.buffer :=
  build_get_is_pkg_init_wf

/-- The address of the field `f` of `logging.settings` (klog's global `loggingT`, which embeds
`settings`). -/
abbrev klogSettingsField (f : GoString) : Loc :=
  structFieldRef k8s_io.klog.v2.settings f
    (structFieldRef k8s_io.klog.v2.loggingT go!"settings" (globalAddr k8s_io.klog.v2.logging))

/-- **klog's fact** (klog-leaves, 2026-11-23; etcd-grove#25): of the global `logging`, the `-v` level
(`verbosity`) is 0, the `-vmodule` filter's length (`filterLength`) is 0 and no global
logger is set (`logger` is `nil`), all three read-only for good. What `V` reads (`klog.go:1405`: the
level, atomically, then the filter's length, atomically, then, in `newVerbose`, the logger). The
initializer establishes it: `logging` is allocated zero, and klog's `init` (`klog.go:426`, translated since 2026-12-28:
`Spec/k8s_io/klog/v2/init__0.lean`) writes 0 to both counters (`setVState(0, nil, false)`, `klog.go:434`,
587-603) and does not touch the logger, which the zero value already holds. Nothing translated writes them (`-v`, `-vmodule`, `SetLogger`
are not called by verified code). **This is about the programs verified here,
not klog in general.** What breaks it, so that nothing proved from it holds of a program that does it:
* `klog.InitFlags` with the program run with `-v` or `-vmodule`, or the verbosity set in any other way (`Level.Set`);
* `SetLogger`, `SetLoggerWithOptions` and `SetSlogLogger`: they set `logger`, and with `ContextualLogger(true)` (the last always)
  `contextualLogger`;
* `State.Restore` of a state captured with other settings;
* `ClearLogger`: it also writes `logger` and `loggerOptions`; even though it writes the values stated here, it breaks
  the read-only claim.
`EnableContextualLogging` writes only `contextualLoggingEnabled`, which this does not speak of.

`loggerOptions.contextualLogger` and `klogLogger` are what `Background` reads (`contextual.go:177`; 2026-12-28): `loggerOptions.contextualLogger` is
`false`, the zero value, and `klogLogger` holds some fixed logger (`logr.New(&klogger{})`, whose translated initializer runs).

The seven in between are what `Errorf` and `Warningf` read (2026-12-28), each as klog's `init` or the variable's own
initializer leaves it:
* `filter` is `nil`: no `SetLogFilter`;
* `skipHeaders` is `false`: every line has a header, so the buffer `printfDepth` reads the last byte of is not empty (with
  `-skip_headers` an empty message panics, `issues/klog-printf-empty-message-panic.md`; with a logger set too);
* `addDirHeader` is `false`: the header names the file without its directory;
* `toStderr` and `legacyStderrThresholdBehavior` are `true`: a line goes to standard error and nowhere else, so no log file is
  created (a failure to create one exits the process);
* `traceLocation` is zero: no `-log_backtrace_at`, so no stack is dumped;
* `timeNow` is `time.Now` (klog's tests alone replace it).
`InitFlags` with one of these flags given, `SetLogFilter`, `LogToStderr` and `State.Restore` break them. -/
def klogInit : IProp GF :=
  iprop(klogSettingsField (GF := GF) go!"verbosity" ↦□ (W32 0) ∗
    klogSettingsField (GF := GF) go!"filterLength" ↦□ (W32 0) ∗
    klogSettingsField (GF := GF) go!"logger" ↦□ null ∗
    structFieldRef k8s_io.klog.v2.loggerOptions go!"contextualLogger"
      (klogSettingsField (GF := GF) go!"loggerOptions") ↦□ false ∗
    klogSettingsField (GF := GF) go!"filter" ↦□ GoInterface.nil ∗
    klogSettingsField (GF := GF) go!"skipHeaders" ↦□ false ∗
    klogSettingsField (GF := GF) go!"addDirHeader" ↦□ false ∗
    klogSettingsField (GF := GF) go!"toStderr" ↦□ true ∗
    klogSettingsField (GF := GF) go!"legacyStderrThresholdBehavior" ↦□ true ∗
    klogSettingsField (GF := GF) go!"traceLocation" ↦□ (zero_val k8s_io.klog.v2.traceLocation) ∗
    globalAddr k8s_io.klog.v2.timeNow ↦□ (functions _root_.Perennial.time.Now [] : GoFunc) ∗
    ∃ l : github_com.go_logr.logr.Logger, globalAddr k8s_io.klog.v2.klogLogger ↦□ l)

instance klogInit_persistent : Persistent (klogInit (GF := GF)) := by
  unfold klogInit; infer_instance

instance k8s_io_klog_v2_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.klog.v2 :=
  define_is_pkg_init klogInit
instance k8s_io_klog_v2_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.klog.v2 :=
  build_get_is_pkg_init_wf

instance k8s_io_utils_clock_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.utils.clock :=
  define_is_pkg_init iprop(True)
instance k8s_io_utils_clock_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.utils.clock :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_util_wait_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.wait :=
  define_is_pkg_init waitInit
instance k8s_io_apimachinery_pkg_util_wait_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.wait :=
  build_get_is_pkg_init_wf

-- (selection: moved from kubernetes' Base, labels imports it since prove-k8s, 2026-11-20)
instance k8s_io_apimachinery_pkg_selection_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.selection :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_selection_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.selection :=
  build_get_is_pkg_init_wf

-- (version: moved from the cacher's Base, featuregate imports it)
instance k8s_io_apimachinery_pkg_util_version_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.version :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_util_version_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.version :=
  build_get_is_pkg_init_wf

-- (pflag: what featuregate's interfaces name, and what etcdmain's initializer runs)
instance github_com_spf13_pflag_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.spf13.pflag :=
  define_is_pkg_init iprop(True)
instance github_com_spf13_pflag_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.spf13.pflag :=
  build_get_is_pkg_init_wf

instance k8s_io_component_base_featuregate_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.component_base.featuregate :=
  define_is_pkg_init iprop(True)
instance k8s_io_component_base_featuregate_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.component_base.featuregate :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_util_feature_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.util.feature :=
  define_is_pkg_init featureInit
instance k8s_io_apiserver_pkg_util_feature_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.util.feature :=
  build_get_is_pkg_init_wf

-- (sweep repairs 1, B5) after `util/feature`'s: `features` imports it
instance k8s_io_apiserver_pkg_features_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.features :=
  define_is_pkg_init featuresInit
instance k8s_io_apiserver_pkg_features_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.features :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_types_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.types :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_types_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.types :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_conversion_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.conversion :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_conversion_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.conversion :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_runtime_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.runtime :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_runtime_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.runtime :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_apis_meta_v1_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.apis.«meta».v1 :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_apis_meta_v1_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.apis.«meta».v1 :=
  build_get_is_pkg_init_wf

/-- `apimachinery/pkg/api/errors`' fact (prove-k8s2, 2026-11-20; `True` until then): `knownReasons`
holds, read-only for good, the map of the 19 known reasons, which `IsTimeout` looks reasons up in. -/
abbrev apierrorsInit : IProp GF :=
  iprop(∃ mp : Loc, globalAddr _root_.Perennial.k8s_io.apimachinery.pkg.api.errors.knownReasons ↦□ mp ∗
    mp ↦$□ EtcdGrove.apierrors.knownReasonsMap)

instance k8s_io_apimachinery_pkg_api_errors_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.errors :=
  define_is_pkg_init apierrorsInit
instance k8s_io_apimachinery_pkg_api_errors_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.errors :=
  build_get_is_pkg_init_wf

-- (2026-11-19, moved here from `storage/cacher/Base.lean`: `field` imports it since
-- `ErrorList.ToAggregate` is translated with its body; before `errors`, which imports it since
-- `aggregate.Error` is, 2026-11-20)
instance k8s_io_apimachinery_pkg_util_sets_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.sets :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_util_sets_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.sets :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_util_errors_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.errors :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_util_errors_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.errors :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_api_meta_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.«meta» :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_api_meta_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.«meta» :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_util_validation_field_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.validation.field :=
  define_is_pkg_init fieldInit
instance k8s_io_apimachinery_pkg_util_validation_field_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.validation.field :=
  build_get_is_pkg_init_wf

-- `encoding/base64`: its instance is in `Proof/encoding/base64/Base.lean` (the auth plan's E2x,
-- 2026-10-26: the server reads its `StdEncoding`)

-- `encoding/json`'s instance: `etcdserver/apply/Base.lean` (D43 M4, 2026-10-26: membership's).

-- `path`'s instance: `Proof/path/PkgInit.lean` (L1, 2026-11-24)

instance k8s_io_apimachinery_pkg_fields_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.fields :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_fields_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.fields :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_labels_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.labels :=
  define_is_pkg_init labelsInit
instance k8s_io_apimachinery_pkg_labels_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.labels :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_watch_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.watch :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_watch_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.watch :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_sharding_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.sharding :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_sharding_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.sharding :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_api_validate_content_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.validate.content :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_api_validate_content_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.api.validate.content :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_storage_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage :=
  define_is_pkg_init storageInit
instance k8s_io_apiserver_pkg_storage_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_storage_value_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.value :=
  define_is_pkg_init iprop(True)
instance k8s_io_apiserver_pkg_storage_value_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.value :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_endpoints_request_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.endpoints.request :=
  define_is_pkg_init iprop(True)
instance k8s_io_apiserver_pkg_endpoints_request_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.endpoints.request :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_util_runtime_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.runtime :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_util_runtime_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.runtime :=
  build_get_is_pkg_init_wf

-- (2026-11-18) component-base's `metrics` (names only; no initializer fact), which etcd3's
-- `metrics` imports since `OperationLatencyTracker` is a struct (moved here from the cacher's Base)
instance k8s_io_component_base_metrics_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.component_base.metrics :=
  define_is_pkg_init iprop(True)
instance k8s_io_component_base_metrics_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.component_base.metrics :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_storage_etcd3_metrics_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics :=
  define_is_pkg_init metricsInit
instance k8s_io_apiserver_pkg_storage_etcd3_metrics_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics :=
  build_get_is_pkg_init_wf

-- grpc's `grpclog` and `grpclog/internal`: their instances are `cache/v3/Base.lean`'s (phase7-inits
-- batch 2, 2026-11-25: grpc's `logger` calls `grpclog.Component`)

instance iter_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.iter :=
  define_is_pkg_init iprop(True)
instance iter_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.iter :=
  build_get_is_pkg_init_wf

instance go_opentelemetry_io_otel_attribute_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.go_opentelemetry_io.otel.«attribute» :=
  define_is_pkg_init iprop(True)
instance go_opentelemetry_io_otel_attribute_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_opentelemetry_io.otel.«attribute» :=
  build_get_is_pkg_init_wf

instance k8s_io_apimachinery_pkg_apis_meta_v1_unstructured_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apimachinery.pkg.apis.«meta».v1.unstructured :=
  define_is_pkg_init iprop(True)
instance k8s_io_apimachinery_pkg_apis_meta_v1_unstructured_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apimachinery.pkg.apis.«meta».v1.unstructured :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_audit_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.audit :=
  define_is_pkg_init iprop(True)
instance k8s_io_apiserver_pkg_audit_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.audit :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_storage_feature_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.feature :=
  define_is_pkg_init checkerInit
instance k8s_io_apiserver_pkg_storage_feature_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.feature :=
  build_get_is_pkg_init_wf

-- `k8s.io/utils/trace` (names only), which `tracing` imports (its `Span`'s field type)
instance k8s_io_utils_trace_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.utils.trace :=
  define_is_pkg_init iprop(True)
instance k8s_io_utils_trace_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.utils.trace :=
  build_get_is_pkg_init_wf

instance k8s_io_component_base_tracing_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.component_base.tracing :=
  define_is_pkg_init iprop(True)
instance k8s_io_component_base_tracing_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.component_base.tracing :=
  build_get_is_pkg_init_wf

-- (prove-k8s2, 2026-11-20; moved here from `authorization/authorizer/Base.lean`) `flowcontrol` imports it
instance k8s_io_apiserver_pkg_authentication_user_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.authentication.user :=
  define_is_pkg_init iprop(True)
instance k8s_io_apiserver_pkg_authentication_user_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.authentication.user :=
  build_get_is_pkg_init_wf

instance k8s_io_apiserver_pkg_util_flowcontrol_is_pkg_init_inst :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.util.flowcontrol :=
  define_is_pkg_init iprop(True)
instance k8s_io_apiserver_pkg_util_flowcontrol_get_is_pkg_init_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.util.flowcontrol :=
  build_get_is_pkg_init_wf

/-- `etcd3`'s fact: the compactor registry (`EtcdGrove.k8s.registryFact`, `RegistryDefs.lean`),
at the registry's name (`CompactorRegistry`, Q1 (c), 2026-11-05). -/
instance k8s_io_apiserver_pkg_storage_etcd3_is_pkg_init_inst [EtcdGrove.k8s.CompactorRegistry] :
    IsPkgInit (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 :=
  define_is_pkg_init (EtcdGrove.k8s.registryFact (GF := GF))
instance k8s_io_apiserver_pkg_storage_etcd3_get_is_pkg_init_wf_inst [EtcdGrove.k8s.CompactorRegistry] :
    GetIsPkgInitWf (IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 :=
  build_get_is_pkg_init_wf

end init

section errs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An `errors.New` error is one grpc's `status` accepts** (`statusErrOk`; premise fixes 3,
2026-11-10): a `*errorString` is a leaf without `Is` or `GRPCStatus` (`EtcdGrove.ErrorStringLeaf`,
of the method set goose emits), and its `Error()` returns its message. `metricsInit`'s
`ErrTransactionConflict`, which `txnError` returns. -/
theorem errorString_statusErrOk [EtcdGrove.ErrorStringLeaf] [_root_.Perennial.errors.Assumptions] (x : Loc) (msg : GoString) :
    (□ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
      WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
        go!"Error" #x)) (Val #())) {{ Φ }}) ⊢
    go_etcd_io.etcd.cache.v3.statusErrOk
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  obtain ⟨hp, hl, hIs, hG⟩ := EtcdGrove.errorString_errLeaf x
  iintro #Hm
  unfold go_etcd_io.etcd.cache.v3.statusErrOk
  iintro !> %e %he
  cases he
  isplitr
  · iexists msg
    unfold go_etcd_io.etcd.cache.v3.errorMsgIs
    iexact Hm
  isplitr
  · ipureintro; exact hl
  isplitr
  rotate_left
  · ipureintro; exact ⟨⟨EtcdGrove.ErrorStringLeaf.noFormat, EtcdGrove.errorString_errorSig⟩,
      go_etcd_io.etcd.cache.v3.stTypedErr_ptr _ hp, go_etcd_io.etcd.cache.v3.errReflOk_of_ptr _ hp⟩
  unfold go_etcd_io.etcd.cache.v3.grpcErrMethodsOk
  isplitl
  · iintro %h
    simp only [hG] at h; cases h
  · iintro %h
    exact absurd h hIs

/-- **The client's result error is one grpc's `status` accepts** (premise fixes 3): `nil` on
success, `statusErrOk` on failure, as `Client.Get`'s, `OptimisticPut`'s and `OptimisticDelete`'s
posts state it; the post is kept. -/
theorem statusErrOk_split (err : GoInterface) (P Q : IProp GF) (c : Prop) :
    ((⌜err = GoInterface.nil⌝ ∗ P) ∨
      (⌜err ≠ GoInterface.nil⌝ ∗ ⌜c⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗ Q)) ⊢
    go_etcd_io.etcd.cache.v3.statusErrOk err ∗
      ((⌜err = GoInterface.nil⌝ ∗ P) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ ⌜c⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗ Q)) := by
  iintro (⟨%h, HP⟩ | ⟨%h, %hc, #Hs, HQ⟩)
  · subst h
    isplitr
    · iapply go_etcd_io.etcd.cache.v3.statusErrOk_nil
    · ileft; iframe HP; ipureintro; rfl
  · iframe Hs
    iright
    isplitr; · ipureintro; exact h
    isplitr; · ipureintro; exact hc
    iframe HQ

end errs

end k8s_io.apiserver.pkg.storage.etcd3
end Perennial
