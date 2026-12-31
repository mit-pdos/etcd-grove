/-
Package initialization of `go_etcd_io.etcd.server.v3.etcdserver`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`srvInit`, `BaseApply.lean`): its metrics (`metrics.go`: the gauges and counters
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
the counter `learnerPromoteSucceed` and the counter vector `learnerPromoteFailed`. (prove-errinits, 2026-11-19) Its other metrics (`learnerPromoteFailed`,
`learnerPromoteSucceed`, `currentVersion`, `currentGoVersion`, `fdUsed`, `fdLimit`),
and `recommendedMaxRequestBytesString` (`humanize.Bytes`, over its spec) are translated too;
(prove-etcdserver, 2026-11-20) and `monitorVersionInterval` (`rafthttp.ConnWriteTimeout - time.Second`,
from rafthttp's fact) and `_` (`var _ serverversion.Server = ...`, a conversion): no untranslated
initializer is left.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Perennial.Proof.bytes.Link
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.io.Link
public import Perennial.Proof.log.Link
public import Perennial.Proof.math.Link
public import Perennial.Proof.sort.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link
public import Proof.encoding.base64.Init
public import Proof.encoding.json.Init
public import Proof.github_com.Masterminds.semver.v3.Init
public import Proof.github_com.dustin.go_humanize.Init
public import Proof.github_com.prometheus.client_golang.prometheus.Init
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Init
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Init
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Init
public import Proof.go_etcd_io.etcd.api.v3.version.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.Init
public import Proof.go_etcd_io.etcd.pkg.v3.contention.Init
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.Init
public import Proof.go_etcd_io.etcd.pkg.v3.idutil.Init
public import Proof.go_etcd_io.etcd.pkg.v3.notify.Init
public import Proof.go_etcd_io.etcd.pkg.v3.pbutil.Init
public import Proof.go_etcd_io.etcd.pkg.v3.runtime.Init
public import Proof.go_etcd_io.etcd.pkg.v3.schedule.Init
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Init
public import Proof.go_etcd_io.etcd.pkg.v3.wait.Init
public import Proof.go_etcd_io.etcd.server.v3.auth.Init
public import Proof.go_etcd_io.etcd.server.v3.config.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.types.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v2stats.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.errors.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.read.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.Init
public import Proof.go_etcd_io.etcd.server.v3.features.Init
public import Proof.go_etcd_io.etcd.server.v3.lease.Init
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Init
public import Proof.go_etcd_io.raft.v3.Init
public import Proof.go_opentelemetry_io.otel.attribute.Init
public import Proof.go_opentelemetry_io.otel.trace.Init
public import Proof.go_uber_org.zap.Init
public import Proof.golang_org.x.crypto.bcrypt.Init
public import Proof.net.http.Init
public import Proof.os.Init
public import Proof.github_com.prometheus.client_golang.prometheus.MetricLaws
public import Proof.github_com.prometheus.client_golang.prometheus.VecOk
public import Spec.github_com.prometheus.client_golang.prometheus.MustRegister
public import Proof.github_com.prometheus.client_golang.prometheus.Labels
public import Proof.github_com.prometheus.client_golang.prometheus.Registry
public import Proof.runtime.PkgInitRes

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section opaqueInits
namespace go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

end go_etcd_io.etcd.server.v3.etcdserver
end opaqueInits

namespace go_etcd_io.etcd.server.v3.etcdserver

/-- The fully-qualified names of the metrics this package's `init()` registers with
prometheus's default registry, in its order (`MustRegister`; `metrics.go`). -/
def regNames : List GoString :=
  [EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"has_leader",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"is_leader",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"leader_changes_seen_total",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"heartbeat_send_failures_total",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"snapshot_apply_in_progress_total",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_committed_total",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_applied_total",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_pending",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_failed_total",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"request_duration_seconds",
   EtcdGrove.prometheus.fqName go!"etcd_debugging" go!"server" go!"lease_expired_total",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"version",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"go_version",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"id",
   EtcdGrove.prometheus.fqName go!"" go!"" go!"etcd_server_feature_enabled",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_successes",
   EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_failures",
   EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"used",
   EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"limit"]

/-- The IDs besides its names' this package's initializer takes the rights to (prom-registry:
a later registration's, `REG_KEYS`). -/
def regKeys : List w64 := []

/-- The packages of this package's import closure (itself included) whose initializers
register metrics, with their names and other IDs: their registration rights (keyed by ID,
`EtcdGrove.prometheus.regRes`) are its initializer's resources (`ownInitResL`,
`Proof/runtime/PkgInitRes.lean`; its `wp_initialize'`'s precondition: `regsFree regQs`). -/
def regQs : List (GoString × List GoString × List w64) :=
  [(pkg_id.go_etcd_io.etcd.server.v3.auth, _root_.Perennial.go_etcd_io.etcd.server.v3.auth.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.auth.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.apply.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.apply.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.read.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.read.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.lease, _root_.Perennial.go_etcd_io.etcd.server.v3.lease.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.lease.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage.backend, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.mvcc.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.mvcc.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage.wal, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.regKeys)]

end go_etcd_io.etcd.server.v3.etcdserver

section opaqueInitsCustom
namespace go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `go_etcd_io.etcd.server.v3.etcdserver`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`TrustedCode/go_etcd_io/etcd/server/v3/etcdserver.lean`: `metrics.go`'s 19 `prometheus.MustRegister` calls, then `currentVersion.With(...).Set(1)` and `currentGoVersion.With(...).Set(1)`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Its precondition is what the real body needs not to panic: prometheus and `api/v3/version`
initialized; each of the 19 variables holding, for good, a collector describing exactly one valid
descriptor of its name (`collectorName`, what the constructors' specs give); the two version vectors'
label names (`vecLabels`: `With` gets exactly those labels, whose values `version.Version` and
`runtime.Version()` are ASCII); `MustRegister`'s spec (a hypothesis: the function is translated, its
`wp_proof` proved over client_golang's registry); and **the rights to register the 19 names' IDs**
(`idToks`, this package's `regNames`), which it consumes: each `MustRegister` registers one ID, so
no proof keeps a right to register one again (until 2026-12-15 the pre was `True`, and a closed proof
could keep those rights and "prove" a second `MustRegister` of one of them safe, which panics in Go:
audit B1, #39). The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_0_implOk_witness` is its model. -/
axiom init_0_implOk [promreg_gs : EtcdGrove.prometheus.PromRegGS GF] [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions]
    (wp_MustRegister : EtcdGrove.prometheus.MustRegister.spec (GF := GF) (hG := hG))
    (chasLeader cisLeader cleaderChanges cheartbeatSendFailures capplySnapshotInProgress cproposalsCommitted cproposalsApplied cproposalsPending cproposalsFailed cLE clearnerPromoteSucceed cfdUsed cfdLimit : GoInterfaceOk)
    (vrequestDurationSec vcurrentVersion vcurrentGoVersion vserverID vserverFeatureEnabled vlearnerPromoteFailed : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version ∗
        globalAddr hasLeader ↦□ GoInterface.ok chasLeader ∗
        EtcdGrove.prometheus.collectorName chasLeader (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"has_leader") ∗
        globalAddr isLeader ↦□ GoInterface.ok cisLeader ∗
        EtcdGrove.prometheus.collectorName cisLeader (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"is_leader") ∗
        globalAddr leaderChanges ↦□ GoInterface.ok cleaderChanges ∗
        EtcdGrove.prometheus.collectorName cleaderChanges (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"leader_changes_seen_total") ∗
        globalAddr heartbeatSendFailures ↦□ GoInterface.ok cheartbeatSendFailures ∗
        EtcdGrove.prometheus.collectorName cheartbeatSendFailures (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"heartbeat_send_failures_total") ∗
        globalAddr applySnapshotInProgress ↦□ GoInterface.ok capplySnapshotInProgress ∗
        EtcdGrove.prometheus.collectorName capplySnapshotInProgress (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"snapshot_apply_in_progress_total") ∗
        globalAddr proposalsCommitted ↦□ GoInterface.ok cproposalsCommitted ∗
        EtcdGrove.prometheus.collectorName cproposalsCommitted (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_committed_total") ∗
        globalAddr proposalsApplied ↦□ GoInterface.ok cproposalsApplied ∗
        EtcdGrove.prometheus.collectorName cproposalsApplied (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_applied_total") ∗
        globalAddr proposalsPending ↦□ GoInterface.ok cproposalsPending ∗
        EtcdGrove.prometheus.collectorName cproposalsPending (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_pending") ∗
        globalAddr proposalsFailed ↦□ GoInterface.ok cproposalsFailed ∗
        EtcdGrove.prometheus.collectorName cproposalsFailed (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_failed_total") ∗
        globalAddr requestDurationSec ↦□ vrequestDurationSec ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.HistogramVec.ty) #vrequestDurationSec) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"request_duration_seconds") ∗
        globalAddr leaseExpired ↦□ GoInterface.ok cLE ∗
        EtcdGrove.prometheus.collectorName cLE (EtcdGrove.prometheus.fqName go!"etcd_debugging" go!"server" go!"lease_expired_total") ∗
        globalAddr currentVersion ↦□ vcurrentVersion ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vcurrentVersion) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"version") ∗
        globalAddr currentGoVersion ↦□ vcurrentGoVersion ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vcurrentGoVersion) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"go_version") ∗
        globalAddr serverID ↦□ vserverID ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vserverID) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"id") ∗
        globalAddr serverFeatureEnabled ↦□ vserverFeatureEnabled ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vserverFeatureEnabled) (EtcdGrove.prometheus.fqName go!"" go!"" go!"etcd_server_feature_enabled") ∗
        globalAddr learnerPromoteSucceed ↦□ GoInterface.ok clearnerPromoteSucceed ∗
        EtcdGrove.prometheus.collectorName clearnerPromoteSucceed (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_successes") ∗
        globalAddr learnerPromoteFailed ↦□ vlearnerPromoteFailed ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.CounterVec.ty) #vlearnerPromoteFailed) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_failures") ∗
        globalAddr fdUsed ↦□ GoInterface.ok cfdUsed ∗
        EtcdGrove.prometheus.collectorName cfdUsed (EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"used") ∗
        globalAddr fdLimit ↦□ GoInterface.ok cfdLimit ∗
        EtcdGrove.prometheus.collectorName cfdLimit (EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"limit") ∗
        ⌜EtcdGrove.prometheus.vecLabels .gauge vcurrentVersion [go!"server_version"]⌝ ∗
        ⌜EtcdGrove.prometheus.vecLabels .gauge vcurrentGoVersion [go!"server_go_version"]⌝ ∗
        EtcdGrove.prometheus.idToks (EtcdGrove.prometheus.PromRegGS.γ (GF := GF)) (regNames.map EtcdGrove.prometheus.descId ++ regKeys) }}
      (App (Val init.«0».impl) (Val #()))
    {{ RET #(); True }}

/-- The model of `init.«0».impl`: `metrics.go`'s `init` up to its two `Set`s, the 19
registrations in its order (each: load the variable, convert it to `Collector`, `MustRegister`
of a one-element slice), as goose translates them. -/
noncomputable def init_0_implOk_model : val :=
  (LamV BAnon
  (Seq (App (Val exceptionDo)
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr fdLimit))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0"))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr fdUsed))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.CounterVec.ty) _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.CounterVec.ty)))) (App (Val (GoInstruction (GlobalVarAddr learnerPromoteFailed))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty))) (App (Val (GoInstruction (GlobalVarAddr learnerPromoteSucceed))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty)))) (App (Val (GoInstruction (GlobalVarAddr serverFeatureEnabled))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty)))) (App (Val (GoInstruction (GlobalVarAddr serverID))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty)))) (App (Val (GoInstruction (GlobalVarAddr currentGoVersion))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty)))) (App (Val (GoInstruction (GlobalVarAddr currentVersion))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty))) (App (Val (GoInstruction (GlobalVarAddr leaseExpired))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.HistogramVec.ty) _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.HistogramVec.ty)))) (App (Val (GoInstruction (GlobalVarAddr requestDurationSec))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty))) (App (Val (GoInstruction (GlobalVarAddr proposalsFailed))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr proposalsPending))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr proposalsApplied))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr proposalsCommitted))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr applySnapshotInProgress))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty))) (App (Val (GoInstruction (GlobalVarAddr heartbeatSendFailures))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Counter.ty))) (App (Val (GoInstruction (GlobalVarAddr leaderChanges))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr isLeader))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0")))))))
  (App (Val doExecute)
    (Let "$a0" (Let "$sl0" (App (Val (GoInstruction (Convert _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty))) (App (Val (GoInstruction (GoLoad _root_.Perennial.github_com.prometheus.client_golang.prometheus.Gauge.ty))) (App (Val (GoInstruction (GlobalVarAddr hasLeader))) (Val #()))))
    (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty)))) (LiteralValue [(KeyedElement none (ElementExpression _root_.Perennial.github_com.prometheus.client_golang.prometheus.Collector.ty (Var "$sl0")))])))
    (App (App (Val (GoInstruction (FuncResolve _root_.Perennial.github_com.prometheus.client_golang.prometheus.MustRegister []))) (Val #())) (Var "$a0"))))))
  (Val #())))

/-- **`init_0_implOk` has a model.** The same triple, of `init_0_implOk_model` in place of the
`opaque` `init.«0».impl`, holds in every instance: interpreting the opaque as the model turns the
axiom into this theorem. Each registration consumes one right (`MustRegister`'s spec). -/
theorem init_0_implOk_witness [promreg_gs : EtcdGrove.prometheus.PromRegGS GF] [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions]
    (wp_MustRegister : EtcdGrove.prometheus.MustRegister.spec (GF := GF) (hG := hG))
    (chasLeader cisLeader cleaderChanges cheartbeatSendFailures capplySnapshotInProgress cproposalsCommitted cproposalsApplied cproposalsPending cproposalsFailed cLE clearnerPromoteSucceed cfdUsed cfdLimit : GoInterfaceOk)
    (vrequestDurationSec vcurrentVersion vcurrentGoVersion vserverID vserverFeatureEnabled vlearnerPromoteFailed : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version ∗
        globalAddr hasLeader ↦□ GoInterface.ok chasLeader ∗
        EtcdGrove.prometheus.collectorName chasLeader (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"has_leader") ∗
        globalAddr isLeader ↦□ GoInterface.ok cisLeader ∗
        EtcdGrove.prometheus.collectorName cisLeader (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"is_leader") ∗
        globalAddr leaderChanges ↦□ GoInterface.ok cleaderChanges ∗
        EtcdGrove.prometheus.collectorName cleaderChanges (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"leader_changes_seen_total") ∗
        globalAddr heartbeatSendFailures ↦□ GoInterface.ok cheartbeatSendFailures ∗
        EtcdGrove.prometheus.collectorName cheartbeatSendFailures (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"heartbeat_send_failures_total") ∗
        globalAddr applySnapshotInProgress ↦□ GoInterface.ok capplySnapshotInProgress ∗
        EtcdGrove.prometheus.collectorName capplySnapshotInProgress (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"snapshot_apply_in_progress_total") ∗
        globalAddr proposalsCommitted ↦□ GoInterface.ok cproposalsCommitted ∗
        EtcdGrove.prometheus.collectorName cproposalsCommitted (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_committed_total") ∗
        globalAddr proposalsApplied ↦□ GoInterface.ok cproposalsApplied ∗
        EtcdGrove.prometheus.collectorName cproposalsApplied (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_applied_total") ∗
        globalAddr proposalsPending ↦□ GoInterface.ok cproposalsPending ∗
        EtcdGrove.prometheus.collectorName cproposalsPending (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_pending") ∗
        globalAddr proposalsFailed ↦□ GoInterface.ok cproposalsFailed ∗
        EtcdGrove.prometheus.collectorName cproposalsFailed (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_failed_total") ∗
        globalAddr requestDurationSec ↦□ vrequestDurationSec ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.HistogramVec.ty) #vrequestDurationSec) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"request_duration_seconds") ∗
        globalAddr leaseExpired ↦□ GoInterface.ok cLE ∗
        EtcdGrove.prometheus.collectorName cLE (EtcdGrove.prometheus.fqName go!"etcd_debugging" go!"server" go!"lease_expired_total") ∗
        globalAddr currentVersion ↦□ vcurrentVersion ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vcurrentVersion) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"version") ∗
        globalAddr currentGoVersion ↦□ vcurrentGoVersion ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vcurrentGoVersion) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"go_version") ∗
        globalAddr serverID ↦□ vserverID ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vserverID) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"id") ∗
        globalAddr serverFeatureEnabled ↦□ vserverFeatureEnabled ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vserverFeatureEnabled) (EtcdGrove.prometheus.fqName go!"" go!"" go!"etcd_server_feature_enabled") ∗
        globalAddr learnerPromoteSucceed ↦□ GoInterface.ok clearnerPromoteSucceed ∗
        EtcdGrove.prometheus.collectorName clearnerPromoteSucceed (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_successes") ∗
        globalAddr learnerPromoteFailed ↦□ vlearnerPromoteFailed ∗
        EtcdGrove.prometheus.collectorName (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.CounterVec.ty) #vlearnerPromoteFailed) (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_failures") ∗
        globalAddr fdUsed ↦□ GoInterface.ok cfdUsed ∗
        EtcdGrove.prometheus.collectorName cfdUsed (EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"used") ∗
        globalAddr fdLimit ↦□ GoInterface.ok cfdLimit ∗
        EtcdGrove.prometheus.collectorName cfdLimit (EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"limit") ∗
        ⌜EtcdGrove.prometheus.vecLabels .gauge vcurrentVersion [go!"server_version"]⌝ ∗
        ⌜EtcdGrove.prometheus.vecLabels .gauge vcurrentGoVersion [go!"server_go_version"]⌝ ∗
        EtcdGrove.prometheus.idToks (EtcdGrove.prometheus.PromRegGS.γ (GF := GF)) (regNames.map EtcdGrove.prometheus.descId ++ regKeys) }}
      (App (Val init_0_implOk_model) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#G1, #N1, #G2, #N2, #G3, #N3, #G4, #N4, #G5, #N5, #G6, #N6, #G7, #N7, #G8, #N8, #G9, #N9, #G10, #N10, #G11, #N11, #G12, #N12, #G13, #N13, #G14, #N14, #G15, #N15, #G16, #N16, #G17, #N17, #G18, #N18, #G19, #N19, %LcV, %LcGV, HR⟩
  iunfold regNames at HR
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR1, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok chasLeader])
  isplitr
  · ipureintro; rfl
  iintro %s1 ⟨S1, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"has_leader") (by decide +kernel)) $$ [S1 HR1] as S1
  · iframe S1 HR1 N1
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR2, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cisLeader])
  isplitr
  · ipureintro; rfl
  iintro %s2 ⟨S2, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"is_leader") (by decide +kernel)) $$ [S2 HR2] as S2
  · iframe S2 HR2 N2
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR3, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cleaderChanges])
  isplitr
  · ipureintro; rfl
  iintro %s3 ⟨S3, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"leader_changes_seen_total") (by decide +kernel)) $$ [S3 HR3] as S3
  · iframe S3 HR3 N3
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR4, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cheartbeatSendFailures])
  isplitr
  · ipureintro; rfl
  iintro %s4 ⟨S4, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"heartbeat_send_failures_total") (by decide +kernel)) $$ [S4 HR4] as S4
  · iframe S4 HR4 N4
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR5, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok capplySnapshotInProgress])
  isplitr
  · ipureintro; rfl
  iintro %s5 ⟨S5, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"snapshot_apply_in_progress_total") (by decide +kernel)) $$ [S5 HR5] as S5
  · iframe S5 HR5 N5
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR6, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cproposalsCommitted])
  isplitr
  · ipureintro; rfl
  iintro %s6 ⟨S6, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_committed_total") (by decide +kernel)) $$ [S6 HR6] as S6
  · iframe S6 HR6 N6
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR7, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cproposalsApplied])
  isplitr
  · ipureintro; rfl
  iintro %s7 ⟨S7, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_applied_total") (by decide +kernel)) $$ [S7 HR7] as S7
  · iframe S7 HR7 N7
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR8, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cproposalsPending])
  isplitr
  · ipureintro; rfl
  iintro %s8 ⟨S8, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_pending") (by decide +kernel)) $$ [S8 HR8] as S8
  · iframe S8 HR8 N8
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR9, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cproposalsFailed])
  isplitr
  · ipureintro; rfl
  iintro %s9 ⟨S9, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"proposals_failed_total") (by decide +kernel)) $$ [S9 HR9] as S9
  · iframe S9 HR9 N9
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR10, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.HistogramVec.ty) #vrequestDurationSec)])
  isplitr
  · ipureintro; rfl
  iintro %s10 ⟨S10, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"request_duration_seconds") (by decide +kernel)) $$ [S10 HR10] as S10
  · iframe S10 HR10 N10
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR11, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cLE])
  isplitr
  · ipureintro; rfl
  iintro %s11 ⟨S11, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd_debugging" go!"server" go!"lease_expired_total") (by decide +kernel)) $$ [S11 HR11] as S11
  · iframe S11 HR11 N11
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR12, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vcurrentVersion)])
  isplitr
  · ipureintro; rfl
  iintro %s12 ⟨S12, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"version") (by decide +kernel)) $$ [S12 HR12] as S12
  · iframe S12 HR12 N12
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR13, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vcurrentGoVersion)])
  isplitr
  · ipureintro; rfl
  iintro %s13 ⟨S13, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"go_version") (by decide +kernel)) $$ [S13 HR13] as S13
  · iframe S13 HR13 N13
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR14, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vserverID)])
  isplitr
  · ipureintro; rfl
  iintro %s14 ⟨S14, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"id") (by decide +kernel)) $$ [S14 HR14] as S14
  · iframe S14 HR14 N14
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR15, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.GaugeVec.ty) #vserverFeatureEnabled)])
  isplitr
  · ipureintro; rfl
  iintro %s15 ⟨S15, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"" go!"" go!"etcd_server_feature_enabled") (by decide +kernel)) $$ [S15 HR15] as S15
  · iframe S15 HR15 N15
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR16, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok clearnerPromoteSucceed])
  isplitr
  · ipureintro; rfl
  iintro %s16 ⟨S16, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_successes") (by decide +kernel)) $$ [S16 HR16] as S16
  · iframe S16 HR16 N16
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR17, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok (interface.mk (go.GoType.PointerType _root_.Perennial.github_com.prometheus.client_golang.prometheus.CounterVec.ty) #vlearnerPromoteFailed)])
  isplitr
  · ipureintro; rfl
  iintro %s17 ⟨S17, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"etcd" go!"server" go!"learner_promote_failures") (by decide +kernel)) $$ [S17 HR17] as S17
  · iframe S17 HR17 N17
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR18, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cfdUsed])
  isplitr
  · ipureintro; rfl
  iintro %s18 ⟨S18, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"used") (by decide +kernel)) $$ [S18 HR18] as S18
  · iframe S18 HR18 N18
    try iframe #
  try wp_auto
  icases (EtcdGrove.prometheus.idToks_names_cons (GF := GF) _ _ _ _).1 $$ HR with ⟨HR19, HR⟩
  wp_apply wp_slice_literal (l := [GoInterface.ok cfdLimit])
  isplitr
  · ipureintro; rfl
  iintro %s19 ⟨S19, -⟩
  try wp_auto
  wp_apply (wp_MustRegister _ _ _ (EtcdGrove.prometheus.fqName go!"os" go!"fd" go!"limit") (by decide +kernel)) $$ [S19 HR19] as S19
  · iframe S19 HR19 N19
    try iframe #
  try wp_auto
  iclear HR
  iapply HΦ
  itrivial

end go_etcd_io.etcd.server.v3.etcdserver
end opaqueInitsCustom

end Perennial
