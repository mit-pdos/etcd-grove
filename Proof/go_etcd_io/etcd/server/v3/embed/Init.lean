/-
Package initialization of `go_etcd_io.etcd.server.v3.embed`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`embedInit` and `getClusterInit`, `embed/PkgInit.lean`): the compactor modes, the default advertised
URLs, the machine's default host and `getCluster` hold their values for good. Its initializer initializes its imports, runs its variables'
translated initializers (`config.go`) and its `init()`, `defaultHostname, defaultHostStatus =
netutil.GetDefaultHost()`, whose spec is a hypothesis nobody has proved (`hhost`,
`Spec/go_etcd_io/etcd/pkg/v3/netutil/GetDefaultHost.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit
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
public import Perennial.Proof.time.Link
public import Proof.crypto.tls.Init
public import Proof.flag.Init
public import Proof.github_com.coreos.go_systemd.v22.journal.Init
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Init
public import Proof.github_com.soheilhy.cmux.Init
public import Proof.github_com.tmc.grpc_websocket_proxy.wsproxy.Init
public import Proof.go_etcd_io.bbolt.Init
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.gw.Init
public import Proof.go_etcd_io.etcd.api.v3.version.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.systemd.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.tlsutil.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Init
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.Init
public import Proof.go_etcd_io.etcd.client.v3.Init
public import Proof.go_etcd_io.etcd.client.v3.credentials.Init
public import Proof.go_etcd_io.etcd.pkg.v3.debugutil.Init
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.Init
public import Proof.go_etcd_io.etcd.pkg.v3.flags.Init
public import Proof.go_etcd_io.etcd.pkg.v3.httputil.Init
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.Init
public import Proof.go_etcd_io.etcd.pkg.v3.runtime.Init
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Init
public import Proof.go_etcd_io.etcd.server.v3.config.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.gw.Init
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Init
public import Proof.go_etcd_io.etcd.server.v3.features.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.Init
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Init
public import Proof.go_etcd_io.etcd.server.v3.verify.Init
public import Proof.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.Init
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.Init
public import Proof.go_opentelemetry_io.otel.propagation.Init
public import Proof.go_opentelemetry_io.otel.sdk.resource.Init
public import Proof.go_opentelemetry_io.otel.sdk.trace.Init
public import Proof.go_opentelemetry_io.otel.semconv.v1_40_0.Init
public import Proof.go_uber_org.zap.Init
public import Proof.go_uber_org.zap.zapcore.Init
public import Proof.go_uber_org.zap.zapgrpc.Init
public import Proof.golang_org.x.crypto.bcrypt.Init
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.grpc.credentials.insecure.Init
public import Proof.google_golang_org.grpc.grpclog.Init
public import Proof.google_golang_org.grpc.keepalive.Init
public import Proof.gopkg_in.natefinch.lumberjack_v2.Init
public import Proof.net.Init
public import Proof.net.http.Init
public import Proof.net.netip.Init
public import Proof.net.url.Init
public import Proof.os.Init
public import Proof.path.filepath.Init
public import Proof.runtime.Init
public import Proof.sigs_k8s_io.yaml.Init
public import Spec.go_etcd_io.etcd.pkg.v3.netutil.GetDefaultHost
public import Perennial.Proof.errors.NewVar
public import Proof.fmt.OutLemmas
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

namespace go_etcd_io.etcd.server.v3.embed

/-- The packages of this package's import closure (itself included) whose initializers
register metrics, with their names and other IDs: their registration rights (keyed by ID,
`EtcdGrove.prometheus.regRes`) are its initializer's resources (`ownInitResL`,
`Proof/runtime/PkgInitRes.lean`; its `wp_initialize'`'s precondition: `regsFree regQs`). -/
def regQs : List (GoString × List GoString × List w64) :=
  [(pkg_id.go_etcd_io.etcd.server.v3.auth, _root_.Perennial.go_etcd_io.etcd.server.v3.auth.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.auth.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.apply.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.apply.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.read, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.read.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.read.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.txn.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.lease, _root_.Perennial.go_etcd_io.etcd.server.v3.lease.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.lease.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage.backend, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.mvcc.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.mvcc.regKeys), (pkg_id.go_etcd_io.etcd.server.v3.storage.wal, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.regNames, _root_.Perennial.go_etcd_io.etcd.server.v3.storage.wal.regKeys)]

end go_etcd_io.etcd.server.v3.embed

end Perennial
