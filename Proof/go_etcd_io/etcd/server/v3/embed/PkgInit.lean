/-
The package fact of etcd's `server/v3/embed` (`embedInit`): the variables its methods read hold their initial values
for good (real start-up, 2026-12-24, notes/real-startup-plan.md). Its initializer's proof is `InitLinked.lean`
(`etc/gen-init.py`). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.embed
public import Net.Proof.net.Base
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.context.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.fmt.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.log.Base
public import Perennial.Proof.math.Base
public import Perennial.Proof.runtime.Base
public import Perennial.Proof.sort.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.strings.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Proof.crypto.tls.PkgInit
public import Proof.flag.PkgInit
public import Proof.github_com.coreos.go_systemd.v22.journal.Base
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Base
public import Proof.github_com.soheilhy.cmux.PkgInit
public import Proof.github_com.tmc.grpc_websocket_proxy.wsproxy.Base
public import Proof.go_etcd_io.bbolt.PkgInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.gw.Base
public import Proof.go_etcd_io.etcd.api.v3.version.PkgInit
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.systemd.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.tlsutil.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.debugutil.Base
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.flags.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.httputil.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.runtime.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.auth.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.gw.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.gw.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.features.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.verify.Base
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.Base
public import Proof.go_opentelemetry_io.otel.sdk.resource.Base
public import Proof.go_opentelemetry_io.otel.sdk.trace.Base
public import Proof.go_opentelemetry_io.otel.semconv.v1_40_0.Base
public import Proof.go_uber_org.zap.PkgInit
public import Proof.go_uber_org.zap.zapgrpc.Base
public import Proof.gopkg_in.natefinch.lumberjack_v2.Base
public import Proof.net.http.Base
public import Proof.net.netip.PkgInit
public import Proof.net.url.PkgInit
public import Proof.os.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.sigs_k8s_io.yaml.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace go_etcd_io.etcd.server.v3.embed
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- The variables `embed`'s methods read (nothing writes them after the initializer): the compactor modes, the
default advertised URLs, and the machine's default host, any string and any error (`netutil.GetDefaultHost`'s
answer). -/
def embedInit : IProp GF :=
  iprop(globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModePeriodic ↦□ go!"periodic" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModeRevision ↦□ go!"revision" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultInitialAdvertisePeerURLs ↦□ go!"http://localhost:2380" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultAdvertiseClientURLs ↦□ go!"http://localhost:2379" ∗
    (∃ h : GoString, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostname ↦□ h) ∗
    ∃ st : GoInterface, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostStatus ↦□ st)

instance embedInit_persistent : Persistent (embedInit (GF := GF)) := by
  unfold embedInit; infer_instance

/-- `getCluster` holds `srv.GetCluster` (`config.go:133`: "indirection for testing"; discovery, 2026-12-28). -/
def getClusterInit : IProp GF :=
  iprop(globalAddr go_etcd_io.etcd.server.v3.embed.getCluster ↦□
    (functions go_etcd_io.etcd.client.pkg.v3.srv.GetCluster []))

instance getClusterInit_persistent : Persistent (getClusterInit (GF := GF)) := by
  unfold getClusterInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed :=
  define_is_pkg_init iprop(getClusterInit ∗ embedInit)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed :=
  build_get_is_pkg_init_wf

/-- The package's fact. -/
theorem embedInit_of_isPkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ⊢ embedInit := by
  with_unfolding_all exact (isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed).trans sep_elim_right

theorem getClusterInit_of_isPkgInit :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ⊢ getClusterInit := by
  with_unfolding_all exact (isPkgInit_access (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed).trans sep_elim_left

end go_etcd_io.etcd.server.v3.embed
end Perennial
