/-
`v3rpc.newHealthNotifier` (`v3rpc/health.go`; item 4, the server start). Lean-first (no Rocq counterpart); the
vocabulary is `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvGrpcStart.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.google_golang_org.grpc.InvGrpcHealth

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`newHealthNotifier(hs, s)`** over grpc's (non-nil) health server returns a notifier, a
`*healthNotifier`, having set the health server's statuses to serving (`initServingStatuses`); the
logger's reader slot comes back. (pr-nocrash etcd#22675) It reads the election timeout's fields and,
with the `ServerHealthCheck` gate on, the health check timeout's (and only logs). -/
abbrev v3rpc.newHealthNotifier.spec : Prop :=
  ∀ (hs s lg : Loc) (fg : GoInterface) (et tm : w64) (hct : _root_.Perennial.time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗ ⌜hs ≠ null⌝ ∗ grpcHealthSrv hs ∗ srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
      cfgElectionTicksAddr (srvCfgAddr s) ↦□ et ∗ cfgTickMsAddr (srvCfgAddr s) ↦□ tm ∗
      srvCfgFieldAddr s go!"HealthCheckTimeout" ↦□ hct }}
    (App (App (Val (@! v3rpc.newHealthNotifier)) (Val #hs)) (Val #s))
  {{ (n : GoInterface), RET #n;
      ⌜∃ p : Loc, n = interface.mkOk (go.GoType.PointerType v3rpc.healthNotifier.ty) #p⌝ ∗ srvLgReader s }}

end spec

end EtcdGrove
end Perennial
