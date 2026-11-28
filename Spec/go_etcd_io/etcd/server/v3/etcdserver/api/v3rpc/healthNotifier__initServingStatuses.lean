/-
`v3rpc.healthNotifier.initServingStatuses` (`v3rpc/health.go`; pr-nocrash etcd#22675, from item 4's
`startServe`, which `newHealthNotifier` called until then). Lean-first (no Rocq counterpart); the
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

/-- **`hc.initServingStatuses()`** on a health notifier over grpc's health server `hs` with a zap
logger: it sets the aggregate entry's status, logs, and sets each per-check entry's (the package's
`healthCheckServiceNames`, `healthVars`). -/
abbrev v3rpc.healthNotifier.initServingStatuses.spec : Prop :=
  ∀ (hc hs lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗ structFieldRef v3rpc.healthNotifier go!"hs" hc ↦□ hs ∗ grpcHealthSrv hs ∗
      structFieldRef v3rpc.healthNotifier go!"lg" hc ↦□ lg ∗ zapLoggerOk lg }}
    (App (Val (hc @!! go.GoType.PointerType v3rpc.healthNotifier.ty @!! go!"initServingStatuses"))
      (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
