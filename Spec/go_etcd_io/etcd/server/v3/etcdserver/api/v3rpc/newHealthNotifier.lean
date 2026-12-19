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

/-- The notifier installed at construction, including the sampled feature
flag. The two callbacks may use it long after startup. -/
def v3rpc.healthNotifierIs (hn : GoInterface) : IProp GF :=
  iprop(∃ (hc hs lg : Loc) (b : Bool),
    ⌜hn = interface.mkOk (go.GoType.PointerType v3rpc.healthNotifier.ty) #hc⌝ ∗
    structFieldRef v3rpc.healthNotifier go!"hs" hc ↦□ hs ∗ grpcHealthSrv hs ∗
    structFieldRef v3rpc.healthNotifier go!"lg" hc ↦□ lg ∗ zapLoggerOk lg ∗
    structFieldRef v3rpc.healthNotifier go!"stopGRPCServiceOnDefrag" hc ↦□ b)

instance v3rpc.healthNotifierIs_persistent (hn : GoInterface) :
    Persistent (v3rpc.healthNotifierIs (GF := GF) hn) := by
  unfold v3rpc.healthNotifierIs; infer_instance

/-- **`newHealthNotifier(hs, s)`** over grpc's (non-nil) health server returns a notifier, having
set the health server's status to serving; the logger's reader slot comes back. -/
abbrev v3rpc.newHealthNotifier.spec : Prop :=
  ∀ (hs s lg : Loc) (fg : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗ ⌜hs ≠ null⌝ ∗ grpcHealthSrv hs ∗ srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗
      srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg }}
    (App (App (Val (@! v3rpc.newHealthNotifier)) (Val #hs)) (Val #s))
  {{ (n : GoInterface), RET #n; srvLgReader s ∗ v3rpc.healthNotifierIs n }}

end spec

end EtcdGrove
end Perennial
