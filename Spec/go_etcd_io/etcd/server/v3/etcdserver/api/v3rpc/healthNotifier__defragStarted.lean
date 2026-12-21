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

abbrev v3rpc.healthNotifier.defragStarted.spec : Prop :=
  ∀ (hc hs lg : Loc) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗ structFieldRef v3rpc.healthNotifier go!"hs" hc ↦□ hs ∗ grpcHealthSrv hs ∗
      structFieldRef v3rpc.healthNotifier go!"lg" hc ↦□ lg ∗ zapLoggerOk lg ∗
      structFieldRef v3rpc.healthNotifier go!"stopGRPCServiceOnDefrag" hc ↦□ b }}
    (App (Val (hc @!! go.GoType.PointerType v3rpc.healthNotifier.ty @!! go!"defragStarted"))
      (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
