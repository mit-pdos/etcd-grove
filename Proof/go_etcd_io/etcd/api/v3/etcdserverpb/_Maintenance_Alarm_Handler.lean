/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/_Maintenance_Alarm_Handler.lean` (#98). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Alarm_Handler
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The generated handler of `Maintenance.Alarm`: decode a `*AlarmRequest`, call `srv.Alarm` (directly or
through the interceptor chain, with `info.FullMethod = "/etcdserverpb.Maintenance/Alarm"`), as every
generated unary handler (`wp_unaryHandlerMd`; the build checks that this handler's body is
`unaryHandlerImpl` at these arguments). -/
theorem etcdserverpb._Maintenance_Alarm_Handler.wp_proof :
    etcdserverpb._Maintenance_Alarm_Handler.spec (GF := GF) (hG := hG) :=
  wp_unaryHandlerMd etcdserverpb._Maintenance_Alarm_Handler etcdserverpb.MaintenanceServer.ty
    etcdserverpb.AlarmRequest.ty etcdserverpb.AlarmResponse.ty go!"Alarm" go!"/etcdserverpb.Maintenance/Alarm"
    (by decide)

end proof

end EtcdGrove
end Perennial
