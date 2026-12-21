/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/_Maintenance_MoveLeader_Handler.lean` (#101 item 10). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_MoveLeader_Handler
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

/-- The generated handler of `Maintenance.MoveLeader`: decode a `*MoveLeaderRequest`, call `srv.MoveLeader` (directly or
through the interceptor chain, with `info.FullMethod = "/etcdserverpb.Maintenance/MoveLeader"`), as every
generated unary handler (`wp_unaryHandlerMd`; the build checks that this handler's body is
`unaryHandlerImpl` at these arguments). -/
theorem etcdserverpb._Maintenance_MoveLeader_Handler.wp_proof :
    etcdserverpb._Maintenance_MoveLeader_Handler.spec (GF := GF) (hG := hG) :=
  wp_unaryHandlerMd etcdserverpb._Maintenance_MoveLeader_Handler etcdserverpb.MaintenanceServer.ty
    etcdserverpb.MoveLeaderRequest.ty etcdserverpb.MoveLeaderResponse.ty go!"MoveLeader" go!"/etcdserverpb.Maintenance/MoveLeader"
    (by decide)

end proof

end EtcdGrove
end Perennial
