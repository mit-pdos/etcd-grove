/- Server-streaming dispatch for Maintenance.Snapshot (#102).
The caller supplies the method contract and the raw gRPC stream.
The handler receives one request and forwards it to the service.
An error before dispatch returns directly to gRPC. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvSsHandler

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The Snapshot service gets the request content and receive token
at the first message, together with an unused send token. -/
abbrev etcdserverpb._Maintenance_Snapshot_Handler.spec : Prop :=
  ∀ (Req Rep : StreamMsg GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (srv : GoInterfaceOk) (S : IProp GF) (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (st : GoInterface),
  Req.ty = etcdserverpb.SnapshotRequest.ty → Rep.ty = etcdserverpb.SnapshotResponse.ty →
  go.typeSetContains srv.ty etcdserverpb.MaintenanceServer.ty = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.SnapshotRequest) -∗ Req.own l) ∗
      grpcSsMethodOk #(methods srv.ty go!"Snapshot" srv.v) S Up Spec ∗
      grpcStreamSpecAt Spec ci γ Dn ∗ S ∗
      srvRawStreamIsW st γ Req Rep Up Dn ci cd ∗ srvRecvTok (Req := Req) γ [] ∗
      srvSendTok (Rep := Rep) γ [] ∗ streamAuxTok γ }}
    (streamHandlerCall (@! etcdserverpb._Maintenance_Snapshot_Handler) #(GoInterface.ok srv) #st)
  {{ (err : GoInterface), RET #err; go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S }}

end spec

end EtcdGrove
end Perennial
