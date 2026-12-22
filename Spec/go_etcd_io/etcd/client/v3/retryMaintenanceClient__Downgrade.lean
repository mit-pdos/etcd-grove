module

public import Proof.go_etcd_io.etcd.client.v3.InvMaintenance
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvMaintenanceStub

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The wrapper passes its arguments to the stub unchanged: unlike `MoveLeader`'s it adds no retry
policy (a downgrade request is not repeatable), and its contract is the stub's. -/
abbrev retryMaintenanceClient.Downgrade.spec : Prop :=
  ∀ (rmc conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbDowngradeRequest pbDowngradeResponse)
    (Q : DowngradeRespC → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.DowngradeRequest) (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryMaintenanceAt rmc conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Maintenance/Downgrade" Spec ∗
      metadata.outMD ctx om ∗ □ ▷ attemptPre conn om Spec ⟨req.Action', req.Version', []⟩ Q ∗ ctxOk ctx cd ∗ inp ↦ req ∗
      opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil ∧
        (pbDowngradeRequest (GF := GF)).wireLen ⟨req.Action', req.Version', []⟩ < grpcMsgMax⌝) }}
    (App (App (App (Val (rmc @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty @!!
        go!"Downgrade")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
     levelTok 0 ∗ ((∃ req' : etcdserverpb.DowngradeRequest, inp ↦ req') ∗ downgradeCallOut Q resp err) }}

end spec

end EtcdGrove
end Perennial
