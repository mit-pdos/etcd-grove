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

/-- The full options slice forces append to allocate fresh storage for the repeatable policy. -/
abbrev retryMaintenanceClient.MoveLeader.spec : Prop :=
  ∀ (rmc conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbMoveLeaderRequest pbMoveLeaderResponse)
    (Q : MoveLeaderRespC → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.MoveLeaderRequest) (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryMaintenanceAt rmc conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Maintenance/MoveLeader" Spec ∗
      metadata.outMD ctx om ∗ □ ▷ attemptPre conn om Spec ⟨req.TargetID', []⟩ Q ∗ ctxOk ctx cd ∗ inp ↦ req ∗
      opts ↦*□ vs ∗ ⌜opts.len = opts.cap⌝ ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil⌝) }}
    (App (App (App (Val (rmc @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty @!!
        go!"MoveLeader")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
     levelTok 0 ∗ ((∃ req' : etcdserverpb.MoveLeaderRequest, inp ↦ req') ∗ moveLeaderCallOut Q resp err) }}

end spec

end EtcdGrove
end Perennial
