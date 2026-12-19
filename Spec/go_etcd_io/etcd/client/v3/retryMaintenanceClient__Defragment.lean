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

/-- The defragmentation wrapper passes the original options through to the stub. -/
abbrev retryMaintenanceClient.Defragment.spec : Prop :=
  ∀ (rmc conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbDefragmentRequest pbDefragmentResponse)
    (Q : DefragRespC → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.DefragmentRequest) (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryMaintenanceAt rmc conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Maintenance/Defragment" Spec ∗
      metadata.outMD ctx om ∗ □ ▷ attemptPre conn om Spec ⟨[]⟩ Q ∗ ctxOk ctx cd ∗ inp ↦ req ∗
      opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil⌝) }}
    (App (App (App (Val (rmc @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryMaintenanceClient.ty @!!
        go!"Defragment")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
     levelTok 0 ∗ ((∃ req' : etcdserverpb.DefragmentRequest, inp ↦ req') ∗ defragmentCallOut Q resp err) }}

end spec

end EtcdGrove
end Perennial
