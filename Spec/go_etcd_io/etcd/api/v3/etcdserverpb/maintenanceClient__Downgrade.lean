/- The generated Maintenance.Downgrade stub accepts a persistent precondition
for all possible attempts on this connection. -/
module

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

/-- **`c.Downgrade(ctx, in, opts...)`** on a stub over a connection to `addr` whose
`/etcdserverpb.Maintenance/Downgrade` meets `Spec`, for a request the caller owns, without unknown
fields and within gRPC's bound, and a `Q` every attempt of it may promise: on `nil`, a reply whose
version can be read, with `Q` of it; otherwise a client error and a nil reply. The request comes back
with some content (marshaling writes its size cache). -/
abbrev maintenanceClient.Downgrade.spec : Prop :=
  ∀ (mc conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbDowngradeRequest pbDowngradeResponse)
    (Φ : DowngradeRespC → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.DowngradeRequest) (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗
      (maintenanceStubAt mc conn ∗ isEtcdConn conn addr ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.Maintenance/Downgrade" Spec ∗ metadata.outMD ctx om ∗
      □ ▷ attemptPre conn om Spec ⟨req.Action', req.Version', []⟩ Φ ∗
      ctxOk ctx cd ∗ inp ↦ req ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil ∧
        (pbDowngradeRequest (GF := GF)).wireLen ⟨req.Action', req.Version', []⟩ < grpcMsgMax⌝) }}
    (App (App (App (Val (mc @!! go.GoType.PointerType etcdserverpb.maintenanceClient.ty @!! go!"Downgrade"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
    levelTok 0 ∗ ((∃ req' : etcdserverpb.DowngradeRequest, inp ↦ req') ∗ downgradeCallOut Φ resp err) }}

end spec

end EtcdGrove
end Perennial
