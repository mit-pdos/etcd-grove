/- The generated Maintenance.HashKV stub accepts a persistent precondition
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

abbrev maintenanceClient.HashKV.spec : Prop :=
  ∀ (mc conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbHashKVRequest pbHashKVResponse)
    (Φ : HashKVRespC → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.HashKVRequest) (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗
      (maintenanceStubAt mc conn ∗ isEtcdConn conn addr ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.Maintenance/HashKV" Spec ∗ metadata.outMD ctx om ∗
      □ ▷ attemptPre conn om Spec ⟨req.Revision', []⟩ Φ ∗
      ctxOk ctx cd ∗ inp ↦ req ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil⌝) }}
    (App (App (App (Val (mc @!! go.GoType.PointerType etcdserverpb.maintenanceClient.ty @!! go!"HashKV"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
    levelTok 0 ∗ ((∃ req' : etcdserverpb.HashKVRequest, inp ↦ req') ∗ hashKVCallOut Φ resp err) }}

end spec

end EtcdGrove
end Perennial
