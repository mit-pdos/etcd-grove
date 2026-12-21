/-
`clientv3.maintenance.MoveLeader(ctx, transfereeID)` (`client/v3/maintenance.go:331`, #101 item 10):
`m.remote.MoveLeader(ctx, &pb.MoveLeaderRequest{TargetID: transfereeID}, m.callOpts...)` on the
client's own connection, then `ContextError(ctx, err)`. Lean-first (no Rocq counterpart).

Generic in the service: the caller names the method's spec `Spec` at the connection's addresses and
proves `attemptPre` of the request `⟨transfereeID, []⟩` for its `Q`, which a successful reply has.
-/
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

/-- **`m.MoveLeader(ctx, t)`** on a `*maintenance` whose remote is the retry client over `conn`
(`maintenanceRemoteAt`, which `maintenanceObjS` gives), a connection to `addr` whose
`/etcdserverpb.Maintenance/MoveLeader` meets `Spec`, at the context's outgoing metadata `om`, for a
`Q` every attempt of the request `⟨t, []⟩` may promise: on `nil`, a non-nil reply with `Q` of some
reply; otherwise an error the client may return (`clientErr`, `statusErrOk`) and a nil reply. A
lost reply after the leader moved is an error: the caller must handle every error. -/
abbrev maintenance.MoveLeader.spec : Prop :=
  ∀ (mp conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbMoveLeaderRequest pbMoveLeaderResponse)
    (Q : MoveLeaderRespC → IProp GF) (ci : GoInterfaceOk) (om : GrpcMd)
    (cd : context.ContextDesc (IProp GF)) (t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (maintenanceRemoteAt mp conn ∗ isEtcdConn conn addr ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.Maintenance/MoveLeader" Spec ∗ metadata.outMD ci om ∗
      □ ▷ attemptPre conn om Spec ⟨t, []⟩ Q ∗ ctxOk ci cd ∗ ctxErrClient ci cd) }}
    (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"MoveLeader")) (Val #(GoInterface.ok ci))) (Val #t))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
     levelTok 0 ∗ moveLeaderCallOut Q resp err }}

end spec

end EtcdGrove
end Perennial
