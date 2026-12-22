/-
`clientv3.maintenance.Downgrade(ctx, action, version)` (`client/v3/maintenance.go:336`, #102 item 10):
an unknown `action` is an error at once; otherwise
`m.remote.Downgrade(ctx, &pb.DowngradeRequest{Action, Version}, m.callOpts...)` on the client's own
connection, then `ContextError(ctx, err)`. Lean-first (no Rocq counterpart).

Generic in the service: the caller names the method's spec `Spec` at the connection's addresses and
proves `attemptPre` of the request `⟨action, version, []⟩` for its `Q`, which a successful reply has.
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

/-- **`m.Downgrade(ctx, action, ver)`** on a `*maintenance` whose remote is the retry client over
`conn` (`maintenanceRemoteAt`), a connection to `addr` whose `/etcdserverpb.Maintenance/Downgrade`
meets `Spec`, at the context's outgoing metadata `om`. For a known action (`downgradeActionOk`) the
caller gives a `Q` every attempt of the request `⟨action, ver, []⟩` may promise; an unknown action
sends nothing and asks nothing. On `nil` the action was known, and the reply, whose version can be
read, has `Q`; otherwise an error the client may return (`clientErr`, `statusErrOk`) and a nil reply.
An error says nothing about whether the member acted on the request. The version is at most `2 ^ 30`
bytes (`strsSizeOk`: the request's encoding is below `grpcMsgMax`). -/
abbrev maintenance.Downgrade.spec : Prop :=
  ∀ (mp conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbDowngradeRequest pbDowngradeResponse)
    (Q : DowngradeRespC → IProp GF) (ci : GoInterfaceOk) (om : GrpcMd)
    (cd : context.ContextDesc (IProp GF)) (action : w32) (ver : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (maintenanceRemoteAt mp conn ∗ isEtcdConn conn addr ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.Maintenance/Downgrade" Spec ∗ metadata.outMD ci om ∗
      (⌜downgradeActionOk action⌝ → □ ▷ attemptPre conn om Spec ⟨action, ver, []⟩ Q) ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ ⌜strsSizeOk [ver]⌝) }}
    (App (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"Downgrade")) (Val #(GoInterface.ok ci))) (Val #action)) (Val #ver))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
     levelTok 0 ∗ ⌜err = GoInterface.nil → downgradeActionOk action⌝ ∗ downgradeCallOut Q resp err }}

end spec

end EtcdGrove
end Perennial
