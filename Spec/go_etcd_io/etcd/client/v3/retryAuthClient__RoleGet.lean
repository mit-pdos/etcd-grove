/-
`(*clientv3.retryAuthClient).RoleGet(ctx, in, opts...)` (`client/v3/retry.go`; an auth query:
#102 item 5). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery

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
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `rac.RoleGet(ctx, in, opts...)` on a `*retryAuthClient` over a stub on a connection to `addr`:
`rac.ac.RoleGet(ctx, in, append(opts, withRepeatablePolicy())...)` (the options' slice full, `len = cap`: the
`append` reallocates): the call's answer
(`authReadOut`). -/
abbrev retryAuthClient.RoleGet.spec : Prop :=
  ∀ (rac conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbAuthRoleGetRequest pbAuthRoleGetResponse) (Φ : (pbAuthRoleGetResponse (GF := GF)).M → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd)
    (cd : context.ContextDesc (IProp GF)) (inp : Loc) (m : (pbAuthRoleGetRequest (GF := GF)).M)
    (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryAuthAt rac conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Auth/RoleGet" Spec ∗ metadata.outMD ctx om ∗ □ ▷ attemptPre conn om Spec m Φ ∗ ctxOk ctx cd ∗
      (pbAuthRoleGetRequest (GF := GF)).send inp m ∗ opts ↦*□ vs ∗ ⌜opts.len = opts.cap⌝ ∗ callOptsOk vs ∗
      ⌜(pbAuthRoleGetRequest (GF := GF)).wireLen m < grpcMsgMax⌝) }}
    (App (App (App (Val (rac @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryAuthClient.ty @!!
        go!"RoleGet")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((pbAuthRoleGetRequest (GF := GF)).send inp m ∗ authReadOut pbAuthRoleGetResponse Φ resp err) }}

end spec

end EtcdGrove
end Perennial
