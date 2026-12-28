/-
`(*clientv3.retryAuthClient).AuthEnable(ctx, in, opts...)` (`client/v3/retry.go`; translated for the auth
plan's E2h). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.client.v3.InvRefund
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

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

/-- `rac.AuthEnable(ctx, in, opts...)` on a `*retryAuthClient` over a stub on a connection to `addr`:
`rac.ac.AuthEnable(ctx, in, opts...)` (no retry option added: an admin call): the call's answer
(`authCallOut`). -/
abbrev retryAuthClient.AuthEnable.spec : Prop :=
  ∀ (rac conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbAuthEnableRequestU pbAuthEnableResponse) (Φ : Unit → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd)
    (cd : context.ContextDesc (IProp GF)) (inp : Loc) (m : (pbAuthEnableRequestU (GF := GF)).M)
    (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryAuthAt rac conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Auth/AuthEnable" Spec ∗ metadata.outMD ctx om ∗ adminReqPre vs (fun Ψ => attemptPre conn om Spec m Φ Ψ) ∗ ctxOk ctx cd ∗
      (pbAuthEnableRequestU (GF := GF)).send inp m ∗ opts ↦*□ vs ∗ callOptsOk vs) }}
    (App (App (App (Val (rac @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryAuthClient.ty @!!
        go!"AuthEnable")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((pbAuthEnableRequestU (GF := GF)).send inp m ∗ authCallOut Φ resp err) }}

end spec

end EtcdGrove
end Perennial
