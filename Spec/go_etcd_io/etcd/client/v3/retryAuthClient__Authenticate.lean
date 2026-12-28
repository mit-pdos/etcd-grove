/-
`(*clientv3.retryAuthClient).Authenticate(ctx, in, opts...)` (`client/v3/retry.go`; the auth plan's
C1, 2026-10-28). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec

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

/-- `rac.Authenticate(ctx, in, opts...)` on a `*retryAuthClient` over a stub on a connection to
`addr`: `rac.ac.Authenticate(ctx, in, opts...)` (no retry option added): the call's answer
(`authnCallOutE`). -/
abbrev retryAuthClient.Authenticate.spec : Prop :=
  ∀ (rac conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbAuthenticateRequestU pbAuthenticateResponse)
    (Φ Ψe : GoString → IProp GF) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (m : (pbAuthenticateRequestU (GF := GF)).M) (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryAuthAt rac conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr authnMethod Spec ∗ □ ▷ (∀ md, Spec md m Φ Ψe) ∗ ctxOk ctx cd ∗
      (pbAuthenticateRequestU (GF := GF)).send inp m ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜(pbAuthenticateRequestU (GF := GF)).wireLen m < grpcMsgMax⌝) }}
    (App (App (App (Val (rac @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryAuthClient.ty @!!
        go!"Authenticate")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((pbAuthenticateRequestU (GF := GF)).send inp m ∗ authnCallOutE Φ Ψe resp err) }}

end spec

end EtcdGrove
end Perennial
