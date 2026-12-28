/-
`peer.FromContext(ctx)` (grpc's `peer/peer.go:80-83`: `p, ok = ctx.Value(peerKey{}).(*Peer)`): the peer of a
context, which etcd's `(*authStore).AuthInfoFromTLS` reads. Proved in
`Proof/google_golang_org/grpc/peer/FromContext.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.context.LibKeys
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `peer.FromContext(ctx)`, for a context whose peer is grpc's transport's (`peer.peerCtxOk`): `(nil, false)`,
the value under `peerKey{}` being no `*Peer`, or `(p, true)` with `p` such a peer (`peer.peerHeld`: frozen, with
both addresses and no TLS `AuthInfo`). -/
abbrev peer.FromContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.peer ∗ peer.peerCtxOk ctx }}
    (App (Val (@! google_golang_org.grpc.peer.FromContext)) (Val #(GoInterface.ok ctx)))
  {{ (p : Loc) (ok : Bool), RET (PairV #p #ok);
      ⌜p = null ∧ ok = false⌝ ∨
      ⌜ok = true⌝ ∗ peer.peerHeld (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.peer.Peer.ty) #p) }}

end spec

end EtcdGrove
end Perennial
