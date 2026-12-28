/-
`peer.FromContext(ctx)` (grpc's `peer/peer.go`: `p, ok = ctx.Value(peerKey{}).(*Peer)`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.context.LibKeys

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

/-- `FromContext(ctx)` of a context whose peer is the transport's (`peer.peerCtxOk`) returns its peer, read-only, whose `Addr` is
a `*net.TCPAddr`, and true; or false (a context without one). -/
abbrev peer.FromContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.peer ∗ peer.peerCtxOk ctx }}
    (App (Val (@! google_golang_org.grpc.peer.FromContext)) (Val #(GoInterface.ok ctx)))
  {{ (l : Loc) (ok : Bool), RET PairV #l #ok; ⌜ok = false⌝ ∨
      (⌜ok = true⌝ ∗ ∃ (pv : google_golang_org.grpc.peer.Peer) (a : Loc),
        ⌜pv.Addr' = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.TCPAddr.ty) #a⌝ ∗ l ↦□ pv) }}

end spec

end EtcdGrove
end Perennial
