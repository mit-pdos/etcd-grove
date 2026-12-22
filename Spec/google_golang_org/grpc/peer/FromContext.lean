/-
`peer.FromContext` (grpc-go v1.84.0 `peer/peer.go:90-93`: `p, ok = ctx.Value(peerKey{}).(*Peer)`), translated for
v3rpc's `logUnaryRequestStats` (2026-12-22). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.peer.Init
public import Proof.context.LibKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `FromContext(ctx)` of a context whose peer, if any, is the transport's (`peer.peerCtxOk`): no peer
(`nil, false`), or the transport's (`peer.peerHeld` of it as a `*Peer`: a read-only `Peer` with non-nil
`*net.TCPAddr` addresses). -/
abbrev peer.FromContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.peer ∗ peer.peerCtxOk ctx }}
    (App (Val (@! google_golang_org.grpc.peer.FromContext)) (Val #(GoInterface.ok ctx)))
  {{ (p : Loc) (ok : Bool), RET (PairV #p #ok);
      ⌜ok = false ∧ p = null⌝ ∨
      ⌜ok = true⌝ ∗ peer.peerHeld (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.peer.Peer.ty) #p) }}

end spec

end EtcdGrove
end Perennial
