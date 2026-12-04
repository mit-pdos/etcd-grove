/-
`peer.NewContext(ctx, p)` (grpc's `peer/peer.go:75-77`, `context.WithValue(ctx, peerKey{}, p)`; #81 stage
B6: the server's `serveStreams` attaches the connection's peer). Proved in `Proof/google_golang_org/grpc/peer/NewContext.lean`, over Perennial's `context.WithValue`.
-/
module

public import Perennial.Proof.context.CtxValue
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import GeneratedProof.google_golang_org.grpc.peer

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

/-- `NewContext(ctx, …)` for a non-nil `ctx` returns, as a `Context`, a new `*valueCtx` `q`
(`context.WithValue`'s) whose fields hold `ctx`, grpc's key `peerKey{}` and `p` as a `*Peer`, for good (`↦□`:
nothing writes a `valueCtx`'s fields). What its `Value` answers, and that it is a context over a context
(Perennial's `ctxValue_valueCtx`, `isContext_valueCtx_notIntPtr`), follow from these fields. -/
abbrev peer.NewContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.peer }}
    (App (App (Val (@! google_golang_org.grpc.peer.NewContext)) (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (q : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q);
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□
        interface.mkOk google_golang_org.grpc.peer.peerKey.ty #(zero_val google_golang_org.grpc.peer.peerKey) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.peer.Peer.ty) #p : GoInterface) }}

end spec

end EtcdGrove
end Perennial
