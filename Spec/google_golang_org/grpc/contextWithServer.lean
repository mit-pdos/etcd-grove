/-
`contextWithServer(ctx, s)` (the grpc model's `server.go`, `context.WithValue(ctx, serverKey{}, s)`;
#81 stage B5: `handleStream` attaches the server to the call's context). Proved in `Proof/google_golang_org/grpc/contextWithServer.lean`, over Perennial's `context.WithValue`.
-/
module

public import Perennial.Proof.context.CtxValue
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import GeneratedProof.google_golang_org.grpc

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

/-- `contextWithServer(ctx, …)` for a non-nil `ctx` returns, as a `Context`, a new `*valueCtx` `q`
(`context.WithValue`'s) whose fields hold `ctx`, grpc's key `serverKey{}` and `gs` as a `*Server`, for good (`↦□`:
nothing writes a `valueCtx`'s fields). What its `Value` answers, and that it is a context over a context
(Perennial's `ctxValue_valueCtx`, `isContext_valueCtx_notIntPtr`), follow from these fields. -/
abbrev grpc.contextWithServer.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (gs : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (App (Val (@! google_golang_org.grpc.contextWithServer)) (Val #(GoInterface.ok ctx))) (Val #gs))
  {{ (q : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q);
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□
        interface.mkOk google_golang_org.grpc.serverKey.ty #(zero_val google_golang_org.grpc.serverKey) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs : GoInterface) }}

end spec

end EtcdGrove
end Perennial
