/-
`NewContextWithServerTransportStream(ctx, stream)` (the grpc model's `server.go`,
`context.WithValue(ctx, streamKey{}, stream)`; #81 stage B4: `processRPC` attaches the call's stream). Proved in `Proof/google_golang_org/grpc/NewContextWithServerTransportStream.lean`, over Perennial's `context.WithValue`.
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

/-- `NewContextWithServerTransportStream(ctx, …)` for a non-nil `ctx` returns, as a `Context`, a new `*valueCtx` `q`
(`context.WithValue`'s) whose fields hold `ctx`, grpc's key `streamKey{}` and the interface `stream`, for good (`↦□`:
nothing writes a `valueCtx`'s fields). What its `Value` answers, and that it is a context over a context
(Perennial's `ctxValue_valueCtx`, `isContext_valueCtx_notIntPtr`), follow from these fields. -/
abbrev grpc.NewContextWithServerTransportStream.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (stream : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (App (Val (@! google_golang_org.grpc.NewContextWithServerTransportStream)) (Val #(GoInterface.ok ctx))) (Val #stream))
  {{ (q : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q);
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□
        interface.mkOk google_golang_org.grpc.streamKey.ty #(zero_val google_golang_org.grpc.streamKey) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ (stream : GoInterface) }}

end spec

end EtcdGrove
end Perennial
