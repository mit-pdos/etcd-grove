/-
`metadata.NewIncomingContext(ctx, md)` (grpc's `metadata/metadata.go:235-237`,
`context.WithValue(ctx, mdIncomingKey{}, md)`, with its body since grpc-s1; spec grpc-s0, 2026-12-03,
#81 group S stage 0: the server transport's `operateHeaders` attaches the request's metadata). Proved
in `Proof/google_golang_org/grpc/metadata/NewIncomingContext.lean`, over Perennial's
`context.WithValue`.
-/
module

public import Proof.context.LibKeys
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.context.CtxValue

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

/-- `NewIncomingContext(ctx, md)` for a non-nil `ctx` returns, as a `Context`, a new `*valueCtx` `q`
(`context.WithValue`'s) whose fields hold `ctx`, grpc's key `mdIncomingKey{}` and `md` as an `MD`,
for good (`↦□`: nothing writes a `valueCtx`'s fields). What its `Value` answers follows from these
fields (Perennial's `ctxValue_valueCtx`); nothing is said here of the map `md` itself, which is the
caller's. -/
abbrev metadata.NewIncomingContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (md : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata }}
    (App (App (Val (@! google_golang_org.grpc.metadata.NewIncomingContext))
      (Val #(GoInterface.ok ctx))) (Val #md))
  {{ (q : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q);
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdIncomingKeyAny ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□
        interface.mkOk google_golang_org.grpc.metadata.MD.ty #md }}

end spec

end EtcdGrove
end Perennial
