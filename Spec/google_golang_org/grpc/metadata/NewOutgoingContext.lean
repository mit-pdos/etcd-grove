/-
`metadata.NewOutgoingContext` (grpc, `metadata/metadata.go:243`): proved over grpc's translated body
(pinEb, 2026-12-16; until then names-only). Its callers are etcd's client (`withVersion`,
`WithRequireLeader`). Lean-first.
-/
module

public import Proof.context.LibKeysChain
public import Proof.google_golang_org.grpc.metadata.Outgoing

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.grpc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- `metadata.NewOutgoingContext(ctx, md)` with a map `md` the caller made read-only, whose `rawMD{md: md}`
is one grpc's `metadata` can store (`builtRawMDRaw`: lower-case keys, read-only values; view `f`): the new
`*valueCtx` `q` `context.WithValue(ctx, mdOutgoingKey{}, rawMD{md: md})` makes (grpc v1.84.0
`metadata/metadata.go:243-245`), its fields read-only (its parent `ctx`, its key and value), and its outgoing
metadata `f` (`metadata.outMD`, whatever `ctx` is: the chain stops at grpc's own key). -/
abbrev metadata.NewOutgoingContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (md : GoMap) (f : GoString → Option (List GoString)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.metadata ∗
      metadata.builtRawMDRaw (interface.mkOk google_golang_org.grpc.metadata.rawMD.ty
        #({ md' := md, added' := slice.nil } : google_golang_org.grpc.metadata.rawMD)) f }}
    (App (App (Val (@! google_golang_org.grpc.metadata.NewOutgoingContext)) (Val #(GoInterface.ok ctx)))
      (Val #md))
  {{ (q : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q);
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdOutgoingKeyAny ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□
        (interface.mkOk google_golang_org.grpc.metadata.rawMD.ty
          #({ md' := md, added' := slice.nil } : google_golang_org.grpc.metadata.rawMD)) ∗
      metadata.outMD (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q)
        (some f) }}

end spec

end EtcdGrove
end Perennial
