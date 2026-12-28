/-
`context.WithValue` at etcd's keys, over Perennial's spec of it (which gives the new `*valueCtx`'s fields). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange
public import Perennial.Proof.context
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Code.go_etcd_io.etcd.client.v3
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
variable [package_sem : context.Assumptions]

/-- `context.WithValue(parent, key, v)`: a context, not nil (a `*valueCtx` over `parent`), for a key of
etcd's five, all empty structs: the auth store's two parameter keys (the backend's `Authenticate`),
`traceutil.StartTimeKey{}` (the server's `Put` and `Txn`), `traceutil.TraceKey{}` (`traceutil.EnsureTrace`)
and clientv3's `keepAliveCtxKey{}` (`lessor.KeepAlive`). `WithValue` panics on a nil or incomparable key.

* A `valueCtx`'s `Deadline`, `Done` and `Err` are its parent's, so a description of the parent
  (`mvcc.txnCtx`, `context.isContext`, at a descriptor `cd`) describes the new context at `cd` with other
  values (a descriptor's `Values` is read by no context predicate).
* What it answers to `Value` (`context.valueFromParent`): `v` at `key`, and at `nil` or a key of another type
  what the parent does, both along the parent chain (`context.ctxValue`), as Go's `value`
  (go1.27.3 `src/context/context.go:776-800`) reads it. From it: its trace (`traceutil.ctxTraceIs`) is `v`'s
  for the key `TraceKey{}`, else the parent's; its incoming gRPC metadata (`metadata.ctxInMD`) is the parent's.
* It is a `*valueCtx` (`context.go:738`, `WithValue`'s only return), whose fields are never written: the
  last conjunct, from which a description of the parent stated over its `Done`/`Err` alone carries to it
  (`mvcc.reqCtx_valueCtx`). -/
abbrev context.WithValue.spec : Prop :=
  ∀ (parent key : GoInterfaceOk) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      ⌜key = ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty,
            #(zero_val go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex)⟩ ∨
          key = ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty,
            #(zero_val go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix)⟩ ∨
          key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey)⟩ ∨
          key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ ∨
          key = ⟨go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty,
            #(zero_val go_etcd_io.etcd.client.v3.keepAliveCtxKey)⟩⌝ }}
    (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
      (Val #(GoInterface.ok key))) (Val #v))
  {{ (c : GoInterface), RET #c; ⌜c ≠ GoInterface.nil⌝ ∗
      □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗
        ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
          ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
          mvcc.txnCtx c' { cd with Values := vs }) ∗
      □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
        ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
          ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
          context.isContext c' { cd with Values := vs }) ∗
      ∃ (c' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), ⌜c = GoInterface.ok c'⌝ ∗
        ⌜c'.ty = go.GoType.PointerType _root_.Perennial.context.valueCtx.ty⌝ ∗
        □ (∀ md, metadata.ctxInMD parent md -∗ metadata.ctxInMD c' md) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗
          mvcc.txnCtx c' { cd with Values := vs }) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
          context.isContext c' { cd with Values := vs }) ∗
        □ (∀ t : Loc, ⌜key.ty = go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty ∧ t ≠ null ∧
            v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.traceutil.Trace.ty) #t⌝ -∗
          traceutil.ctxTraceIs c' (some t)) ∗
        □ (∀ o : Option Loc, ⌜key.ty ≠ go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty⌝ -∗
          traceutil.ctxTraceIs parent o -∗ traceutil.ctxTraceIs c' o) ∗
        context.valueFromParent parent c' key v ∗
        (∃ q : Loc, ⌜c' = interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q⌝ ∗
          _root_.Perennial.context.vctxField q ↦□ (interface.ok parent : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ (interface.ok key : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v) }}

end spec

end EtcdGrove
end Perennial
