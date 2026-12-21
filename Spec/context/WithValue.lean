/-
`context.WithValue`: the trust boundary (Perennial translates and proves `WithValue`, `Perennial.context.WithValue.wp_proof`, with a post that gives the new `*valueCtx`'s fields; this spec's context facts over them are not proved yet). Lean-first (no Rocq counterpart).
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

/-- `context.WithValue(parent, key, v)`: a context, not nil (a `valueCtx` over `parent`), for a
key of the auth store's two parameter types (as the backend's `Authenticate` passes),
`traceutil.StartTimeKey` (2026-10-12: the server's `Put` and `Txn`) or `traceutil.TraceKey{}`
(2026-10-14, unit P1b: `traceutil.EnsureTrace`) or clientv3's `keepAliveCtxKey{}` (2026-10-18, item
1, the client lease: `lessor.KeepAlive`); all empty structs,
comparable (`WithValue` panics on a nil or incomparable key). A `valueCtx`'s `Deadline`, `Done`
and `Err` are its parent's, so for any description of the parent (`mvcc.txnCtx`, at a
descriptor `cd`) the context is described by `cd` with other values; in particular (2026-10-12,
the request path's unit 2: `processInternalRaftRequestOnce` takes a `context.WithTimeout` of it,
which needs `isContext`), a context (`context.isContext`) gives a context. Its trace
(`traceutil.ctxTraceIs`, unit P1b): `v`'s for the key `TraceKey{}` (`valueCtx.Value` returns `v`
at an equal key), else its parent's (a key of another type is not equal to `TraceKey{}`, so
`Value(TraceKey{})` asks the parent); the two descriptions at the same values (a descriptor's
`Values` is read by no context predicate). Its incoming gRPC metadata (2026-10-28, the auth plan's
E3zb) is its parent's: `metadata.FromIncomingContext` reads `Value(mdIncomingKey{})`, which none of
the keys above equals (grpc's key is a type of its own), so the `valueCtx` asks the parent; stated per
heap (perheap step 0 and 1b, 2026-11-18, in place of an equation on the pure `metadata.incomingOf`):
every `md` that is the parent's incoming metadata (`metadata.ctxInMD`, over Perennial's chain) is
`c'`'s, since `c'` is a `*valueCtx` over `parent` whose fields are never written, at a key of another
type than grpc's, which `context.value` walks past to `parent`. Its `Value` method (C1's A2, 2026-10-28: the auth store's
`assign` reads the index and prefix the backend's `Authenticate` stored): Go's `valueCtx.Value(k)`
returns `v` when `k == key`, else `value(parent, k)`, which for the standard library's contexts
returns what `parent.Value(k)` does; stated for any pure property `R` of the result, at the key itself or at
`nil` or a key of another type (where Go's `==` on the two interfaces is false, with no panic, and
Lean's equality agrees); nothing is said of a key of `key`'s type at another value.
(#94 `dyn`, 2026-12-15) Each context `c'` the post names is a `*valueCtx` (`c'.ty = ptr
context.valueCtx.ty`): go1.27.3 `src/context/context.go:738` returns `&valueCtx{parent, key, val}`,
its only return (`:728-739`; Perennial's `context.WithValue.spec` returns the same type), so the
methods the post claims (`Deadline`, `Done`, `Err`, `Value`) are `*valueCtx`'s, which
`context.Assumptions` pins to their translated bodies. (#101 item 7, 2026-12-21) Its last conjunct is
that `*valueCtx`'s fields, as `wp_core` gives them (`c'` is `&valueCtx{parent, key, v}`, its fields never
written), so a description of the parent stated over its `Done`/`Err` alone carries to `c'`
(`mvcc.reqCtx_valueCtx`). -/
abbrev context.WithValue.spec : Prop :=
  ∀ (parent key : GoInterfaceOk) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      ⌜key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty ∨
        key.ty = go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty ∨
        key.ty = go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty ∨
        key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
          #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ ∨
        key.ty = go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty⌝ }}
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
        □ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜k = GoInterface.ok key ∨ ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty⌝ -∗
          ⌜k = GoInterface.ok key → R v⌝ -∗
          (⌜k ≠ GoInterface.ok key⌝ -∗
            {{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
            {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
          {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) ∗
        (∃ q : Loc, ⌜c' = interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q⌝ ∗
          _root_.Perennial.context.vctxField q ↦□ (interface.ok parent : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ (interface.ok key : GoInterface) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v) }}

end spec

end EtcdGrove
end Perennial
