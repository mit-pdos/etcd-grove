/-
`context.WithValue` over a stream handler's weak context (`srvCtxWeak`), at `traceutil.TraceKey{}`:
the trust boundary (Perennial translates `context` without `WithValue`'s body). Lean-first (no Rocq
counterpart); pr-nocrash/etcd-22774 (2026-11-27): since etcd-io/etcd#22774 `LeaseRenew` traces its
weak context (`traceutil.EnsureTrace`).
-/
module

public import Spec.context.WithValue
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.NetCtx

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

/-- `context.WithValue(parent, TraceKey{}, v)` (`context.WithValue.spec` at the trace's key, the
facts a stream handler's context has carried over too): a `*valueCtx` over `parent`, whose
`Deadline`, `Done` and `Err` are its parent's (the embedded `Context`'s methods, promoted), and whose
`Value(k)` at a key `k` of another type than `TraceKey` (`&cancelCtxKey`, net/http's keys) is
`context.value(parent, k)`, which asks `parent.Value(k)` for a context of a type `value()` does not
special-case and walks the standard library's chain otherwise. So a weak context (`srvCtxWeak`: its
clauses are `Deadline`, `Done`, `Err` and `Value(&cancelCtxKey)`, and `parentCancelCtx`, which calls
`Done` and `Value(&cancelCtxKey)`) gives a weak context at the same descriptor; nothing at net/http's
keys in the chain form (`http.netCtxOkC`) and the causes (`v3rpc.ctxCauseOk`: `Cause` reads
`Value(&cancelCtxKey)` and `Err()`) are the parent's (the reasons `traceutil.Tracer.Start.spec`
gives for `ContextWithSpan`, itself a `WithValue`). The trace, the incoming metadata and the
delegation of `Value` as `context.WithValue.spec` says. -/
abbrev context.WithValue.specWeak : Prop :=
  ∀ (parent : GoInterfaceOk) (v : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
    (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
      (Val #(interface.mkOk go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
        #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey) : GoInterface))) (Val #v))
  {{ (c' : GoInterfaceOk), RET #(GoInterface.ok c');
      □ (∀ md, metadata.ctxInMD parent md -∗ metadata.ctxInMD c' md) ∗
      □ (∀ t : Loc, ⌜t ≠ null ∧
          v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.traceutil.Trace.ty) #t⌝ -∗
        traceutil.ctxTraceIs c' (some t)) ∗
      □ (∀ (k : GoInterface) (R : GoInterface → Prop),
        ⌜k = interface.mkOk go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey) ∨
          ∀ k' : GoInterfaceOk, k = GoInterface.ok k' →
            k'.ty ≠ go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty⌝ -∗
        ⌜k = interface.mkOk go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey) → R v⌝ -∗
        (⌜k ≠ interface.mkOk go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
            #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⌝ -∗
          {{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
        {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
        {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) ∗
      □ (∀ cd : context.ContextDesc (IProp GF), srvCtxWeak parent cd -∗ srvCtxWeak c' cd) ∗
      □ (http.netCtxOkC parent -∗ http.netCtxOkC c') ∗
      □ (v3rpc.ctxCauseOk parent -∗ v3rpc.ctxCauseOk c') }}

end spec

end EtcdGrove
end Perennial
