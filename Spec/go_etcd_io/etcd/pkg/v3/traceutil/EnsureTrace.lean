/-
`traceutil.EnsureTrace` (`trace.go`: `ctx` itself if it carries a trace that is not empty, else
`context.WithValue(ctx, TraceKey{}, newTrace(...))`). Lean-first (no Rocq counterpart); unit P1b (2026-10-14): the trace owned (`ownTrace`,
`notes/decisions.md`, "Traces on the request path").

The returned context is described by the input's descriptor with other values: `WithValue`
derives a context with the parent's deadline and `Done` channel. The input is a `txnCtx`
(2026-10-12): an `isContext`, or a context whose `Done()` is `nil` (`context.TODO()`'s, at which
the apply package calls the txn package); the output is the same kind.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange
public import Perennial.Proof.context
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.context.LibKeys
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.NetCtx
public import Proof.context.ReqKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI _root_.Perennial.go_etcd_io.etcd.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

/-- `EnsureTrace(ctx, lg, op, fields...)`, `ctx` carrying the trace `o` (owned by the caller, empty
or not as `e`), the fields owned: a context like `ctx` (an `isContext` of `ctx` stays one),
carrying the trace `t` returned, owned, not empty: the caller's if not empty, else a new one; and
(2026-10-28, the auth plan's E3zb) `ctx`'s incoming gRPC metadata (`metadata.ctxInMD` carried over,
since perheap C1a, 2026-11-18: `ctx` itself, or a `context.WithValue` of it); and (R8, 2026-11-07) `ctx`'s span fact
(`trace.spanCtxOk`: `WithValue` at `TraceKey{}`, not otel's key, delegates otel's key to `ctx`).
(Premise fixes 6) The logger nil or a zap logger: a new trace keeps it (`ownTrace`).
(pr-nocrash/etcd-22774, 2026-11-27) Since etcd-io/etcd#22774 a new trace holds a child span of
`ctx`'s: `trace.SpanFromContext(ctx).TracerProvider().Tracer(instrumentationScope).Start(ctx, op,
trace.WithAttributes(fieldsToAttributes(fields)...))`, and the context returned is
`WithValue(ctx', TraceKey{}, t)` over the context `ctx'` `Start` returns. So, unless `ctx` carries a
trace that is not empty, `ctx`'s span is otel's (`trace.spanValOk`, what otel's tracers need), and the
post carries the facts `Start`'s triple carries (`trace.tracerStartOk`), the start time's among them
(`context.startTimeOk`, which `Tracer.Start` carried for the server's request path before). -/
abbrev traceutil.EnsureTrace.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (o : Option Loc) (e : Bool)
    (lg : Loc) (op : GoString) (fields : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil ∗ mvcc.txnCtx ctx cd ∗ traceutil.ctxTraceIs ctx o ∗
      traceutil.ownTraceOpt o e ∗ traceutil.ownFields fields ∗ zapLoggerOrNil lg ∗
      (⌜o.isSome ∧ e = false⌝ ∨ trace.spanValOk ctx) }}
    (App (App (App (App (Val (@! traceutil.EnsureTrace)) (Val #(GoInterface.ok ctx))) (Val #lg))
      (Val #op)) (Val #fields))
  {{ (ctx' : GoInterfaceOk) (t : Loc), RET (PairV #(GoInterface.ok ctx') #t);
      ⌜t ≠ null ∧ ∀ t0, o = some t0 → e = false → t = t0⌝ ∗ traceutil.ownTrace t false ∗
      traceutil.ctxTraceIs ctx' (some t) ∗
      □ (∀ md, metadata.ctxInMD ctx md -∗ metadata.ctxInMD ctx' md) ∗
      ∃ vs : GMap GoInterface GoInterface,
        mvcc.txnCtx ctx' { cd with Values := vs } ∗
        (context.isContext ctx cd -∗ context.isContext ctx' { cd with Values := vs }) ∗
        □ (trace.spanCtxOk ctx -∗ trace.spanCtxOk ctx') ∗
        □ (context.libCtxOk ctx -∗ context.libCtxOk ctx') ∗
        □ (context.startTimeOk ctx -∗ context.startTimeOk ctx') }}

/-- (pr-nocrash/etcd-22774) **`EnsureTrace` on a stream handler's weak context** (`srvCtxWeak`:
etcd's `cancellableContext`, the lease keep-alive stream's, which `LeaseRenew` traces since
etcd-io/etcd#22774): the same, the context returned a weak one too, and the facts at net/http's keys
and the causes (`http.netCtxOkC`, `v3rpc.ctxCauseOk`) carried over (otel's tracers and
`context.WithValue` make `*valueCtx`s over `ctx`, `traceutil.Tracer.Start.spec`'s reasons). -/
abbrev traceutil.EnsureTrace.specWeak : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (o : Option Loc) (e : Bool)
    (lg : Loc) (op : GoString) (fields : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil ∗ srvCtxWeak ctx cd ∗ traceutil.ctxTraceIs ctx o ∗
      traceutil.ownTraceOpt o e ∗ traceutil.ownFields fields ∗ zapLoggerOrNil lg ∗
      (⌜o.isSome ∧ e = false⌝ ∨ trace.spanValOk ctx) }}
    (App (App (App (App (Val (@! traceutil.EnsureTrace)) (Val #(GoInterface.ok ctx))) (Val #lg))
      (Val #op)) (Val #fields))
  {{ (ctx' : GoInterfaceOk) (t : Loc), RET (PairV #(GoInterface.ok ctx') #t);
      ⌜t ≠ null ∧ ∀ t0, o = some t0 → e = false → t = t0⌝ ∗ traceutil.ownTrace t false ∗
      traceutil.ctxTraceIs ctx' (some t) ∗
      □ (∀ md, metadata.ctxInMD ctx md -∗ metadata.ctxInMD ctx' md) ∗
      srvCtxWeak ctx' cd ∗
      □ (context.libCtxOk ctx -∗ context.libCtxOk ctx') ∗
      □ (http.netCtxOkC ctx -∗ http.netCtxOkC ctx') ∗
      □ (v3rpc.ctxCauseOk ctx -∗ v3rpc.ctxCauseOk ctx') }}

end spec

end EtcdGrove
end Perennial
