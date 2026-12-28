/-
**A server stats handler** (split out of `InvGrpcServer.lean`, 2026-11-25,
`notes/phase7-endstate.md` §4): `grpcStatsHandlerOk h`, the property of the `stats.Handler` `h` which
`grpc.StatsHandler`'s spec takes (the option's kind `.stats h`,
`InvGrpcServer.lean`). Since 2026-12-04 (#81 D2 §1, ledger) a persistent definition, four triples on
the handler's methods, in place of an opaque `Prop` axiom: what the server's `serveStreams`,
`handleStream`, `processRPC` and its stream's `writeHeaderLocked`/`WriteStatus` call (the model's
`models/grpc/server.go`, `model_transport.go`, `stream.go`), and what otelgrpc's handler
does with a tracer whose spans are `trace.isSpan` (no spec claims it: etcd installs that handler only with
distributed tracing on, which `v3rpc.grpcCfgOk` excludes; its axiom was removed 2026-12-28).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcBase
public import GeneratedProof.google_golang_org.grpc.stats

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The prefix of OpenTelemetry's Go packages' paths (otel's `trace`, `baggage`, otelgrpc, ...). -/
def otelPkgPrefix : GoString := go!"go.opentelemetry.io/"

/-- **`k` is a context key of an OpenTelemetry package** (pure): a value of a named type declared in
a package under `go.opentelemetry.io/` (otel's `currentSpanKey`, of `trace.traceContextKeyType`;
otelgrpc's `gRPCContextKey{}` and `dialTargetContextKey{}`; baggage's key). -/
def statsOtelKey (k : GoInterface) : Prop :=
  ∃ (n : GoString) (args : List go.GoType) (v : val),
    k = interface.mkOk (go.GoType.Named n args) v ∧ otelPkgPrefix <+: n

/-- **`k` is a context key a stats handler leaves alone** (pure): a value of a named type declared
outside `go.opentelemetry.io/` (grpc's `mdIncomingKey{}`, `peerKey{}`, `streamKey{}`, net/http's,
etcd's keys). -/
def statsKeyKept (k : GoInterface) : Prop :=
  ∃ (n : GoString) (args : List go.GoType) (v : val),
    k = interface.mkOk (go.GoType.Named n args) v ∧ ¬ otelPkgPrefix <+: n

/-- **The contexts grpc's server hands a stats handler** (persistent): a run context (`grpcRunCtx`; so,
since 2026-12-16, a `*valueCtx`, `*cancelCtx` or `*timerCtx`, `grpcSrvCtxTy`, which a handler's `TagConn`
and `TagRPC` posts claim of what they return: otelgrpc's `TagConn` returns its argument, its `TagRPC` a
`context.WithValue`, v0.71.0 `stats_handler.go:95-97,162`),
with the chain forms of its library facts (`context.libCtxOk`, `trace.spanCtxOk`,
`http.netCtxOkC`, which `WithCancel` and the deadline constructors carry), and whose `Value(k)`
returns at every key of an OpenTelemetry package (`statsOtelKey`): otelgrpc's `handleRPC` reads
`ctx.Value(gRPCContextKey{})` (`stats_handler.go:327`; for a client's events also `dialTargetContextKey{}`), its `TagRPC`
the span key through `trace.SpanContextFromContext` (otelgrpc v0.71.0 `stats_handler.go:146`). -/
def statsCtxOk (ci : GoInterfaceOk) : IProp GF :=
  iprop(grpcRunCtx ci ∗ context.libCtxOk ci ∗ trace.spanCtxOk ci ∗ http.netCtxOkC ci ∗
    □ ∀ k : GoInterface, ⌜statsOtelKey k⌝ →
      _root_.Perennial.context.ctxValue ci k (fun _ => True))

instance statsCtxOk_persistent (ci : GoInterfaceOk) : Persistent (statsCtxOk (GF := GF) ci) := by
  unfold statsCtxOk; infer_instance

/-- **`child` answers every key a stats handler leaves alone as `parent` does** (persistent):
`ctx.Value(k)` and `context.value(ctx, k)`, as Perennial's chain says (`ctxValue`), at every key
`statsKeyKept`. What `TagConn`/`TagRPC` keep of their context (they add `WithValue` links at
OpenTelemetry's keys only). -/
def statsCtxFrom (parent child : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ (k : GoInterface) (R : GoInterface → Prop), ⌜statsKeyKept k⌝ -∗
    _root_.Perennial.context.ctxValue parent k R -∗ _root_.Perennial.context.ctxValue child k R)

instance statsCtxFrom_persistent (parent child : GoInterfaceOk) :
    Persistent (statsCtxFrom (GF := GF) parent child) := by
  unfold statsCtxFrom; infer_instance

/-- **`info` is a read-only `*stats.ConnTagInfo`** (persistent): what the server's `serveStreams`
passes to `TagConn` (`&stats.ConnTagInfo{RemoteAddr, LocalAddr}`, never written after). -/
def connTagInfoIs (info : Loc) : IProp GF :=
  iprop(∃ v : google_golang_org.grpc.stats.ConnTagInfo, info ↦□ v)

instance connTagInfoIs_persistent (info : Loc) : Persistent (connTagInfoIs (GF := GF) info) := by
  unfold connTagInfoIs; infer_instance

/-- **`info` is a read-only `*stats.RPCTagInfo`** (persistent): what the server's `handleStream`
passes to `TagRPC` (`&stats.RPCTagInfo{FullMethodName: stream.Method()}`, never written after). -/
def rpcTagInfoIs (info : Loc) : IProp GF :=
  iprop(∃ v : google_golang_org.grpc.stats.RPCTagInfo, info ↦□ v)

instance rpcTagInfoIs_persistent (info : Loc) : Persistent (rpcTagInfoIs (GF := GF) info) := by
  unfold rpcTagInfoIs; infer_instance

/-- **The metadata `md` of a stats event** (persistent): `nil`, or a read-only map whose values are
read-only slices (the server hands a handler a fresh `Copy()` of its header or trailer, or the
transport's incoming `MD`, and writes neither after). -/
def statsMDIs (md : GoMap) : IProp GF :=
  iprop(⌜md = map.nil⌝ ∨ ∃ ms : GMap GoString GoSlice, ownMap md DFrac.discard ms ∗
    [∗map] _k ↦ sl ∈ ms, ∃ vs : List GoString, sl ↦*□ vs)

instance statsMDIs_persistent (md : GoMap) : Persistent (statsMDIs (GF := GF) md) := by
  unfold statsMDIs; infer_instance

/-- **`ev` is a connection event of grpc's server** (persistent): a read-only `*stats.ConnBegin` or
`*stats.ConnEnd` with `Client` false (`serveStreams`'s `&stats.ConnBegin{}`, `&stats.ConnEnd{}`). -/
def connEvIs (ev : GoInterface) : IProp GF :=
  iprop(∃ l : Loc,
    (∃ v : google_golang_org.grpc.stats.ConnBegin,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.ConnBegin.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v) ∨
    (∃ v : google_golang_org.grpc.stats.ConnEnd,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.ConnEnd.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v))

instance connEvIs_persistent (ev : GoInterface) : Persistent (connEvIs (GF := GF) ev) := by
  unfold connEvIs; infer_instance

/-- **`ev` is an RPC event of grpc's server** (persistent): a read-only `*stats.Begin`, `*InHeader`,
`*InPayload`, `*OutHeader`, `*OutPayload`, `*OutTrailer` or `*End`, each with `Client` false (the
server's: `processRPC`'s `Begin` and `End`, `handleStream`'s `InHeader`, `writeHeaderLocked`'s
`OutHeader`, `WriteStatus`'s `OutTrailer`, the server stream's `InPayload`/`OutPayload`), never written
after it is handed over: its metadata maps read-only (`statsMDIs`), `InHeader`'s `LocalAddr` `nil` or a
`*net.TCPAddr` (the transport's peer's, `peer.peerHeld`; otelgrpc calls its `String()`), `End`'s error
`nil` or one `status.FromError` takes (`statusErrOk`; the server's `toRPCErr(err)`). (pinE grpcerr,
2026-12-16, #94) `End`'s error is a `*status.Error` (stated as the value, so that the methods
`statusErrOk` claims are that type's): the model's `processRPC` (`models/grpc/server.go:1176-1289`)
sets `end.Error = toRPCErr(err)` for `err ∉ {nil, io.EOF}` (`:1203-1210`, the only `stats.End` the
server builds), where `err` is `st.Err()` (`:1223`), `status.Errorf` (`:1244`), the handler's (or
stream interceptor's) error `appErr`, made a status error (`FromContextError(appErr).Err()`,
`:1281-1282`) unless `status.FromError` accepts it (`:1277`), returned at `:1285`, or `nil` (`:1288`). An `appErr` `FromError` accepts is, under the handler contracts'
`srvErrOk`, a `*status.Error`: a leaf `statusErrOk` error has a `GRPCStatus` method, so is a
`*status.Error` (`grpcErrMethodsOk`'s `grpcStatusIs`), and a `ctxWrapErr` chain holds none (no
`GRPCStatus` in its tree: `FromError` refuses it). `toRPCErr` (`rpc_util.go:1132-1156`) returns a
`*status.Error` as it is (`FromError` accepts it, `:1151-1153`; it is none of the values or types it
switches on first) and maps every other input to one (`errContextDeadline`/`errContextCanceled`,
`:1128-1129`; `status.Error`, `:1141`, `:1146`, `:1155`). -/
def rpcEvIs (ev : GoInterface) : IProp GF :=
  iprop(∃ l : Loc,
    (∃ v : google_golang_org.grpc.stats.Begin,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.Begin.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v) ∨
    (∃ v : google_golang_org.grpc.stats.InHeader,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.InHeader.ty) #l ∧
        v.Client' = false ∧ (v.LocalAddr' = GoInterface.nil ∨ ∃ a : Loc,
          v.LocalAddr' = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.TCPAddr.ty) #a)⌝ ∗
      l ↦□ v ∗ statsMDIs v.Header') ∨
    (∃ v : google_golang_org.grpc.stats.InPayload,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.InPayload.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v) ∨
    (∃ v : google_golang_org.grpc.stats.OutHeader,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.OutHeader.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v ∗ statsMDIs v.Header') ∨
    (∃ v : google_golang_org.grpc.stats.OutPayload,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.OutPayload.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v) ∨
    (∃ v : google_golang_org.grpc.stats.OutTrailer,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.OutTrailer.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v ∗ statsMDIs v.Trailer') ∨
    (∃ v : google_golang_org.grpc.stats.End,
      ⌜ev = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.stats.End.ty) #l ∧
        v.Client' = false⌝ ∗ l ↦□ v ∗ statsMDIs v.Trailer' ∗
      (⌜v.Error' = GoInterface.nil⌝ ∨ ∃ le : Loc,
        ⌜v.Error' = interface.mkOk
          (go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) #le⌝ ∗
        go_etcd_io.etcd.cache.v3.statusErrOk (interface.mkOk
          (go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) #le))))

instance rpcEvIs_persistent (ev : GoInterface) : Persistent (rpcEvIs (GF := GF) ev) := by
  unfold rpcEvIs; infer_instance

/-- **The `stats.Handler` `h` lets every connection and call run** (persistent; until 2026-12-04 an
axiomatized `Prop`, #81 D2 §1, ledger): `h` is a non-nil interface `ok hi`, and, from any goroutine,
any number of times, concurrently (no resource is consumed):
* `hi.TagConn(ctx, info)` and `hi.TagRPC(ctx, info)` (`info` read-only), at a context `ci` the server
  made (`isContext ci cd`, `statsCtxOk ci`), return a context `ci'` with the same `Done`, deadline and
  cancellation (`isContext ci' {cd with Values := vs}`), again one the server may hand on
  (`statsCtxOk ci'`), which answers every key outside OpenTelemetry's packages as `ci` does
  (`statsCtxFrom ci ci'`): grpc calls `TagConn` once per connection, whose returned context becomes the
  connection's (the parent of every call's), and `TagRPC` once per call, whose returned context becomes
  the call's (grpc-go v1.84 `server.go` `serveStreams`, `handleStream`; the model's
  `models/grpc/server.go:990-1004`, `1313-1324`);
* `hi.HandleConn(ctx, ev)` (`ConnBegin`, `ConnEnd`: `connEvIs`) and `hi.HandleRPC(ctx, ev)` (the
  server's events, `rpcEvIs`), at such a context, return.
otelgrpc's server handler (v0.71.0 `stats_handler.go`): `TagConn` returns its context, `HandleConn`
does nothing; `TagRPC` extracts the propagated span context and baggage, starts a span with its
tracer (etcd's provider) and stores it and its `*gRPCContext` with `WithValue` at otel's and
otelgrpc's keys; `HandleRPC` reads the event and the context and records span attributes, status and
end (`IsRecording`, `SetAttributes`, `SetStatus`, `AddEvent`, `End` on the context's span: `statsCtxOk`'s
`trace.spanCtxOk`, whose span is a `trace.isSpan`, which gives them all since 2026-12-04), and the call duration. (2026-12-28) No spec claims this of
it any more: with an SDK tracer its contexts hold SDK spans, which are not `trace.isSpan`. -/
def grpcStatsHandlerOk (h : GoInterface) : IProp GF :=
  iprop(∃ hi : GoInterfaceOk, ⌜h = GoInterface.ok hi⌝ ∗ □ (
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (info : Loc),
      {{ context.isContext ci cd ∗ statsCtxOk ci ∗ connTagInfoIs info }}
        (App (App (Val #(methods hi.ty go!"TagConn" hi.v)) (Val #(GoInterface.ok ci))) (Val #info))
      {{ (ci' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), RET #(GoInterface.ok ci');
          context.isContext ci' { cd with Values := vs } ∗ statsCtxOk ci' ∗ statsCtxFrom ci ci' }}) ∗
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (info : Loc),
      {{ context.isContext ci cd ∗ statsCtxOk ci ∗ rpcTagInfoIs info }}
        (App (App (Val #(methods hi.ty go!"TagRPC" hi.v)) (Val #(GoInterface.ok ci))) (Val #info))
      {{ (ci' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), RET #(GoInterface.ok ci');
          context.isContext ci' { cd with Values := vs } ∗ statsCtxOk ci' ∗ statsCtxFrom ci ci' }}) ∗
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ev : GoInterface),
      {{ context.isContext ci cd ∗ statsCtxOk ci ∗ connEvIs ev }}
        (App (App (Val #(methods hi.ty go!"HandleConn" hi.v)) (Val #(GoInterface.ok ci))) (Val #ev))
      {{ RET #(); True }}) ∗
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ev : GoInterface),
      {{ context.isContext ci cd ∗ statsCtxOk ci ∗ rpcEvIs ev }}
        (App (App (Val #(methods hi.ty go!"HandleRPC" hi.v)) (Val #(GoInterface.ok ci))) (Val #ev))
      {{ RET #(); True }})))

instance grpcStatsHandlerOk_persistent (h : GoInterface) :
    Persistent (grpcStatsHandlerOk (GF := GF) h) := by
  unfold grpcStatsHandlerOk; infer_instance

/-- **A handler with `grpcStatsHandlerOk` is not `nil`.** -/
theorem grpcStatsHandlerOk_ne_nil (h : GoInterface) :
    grpcStatsHandlerOk (GF := GF) h ⊢ ⌜h ≠ interface.nil⌝ := by
  iintro H
  iunfold grpcStatsHandlerOk at H
  icases H with ⟨%hi, %Heq, -⟩
  ipureintro
  subst Heq
  intro h; cases h

end defs

end EtcdGrove
end Perennial
