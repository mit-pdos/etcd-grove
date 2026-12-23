# #94 batch S, helper srvctx: the contexts grpc's server hands out (2026-12-16)

Branch `p2-pinS-srvctx/2026-12-16` (off `p2-pinS/2026-12-16` `9bd4b67995f`, which has helpers grpc and mw). Ledger entry
(for the lead to merge): `/shared/tmp/ps2/pinS/srvctx/ledger.md`. Go: grpc-go v1.84.0 and its model `models/grpc`,
go1.27.3 `context`, otelgrpc v0.71.0, otel trace v1.47.0 (etcd's `server/go.mod`).

## What changed

`grpcRunCtx ci` (`Proof/google_golang_org/grpc/InvGrpcBase.lean`) gains a last conjunct `⌜grpcSrvCtxTy ci⌝`, the new
`grpcSrvCtxTy ci := ci.ty = ptr valueCtx ∨ ci.ty = ptr cancelCtx ∨ ci.ty = ptr timerCtx`. `grpcRunCtx` is the first part of
`statsCtxOk`, so the one change reaches every context the two axioms claim `isContext` of:

- `grpc.Server.Serve.wp_proof`: the unary runs' contexts (`grpcRunOkMd`/`grpcRunNRMd` preconditions), the stream run's
  (`srvRawStreamIs`'s `Context()` post), the four stats-handler calls' (`grpcStatsHandlerOk`'s preconditions);
- `otelgrpc.NewServerHandler.implOk`: what `TagConn`/`TagRPC` return (`statsCtxOk ci'` in their posts) and the context
  handed to its tracer's `Start` (`otelTracerOk`'s precondition).

The type fact sits in a sibling of each `isContext` (through `statsCtxOk` → `grpcRunCtx` → `grpcSrvCtxTy`, within the
gate's `factFuel`). Nothing in the repository builds a `grpcRunCtx` (no proof unfolds it to prove it), so every consumer
(etcd's unary handlers and interceptors, grpc's transport proofs, `grpcStatsHandlerOk_combined`) only gets one more pure
fact: no caller proof changes. `grpcSrvCtxTy_of_runCtx` (new, proved); `ctxCauseOk_of_runCtx`'s pattern adjusted.

## Go evidence (every return path)

Constructors (go1.27.3 `context/context.go`): `WithValue` returns `&valueCtx{…}` (`:738`, panics before otherwise);
`WithCancel` a `*cancelCtx` (`:241-243`, `withCancel` `:274-281`); `WithTimeout` → `WithDeadlineCause` returns
`WithCancel(parent)` (`:639`) or a `*timerCtx` (`:641`, returns `:648`, `:657`).

- `TagConn`'s argument: `transport.SetConnection` then `peer.NewContext`, both `WithValue` (v1.84.0 `server.go:1072-1073`,
  `internal/transport/http2_server.go:1518-1519`, `peer/peer.go:75-76`; model `server.go:991`). `HandleConn` (both calls)
  gets `TagConn`'s return (`server.go:1075,1079,1085`; model `:993,997,1003`).
- `TagRPC`'s argument: `contextWithServer(stream.Context(), s)`, `WithValue` (`server.go:1538-1539,1786-1788`; model
  `:1297-1298,1502-1504`); the real code's optional `pprof.WithLabels` (`:1543`; `runtime/pprof/label.go:56-58`) and
  `newTraceContext` (`:1549`; `trace_withtrace.go:33-34`, x/net v0.57.0 `trace/trace.go:136-137`) are `WithValue` too.
- `HandleRPC`: `TagRPC`'s return (`server.go:1578-1579`; model `:1316-1317`); `processRPC`'s `End` at
  `NewContextWithServerTransportStream(…)`, `WithValue` (`server.go:1306,1636-1638`; model `:1187,1210,1361-1363`); the
  transport/server stream's calls (model `model_transport.go:1383,1433`, `stream.go:1135,1173`) at `s.Context()`:
  `TagRPC`'s return after `SetContext` (`server.go:1590`; model `:1328`), before it the transport's `WithTimeout`/`WithCancel`,
  maybe wrapped by `metadata.NewIncomingContext` (`WithValue`) (`http2_server.go:536-545`, `metadata/metadata.go:235-236`;
  model `model_transport.go:1096-1102`). `inTapHandle` (`http2_server.go:574-575`) could substitute any context; it is set
  only by the `InTapHandle` server option, which etcd never passes, and the model has none.
- A unary run's: `wrapUnaryHandler`'s `stream.Context()` (`server.go:1284`; model `:1168`), unary calls going straight to
  `sd.Handler(server, wrappedStream)` (`server.go:1446-1450`; model `:1262-1266`) with `wrappedStream = ss` (helper grpc);
  `ss.ctx = newContextWithRPCInfo(…)`, `WithValue` (`server.go:1429`, `rpc_util.go:1089-1090`; model `server.go:1248`,
  `stream.go:1044-1046`). A stream run's: the same `ss.Context()`.
- otelgrpc: `TagConn` returns its argument (`stats_handler.go:95-97`); `TagRPC`'s one return is
  `context.WithValue(ctx, gRPCContextKey{}, &gctx)` (`:162`; the key a comparable empty struct, `:27`); `Start` gets
  `trace.ContextWithRemoteSpanContext(…)` (`:145-149`) = `ContextWithSpan(…)` = `WithValue` (otel trace v1.47.0
  `context.go:29-30,21-22,13-14`).

All three types' methods are translated (`context.Assumptions`, which both axioms take). No class added.

## Per axiom

Measured: targeted VM build (18 targets incl. `v3rpc.Link`, `client/v3/Results`, `Server__Serve`, otelgrpc `ImplOk`,
`InvGrpcStatsCombined`, grpc transport proofs, the grpcdriver and QuePaxa handlers that use `grpcRunCtx`: 28737 jobs,
green), then `etc/PinCheck.lean --axioms` on both axioms (`/shared/tmp/ps2/pinS/srvctx/pin1.jsonl`): every `isContext`
occurrence resolves to `*context.{valueCtx,cancelCtx,timerCtx}.{Deadline,Done,Err,Value}`, all pinned by
`context.Assumptions`; no `dyn .Deadline/.Done/.Err` left.

| axiom | rows before | cleared | left (findings, unchanged) |
|---|---|---|---|
| `grpc.Server.Serve.wp_proof` | 14 | `.Deadline .Done .Err` | `.Value` (`context.ctxChain`'s foreign-root base case: Perennial-side), `.cancel` (`childCancelSpec`: Perennial-side), the six span methods (`trace.isSpan`: needs a shared model of otel's spans), `.Error .Is .Unwrap` (untyped error trees) |
| `otelgrpc.NewServerHandler.implOk` | 12 | `.Deadline .Done .Err` | `.Value`, `.cancel` (as above), the six span methods, `.Error` (dyn-cb, error trees) |

`.Value`: the `grpcRunCtx`/`statsCtxOk` occurrences are now pinned too, but the row stays for `ctxChain`'s base case.
Spans: pinning the span `TagRPC` stores would need the tracer's (etcd's SDK or no-op) span type, which no pin here fixes.

## NEW trusted entries

None. No new axioms, opaques or `sorry`.

## Forwarded unary calls (#102, 2026-12-23)

A client may wrap the unary run context for a retry. The Go implementation
of `context.value` (go1.27.3, context/context.go lines 776–802) can traverse
the parents of the built-in wrappers directly. A contract for a single
call to `ctx.Value` leaves that traversal unspecified. The added conjunct
`metadata.outgoingCtxOkC ci` in `grpcRunCtx` supplies the chain fact and
a model of the outgoing metadata. It leaves that model existential.

The guarantee is about the context that Serve hands the chain. An
interceptor that constructs a child context must justify its own additions.
For the existing transports the argument is as follows.

1. grpc-go v1.84.0 starts from Background or the HTTP request context
   (server.go lines 1024 and 1152). The default HTTP/2 path uses the Go
   server's base, connection and stream contexts (net/http/server.go
   lines 3562–3572 and 1953, net/http/internal/http2/server.go lines 394
   and 2087). The constructors above preserve lookup through the parents.
2. The transport adds cancellation or timeout and uses NewIncomingContext
   (internal/transport/http2_server.go lines 536–545 and handler_server.go
   lines 395–413). In metadata/metadata.go lines 230–262, 332 and 363 the
   incoming and outgoing keys are distinct private types. The incoming
   value cannot satisfy the outgoing lookup.
3. The connection, peer, server and stream wrappers add values at other
   keys (server.go lines 1072–1076, 1538–1539, 1575–1590, 1306 and 1429).
   No step installs outgoing metadata. See also models/grpc/server.go
   lines 983, 991, 1298, 1316, 1187 and 1248 and model_transport.go
   lines 1154–1160. The absent case uses no ownership of a metadata map.
4. The generated Range handler passes the run to its unary chain (etcd
   3a7049410881, etcdserverpb/rpc_grpc.pb.go lines 217–232). Prometheus
   v1.1.0 reporter.go lines 84–85 and 130 keeps the context, and otelgrpc
   v0.71.0 stats_handler.go lines 95–96 and 145–162 adds no outgoing key.

`examples/premisefix/streamctx.TestRunCtxChainUnary` checks all 16 choices
of TCP Serve or HTTP/2 ServeHTTP, Prometheus unary interceptor, otelgrpc
stats and deadline. A client probe arrives as incoming metadata. Each
chain consists of value, cancel and timer wrappers up to Background and
has no outgoing key. A positive control using NewOutgoingContext observes
rawMD and reads the marker back. The check covers the pinned configurations.
It does not establish ownership by reflection or cover custom HTTP base
contexts and arbitrary interceptor chains.
