# #94 batch S, helper mw: otelgrpc's server handler and grpc-prometheus's server metrics (2026-12-16)

Branch `p2-pinS-mw/2026-12-16` (off `p2-pinS/2026-12-16` `9f31a1bdbbc`). Rows: `/shared/tmp/ps2/pinS/mw/rows.txt` (58).
Ledger entry (for the lead to merge): `/shared/tmp/ps2/pinS/mw/ledger.md`. Go read from the module cache at etcd's
`server/go.mod` versions: otelgrpc v0.71.0, go-grpc-middleware `providers/prometheus` v1.1.0 and `v2` v2.3.4;
grpc's model `models/grpc` (grpc-go v1.84.0).

## What changed

- **`promSrvMetrics` and `grpcProtoCodec` are no longer `axiom` predicates.** `promSrvMetrics m := □ promSrvMetricsRaw m`
  with `opaque promSrvMetricsRaw` (`Proof/google_golang_org/grpc/InvGrpcProm.lean`; its persistence, an axiom until now,
  is a proved instance), `opaque grpcProtoCodec` (`InvGrpcServer.lean:117`, same signature). An `axiom` declaring a
  predicate is a constant, not a claim; but the pin gate requires a witness to rest on Lean's three axioms only, and N5's
  two witnesses (`ImplOkWitness.lean`) rested on these ("rests on [grpcProtoCodec, promSrvMetrics]", pingate4's raw run).
  The pattern is `srvReqCtxRaw`'s (`Proof/net/http/ReqContext.lean`). Three axioms leave the TCB baseline:
  `promSrvMetrics`, `promSrvMetrics_persistent`, `grpcProtoCodec`.
- **`ServerMetrics.Describe` translated with its body** (goose `translate`, server_metrics.go:84-92): `NewServerMetrics`'
  post claims `prometheus.describes` of the `*ServerMetrics` it returns (already stated at `interface.mk (ptr
  ServerMetrics) #m`), so the claim is now about the real method (`MethodUnfold (ptr ServerMetrics) "Describe"`, pinned
  by the package's `Assumptions`, which `NewServerMetrics.implOk` takes).
- **`otelgrpc.NewServerHandler` over an `opaque` body** (the N recipe): goose `trusted`, `opaque NewServerHandler.impl`
  (`TrustedCode/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc.lean`), axiom
  `otelgrpc.NewServerHandler.implOk : implSpec NewServerHandler.impl` (`Proof/.../otelgrpc/ImplOk.lean`, the old spec,
  binders `[otelgrpc.Assumptions] [context.Assumptions]`), `otelgrpc.NewServerHandler.wp_proof` a theorem. The returned
  handler's methods: `serverHandler.TagConn` and `serverHandler.HandleConn` translated with their bodies (`stats_handler.go:95-97`
  `return ctx`, `:100-101` empty); `serverHandler.TagRPC` and `serverHandler.HandleRPC` goose `trusted` (opaque). Caller
  unchanged (`v3rpc/Link.lean` passes the instance implicitly). `etc/axiom-tok-allow.txt`: its `trunc` line renamed.

## Per axiom

| axiom | class | rows | outcome |
|---|---|---|---|
| `otelgrpc.NewServerHandler.implOk` (was `.wp_proof`) | G1 | 17 (1 unpinned, 15 dyn, 1 dyn-cb) | **pinned + methods pinned**: the `unpinned` row and `.TagConn .TagRPC .HandleConn .HandleRPC` clear (5). **Finding** for the other 12 (below). |
| `grpc_prometheus.NewServerMetrics.implOk` | G1 | 1 (`.Describe`) | **type already pinned; method translated**: clears. |
| `grpc_prometheus.ServerMetrics.InitializeMetrics.implOk` | P | 20 (17 dyn/dyn-cb, 3 unpinned) | **witness made valid** (N5's `implOk_witness`, no longer resting on axiom predicates): the 17 dyn/dyn-cb rows clear. The 3 `unpinned google.golang.org/grpc.ServerStream.*` rows are a **gate false positive** (below). |
| `grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk` | G3 | 17 (3 dyn, 14 dyn-cb) | **witness made valid** (N5's): all 17 clear. |
| `grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk` | G3 | 3 (`.Error .Is .Unwrap`) | **finding** (unchanged from N5): the witness needs a shared model of `promUnaryIc` (below). |

### Go evidence for every claimed type (all return paths)

- `NewServerHandler` returns `*serverHandler`: otelgrpc v0.71.0 `stats_handler.go:49-92`; its only `return` is `return h`
  (`:91`), `h := &serverHandler{config: c}` (`:55`); the meters' errors go to `otel.Handle` and fall through (`:70-89`).
  The returned handler's methods are `(*serverHandler)`'s: `TagConn` `:95`, `HandleConn` `:100`, `TagRPC` `:104-163`,
  `HandleRPC` `:166-182` (calling the embedded `(*config).handleRPC`, `:320-448`).
- `NewServerMetrics` returns `*ServerMetrics` (go-grpc-middleware providers/prometheus v1.1.0 `server_metrics.go:29-79`,
  pinned by N5's statement, unchanged); `(*ServerMetrics).Describe` `:84-92`.

### Findings

- **`NewServerHandler`'s 12 remaining rows** (`.Deadline .Done .Err .Value .cancel` of `context.isContextDef`, `.End
  .AddEvent .RecordError .IsRecording .SetAttributes .SetStatus` of `trace.isSpan`, `.Error` dyn-cb): the contexts and
  spans of `grpcStatsHandlerOk`'s `TagConn`/`TagRPC` posts (`ci'`) and of the tracer's `Start` precondition inside the
  option premise (`otelTracerOk`). `TagRPC`'s context is `context.WithValue(...)` (`:162`) of the tracer's `Start`'s
  context, whose type is the tracer's (etcd's SDK provider or a no-op one), and `TagConn`'s is its argument: no fixed
  type to pin, and the rows are keyed by method name, so all occurrences would have to be fixed. A witness of
  `NewServerHandler.implOk` would have to prove `grpcStatsHandlerOk` of a `*serverHandler`, whose `TagRPC`/`HandleRPC`
  are now opaque: **witness needs a shared model of otelgrpc's `serverHandler` (an axiomatized type) and of otel's
  tracer and spans (`otelTracerOk`, `trace.isSpan`)**, i.e. `TagRPC`/`HandleRPC` translated over a model of otel's SDK.
  (The alternative, restating `grpcStatsHandlerOk`'s `TagRPC`/`HandleRPC` triples as NEW method axioms over the
  opaques, with witnesses (a `TagRPC` returning its context meets the stated triple), needs a handler representation
  predicate for their premise, i.e. `serverHandler`'s struct translated; not done.)
- **`UnaryServerInterceptor`**: the real interceptor returns the handler's result unchanged (v2.3.4
  `interceptors/server.go:16-28`, `return resp, err` `:26`), so its `.Error/.Is/.Unwrap` rows restate the handler's
  error facts; the pass-through model would witness `srvInterceptorOk`/`srvInterceptorNR`, but the post's
  `⌜promUnaryIc ic⌝` (an `opaque` `Prop`, `Defs.lean:61`) is made only by this axiom: witness needs a shared model of
  `promUnaryIc` (`ic` is `interceptors.UnaryServerInterceptor(&reportable{nil, m})`: go-grpc-middleware v2's
  `interceptors` translated). **For E**: the gate's witness check replaces *every* `opaque` application of the
  statement by a metavariable, so a "witness" choosing `promUnaryIc := fun _ => True` would pass it mechanically; it is
  not the axiom's real post (7742502006), and `promUnaryIc` is consumed elsewhere (`v3rpc/UnaryChain.lean`), so such a
  per-axiom reinterpretation proves nothing jointly. Not done; the gate may want to restrict substitution to opaques of
  type `val` (the bodies).
- **The 3 `unpinned google.golang.org/grpc.ServerStream.{Context,RecvMsg,SendMsg}` rows of `InitializeMetrics` are a
  gate false positive.** They come from `grpcSrvNew` (pre and post, pass-through), whose registered unary handlers are
  `wrapUnaryClosure` (`InvGrpcServer.lean:404-414`), the literal of grpc's `Server.wrapUnaryHandler.impl`
  (`Code/google_golang_org/grpc/chunk0.lean:19239`), which calls `MethodResolve ServerStream.ty "RecvMsg"` (and
  `Context`, `SendMsg`) on its stream. `ServerStream` is a **named interface type** (`ServerStream.underlying` is a
  `go.GoType.InterfaceType`, `chunk0.lean:27174`), and Perennial resolves `MethodResolve t m` for `t ≤u InterfaceType`
  by the value's dynamic type (`go.InterfaceSemantics.method_interface_ok`, `Perennial/Golang/Defn/Interface.lean:146-150`):
  `methods i.ty m i.v`, no table entry of `ServerStream`. The gate's `isInterfaceType` (`etc/PinCheck.lean:170`) only
  recognizes a type that *renders* as `InterfaceType…`; `ServerStream.ty` renders as its name, so the walk keys it as the
  fixed entry `google.golang.org/grpc.ServerStream.Context`. **Fix (gate owner):** treat a `Named` type `X.ty` whose
  `X.underlying` definition is a `go.GoType.InterfaceType` as an interface type (then these are `dyn .Context/.RecvMsg/
  .SendMsg`, which `InitializeMetrics`' valid witness clears). The same false positive elsewhere in the baseline:
  `internal/reflectlite.Type.Elem` (14 axioms), `prometheus.Counter.Inc`. No statement change can remove them honestly:
  the statement names the real closure.

## NEW trusted entries (for E)

- `otelgrpc.NewServerHandler` (goose `trusted`, `opaque NewServerHandler.impl`; otelgrpc v0.71.0 `stats_handler.go:49-92`).
- `(*otelgrpc.serverHandler).TagRPC` (goose `trusted`, opaque; `stats_handler.go:104-163`).
- `(*otelgrpc.serverHandler).HandleRPC` (goose `trusted`, opaque; `stats_handler.go:166-182`).
- No new claim: `NewServerHandler.implOk` is the old axiom restated over the opaque (with the package's `Assumptions`);
  the two methods' behavior is claimed by its post, as before.
- Translated (not trusted): `(*otelgrpc.serverHandler).TagConn`, `.HandleConn`, `(*grpc_prometheus.ServerMetrics).Describe`.

## Checked

Targeted VM build (`ImplOkWitness`, otelgrpc `NewServerHandler`, `v3rpc.Link`, `InvGrpcStart`, `BaseStart`, grpc
`NewServer`, `CustomCodec`: 27334 jobs, green), then `etc/PinCheck.lean --axioms` on the five axioms: both grpc-prometheus
witnesses accepted (no extra classes); `NewServerMetrics.implOk` no finding; `NewServerHandler.implOk` no `unpinned`
row and no handler-method row. Rows expected to clear: 40 of 58 (otelgrpc 5, `NewServerMetrics` 1, `InitializeMetrics`
17, `StreamServerInterceptor` 17); left 18 (otelgrpc 12, `InitializeMetrics`' 3 `ServerStream.*` gate false positives,
`UnaryServerInterceptor` 3). `etc/gen-init.py --check`, `etc/tier-check.py --check`, `etc/gen-link.py --v3rpc` unchanged.
