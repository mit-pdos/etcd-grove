# #94 pin428 G2: `trace.isSpan` split (3a)

2026-12-16, zeldovich-proving-2 (branch `p2-pin428-g2/2026-12-16`). Group G2 of the pin428 batch: 18 pin-gate rows
(`otelgrpc.NewServerHandler.implOk` 6 `dyn`, `grpc.Server.Serve.wp_proof` 6 `dyn-cb`, `etcd_noRefusal` 6 `dyn-cb`;
methods `AddEvent End IsRecording RecordError SetAttributes SetStatus`), all from `trace.isSpan`, whose span type was
open.

## The change (meaning unchanged)

`Proof/go_opentelemetry_io/otel/trace/Defs.lean`, in the shape coordinator-E approved for `ctxChain` ((3a): a typed
part plus an explicit foreign disjunct marked `Perennial.callerSupplied`, cf. Perennial's `context.foreignCtxValue`):

- `trace.isSpanRaw sp`: the old body (the six method triples of a non-nil span of any type);
- `trace.isSpan sp := (∃ x : trace.noopSpan, ⌜sp = interface.mkOk trace.noopSpan.ty #x⌝) ∨ callerSupplied (trace.isSpanRaw sp)`;
- laws: `trace.isSpan_raw` (`[go_opentelemetry_io.otel.trace.Assumptions]`: the no-op span's methods are translated,
  `trace.isSpanRaw_noopSpan`), `trace.isSpan_of_raw`, `trace.isSpan_noopSpan` (the typed disjunct, no `Assumptions`);
  `trace.spanCtxOkRaw` with `trace.spanCtxOk_raw`/`_of_raw`.

Why the foreign disjunct is caller-supplied: a span reaches these specs through a context (a stats handler's or a
request's, `trace.spanCtxOk`/`spanCtxOkC`) or a tracer's `Start` (`traceutil.Tracer.Start`, otelgrpc's
`otelTracerOk`), and it is the span of the tracer the program configured: etcd builds otelgrpc only `if
s.Cfg.EnableDistributedTracing` (etcd d3feef9bc `server/etcdserver/api/v3rpc/grpc.go:67-69`) and always with
`otelgrpc.WithTracerProvider(traceProvider)`, the SDK provider (`server/embed/config_tracing.go:88-97`), whose spans are
not translated.

## otelgrpc's own claim (coordinator-E's condition, #94 7790513163)

The cs tag is honest only where the span comes from the caller. `otelgrpc.NewServerHandler.implOk` produces the stats
handler, and the span in the contexts its `TagRPC` returns (which `HandleRPC` then uses) is its own tracer's: with no
`WithTracerProvider` option, otel's global provider's. Routes considered:

- (a) a premise requiring the provider option: `otelSrvOptOk`/`otelCfgStep` allow no option (`⌜cv' = cv⌝`, or
  propagators only), and the server proofs' callers leave `EnableDistributedTracing` free with `TracerOptions = nil`
  (`MemberLessor.lean`, `MemberBuiltK.lean`, ...), so the strengthened premise of `v3rpc.Server`'s `grpcCfgOk` could
  not be discharged without a configuration premise up to the examples. Not taken.
- (b) the global provider's span (`internal/global`'s `nonRecordingSpan`, the delegate's) in the typed disjunct: not
  translated (no new trusted code). Not taken.
- (c) taken: `implOk`'s post is `grpcStatsHandlerOkRaw` (`otelgrpc/Defs.lean`: `statsCtxOkRaw`, `grpcRunCtxRaw`,
  `trace.spanCtxOkCRaw`, over `trace.isSpanRaw`), with `grpcStatsHandlerOk_of_raw` and its converse `grpcStatsHandlerOk_raw` (meaning-equal; both directions of each part
  inside, since the triples take and return the context fact) applied in `NewServerHandler.wp_proof`. So otelgrpc's
  direct rows stay `dyn` (its claim about its tracer's spans), and the cs tag appears only where the span is the
  caller's: `Serve`/`etcd_noRefusal` (the stats handler a precondition) and `implOk`'s option path
  (`otelSrvOptOk > ... > otelTracerProviderOk > otelTracerOk`, the caller's provider).

## Proofs touched

The callers that read a span's methods route through `trace.isSpan_raw` (the server's `Put`, `Range`, `RangeStream`,
`DeleteRange`, `Txn`, `Compact`, `LeaseGrant`, `LeaseRenew`, `LeaseRevoke`, `processInternalRaftRequestOnce`,
`raftRequest`, mvcc's `watchStream.Watch`); `trace.SpanFromContext.wp_proof` returns the no-op span through the typed
disjunct; `traceutil.Tracer.Start.implOk_witness` (the model returns otel's `noop.Span`, of package `trace/noop`, not
`trace.noopSpan`) through `trace.isSpan_of_raw`.

## Superseded by route (a) (#94 pin32 G2, 2026-12-17)

Route (a) was taken after all (coordinator-E, #94 7793765791): `otelgrpc.NewServerHandler`'s premise requires an
option setting the tracer provider (`otelSrvProvOpt`, `otelgrpc/Defs.lean`; `WithTracerProvider.spec` gives it for a
non-nil provider), so its post is `grpcStatsHandlerOk` again and the raw forms (`grpcStatsHandlerOkRaw`,
`statsCtxOkRaw`, `grpcRunCtxRaw`, `trace.spanCtxOkCRaw`, `trace.spanCtxOkRaw` and their laws) are gone.
`v3rpc.grpcCfgOk` carries `⌜C.tr = false⌝ ∨ ∃ o ∈ C.tos, otelSrvProvOpt o`, and the configuration premise the route
lacked is the examples' own: the etcdstart/dist facts that said `cfg.TracerOptions' = slice.nil` now say
`(cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false)` (their `ServerConfig` literals leave
tracing off). Ledger: "2026-12-17, #94 pin32", G2.
