# `otelgrpc.NewServerHandler.wp_proof`: no condition on the options (false; fixed 2026-12-04)

**Target.** The trust-boundary axiom `otelgrpc.NewServerHandler.wp_proof`
(`Proof/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc/NewServerHandler.lean`, spec
`Spec/.../otelgrpc/NewServerHandler.lean`), with D2's restated post `grpcStatsHandlerOk h` (branch
`grpc-sa4/2026-12-04` at `48ef2e677c`), and its consumer `v3rpc.Server.wp_proof`. Review r22 of the grpc track
(`axiom` skill, 2026-12-03), adapted here; the fix is branch `grpc-otelopt/2026-12-04` (helper otelopt).
Real code: otelgrpc **v0.71.0** (etcd's `server/go.mod`), otel v1.47.0, otel/sdk v1.47.0, grpc v1.84.0, Go
go1.27.3.

## Verdict: UNSOUND (a missing premise on the options), on `lean` before D2

The four triples of `grpcStatsHandlerOk` hold of the real `*serverHandler` for the options etcd passes, and for
no options. But the precondition was only `sl ↦*□ os`, for **every** `os : List GoInterface`, and
`NewServerHandler` runs `o.apply(c)` on every element (`config.go:82-84`, `newConfig`). The old post
(`h ≠ nil ∧ grpcStatsHandlerOk h`, and before that the opaque) was false in the same way: the fault predates D2.
The earlier review `grpc-statshandler.md` read `newConfig` and missed it.

### Counterexample 1 (provable before the fix): a nil option

The program (`otelgrpc-newserverhandler-options/main.go.txt`):

```go
func Main() {
	h := otelgrpc.NewServerHandler(nil)
	if h == nil { panic("unreachable per spec") }
}
```

Run (a module at otelgrpc v0.71.0, `go.mod.txt`; `GOTOOLCHAIN=go1.27.3 go run ./main`): exit 1,

```
panic: runtime error: invalid memory address or nil pointer dereference
otelgrpc.newConfig(...)          otelgrpc@v0.71.0/config.go:83
otelgrpc.NewServerHandler(...)   otelgrpc@v0.71.0/stats_handler.go:50
```

(`run.out`; also `cx_test.go.txt`, `TestNilOption`.)

The Lean proof of `{{ True }} Main #() {{ RET #(); True }}` from the axiom (a sketch, every step an existing
lemma; r22 had no Lean): Goose translates the variadic call as the slice literal `[]Option{nil}`;
`wp_slice_literal (V := GoInterface) (l := [interface.nil])` gives `sl ↦* [nil]`, `ownSlice_persist` gives
`sl ↦*□ [nil]`; `wp_apply (otelgrpc.NewServerHandler.wp_proof sl [interface.nil])` returns `h` with
`grpcStatsHandlerOk h`; `grpcStatsHandlerOk_ne_nil` refutes the `h == nil` branch. No other axiom is needed.

On etcd's path: `v3rpc.Server.wp_proof` applied the axiom to `C.tos`, any `ServerConfig.TracerOptions`. An
embedder setting `TracerOptions = []otelgrpc.Option{nil}` with `EnableDistributedTracing` panics in
`v3rpc.Server` (`grpc.go:68`), yet that function's triple was provable. etcd's own `embed` sets
`TracerOptions` only from its tracing exporter (two non-nil options), so etcd as shipped is not affected: a spec
defect, not an etcd or otelgrpc bug.

### Counterexample 2 (real in Go, latent in Lean): options carrying user code

Also admitted by the old pre, and panicking in the handler's methods (`opts_test.go.txt`,
`TestCallbackOptions`, all three panic):

- `WithFilter(func(*stats.RPCTagInfo) bool { panic(...) })`: `TagRPC` calls it (`stats_handler.go:127`);
- `WithMetricAttributesFn(f)` with `f` panicking (`:158`);
- `WithTracerProvider(p)` where `p.Tracer` returns a nil `trace.Tracer` (`TagRPC` `:145`, a nil interface's
  `Start`); likewise `WithPropagators`, `WithMeterProvider` and `WithPublicEndpointFn` with user code.

The `With*` constructors had no Lean spec, so no Lean program could build such an `os`; any future `With*` spec
would have made them provable. Excluding `nil` alone would not be enough.

## The fix (2026-12-04, ledger entry of that date)

- **Translated with bodies:** otelgrpc's `optionFunc.apply`, `WithPropagators`, `WithTracerProvider` and the
  struct `config` (`Code/.../otelgrpc.toml`; otel's `metric` and `metric/embedded` types only, for `config`'s
  `MeterProvider` field). `newConfig` stays names only: it reads otel's global providers (otel's
  `internal/global`, not translated) and `os.Getenv`, and only the axiom calls it.
- **`otelSrvOptOk o`** (`Proof/.../otelgrpc/Defs.lean`), a persistent definition: `o` is an `optionFunc` `f`
  (not nil), and `f(c)` on any `*config` returns with the configuration unchanged, or its `Propagators` set to
  a propagator `otelPropagatorOk` (`TraceContext{}`, `Baggage{}`, or a `compositeTextMapPropagator` over a
  read-only slice of them: etcd's `NewCompositeTextMapPropagator(TraceContext{}, Baggage{})`), or its
  `TracerProvider` set to a provider `otelTracerProviderOk` (non-nil; its `Tracer(name, opts)` returns a tracer
  whose `Start(ctx, name, opts)`, at a context `statsCtxOk`, returns a context with the same done, deadline and
  cancellation that adds only OpenTelemetry's keys, the shape of `grpcStatsHandlerOk`'s `TagRPC` post). The
  provider clause is a definition premise: otel's SDK is not translated, so it is discharged where a provider is
  built (etcd's `embed`, not translated here; every caller in this repository passes nil `TracerOptions`). A
  filter, attribute or public-endpoint function satisfies no clause: a spec of such a constructor would add a
  clause stating what its function must do.
- **`NewServerHandler.spec`'s pre:** `sl ↦*□ os ∗ [∗list] o ∈ os, otelSrvOptOk o` (stronger: the axiom
  claims less). Counterexample 1 no longer goes through (`otelSrvOptOk nil` is false: `nil` is no
  `optionFunc`), nor does 2 (no clause admits a configuration whose filter, attribute function or tracer is
  user code).
- **Proved:** `otelgrpc.WithPropagators.spec` (`p` nil or `otelPropagatorOk p`) and
  `otelgrpc.WithTracerProvider.spec` (`tp` nil or `otelTracerProviderOk tp`) give `otelSrvOptOk` of the
  option, over the translated bodies (`Proof/.../otelgrpc/WithPropagators.lean`, `WithTracerProvider.lean`).
- **Threaded:** `v3rpc.grpcCfgOk s C` (the server-config premise of `v3rpc.Server.spec`) carries
  `[∗list] o ∈ C.tos, otelSrvOptOk o`; `grpcCfgOk_of_started`, `grpcCfgOk_of_startedM` and its law take it for
  `tos`, discharged by etcdstart's `Serve` and cluster3's `StartMember` at `tos = []`. SpecPlan's copy of the
  spec takes `[∗list] v ∈ vs, srvOptOk v` (an opaque of the plan with this meaning). No top-level statement
  changes; no axiom, `sorry` or opaque is added to the trust base.

What the axiom still trusts of the options' defaults: `newConfig` starts from otel's global propagator, tracer
and meter providers (`otel.GetTextMapPropagator`, ...). The program can replace them (`otel.SetTracerProvider`,
...), with user code; no spec lets a Lean program call those setters today (latent, as counterexample 2 was;
r22's caveats). An option of `os` that sets a field overrides the global for it.

## The four triples, checked against v0.71.0 for etcd's options (r22: all hold)

etcd's options: `WithPropagators(Composite(TraceContext, Baggage))`, `WithTracerProvider(sdk provider with
batcher, ParentBased(TraceIDRatioBased))`; the meter provider the global one; `Filter`, `MetricAttributesFn`,
`PublicEndpointFn` nil; `SpanKind` defaulted to Server.

- **TagConn** (`:95-97`) returns its `ctx`; **HandleConn** (`:100-101`) is empty.
- **TagRPC** (`:104-163`): `extract` reads `metadata.FromIncomingContext(ctx)`, `TraceContext.Extract` (returns
  `ctx` or `ContextWithRemoteSpanContext`, a `WithValue` at otel's `traceContextKeyType`), `Baggage.Extract` (a
  `WithValue` at otel's baggage key); `ParseFullMethod` is total; `tracer.Start` (SDK or no-op:
  `ContextWithSpan`, a `WithValue`); a final `WithValue(gRPCContextKey{})`. Every added link is a `*valueCtx` at
  a key of a named type under `go.opentelemetry.io/`. Tested: a user key, deadline and `Done()` identity
  survive; malformed `traceparent`/`baggage` headers only log through `otel.Handle`.
- **HandleRPC** (`:166-182`, `handleRPC` `:320-448`): `Inst()` of a zero instrument returns a nil interface,
  checked; the comma-ok `ctx.Value(gRPCContextKey{})` (`statsCtxOk`'s fifth clause makes it return; needed);
  `SpanFromContext`; the client-only branches excluded by `Client = false`; `InHeader.LocalAddr` nil or a
  `*net.TCPAddr` (a typed nil too); `End`: `status.FromError`, `canonicalString` total, the SDK span's
  `SetStatus`/`SetAttributes`/`End` idempotent and locked; `Record` with any duration. Tested: 64 goroutines
  times every event on one context, under `-race` (`TestStress`), and `End` after the provider's shutdown
  (`shutdown_test.go.txt`).
- The combined handler (`InvGrpcStatsCombined.lean`) agrees with grpc-go v1.84's `internal/stats`.

## Known-unsound-in-principle caveat: `HandleRPC`'s span methods (2026-12-04, #81 7401163764)

`grpcStatsHandlerOk`'s `HandleRPC` triple takes any context with `statsCtxOk ci`, whose span part
(`trace.spanCtxOk`, `trace.isSpan`) guarantees only that the span stored under otel's span key has
`End`, `AddEvent` and `RecordError` returning. otelgrpc v0.71.0's `handleRPC` also calls `IsRecording`,
`SetAttributes` and `SetStatus` on `trace.SpanFromContext(ctx)` (`stats_handler.go:327-385`). So the pre
admits a context whose span panics in one of those three, on which the real handler panics: the axiom is
false in principle. **It is latent under one condition: no spec lets a program store an arbitrary span
under otel's span key** (`trace.ContextWithSpan` has no spec; traceutil's tracer is a no-op; otelgrpc's
own `TagRPC` stores only its tracer's spans). Any future spec that stores a span there trips this review.
The fix, tracked as a follow-up with the trace vocabulary's owner: strengthen `trace.isSpan` with the
three methods (found by helper otelopt; decision (b) now, (a) later, coordinator-E #81 7401163764).

**Closed (2026-12-04, branch `grpc-isspan/2026-12-04`, ledger entry of that date):** `trace.isSpan`
(`Proof/go_opentelemetry_io/otel/trace/Defs.lean`) gains the three triples (`IsRecording()` returns some
boolean, `SetAttributes(kv)` and `SetStatus(c, d)` return), proved of the no-op span (`trace.isSpan_noopSpan`,
noop.go's methods translated) and claimed, in addition, by the posts that produce a span (`Tracer.Start`,
`grpc.Server.Serve`'s run contexts, `NewServerHandler`'s `TagRPC`). The latency condition above no longer
matters for this caveat; the claim itself awaits the separate axiom review.

## Files

`otelgrpc-newserverhandler-options/`: `go.mod.txt` (the pins), `cx_test.go.txt` (`TestNilOption`,
`TestStress`, `TestTwoHandlers`), `opts_test.go.txt` (`TestCallbackOptions`), `shutdown_test.go.txt`,
`main.go.txt` (counterexample 1) and `run.out` (its output). `.txt` so that no Go tool picks them up: rename to
run them in a module of their own.
