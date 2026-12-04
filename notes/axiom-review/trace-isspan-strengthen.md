# r23: axiom review after the `trace.isSpan` strengthening (grpc track, #81)

Reviewer r23, 2026-12-04. Read-only. Code: branch `grpc-isspan/2026-12-04`, worktree
`/shared/etcd-grove-wt/grpc-isspan`, head `066d473fb1` (the change: `f2599a48fa`, `0acea5cd0a`; the head is a
merge of `lean` that leaves the change as it was). Method: `.claude/skills/axiom/SKILL.md`. I looked for a Go
program that panics but still has a no-panic triple derivable from the axioms. I found none.

Pinned versions (`examples/go.mod`, etcd's `server/go.mod`): otel, otel/trace, otel/sdk v1.47.0; otelgrpc
v0.71.0; grpc v1.84.0; auto/sdk v1.2.1; toolchain go1.27.3 (`etc/goose.py` `GO_TOOLCHAIN`). Sources come from
the Go module cache (`/root/go/pkg/mod/...`), at exactly those versions.

## The change

`trace.isSpan sp` (`Proof/go_opentelemetry_io/otel/trace/Defs.lean:35-52`) adds three persistent triples to the
existing ones for `End`/`AddEvent`/`RecordError`:
- `IsRecording()` returns some `Bool`;
- `SetAttributes(kv)` returns, for any `kv : GoSlice`, and the pre asks no ownership of the slice;
- `SetStatus(c, d)` returns, for any `c : w32` and any `d : GoString`.

All three have pre `True`, may be called from any goroutine, and may be called any number of times.
`trace.isSpan_noopSpan` proves them for the translated `noopSpan` methods
(`SpanFromContext.lean:32-66`; the translation is in `Code/go_opentelemetry_io/otel/trace.lean`, noop.go:58,61,67).
The two existing proofs that destructure `isSpan` gain a `-` (`raftRequest`,
`processInternalRaftRequestOnce`). No other Lean statement changed. Because `otelTracerOk`'s post goes through
`statsCtxOk` → `spanCtxOkC` → `isSpan`, its premise got stronger. That is the sound direction: more is asked of
whoever discharges it.

## Which spans can reach the three posts

| Producer | Spans it can yield (pinned code) |
|---|---|
| `traceutil.Tracer.Start` (axiom) | The tracer is the variable's initializer, `noop.NewTracerProvider().Tracer("")` (etcd `pkg/traceutil/trace.go:32`). `noop.Tracer.Start` (otel/trace v1.47.0 `noop/noop.go:56-74`) returns one of three spans: `noopSpanInstance` (`noop.Span{}`); `noop.Span{sc}`; or `ctx`'s own span when that span is not recording. The premise `trace.spanValOk ctx` makes `ctx`'s span nil or `trace.otelSpan`. `otelSpan` is an SDK `*recordingSpan`/`nonRecordingSpan`, `trace.noopSpan`, or `trace.nonRecordingSpan` (`LibKeys.lean:56-86`). Outside the model, `traceutil.Init` (no spec) installs etcd's SDK provider (`server/embed/config_tracing.go:86`), which adds SDK spans. |
| `grpc.Server.Serve` (axiom), via `grpcRunCtx`'s `trace.spanCtxOk` (`InvGrpcBase.lean:301-306`) | grpc stores nothing under otel's key. Interceptors call the handler on the same context (`srvInterceptorOk`, `InvGrpcBase.lean:833`). The only span comes from a stats handler's `TagRPC`, whose own triple (`grpcStatsHandlerOk`, the premise of `grpc.StatsHandler`) supplies `statsCtxOk ci'` ⊇ `grpcRunCtx ci'`. So `Serve`'s claim adds nothing beyond `nil` or a handler's span. |
| `otelgrpc.NewServerHandler` (axiom), `TagRPC`'s `statsCtxOk` | Option `WithTracerProvider(tp)`: the span's `isSpan` comes from the premise `otelTracerProviderOk tp` (`otelgrpc/Defs.lean`), not from the axiom. No options: `otel.GetTracerProvider()` (otelgrpc `config.go:76-79`). That is the global delegating provider. With no delegate (`otel.SetTracerProvider` is not translated and has no spec), `internal/global/trace.go:144-182` gives a `global.nonRecordingSpan`; with `autoInstEnabled` (false: the translated initializer `new(bool)`) it gives an auto/sdk span. The `extract`ed remote parent is a `trace.nonRecordingSpan`. |
| `trace.SpanFromContext` (proved) | The ctx's `isSpan` span, or `noopSpan` (proved). |

`git grep isSpan` finds no other producer of `trace.isSpan` or of `spanCtxOk`/`spanCtxOkC` besides these three
axioms and the proved laws (`SpanCtxLaws.lean`, `LibKeysChain.lean`, `CtxLaws.lean`, `SrvCtxWeakLaws.lean`,
`EnsureTrace`/`StartLaws`). The laws carry a parent's value or `nil` and never invent a span.
`GenericServerStream.Context` is stated as its body. `k8s tracing.SpanFromContext` uses `spanValOk`/`otelSpan`,
not `isSpan`. No part (`RaftNoAx/`, `RaftWitness/`, `RaftTla/`, `SpecPlan/`, ...) mentions `isSpan`.

## The methods at the pins (code reading)

- `trace.noopSpan` (`trace/noop.go:58,61,67`), `trace.nonRecordingSpan` (it embeds `noopSpan`,
  `nonrecording.go`), `noop.Span` (`noop/noop.go:88-94`), `global.nonRecordingSpan`
  (`otel/internal/global/trace.go:206-215`), SDK `nonRecordingSpan` (`sdk/trace/span.go:875-884`): empty
  bodies, `IsRecording` returns `false`. All are value receivers, so nothing can be nil.
- SDK `*recordingSpan` (`sdk/trace/span.go`):
  - `IsRecording` (185-193): nil-checked, then a lock.
  - `SetStatus` (210-230): nil-checked, locked; for any `code` it only compares and stores. Later export maps
    an unknown code to UNSET (otlptrace `tracetransform/span.go:136-150`). `codes.Code.String` is a map lookup
    and cannot panic.
  - `SetAttributes` (242-289): nil-checked and returns on an empty slice; locked; drops `!a.Valid()`;
    `addOverCapAttrs` (333-382) and `dedupeAttrsFromRecord` (653-667) only index within bounds.
    `addDroppedAttr` runs `global.Warn` once. That is otel's logger: stdr to stderr by default, and
    `otel.SetLogger` has no spec and is never called by etcd. `normAttr` (384-394) calls attrnorm `Truncate`
    and `KeyValueDedupLimitDepth` (`sdk/internal/attrnorm`). Each type switch or reflect path checks the array
    element type before indexing. Dedup recursion is bounded by `AttributeValueDepthLimit` (default 64,
    `span_limits.go:15`). Truncation recursion is unbounded only when a length limit is configured and the
    value is nested very deeply. That is ordinary Go stack depth, which the model does not represent for any
    code, so it is not specific to this axiom.
- auto/sdk span and `trace.autoSpan` (`trace/auto.go:184-250`): nil-checked and locked; `SetStatus` switches
  over the three codes and ignores the rest. Unreachable in the model (`autoInstEnabled` is false), and tested
  anyway.

## Go tests run (this host, go1.27.3, pinned modules, `GOPROXY=off`)

Scratch module: `notes/axiom-review/trace-isspan-strengthen-gotest/` (`span_test.go`, `auto_test.go`,
`race/race_test.go`). Logs: `test.log`, `test-auto.log`, `race.log` in the same directory.

1. `TestSpans`, `TestHandler` with `-race`. They cover every reachable span type, plus SDK spans from seven
   providers: AlwaysSample+Syncer; NeverSample; etcd's `ParentBased(TraceIDRatioBased)`+Batcher; and limits
   0/0/0, 1/1/1, 3/3/-1 and -1/-1/-1. Each runs from Background and from a remote-parent context, with child
   spans and the noop tracer over an SDK context.
   - Each span gets `IsRecording`, then `SetAttributes` with nine kv sets: nil; empty; `KeyValue{}`; an
     invalid value; an empty key; every attribute type, including non-UTF-8 strings, NaN/Inf, empty and
     nested `Slice`/`Map`, invalid inner values and a 200-deep nesting; duplicates; 1000 attributes.
   - Then `SetStatus` with codes {0,1,2,3,4,255,MaxUint32} × descriptions {"", "desc", "\xff\x00", 64 KiB}.
   - Then eight goroutines mix all three calls with `End`. A second round runs on the ended span.
   - Also otelgrpc's real `NewServerHandler` (no options, and etcd's options), `TagRPC` over four method names,
     and `HandleRPC` over every server event, including `End` with errors of code 99 and `Internal`.

   **Result: PASS, no panic, no race report.** Types observed: `trace.noopSpan`, `trace.nonRecordingSpan`
   (otel's and the SDK's both print this name), `noop.Span`, `global.nonRecordingSpan`,
   `*trace.recordingSpan` (sdk).
2. `TestAutoSDK` (`*sdk.span` of auto/sdk, from Background and from a remote parent): **PASS**.
3. `race/TestTornKV` attacks the ownership-free `kv`. It races writes of `kv[0]` (a StringSlice against an
   Int64Slice whose words look like `{ptr 0x10000, len 2^40}`) against `SetAttributes(kv...)` on a recording
   SDK span with `AttributeValueLengthLimit: 1`. The aim was a torn interface read that makes `truncate` read
   unmapped memory. **No crash in 78,451 spans × 1000 calls (60 s).**

## Verdicts

1. **`traceutil.Tracer.Start`: SOUND.** In the model its span is `noop.Span{}`, `noop.Span{sc}` or the
   premise's `otelSpan`. Every one of those types implements the three methods as no-ops or locked SDK code
   that never panics, for any kv slice, code or string (tested). Caveat C1 below applies.
2. **`grpc.Server.Serve` (`grpcRunCtx`'s `spanCtxOk`): SOUND.** The run context's span is `nil` or the one a
   stats handler's `TagRPC` stored. That handler's own triple supplies `isSpan`, so `Serve` claims nothing new
   about it. Caveat C1 applies.
3. **`otelgrpc.NewServerHandler` (`TagRPC`'s `statsCtxOk`): SOUND WITH CAVEATS.**
   - With `WithTracerProvider`, `isSpan` is the premise's burden.
   - Without options, the span is `global.nonRecordingSpan` or a remote `trace.nonRecordingSpan`, both
     no-ops (tested).
   - Caveats C1 and C2 apply.

**C1 (latent; part of `isSpan`'s definition, not of any one axiom).** `SetAttributes`'s pre owns nothing of
`kv`'s elements, yet the SDK's recording span reads them (`span.go:275`, `350`). A proof could race a write it
owns against the call; in Go that is a data race on multi-word values. I could not make it crash (test 3).
`End(opts)`/`AddEvent(opts)` already had the same pattern on `opts`. Nothing in the model can obtain a
recording SDK span: that needs `otelTracerProviderOk` discharged for an SDK provider, and no proof does it.
Before someone discharges it, `isSpan`'s `SetAttributes` (and `End`/`AddEvent`) should take `kv ↦*□ _` or a
fraction.

**C2 (docstring).** `trace.otelSpan`'s list (`LibKeys.lean:56-66`) leaves out `global.nonRecordingSpan`. That
is the span `TagRPC` stores under otelgrpc's default (global) provider, which the model reaches through
`NewServerHandler` with no options. Its methods are no-ops (`internal/global/trace.go:193-230`) and
`SpanContext` returns the stored context, so the trusted claim still holds, but the docstring should name it.

No counterexample found.

## The HandleRPC caveat: closed (for the span)

`handleRPC` (otelgrpc v0.71.0 `stats_handler.go:320-392`) calls these methods on `trace.SpanFromContext(ctx)`,
and nothing else on the span: `IsRecording` (342, 353, 364, 367, 385), `SetAttributes` (343, 354, 368, 390),
`SetStatus` (388) and `End` (391). `statsCtxOk`'s `spanCtxOkC` makes that span `nil` or an `isSpan`, and
`isSpan` now gives all four. So the gap named in `notes/audit.md`'s row and in
`notes/axiom-review/otelgrpc-newserverhandler-options.md` is closed. `TagRPC`'s `SpanContextFromContext` (146)
calls `SpanContext()`, which `isSpan` does not cover. It is covered instead by `statsCtxOk` ⊇ `grpcRunCtx` ⊇
`context.libCtxOk` ⊇ `trace.spanValOk` (`otelSpan`, whose docstring lists `SpanContext`). Outside this
caveat's scope: `handleRPC`'s meter calls (`duration.Enabled(ctx)`, `Record`) go to the default global
`MeterProvider`, which no option of `otelSrvOptOk` changes.
