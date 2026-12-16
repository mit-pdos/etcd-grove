/-
Trusted code for otelgrpc v0.71.0 (`go.opentelemetry.io/contrib/instrumentation/google.golang.org/grpc/otelgrpc`,
etcd's `server/go.mod`), in namespace `go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc`
like the generated package (`Code/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc.toml`).

### The names-only function etcd's axiom speaks of, and the methods its post claims (etcd-grove#94 pinS mw, 2026-12-16)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold NewServerHandler`, `MethodUnfold (ptr serverHandler)`). **Not
models**: an `opaque` body, not a model of the Go code; the claim made about them is the trust-boundary axiom
`otelgrpc.NewServerHandler.implOk`
(`Proof/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc/ImplOk.lean`), whose post
states the returned handler at `*serverHandler` and its four methods' triples (`grpcStatsHandlerOk`): `TagConn`
and `HandleConn` are translated with their bodies, `TagRPC` and `HandleRPC` are these opaques.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `stats_handler.go:49-92` `func NewServerHandler(opts ...Option) stats.Handler`: `c := newConfig(opts)`
(applies the options over otel's global providers), sets the span kind, `h := &serverHandler{config: c}`
(`:55`), `h.tracer = c.TracerProvider.Tracer(...)`, makes its duration histograms (errors handled by
`otel.Handle`, falling through) and `return h` (`:91`, its only return). Claim:
`otelgrpc.NewServerHandler.implOk`. -/
opaque NewServerHandler.impl [GooseExts] [GoGlobalContext] : val

/-- `stats_handler.go:104-163` `func (h *serverHandler) TagRPC(ctx context.Context, info *stats.RPCTagInfo)
context.Context`: extracts the propagated span context and baggage (`extract`, over `h.Propagators`), starts a
span with `h.tracer` (unless `h.Filter` says not to record), and returns `context.WithValue(ctx,
gRPCContextKey{}, &gctx)`. Claim: `grpcStatsHandlerOk`'s `TagRPC` triple, in
`otelgrpc.NewServerHandler.implOk`'s post. -/
opaque serverHandler.TagRPC.impl [GooseExts] [GoGlobalContext] : val

/-- `stats_handler.go:166-182` `func (h *serverHandler) HandleRPC(ctx context.Context, rs stats.RPCStats)`:
picks the duration histograms by semconv mode and calls `h.handleRPC` (the embedded `(*config).handleRPC`, `:320-448`: reads the event and the span
at otelgrpc's context key, sets the span's attributes, status and end, records the duration). Claim:
`grpcStatsHandlerOk`'s `HandleRPC` triple, in `otelgrpc.NewServerHandler.implOk`'s post. -/
opaque serverHandler.HandleRPC.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc

end Perennial
