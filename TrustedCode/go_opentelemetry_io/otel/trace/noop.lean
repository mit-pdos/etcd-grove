/-
Trusted code for otel's no-op tracer package `go.opentelemetry.io/otel/trace/noop` v1.47.0 (etcd's
`pkg/go.mod`), in namespace `go_opentelemetry_io.otel.trace.noop` like the generated package
(`Code/go_opentelemetry_io/otel/trace/noop.toml`).

### The names-only method etcd's axiom speaks of (etcd-grove#94 batch S, helper ctx, 2026-12-16)

`Tracer.Start` is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the
package's `Assumptions` pin the table entry (`MethodUnfold Tracer`). **Not a model**: an `opaque` body,
not a model of the Go code; the claim made about it is its trust-boundary axiom
`traceutil.Tracer.Start.implOk` (`Proof/go_etcd_io/etcd/pkg/v3/traceutil/Tracer__Start.lean`), which has a
witness (`traceutil.Tracer.Start.implOk_witness`).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_opentelemetry_io.otel.trace.noop

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `noop.go:54-73` `func (Tracer) Start(ctx context.Context, _ string, _ ...trace.SpanStartOption)
(context.Context, trace.Span)`: `span := trace.SpanFromContext(ctx)`; if its span context is not the zero
one, it returns `ctx, span` when `span` is not recording, else `trace.ContextWithSpan(ctx, Span{sc: sc})`
and that span; with no span context, `trace.ContextWithSpan(ctx, noopSpanInstance)` and `noopSpanInstance`
(`ContextWithSpan` is `context.WithValue(parent, currentSpanKey, span)`, `trace/context.go:13-15`).
Claim: `traceutil.Tracer.Start.implOk`. -/
opaque Tracer.Start.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_opentelemetry_io.otel.trace.noop

end Perennial
