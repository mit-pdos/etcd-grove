/-
Trusted code for `k8s.io/component-base/tracing`, in namespace `k8s_io.component_base.tracing` like the generated package (`Code/k8s_io/component_base/tracing.toml`):
the names-only functions and methods its axioms speak of, `opaque` (etcd-grove#94 N9a).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.component_base.tracing

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the axioms speak of (etcd-grove#94 N9a, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: an `opaque` body, not a
model; the claim made about each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/component_base/tracing/ImplOk.lean`). -/

/-- component-base `cd2c1afd246a` `tracing/tracing.go:33-44` `func Start(ctx context.Context, name string, attributes ...attribute.KeyValue) (context.Context, *Span)`: the otel span `trace.SpanFromContext(ctx).TracerProvider().Tracer(instrumentationScope).Start(ctx, name, ...)`, the utiltrace span `utiltrace.FromContext(ctx).Nest(name, ...)`, and `utiltrace.ContextWithTrace(ctx, utilSpan), &Span{otelSpan, utilSpan}`. Claim: `Start.implOk`. -/
opaque Start.impl [GooseExts] [GoGlobalContext] : val

/-- component-base `cd2c1afd246a` `tracing/tracing.go:56-61` `func (s *Span) AddEvent(name string, attributes ...attribute.KeyValue)`: `s.otelSpan.AddEvent(...)`, and `s.utilSpan.Step(...)` if `utilSpan` is non-nil. Claim: `Span.AddEvent.implOk`. -/
opaque Span.AddEvent.impl [GooseExts] [GoGlobalContext] : val

/-- component-base `cd2c1afd246a` `tracing/tracing.go:64-69` `func (s *Span) End(logThreshold time.Duration)`: `s.otelSpan.End()`, and `s.utilSpan.LogIfLong(logThreshold)` if `utilSpan` is non-nil. Claim: `Span.End.implOk`. -/
opaque Span.End.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.component_base.tracing

end Perennial
