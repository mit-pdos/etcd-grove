/-
The trust boundary: `trace.WithTimestamp` (pr-nocrash/etcd-22774, 2026-11-27: `traceutil.Trace.InsertStep`
calls it since etcd-io/etcd#22774). Its body is translated (`config.go`: `return timestampOption(t)`), but
goose declares `timestampOption` (a named `time.Time`) opaque, its underlying type included, so the
conversion to the interface `SpanEventOption` cannot be evaluated over the translation. Lean-first.
-/
module

public import Spec.go_opentelemetry_io.otel.trace.WithTimestamp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_opentelemetry_io.otel.trace.Assumptions]

/-- (TRUSTED) `trace.WithTimestamp(t)` returns: otel v1.47.0 `trace/config.go`,
`func WithTimestamp(t time.Time) SpanEventOption { return timestampOption(t) }`, a conversion of `t` to
the named struct type `timestampOption` (`type timestampOption time.Time`) and of that to the
interface `SpanEventOption`, which `timestampOption` implements (`var _ SpanEventOption =
timestampOption{}`, `config.go:263`); neither conversion can panic. -/
axiom trace.WithTimestamp.wp_proof : trace.WithTimestamp.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
