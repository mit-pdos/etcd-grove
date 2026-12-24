/-
`SDKProcessorSpanProcessed.AttrErrorType(v)` (`metric.go`): the attribute `error.type` with the string `v`
(real start-up's initializers, 2026-12-24). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.semconv.v1_43_0.otelconv

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.Assumptions]

/-- See the file header. -/
abbrev otel.otelconv.SDKProcessorSpanProcessed.AttrErrorType.spec : Prop :=
  ∀ (r : go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.SDKProcessorSpanProcessed) (v : GoString),
  {{ (True : IProp GF) }}
    (App (Val #(methods go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.SDKProcessorSpanProcessed.ty go!"AttrErrorType" #r)) (Val #v))
  {{ (kv : go_opentelemetry_io.otel.«attribute».KeyValue), RET #kv; ⌜kv.Key' = go!"error.type" ∧ kv.Value'.stringly' = v⌝ }}

end spec

end EtcdGrove
end Perennial
