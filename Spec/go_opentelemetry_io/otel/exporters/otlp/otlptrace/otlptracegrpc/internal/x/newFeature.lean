/-
`newFeature[T](suffix, parse)` of otel's internal `x` (`x.go`): the feature whose environment keys are
the suffixes behind `OTEL_GO_X_`, and whose parser is `parse`
(real start-up's initializers, 2026-12-24). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.x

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
variable [package_sem : go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.x.Assumptions]

/-- See the file header. -/
abbrev otel.otlptracegrpc.internal.x.newFeature.spec : Prop :=
  ∀ (T : go.GoType) (V : Type) [ZeroVal V] [TypeRepr T V] [TypedPointsto (GF := GF) V]
    [IntoValTyped (GF := GF) V T] (sl : GoSlice) (dq : DFrac) (suffix : List GoString) (parse : GoFunc),
  {{ (sl ↦*{dq} suffix : IProp GF) }}
    (App (App (Val #(functions _root_.Perennial.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.x.newFeature [T])) (Val #sl)) (Val #parse))
  {{ (keys : GoSlice), RET #(_root_.Perennial.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.x.Feature.mk («T#tp» := V) keys parse);
      keys ↦* (suffix.map (go!"OTEL_GO_X_" ++ ·) : List GoString) }}

end spec

end EtcdGrove
end Perennial
