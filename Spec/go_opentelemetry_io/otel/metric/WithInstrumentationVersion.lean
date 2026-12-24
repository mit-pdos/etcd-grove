/-
`metric.WithInstrumentationVersion(s)` (`config.go`): the option of a meter that sets its instrumentation version to `s`
(real start-up's initializers, 2026-12-24). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.metric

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
variable [package_sem : go_opentelemetry_io.otel.metric.Assumptions]

/-- See the file header. -/
abbrev otel.metric.WithInstrumentationVersion.spec : Prop :=
  ∀ (s : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! go_opentelemetry_io.otel.metric.WithInstrumentationVersion)) (Val #s))
  {{ (f : GoFunc), RET #(interface.mkOk go_opentelemetry_io.otel.metric.meterOptionFunc.ty #f);
      □ (∀ c : go_opentelemetry_io.otel.metric.MeterConfig,
        {{ True }} (App (Val #f) (Val #c)) {{ RET #({ c with instrumentationVersion' := s }); True }}) }}

end spec

end EtcdGrove
end Perennial
