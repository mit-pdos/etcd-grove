/-
`sdk.Version()` (`version.go`): the version of the SDK
(real start-up's initializers, 2026-12-24). Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.sdk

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
variable [package_sem : go_opentelemetry_io.otel.sdk.Assumptions]

/-- See the file header. -/
abbrev otel.sdk.Version.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! go_opentelemetry_io.otel.sdk.Version)) (Val #()))
  {{ RET #(go!"1.47.0"); True }}

end spec

end EtcdGrove
end Perennial
