/-
`prometheus.gauge.Desc` (client_golang v1.24.1, `gauge.go:103`: `return m.desc`), with its body (#94 N1,
2026-12-15).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.MetricRep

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
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `m.Desc()` returns its `desc` field (read-only). -/
abbrev prometheus.gauge.Desc.spec : Prop :=
  ∀ (l p : Loc),
  {{ (prometheus.metric.descRef github_com.prometheus.client_golang.prometheus.gauge l ↦□ p : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.gauge.ty @!! go!"Desc")) (Val #()))
  {{ RET #p; True }}

end spec

end EtcdGrove
end Perennial
