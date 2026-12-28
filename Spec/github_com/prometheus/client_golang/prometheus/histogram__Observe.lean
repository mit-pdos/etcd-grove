/-
client_golang v1.24.1's `histogram.Observe` (`histogram.go`), with its body (#102, 2026-12-28).
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.MetricRep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI prometheus.metric

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `h.Observe(v)` of any float64 `v` on a histogram the package built (`histogramOk`) returns. Until
2026-12-28 a trust-boundary axiom (`histogram.Observe.implOk`). -/
abbrev prometheus.histogram.Observe.spec : Prop :=
  ∀ (l : Loc) (v : w64),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ histogramOk l }}
    (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty @!! go!"Observe")) (Val #v))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
