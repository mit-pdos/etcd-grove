/-
`prometheus.counter.Inc` (client_golang v1.24.1, `counter.go:152`), with its body (#94 N1, 2026-12-15:
until then names-only, claimed by `NewCounter`'s axiom).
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

/-- `c.Inc()`: `atomic.AddUint64(&c.valInt, 1)`; it returns. -/
abbrev prometheus.counter.Inc.spec : Prop :=
  ∀ (l : Loc),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ prometheus.metric.counterCells l }}
    (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.counter.ty @!! go!"Inc")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
