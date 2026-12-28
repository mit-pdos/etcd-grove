/-
client_golang v1.24.1's `histogram.observe` (`histogram.go`), with its body (#102, 2026-12-28).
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

/-- `h.observe(v, bucket)` on a histogram the package built, without native buckets (`histogramOk`):
one more observation in the currently hot counts. -/
abbrev prometheus.histogram.observe.spec : Prop :=
  ∀ (l : Loc) (v bucket : w64), 0 ≤ sint.Z bucket →
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ histogramOk l }}
    (App (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty @!! go!"observe")) (Val #v)) (Val #bucket))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
