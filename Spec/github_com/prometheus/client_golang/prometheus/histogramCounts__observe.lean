/-
client_golang v1.24.1's `histogramCounts.observe` (`histogram.go`), with its body (#102, 2026-12-28).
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

/-- `hc.observe(v, bucket, false)`, without native buckets: the bucket (if the counts have it), the sum
and the number of observations are updated, each atomically. -/
abbrev prometheus.histogramCounts.observe.spec : Prop :=
  ∀ (l : Loc) (v bucket : w64), 0 ≤ sint.Z bucket →
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ histCountsOk l }}
    (App (App (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogramCounts.ty @!! go!"observe")) (Val #v)) (Val #bucket)) (Val #false))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
