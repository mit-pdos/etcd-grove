/-
client_golang v1.24.1's `atomicAddFloat` (`histogram.go`), with its body (#102, 2026-12-28).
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

/-- `atomicAddFloat(bits, v)` adds `v` to the float64 whose bits a cell in an invariant holds (a
compare-and-swap loop: partial correctness, so that it returns is not claimed), and returns. -/
abbrev prometheus.atomicAddFloat.spec : Prop :=
  ∀ (l : Loc) (v : w64),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ inv metricN (∃ n : w64, l ↦ n) }}
    (App (App (Val (@! github_com.prometheus.client_golang.prometheus.atomicAddFloat)) (Val #l)) (Val #v))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
