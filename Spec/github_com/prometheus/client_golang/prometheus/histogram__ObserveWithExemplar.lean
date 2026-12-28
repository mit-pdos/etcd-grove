/-
client_golang v1.24.1's `histogram.ObserveWithExemplar` (`histogram.go`), with its body (#102, 2026-12-28).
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

/-- `h.ObserveWithExemplar(v, nil)`: `Observe(v)`, the nil exemplar ignored. A non-nil one is not
covered (`newExemplar` panics on labels that are too long or not valid UTF-8). -/
abbrev prometheus.histogram.ObserveWithExemplar.spec : Prop :=
  ∀ (l : Loc) (v : w64),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ histogramOk l }}
    (App (App (Val (l @!! go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty @!! go!"ObserveWithExemplar")) (Val #v)) (Val #null))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
