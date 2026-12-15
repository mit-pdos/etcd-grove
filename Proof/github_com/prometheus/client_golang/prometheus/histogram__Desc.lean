/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/histogram__Desc.lean`, over the real body (#94 N1,
2026-12-15).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.histogram__Desc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode prometheus.metric

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

theorem prometheus.histogram.Desc.wp_proof : prometheus.histogram.Desc.spec (GF := GF) (hG := hG) := by
  intro l p
  wp_start as #Hd
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
