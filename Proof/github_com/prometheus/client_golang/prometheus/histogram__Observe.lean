/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/histogram__Observe.lean`, over the real body (#102, 2026-12-28).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.histogram__Observe
public import Spec.github_com.prometheus.client_golang.prometheus.histogram__findBucket
public import Spec.github_com.prometheus.client_golang.prometheus.histogram__observe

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

theorem prometheus.histogram.Observe.wp_proof
    (hFind : prometheus.histogram.findBucket.spec (GF := GF) (hG := hG))
    (hObs : prometheus.histogram.observe.spec (GF := GF) (hG := hG)) :
    prometheus.histogram.Observe.spec (GF := GF) (hG := hG) := by
  intro l v
  wp_start as #Hh
  wp_auto
  wp_apply hFind l v
  · iframe #
  iintro %i %hi
  try wp_auto
  wp_apply hObs l v i hi
  · iframe #
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
