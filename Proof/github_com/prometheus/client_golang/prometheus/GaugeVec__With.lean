/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/GaugeVec__With.lean`: the table entry is the `opaque`
body `GaugeVec.With.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.GaugeVec.With.implOk` (`ImplOk.lean`; its witness `prometheus.GaugeVec.With.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.GaugeVec.With.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Proof.github_com.prometheus.client_golang.prometheus.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

theorem prometheus.GaugeVec.With.wp_proof : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG) := by
  intro gv labels ls M dq
  wp_start as ⟨%Hl, Hs⟩
  wp_apply (prometheus.GaugeVec.With.implOk gv labels ls M dq) $$ [$Hpkg $Hs]
  · ipureintro; exact Hl
  iintro %g ⟨%gi, ⟨%Hg, %_⟩, #HS, Hs⟩
  iapply HΦ
  iexists gi
  isplitr
  · ipureintro; exact Hg
  isplitr
  · iunfold prometheus.metric.gaugeSetSpec at HS
    iexact HS
  iexact Hs

end proof

end EtcdGrove
end Perennial
