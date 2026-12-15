/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/HistogramVec__WithLabelValues.lean`: the table entry is the `opaque`
body `HistogramVec.WithLabelValues.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.HistogramVec.WithLabelValues.implOk` (`ImplOk.lean`; its witness `prometheus.HistogramVec.WithLabelValues.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.HistogramVec.WithLabelValues.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

theorem prometheus.HistogramVec.WithLabelValues.wp_proof : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG) := by
  intro hv lvs ls vs dq
  wp_start as ⟨%Hl, Hs⟩
  wp_apply (prometheus.HistogramVec.WithLabelValues.implOk hv lvs ls vs dq) $$ [$Hpkg $Hs]
  · ipureintro; exact Hl
  iintro %o ⟨%l, ⟨%Ho, %Hok⟩, Hs⟩
  iapply HΦ
  iexists ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty, #l⟩
  iframe
  isplitr
  · ipureintro; exact Ho
  iunfold prometheus.observerSpec
  imodintro
  iintro %x %Ψ
  imodintro
  iintro _ HΨ
  dsimp only
  rw [method_unfold]
  wp_pures
  wp_apply (prometheus.histogram.Observe.implOk l x Hok)
  iapply HΨ
  itrivial

end proof

end EtcdGrove
end Perennial
