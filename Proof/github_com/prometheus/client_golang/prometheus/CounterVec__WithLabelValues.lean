/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/CounterVec__WithLabelValues.lean`: the table entry is the `opaque`
body `CounterVec.WithLabelValues.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.CounterVec.WithLabelValues.implOk` (`ImplOk.lean`; its witness `prometheus.CounterVec.WithLabelValues.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.CounterVec.WithLabelValues.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.counter__Inc
public import Spec.github_com.prometheus.client_golang.prometheus.counter__Add
public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues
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

theorem prometheus.CounterVec.WithLabelValues.wp_proofCounter :
    prometheus.CounterVec.WithLabelValues.specCounter (GF := GF) (hG := hG) := by
  intro cv lvs ls vs dq
  wp_start as ⟨%Hl, Hs⟩
  wp_apply (prometheus.CounterVec.WithLabelValues.implOk cv lvs ls vs dq) $$ [$Hpkg $Hs]
  · ipureintro; exact Hl
  iintro %c H
  iapply HΦ $$ H

/-- A vector's counter counts: its `Inc` and `Add` of a non-negative integer return. -/
theorem prometheus.counterSpec_of_isVecCounter
    (wp_Inc : prometheus.counter.Inc.spec (GF := GF) (hG := hG))
    (wp_Add : prometheus.counter.Add.spec (GF := GF) (hG := hG)) (ci : GoInterfaceOk) :
    isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ prometheus.metric.isVecCounter ci ⊢
      prometheus.counterSpec (GF := GF) ci := by
  iintro ⟨#Hpkg, #Hc⟩
  iunfold prometheus.metric.isVecCounter at Hc
  icases Hc with ⟨%l, %Hci, #Hcells⟩
  subst Hci
  iunfold prometheus.counterSpec
  isplitr
  · imodintro
    iintro %Φ'
    imodintro
    iintro _ HΦ'
    dsimp only
    wp_apply wp_Inc $$ [$Hpkg $Hcells]
    iapply HΦ'
    try itrivial
  · imodintro
    iintro %n %Hn %Φ'
    imodintro
    iintro _ HΦ'
    dsimp only
    wp_apply (wp_Add l _ (int64ToFloat64_sign_clear n Hn)) $$ [$Hpkg $Hcells]
    iapply HΦ'
    try itrivial

theorem prometheus.CounterVec.WithLabelValues.wp_proof
    (wp_Inc : prometheus.counter.Inc.spec (GF := GF) (hG := hG))
    (wp_Add : prometheus.counter.Add.spec (GF := GF) (hG := hG)) :
    prometheus.CounterVec.WithLabelValues.spec (GF := GF) (hG := hG) := by
  intro cv lvs ls vs dq
  iintro %Φ ⟨#Hpkg, %Hl, Hs⟩ HΦ
  iapply (prometheus.CounterVec.WithLabelValues.wp_proofCounter cv lvs ls vs dq) $$ [Hs]
  · iframe Hpkg Hs; ipureintro; exact Hl
  inext
  iintro %c ⟨%ci, %Hc, #HC, Hs⟩
  iapply HΦ
  iexists ci
  iframe Hs
  isplitr
  · ipureintro; exact Hc
  iapply (prometheus.counterSpec_of_isVecCounter wp_Inc wp_Add ci)
  iframe #

end proof

end EtcdGrove
end Perennial
