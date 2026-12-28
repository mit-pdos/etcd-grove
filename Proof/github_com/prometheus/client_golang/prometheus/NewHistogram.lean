/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/NewHistogram.lean`: the table entry is the `opaque`
body `NewHistogram.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.NewHistogram.implOk` (`ImplOk.lean`; its witness `prometheus.NewHistogram.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.NewHistogram.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.histogram__Observe
public import Spec.github_com.prometheus.client_golang.prometheus.NewHistogram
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

theorem prometheus.NewHistogram.wp_proof
    (wp_Observe : prometheus.histogram.Observe.spec (GF := GF) (hG := hG)) :
    prometheus.NewHistogram.spec (GF := GF) (hG := hG) := by
  intro o ns sub name help s bs dq ho hb hn
  wp_start as Hs
  wp_apply (prometheus.NewHistogram.implOk o ns sub name help s bs dq ho hb hn) $$ [$Hpkg $Hs]
  iintro %h ⟨%l, %Hh, #Hok, #HN⟩
  subst Hh
  iapply HΦ
  isplitr
  rotate_left
  · isplitr
    · iexact HN
    · ipureintro; exact ⟨l, rfl⟩
  iunfold prometheus.metric.histSpec
  imodintro
  iintro %x %Ψ
  imodintro
  iintro _ HΨ
  dsimp only
  wp_apply (wp_Observe l x) $$ [$Hpkg $Hok]
  iapply HΨ
  itrivial

end proof

end EtcdGrove
end Perennial
