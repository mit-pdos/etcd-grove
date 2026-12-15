/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/CounterVec__WithLabelValues.lean`: the table entry is the `opaque`
body `CounterVec.WithLabelValues.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.CounterVec.WithLabelValues.implOk` (`ImplOk.lean`; its witness `prometheus.CounterVec.WithLabelValues.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.CounterVec.WithLabelValues.wp_proof` over the table entry).
-/
module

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

theorem prometheus.CounterVec.WithLabelValues.wp_proof : prometheus.CounterVec.WithLabelValues.spec (GF := GF) (hG := hG) := by
  intro cv lvs ls vs dq
  wp_start as ⟨%Hl, Hs⟩
  wp_apply (prometheus.CounterVec.WithLabelValues.implOk cv lvs ls vs dq) $$ [$Hpkg $Hs]
  · ipureintro; exact Hl
  iintro %c ⟨%ci, ⟨%Hc, %_⟩, #HC, Hs⟩
  iapply HΦ
  iexists ci
  isplitr
  · ipureintro; exact Hc
  isplitr
  · iexact HC
  iexact Hs

end proof

end EtcdGrove
end Perennial
