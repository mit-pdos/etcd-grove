/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/CounterVec__With.lean`: the table entry is the `opaque`
body `CounterVec.With.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.CounterVec.With.implOk` (`ImplOk.lean`; its witness `prometheus.CounterVec.With.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(#102 item 9, 2026-12-22).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__With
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

theorem prometheus.CounterVec.With.wp_proof : prometheus.CounterVec.With.spec (GF := GF) (hG := hG) := by
  intro cv labels ls M dq
  wp_start as ⟨%Hl, Hs⟩
  wp_apply (prometheus.CounterVec.With.implOk cv labels ls M dq) $$ [$Hpkg $Hs]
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
