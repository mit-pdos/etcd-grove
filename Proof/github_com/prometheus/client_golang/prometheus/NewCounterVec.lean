/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/NewCounterVec.lean`: the table entry is the `opaque`
body `NewCounterVec.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.NewCounterVec.implOk` (`ImplOk.lean`; its witness `prometheus.NewCounterVec.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.NewCounterVec.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.NewCounterVec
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

theorem prometheus.NewCounterVec.wp_proof : prometheus.NewCounterVec.spec (GF := GF) (hG := hG) := by
  intro o ns sub name help ls s dq ho hn hl
  wp_start as Hs
  wp_apply (prometheus.NewCounterVec.implOk o ns sub name help ls s dq ho hn hl) $$ [$Hs]
  iintro %v ⟨%Hv, #HN⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hv
  iexact HN

end proof

end EtcdGrove
end Perennial
