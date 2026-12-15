/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/NewHistogramVec.lean`: the table entry is the `opaque`
body `NewHistogramVec.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.NewHistogramVec.implOk` (`ImplOk.lean`; its witness `prometheus.NewHistogramVec.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.NewHistogramVec.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.NewHistogramVec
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

theorem prometheus.NewHistogramVec.wp_proof : prometheus.NewHistogramVec.spec (GF := GF) (hG := hG) := by
  intro o ns sub name help bk bs ls s dq dq' ho hn hl hb hle
  wp_start as ⟨Hs, Hb⟩
  wp_apply (prometheus.NewHistogramVec.implOk o ns sub name help bk bs ls s dq dq' ho hn hl hb hle) $$ [$Hs $Hb]
  iintro %v ⟨%Hv, #HN⟩
  iapply HΦ
  isplitr
  · ipureintro; exact Hv
  iexact HN

end proof

end EtcdGrove
end Perennial
