/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/NewGauge.lean`: the table entry is the `opaque`
body `NewGauge.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.NewGauge.implOk` (`ImplOk.lean`; its witness `prometheus.NewGauge.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.NewGauge.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.NewGauge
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

theorem prometheus.NewGauge.wp_proof : prometheus.NewGauge.spec (GF := GF) (hG := hG) := by
  intro o ns sub name help ho hn
  wp_start
  wp_apply (prometheus.NewGauge.implOk o ns sub name help ho hn) 
  iintro %g ⟨#HG, #HN⟩
  iapply HΦ
  isplitr
  · iexact HG
  iexact HN

end proof

end EtcdGrove
end Perennial
