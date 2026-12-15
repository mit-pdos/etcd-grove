/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/NewGaugeFunc.lean`: the table entry is the `opaque`
body `NewGaugeFunc.impl` (`TrustedCode/github_com/prometheus/client_golang/prometheus.lean`, goose `trusted`), whose
trust-boundary axiom `prometheus.NewGaugeFunc.implOk` (`ImplOk.lean`; its witness `prometheus.NewGaugeFunc.implOk_witness`, `ImplOkWitness.lean`, imported so that the pin gate sees it) gives the spec
(etcd-grove#94 N1, 2026-12-15; until then the axiom `prometheus.NewGaugeFunc.wp_proof` over the table entry).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.NewGaugeFunc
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

theorem prometheus.NewGaugeFunc.wp_proof : prometheus.NewGaugeFunc.spec (GF := GF) (hG := hG) := by
  intro o ns sub name help f ho
  wp_start
  wp_apply (prometheus.NewGaugeFunc.implOk o ns sub name help f ho) 
  iintro %g ⟨%_, HN⟩
  iapply HΦ
  iexact HN

end proof

end EtcdGrove
end Perennial
