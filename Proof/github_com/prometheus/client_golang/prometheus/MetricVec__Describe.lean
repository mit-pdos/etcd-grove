/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/MetricVec__Describe.lean`, over the real body
(#94 N1, 2026-12-15).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.MetricVec__Describe
public import Spec.github_com.prometheus.client_golang.prometheus.metricMap__Describe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode prometheus.metric

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

theorem prometheus.MetricVec.Describe.wp_proof
    (wp_mmDescribe : prometheus.metricMap.Describe.spec (GF := GF) (hG := hG)) :
    prometheus.MetricVec.Describe.spec (GF := GF) (hG := hG) := by
  intro mv mm p γ ch P R sent
  wp_start as ⟨#Hmm, #Hd, #Hspsc, Hprod, HP⟩
  wp_auto
  wp_apply (wp_mmDescribe mm p γ ch P R sent) $$ [$Hd $Hspsc $Hprod $HP] as Hprod
  iapply HΦ
  iexact Hprod

end proof

end EtcdGrove
end Perennial
