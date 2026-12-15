/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/selfCollector__Describe.lean`, over the real
body (#94 N1, 2026-12-15).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.selfCollector__Describe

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

theorem prometheus.selfCollector.Describe.wp_proof :
    prometheus.selfCollector.Describe.spec (GF := GF) (hG := hG) := by
  intro sc si p γ ch P R sent
  wp_start as ⟨#Hself, #HDesc, #Hspsc, Hprod, HP⟩
  wp_auto
  iunfold prometheus.metric.descReturns at HDesc
  wp_apply HDesc
  try wp_auto
  wp_apply (wp_spsc_send γ ch P R sent p) $$ [$Hspsc $Hprod $HP] as Hprod
  iapply HΦ
  iexact Hprod

end proof

end EtcdGrove
end Perennial
