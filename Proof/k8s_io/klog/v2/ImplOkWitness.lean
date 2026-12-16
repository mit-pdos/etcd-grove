/-
**Witnesses of klog's `implOk` axioms** (etcd-grove#94 N9a, 2026-12-15): `X.implSpec` of a concrete model body,
proved in every semantics instance with Lean's three axioms only, so that reading the opaque `X.impl` as the model
turns the axiom into a theorem (coordinator-E 7742304004, 7742502006). The loggers' models return (giving back the
arguments' slice and `argsOk`); `Background`'s returns the zero `Logger`.
-/
module

public import Proof.k8s_io.klog.v2.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- `Background`'s model: the zero `Logger`. -/
theorem klog.Background.implOk_witness :
    klog.Background.implSpec (GF := GF) (hG := hG)
      (λ: <>, #(zero_val github_com.go_logr.logr.Logger) : val) := by
  wp_start
  iapply HΦ
  itrivial

/-- `Errorf`'s model: it returns. -/
theorem klog.Errorf.implOk_witness :
    klog.Errorf.implSpec (GF := GF) (hG := hG) (λ: "f", λ: "args", #() : val) := by
  intro f args xs dq
  wp_start as Hpre
  iapply HΦ
  iexact Hpre

/-- `Warningf`'s model: it returns. -/
theorem klog.Warningf.implOk_witness :
    klog.Warningf.implSpec (GF := GF) (hG := hG) (λ: "f", λ: "args", #() : val) := by
  intro f args xs dq
  wp_start as Hpre
  iapply HΦ
  iexact Hpre

/-- `Verbose.InfoS`'s model: it returns. -/
theorem klog.Verbose.InfoS.implOk_witness :
    klog.Verbose.InfoS.implSpec (GF := GF) (hG := hG) (λ: "v", λ: "msg", λ: "args", #() : val) := by
  intro v msg args xs dq _
  wp_start as Hpre
  iapply HΦ
  iexact Hpre

/-- `Verbose.Infof`'s model: it returns. -/
theorem klog.Verbose.Infof.implOk_witness :
    klog.Verbose.Infof.implSpec (GF := GF) (hG := hG) (λ: "v", λ: "f", λ: "args", #() : val) := by
  intro v f args xs dq
  wp_start as Hpre
  iapply HΦ
  iexact Hpre

end witnesses

end EtcdGrove
end Perennial
