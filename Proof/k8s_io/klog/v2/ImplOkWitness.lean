/-
**Witnesses of klog's `implOk` axioms** (etcd-grove#94 N9a, 2026-12-15): `X.implSpec` of a concrete model body,
proved in every semantics instance with Lean's three axioms only, so that reading the opaque `X.impl` as the model
turns the axiom into a theorem (coordinator-E 7742304004, 7742502006). The loggers' models return (giving back the
arguments' slice and `argsOk`).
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

end witnesses

end EtcdGrove
end Perennial
