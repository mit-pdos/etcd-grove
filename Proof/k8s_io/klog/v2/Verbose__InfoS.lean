/-
Proof of `Spec/k8s_io/klog/v2/Verbose__InfoS.lean` over klog's translated body: the test of `v.enabled`, which is false.
(2026-12-28; until then an axiom)
-/
module

public import Spec.k8s_io.klog.v2.Verbose__InfoS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

theorem klog.Verbose.InfoS.wp_proof : klog.Verbose.InfoS.spec (GF := GF) (hG := hG) := by
  intro v msg args hv
  wp_start
  wp_auto
  rw [hv]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
