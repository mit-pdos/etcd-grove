/-
Proof of `Spec/k8s_io/klog/v2/newFlushDaemon.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.newFlushDaemon

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

theorem klog.newFlushDaemon.wp_proof : klog.newFlushDaemon.spec (GF := GF) (hG := hG) := by
  intro flush
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
