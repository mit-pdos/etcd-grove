/-
Proof of `Spec/k8s_io/klog/v2/loggingT__printf.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.loggingT__printf
public import Spec.k8s_io.klog.v2.loggingT__printfDepth

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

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

theorem klog.loggingT.printf.wp_proof (wp_printfDepth : klog.loggingT.printfDepth.spec (GF := GF) (hG := hG)) :
    klog.loggingT.printf.spec (GF := GF) (hG := hG) := by
  intro s f args xs dq hs
  wp_start as ⟨Hargs, Hok⟩
  try wp_auto
  wp_apply wp_printfDepth s (W64 1) f args xs dq hs $$ [$Hargs $Hok] as Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

end proof

end EtcdGrove
end Perennial
