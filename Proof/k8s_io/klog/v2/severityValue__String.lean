/-
Proof of `Spec/k8s_io/klog/v2/severityValue__String.lean`, over the translated body (2026-12-28).
-/
module

public import Spec.k8s_io.klog.v2.severityValue__String
public import Perennial.Proof.strconv.Link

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

theorem klog.severityValue.String.wp_proof : klog.severityValue.String.spec (GF := GF) (hG := hG) := by
  intro p v
  wp_start as Hp
  wp_auto
  wp_apply strconv.wp_FormatInt _ (W64 10) (by decide) (by decide)
  iapply HΦ
  iexact Hp

end proof

end EtcdGrove
end Perennial
