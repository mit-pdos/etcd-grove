/-
`Spec/k8s_io/klog/v2/loggingT__output.lean` from the axiom `klog.loggingT.output.implOk`, on the body the package's
`Assumptions` pin the method table entry to.
-/
module

public import Spec.k8s_io.klog.v2.loggingT__output
public import Proof.k8s_io.klog.v2.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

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

theorem klog.loggingT.output.wp_proof : klog.loggingT.output.spec (GF := GF) (hG := hG) := by
  intro s b bs depth file line hs
  wp_start as ⟨#Hstd, #Hleg, #Htl, Hb⟩
  wp_apply (klog.loggingT.output.implOk s b bs depth file line hs) $$ [$Hstd $Hleg $Htl $Hb]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
